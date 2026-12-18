import type { IrFunction, NodeId } from "../ir/types.ts";
import type { DepGraph } from "./graph.ts";
import { DATA_SPACES } from "./graph.ts";
import { mayOverlap, showPath } from "../ir/types.ts";

export type Use = "unused" | "flag" | "value" | "failSide";

export interface PairClass {
  g: NodeId;
  e: NodeId;
  use: Use;
  why: string | null;
  bal?: boolean;
}

export interface Classes {
  pairs: PairClass[];
  viaCallee: NodeId[];
  balReads: Record<NodeId, NodeId[]>;
}

const ORDER: Use[] = ["value", "flag", "unused", "failSide"];

export function classify(G: DepGraph, calleeInteraction: (id: NodeId) => boolean = () => false): Classes {
  const fn: IrFunction = G.fn;
  const ids = fn.nodes.map((n) => n.id);
  const isI = (id: NodeId) => !!G.byId.get(id)?.roles.has("Interaction");
  const isE = (id: NodeId) => !!G.node.get(id)?.effect;
  const viaCallee = ids.filter((id) => calleeInteraction(id));
  const via = new Set(viaCallee);
  const gs = ids.filter((id) => isI(id) || via.has(id));
  const es = ids.filter(isE);

  type Mark = { V: Map<NodeId, string>; Vb: Set<NodeId>; ok: Set<NodeId>; fail: Set<NodeId> };
  const balReads: Record<NodeId, NodeId[]> = {};
  const isSelfBal = (p: { space: string; base: string }) => p.space === "balance" && p.base === "this";
  const marks = new Map<NodeId, Mark>();
  for (const g of gs) {
    const fe = (fn.failEdges ?? []).filter((x) => x.call === g);
    const oe = (fn.okEdges ?? []).filter((x) => x.call === g);
    const flagBranch = new Set([...fe, ...oe].map((x) => x.from));
    const known = new Set([...fe, ...oe].map((x) => `${x.from}#${x.idx}`));
    const ok = new Set<NodeId>();
    const fail = new Set<NodeId>();
    const spread = (set: Set<NodeId>, seeds: NodeId[]) => {
      const st = [...seeds];
      while (st.length > 0) {
        const u = st.pop()!;
        if (set.has(u)) continue;
        set.add(u);
        for (const x of G.cdOf(u)) st.push(x.u);
      }
    };
    for (const b of flagBranch) {
      for (const x of G.cdOf(b)) {
        if (fe.some((y) => y.from === b && y.idx === x.i)) spread(fail, [x.u]);
        else if (oe.some((y) => y.from === b && y.idx === x.i)) spread(ok, [x.u]);
      }
    }
    const gw = (G.node.get(g)?.writes ?? []).filter((p) => DATA_SPACES.has(p.space));
    const marksOf = (noBal: boolean): Map<NodeId, string> => {
      const V = new Map<NodeId, string>();
      const work: NodeId[] = [];
      const taint = (u: NodeId, why: string) => {
        if (V.has(u)) return;
        V.set(u, why);
        work.push(u);
      };
      for (const u of G.rawTo(g)) {
        if (flagBranch.has(u)) continue;
        const hits = (G.node.get(u)?.reads ?? []).filter((r) => gw.some((w) => mayOverlap(w, r)));
        const writesBal = (G.node.get(u)?.writes ?? []).some(isSelfBal);
        const isI = !!G.byId.get(u)?.roles.has("Interaction");
        if (noBal && hits.length > 0 && hits.every(isSelfBal) && !G.node.get(u)?.top && !G.node.get(g)?.top && (!writesBal || isI)) {
          if (!writesBal) (balReads[g] ??= []).push(u);
          continue;
        }
        const hit = hits[0];
        taint(u, `g の書く ${hit ? showPath(hit).replace(/:local$/, "") : "⊤"} を読む`);
      }
      for (const b of flagBranch) for (const x of G.cdOf(b)) if (!known.has(`${b}#${x.i}`)) taint(x.u, `成否フラグとほかの値を組み合わせた分岐 ${b} に依存`);
      for (const [side, set] of [["成功", ok], ["失敗", fail]] as const) {
        for (const w of set) for (const u of G.rawTo(w)) if (!set.has(u)) taint(u, `${side}の側の ${w} が書いた場所を読む`);
      }
      while (work.length > 0) {
        const v = work.pop()!;
        for (const u of G.rawTo(v)) taint(u, `${v} 経由（RAW）`);
        for (const x of G.cdOf(v)) taint(x.u, `${v} の分岐に依存`);
      }
      return V;
    };
    const V = marksOf(false);
    const Vb = isI(g) ? new Set(marksOf(true).keys()) : new Set(V.keys());
    marks.set(g, { V, Vb, ok, fail });
  }

  const risky = (g: NodeId, e: NodeId): boolean => {
    const cut = new Set([...(fn.failEdges ?? []), ...(fn.retExempt ?? [])].filter((x) => x.call === g).map((x) => `${x.from}#${x.idx}`));
    const seen = new Set<NodeId>();
    const st = [...(fn.succ[g] ?? [])];
    while (st.length > 0) {
      const x = st.pop()!;
      if (seen.has(x)) continue;
      seen.add(x);
      if (x === e) return true;
      (fn.succ[x] ?? []).forEach((s, i) => {
        if (!cut.has(`${x}#${i}`)) st.push(s);
      });
    }
    return false;
  };

  const pairs: PairClass[] = [];
  for (const g of gs) {
    const m = marks.get(g)!;
    for (const e of es) {
      if (e === g || !risky(g, e)) continue;
      const use: Use = m.V.has(e) ? "value" : m.ok.has(e) ? "flag" : m.fail.has(e) ? "failSide" : "unused";
      pairs.push({ g, e, use, why: use === "value" ? m.V.get(e)! : null, ...(use === "value" && !m.Vb.has(e) ? { bal: true } : {}) });
    }
  }
  for (const p of pairs) {
    if (p.use !== "unused") continue;
    for (const g2 of gs) {
      if (g2 === p.g || !G.reach.get(p.g)!.has(g2)) continue;
      const m2 = marks.get(g2)!;
      if ((m2.ok.has(p.e) || m2.V.has(p.e)) && risky(g2, p.e)) {
        p.use = "value";
        p.why = `後ろの呼び出し ${g2} の結果に依存`;
        break;
      }
    }
  }
  pairs.sort((x, y) => ORDER.indexOf(x.use) - ORDER.indexOf(y.use));
  return { pairs, viaCallee, balReads };
}
