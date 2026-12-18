import type { AccessPath, IrFunction, IrNode, IrUnit, NodeId } from "../ir/types.ts";
import { mayOverlap } from "../ir/types.ts";
import { callFootprint } from "../ir/summary.ts";
import type { Footprints } from "../ir/summary.ts";

export const DATA_SPACES: ReadonlySet<string> = new Set(["storage", "local", "memory", "balance", "returndata", "transient"]);

export interface Foot {
  reads: AccessPath[];
  writes: AccessPath[];
  top: boolean;
  effect: boolean;
  pinned: string | null;
  call: { callee: string; reads: AccessPath[]; writes: AccessPath[]; top: boolean } | null;
}

export interface DepGraph {
  fn: IrFunction;
  byId: Map<NodeId, IrNode>;
  node: Map<NodeId, Foot>;
  reach: Map<NodeId, Set<NodeId>>;
  live: Set<NodeId>;
  cd: Map<NodeId, { b: NodeId; i: number }[]>;
  rawTo(d: NodeId): NodeId[];
  cdOf(b: NodeId): { u: NodeId; i: number }[];
}

export interface DepOptions {
  mask?: Map<NodeId, AccessPath[]>;
  pinAst?: Set<number>;
}

export function depGraph(unit: IrUnit, fn: IrFunction, fps: Footprints, opts: DepOptions = {}): DepGraph {
  const byId = new Map(fn.nodes.map((n) => [n.id, n]));
  const ids = fn.nodes.map((n) => n.id);
  const succ = (id: NodeId) => fn.succ[id] ?? [];

  const node = new Map<NodeId, Foot>();
  for (const n of fn.nodes) {
    const masked = opts.mask?.get(n.id) ?? [];
    const reads = [...n.reads.filter((p) => !masked.some((m) => mayOverlap(m, p))), ...(n.plus?.reads ?? [])];
    const writes = [...n.writes, ...(n.plus?.writes ?? [])];
    const cf = callFootprint(fps, unit, n);
    if (cf) {
      reads.push(...cf.reads);
      writes.push(...cf.writes);
    }
    const pinned =
      n.gen === "modifier"
        ? "modifier 展開由来（lock 解除を前へ出す壊す修復を避ける）"
        : n.src && opts.pinAst?.has(n.src.astId)
          ? "T4 で展開した modifier の _; の後ろの文（ロック解除を外部呼び出しの前へ出さない）"
          : null;
    node.set(n.id, {
      reads,
      writes,
      top: !!cf?.top,
      effect: n.roles.has("Effect") || !!n.invBreak || !!cf?.writes.some((p) => p.space === "storage"),
      pinned,
      call: cf ? { callee: n.callee!.name, reads: cf.reads, writes: cf.writes, top: cf.top } : null,
    });
  }

  const reach = new Map<NodeId, Set<NodeId>>();
  for (const s of ids) {
    const seen = new Set<NodeId>();
    const st = [...succ(s)];
    while (st.length > 0) {
      const x = st.pop()!;
      if (seen.has(x)) continue;
      seen.add(x);
      st.push(...succ(x));
    }
    reach.set(s, seen);
  }

  const revertAware = unit.assumptions.cdg !== "strict";
  const live = new Set<NodeId>([fn.exit]);
  for (const s of ids) if (!revertAware || reach.get(s)!.has(fn.exit)) live.add(s);
  if (!revertAware) live.add(fn.revert);
  const lsucc = (id: NodeId) => succ(id).filter((x) => live.has(x));

  const liveIds = ids.filter((x) => live.has(x));
  const sinks = new Set(liveIds.filter((x) => lsucc(x).length === 0));
  const pdom = new Map<NodeId, Set<NodeId>>();
  for (const x of liveIds) pdom.set(x, sinks.has(x) ? new Set([x]) : new Set(liveIds));
  for (let changed = true; changed; ) {
    changed = false;
    for (const x of liveIds) {
      if (sinks.has(x)) continue;
      let acc: Set<NodeId> | null = null;
      for (const s of lsucc(x)) {
        const p = pdom.get(s)!;
        acc = acc === null ? new Set<NodeId>(p) : new Set<NodeId>([...(acc as Set<NodeId>)].filter((y) => p.has(y)));
      }
      const next = new Set<NodeId>(acc ?? []);
      next.add(x);
      const cur = pdom.get(x)!;
      if (next.size !== cur.size || [...next].some((y) => !cur.has(y))) {
        pdom.set(x, next);
        changed = true;
      }
    }
  }
  const cd = new Map<NodeId, { b: NodeId; i: number }[]>();
  for (const b of liveIds) {
    if (lsucc(b).length < 2) continue;
    succ(b).forEach((s, i) => {
      if (!live.has(s)) return;
      for (const u of pdom.get(s)!) {
        if (u !== b && pdom.get(b)!.has(u)) continue;
        if (!cd.has(u)) cd.set(u, []);
        if (!cd.get(u)!.some((x) => x.b === b && x.i === i)) cd.get(u)!.push({ b, i });
      }
    });
  }

  const data = (ps: AccessPath[]) => ps.filter((p) => DATA_SPACES.has(p.space));
  const rawMemo = new Map<NodeId, NodeId[]>();
  const rawTo = (d: NodeId): NodeId[] => {
    const hit = rawMemo.get(d);
    if (hit) return hit;
    const fd = node.get(d)!;
    const ws = data(fd.writes);
    const out: NodeId[] = [];
    if (ws.length > 0 || fd.top) {
      for (const u of reach.get(d) ?? []) {
        const fu = node.get(u);
        if (!fu) continue;
        if (fd.top || fu.top || data(fu.reads).some((r) => ws.some((w) => mayOverlap(w, r)))) out.push(u);
      }
    }
    rawMemo.set(d, out);
    return out;
  };
  const cdOf = (b: NodeId): { u: NodeId; i: number }[] => {
    const out: { u: NodeId; i: number }[] = [];
    for (const [u, list] of cd) for (const x of list) if (x.b === b) out.push({ u, i: x.i });
    return out;
  };

  return { fn, byId, node, reach, live, cd, rawTo, cdOf };
}
