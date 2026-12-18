import type { SolNode } from "../frontend/solc_ast.ts";
import { child, parseSrc, typeString, walk } from "../frontend/solc_ast.ts";
import type { IrNode, NodeId } from "../ir/types.ts";
import type { FileAnalysis } from "../pipeline.ts";
import type { MovePlan, Verdict } from "../move.ts";
import { TMP } from "../move.ts";
import type { PlanEdit, PlanHoist, PlanRestore, PlanSite, SaveSlot, T3Decl, T3Save } from "../emit/plan_ast.ts";
import { textOf } from "../t1.ts";
import type { Ctx } from "../t1.ts";
import type { Stage1 } from "./conditions.ts";

export interface RepairPlan {
  verdict: Verdict;
  saves: { name: string; type: string; expr: string }[];
  condSaves: { name: string; expr: string; sideEffect: boolean }[];
  snaps: { name: string; type: string; expr: string }[];
  hoists: { text: string; guard: string | null; lines: [number, number]; how: "移す" | "条件ごと移す" }[];
  restores: { lines: [number, number]; names: string[] }[];
  reeval: boolean;
  plan: MovePlan | null;
  edit: PlanEdit;
}

const ctxOf = (a: FileAnalysis, file: string): Ctx | null => {
  const sf = a.compiled.sources.find((s) => s.name === file);
  if (!sf) return null;
  const byId = new Map<number, SolNode>();
  const parent = new Map<number, SolNode>();
  walk(sf.ast, (n, p) => {
    byId.set(n.id, n);
    if (p) parent.set(n.id, p);
  });
  return { byId, parent, buf: sf.content };
};

export function planRepair(a: FileAnalysis, contract: string, fnName: string, s1: Stage1): RepairPlan | string {
  const last = s1.outcome.last!;
  const byIr = new Map<NodeId, IrNode>(last.fn.nodes.map((n) => [n.id, n]));
  const srcOf = (id: NodeId) => {
    const n = byIr.get(id);
    if (n?.src && n.src.astId >= 0) return n.src;
    return TMP.test(id) ? (byIr.get(id.replace(TMP, ""))?.src ?? null) : null;
  };
  const files = new Set<string>();
  for (const s of s1.saves) files.add(s.file);
  for (const p of s1.report.conds) {
    const s = srcOf(p.e);
    if (s) files.add(s.file);
  }
  for (const r of s1.outcome.rounds) {
    const g = r.units.find((u) => u.id === r.g);
    if (g?.src && r.mStar.length > 0) files.add(g.src.file);
  }
  if (files.size > 1) return "修正が複数のソースユニットにまたがる";
  const file = [...files][0] ?? a.compiled.sources[0]!.name;
  const cx = ctxOf(a, file);
  if (!cx) return `ソースユニット ${file} が無い`;
  const used = cx.buf.toString("utf8");
  const taken = new Set<string>();
  const fresh = (stem: string) => {
    let k = 0;
    let s: string;
    do s = `${stem}${k++}`;
    while (used.includes(s) || taken.has(s));
    taken.add(s);
    return s;
  };
  const line = (n: SolNode): [number, number] => {
    const { start, len } = parseSrc(n.src);
    const lines = (x: number) => cx.buf.subarray(0, x).toString("utf8").split("\n").length;
    return [lines(start), lines(start + Math.max(0, len - 1))];
  };
  const stmtOf = (n: SolNode): SolNode => {
    let x = n;
    for (let p = cx.parent.get(x.id); p && !/Statement$|^Block$|^UncheckedBlock$/.test(x.nodeType); p = cx.parent.get(x.id)) x = p;
    return x;
  };
  const t = (n: SolNode) => textOf(cx, n).replace(/\s+/g, " ");

  const sites = new Map<number, PlanSite>();
  const siteOf = (at: number, late = false) => {
    let s = sites.get(at);
    if (!s) sites.set(at, (s = { atId: at, saves: [], conds: [], snaps: [], hoists: [], ...(late ? { late } : {}) }));
    return s;
  };
  const out: Omit<RepairPlan, "verdict" | "plan" | "edit" | "reeval"> = { saves: [], condSaves: [], snaps: [], hoists: [], restores: [] };

  const saveByKey = new Map<string, SaveSlot>();
  for (const s of s1.saves) {
    for (const rd of s.reads) {
      const key = `${s.at}\u0000${rd.type}\u0000${rd.text.replace(/\s+/g, "")}${rd.memParam !== undefined ? `\u0000${rd.node.id}` : ""}`;
      let slot = saveByKey.get(key);
      if (!slot) {
        slot = { name: fresh("__ceiOld"), type: rd.type, exprId: rd.node.id, reads: [], ...(rd.memParam !== undefined ? { memParam: rd.memParam } : {}) };
        saveByKey.set(key, slot);
        siteOf(s.at, s.late).saves.push(slot);
        out.saves.push({ name: slot.name, type: slot.type, expr: rd.text.replace(/\s+/g, " ") });
      }
      if (!slot.reads.includes(rd.node.id)) slot.reads.push(rd.node.id);
    }
  }

  const byE = new Map<NodeId, typeof s1.report.conds>();
  for (const p of s1.report.conds) {
    if (p.how === "移す" || p.how === "条件ごと移す") byE.set(p.e, [...(byE.get(p.e) ?? []), p]);
  }
  const es = [...byE.keys()].sort((x, y) => (srcOf(x)?.start ?? 0) - (srcOf(y)?.start ?? 0));
  const condSaved = new Map<number, string>();
  const restores = new Map<number, PlanRestore>();
  const moved: MovePlan["moved"] = [];
  for (const e of es) {
    const ps = byE.get(e)!;
    const p0 = ps[0]!;
    const es0 = srcOf(e);
    const eAst = es0 ? cx.byId.get(es0.astId) : undefined;
    if (!eAst || p0.at === null) return `E ${e} の文が AST に無い`;
    const stmt = stmtOf(eAst);
    const site = siteOf(p0.at);
    let hoist: PlanHoist;
    let guardText: string | null = null;
    if (p0.terms.length === 0) hoist = { kind: "move", stmt: stmt.id };
    else {
      const guard = [];
      const parts: string[] = [];
      for (const tm of p0.terms) {
        const ifNode = cx.byId.get(tm.ifAst)!;
        const cond = child(ifNode, "condition")!;
        const branchNodes = last.fn.nodes.filter((n) => n.id === tm.branch || n.id.startsWith(`${tm.branch}$`));
        const heavy = branchNodes.some((n) => n.reads.some((r) => r.space === "storage") || !!n.callee);
        if (heavy && !condSaved.has(cond.id)) {
          const name = fresh("__ceiG");
          condSaved.set(cond.id, name);
          site.conds.push({ name, cond: cond.id } satisfies T3Save);
          out.condSaves.push({ name, expr: t(cond), sideEffect: branchNodes.some((n) => !!n.callee) });
        }
        guard.push({ cond: cond.id, neg: tm.neg });
        parts.push(`${tm.neg ? "!" : ""}(${condSaved.get(cond.id) ?? t(cond)})`);
      }
      const decls: T3Decl[] = [];
      for (const d of p0.decls) {
        const ds = srcOf(d);
        const dn = ds ? cx.byId.get(ds.astId) : undefined;
        const dstmt = dn ? stmtOf(dn) : undefined;
        const vd = dstmt?.nodeType === "VariableDeclarationStatement" ? (dstmt.declarations as SolNode[])[0] : undefined;
        if (!dstmt || !vd) return `複製する宣言 ${d} が AST に無い`;
        decls.push({ stmt: dstmt.id, decl: vd.id, name: fresh("__ceiL") });
      }
      hoist = { kind: "dup", guard, decls, stmt: stmt.id };
      guardText = parts.join(" && ");
    }
    for (const p of ps) {
      if (p.use !== "flag" || !p.restore) continue;
      const asg = stmt.nodeType === "ExpressionStatement" ? child(stmt, "expression") : null;
      const lhs = asg ? child(asg, "leftHandSide") : null;
      if (!lhs) return `退避・復元の E ${e} の左辺が無い`;
      const type = typeString(lhs);
      const shared = site.saves.find((sl) => sl.type === type && t(cx.byId.get(sl.exprId)!).replace(/\s+/g, "") === t(lhs).replace(/\s+/g, ""));
      let name = shared?.name;
      if (!name) {
        name = fresh("__ceiSnap");
        site.snaps.push({ name, type, lhs: lhs.id });
        out.snaps.push({ name, type, expr: t(lhs) });
      }
      const bn = byIr.get(p.restore.branch);
      const ifAst = bn?.src ? cx.byId.get(bn.src.astId) : undefined;
      if (ifAst?.nodeType !== "IfStatement") return `成否の分岐 ${p.restore.branch} が if 文でない`;
      let r = restores.get(ifAst.id);
      if (!r) restores.set(ifAst.id, (r = { ifId: ifAst.id, failIdx: p.restore.failIdx, items: [] }));
      if (!r.items.some((x) => x.name === name)) r.items.push({ name, lhs: lhs.id });
    }
    site.hoists.push(hoist);
    out.hoists.push({ text: t(stmt), guard: guardText, lines: line(stmt), how: hoist.kind === "move" ? "移す" : "条件ごと移す" });
    moved.push({ unit: e, lines: line(stmt) });
  }
  for (const r of restores.values()) out.restores.push({ lines: line(cx.byId.get(r.ifId)!), names: r.items.map((x) => x.name) });

  const roundMoved = s1.outcome.rounds.flatMap((r) => (r.reordered && r.plan ? r.plan.moved : []));
  const edit: PlanEdit = { file, contract, fnName, sites: [...sites.values()], restores: [...restores.values()] };
  const verdict: Verdict = restores.size > 0 ? "T2" : out.hoists.length > 0 ? "T3" : out.saves.length > 0 ? "T1" : "T0";
  return { ...out, verdict, reeval: false, plan: roundMoved.length + moved.length > 0 ? { file, moved: [...roundMoved, ...moved] } : null, edit };
}
