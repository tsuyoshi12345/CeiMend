import type { Stmt } from "./ir/surface.ts";
import type { AccessPath, IrFunction, IrKind, NodeId, Space, Src } from "./ir/types.ts";
import { loc } from "./ir/types.ts";
import { footprints, summarize, summaryAt } from "./ir/summary.ts";
import { depGraph } from "./dep/graph.ts";
import { classify } from "./dep/classify.ts";
import { stage1 } from "./repair/conditions.ts";
import type { D1Result } from "./d1.ts";
import type { Step } from "./repair/types.ts";
import { finalCheckEdit } from "./repair/final.ts";
import type { FinalCheck } from "./repair/final.ts";
import type { ContractAnalysis, FileAnalysis } from "./pipeline.ts";
import type { A2Query } from "./a2.ts";
import type { Z3Binary } from "./backend/z3.ts";
import type { NusmvBinary } from "./backend/nusmv.ts";
import { planT4 } from "./t4.ts";
import type { T4Result } from "./t4.ts";
import { planBal } from "./bal.ts";
import { planSplit } from "./split.ts";
import type { SplitResult } from "./split.ts";
import { planSendMove } from "./sendmove.ts";
import { planCalleeSplit } from "./calleesplit.ts";
import type { CalleeSplitResult } from "./calleesplit.ts";
import { planInline } from "./inline.ts";
import type { InlineResult } from "./inline.ts";
import type { SendMoveResult } from "./sendmove.ts";
import { planStatic } from "./staticize.ts";
import type { StaticResult } from "./staticize.ts";
import type { BalResult } from "./bal.ts";
import type { Compiled } from "./frontend/solc.ts";
import type { Classes } from "./dep/classify.ts";
import type { Stage1, Stage1Report } from "./repair/conditions.ts";
import type { RepairPlan } from "./repair/plan.ts";
import { planRepair } from "./repair/plan.ts";
import type { PlanEdit } from "./emit/plan_ast.ts";
import { reorderAst } from "./emit/reorder_ast.ts";
import { printSolidity } from "./emit/print.ts";
import { compiledAfter } from "./repair/final.ts";
import { CompileError, recompile } from "./frontend/solc.ts";
import { ToolError, witnessMode } from "./errors.ts";
import { empty, MAX_ROUNDS, violationOf } from "./repair/sites.ts";
import type { RoundIr } from "./repair/sites.ts";

export { allIds, ownIds, runRounds, showLoc, stmtTree, TMP, violationOf } from "./repair/sites.ts";
export type { Pos, RoundIr, Seq } from "./repair/sites.ts";

export type Dep = "RAW" | "WAR" | "WAW";

export type Cls = "T1" | "obs" | "v32" | "top" | "inf";

export interface Label {
  loc: string;
  space: Space | "top";
  deps: Dep[];
  cls: Cls;
  a2: "exit" | "alias" | null;
  obs: string[];
  path?: AccessPath;
}

export interface DepEdge {
  from: NodeId;
  to: NodeId;
  labels: Label[];
  removedByA2?: boolean;
}

export interface MoveUnit {
  id: NodeId;
  kind: IrKind | "BLOCK";
  nodes: NodeId[];
  stmt: Stmt;
  src: Src | null;
  lines: [number, number] | null;
  reads: AccessPath[];
  writes: AccessPath[];
  top: boolean;
  effect: boolean;
  pinned: string | null;
  calls: { node: NodeId; callee: string; reads: AccessPath[]; writes: AccessPath[]; top: boolean }[];
  sendOnly?: boolean;
}

export type Tier = "T0" | "T1" | "obs" | "v32" | "top" | "Tinf";

export type Verdict = "T0" | "T0-unconfirmed" | "partial" | "T1" | "T2" | "T3" | "T4" | "T5" | "T6" | "T7" | "T8" | "T9" | "T10" | "obs" | "none" | "Tinf" | "deferred" | "excluded";

export interface EffectResult {
  unit: NodeId;
  tier: Tier;
  witness: NodeId[] | null;
  cut: { from: NodeId; to: NodeId }[];
  dropObs: string[];
}

export interface MovePlan {
  file: string;
  moved: { unit: NodeId; lines: [number, number] | null }[];
}

export interface MoveResult {
  verdict: Verdict;
  reason: string | null;
  block: { owner: NodeId; slot: string } | null;
  g: NodeId | null;
  units: MoveUnit[];
  edges: DepEdge[];
  eAfter: NodeId[];
  effects: EffectResult[];
  mStar: NodeId[];
  newOrder: NodeId[] | null;
  plan: MovePlan | null;
  a2: A2Query[];
  a1Witness: NodeId[] | null;
  obsHint: { drop: string[]; verdict: Verdict; mStar: NodeId[] } | null;
  assumptions: string[];
  obs: string[];
  reordered: Stmt[] | null;
}

export interface MoveOutcome {
  verdict: Verdict;
  rounds: MoveResult[];
  plan: MovePlan | null;
  planNote: string | null;
  residual: { si: NodeId; sj: NodeId } | null;
  t4?: T4Result | null;
  bal?: BalResult | null;
  split?: SplitResult | null;
  sendmove?: SendMoveResult | null;
  staticize?: StaticResult | null;
  calleesplit?: CalleeSplitResult | null;
  inline?: InlineResult | null;
  steps?: Step[];
  final?: FinalCheck;
  unmasked?: MoveResult[];
  last?: RoundIr;
  classes?: Classes;
  repair?: Stage1Report;
  repairPlan?: Omit<RepairPlan, "edit">;
  repairEdit?: PlanEdit;
}

export interface MoveOptions {
  z3: Z3Binary | null;
  nusmv?: NusmvBinary;
  name?: string;
  obs?: string[];
  noT4?: boolean;
  noBal?: boolean;
  noSplit?: boolean;
  noSendMove?: boolean;
  noStatic?: boolean;
  noCalleeSplit?: boolean;
  noInline?: boolean;
  t10First?: boolean;
  depth?: number;
  pinAst?: Set<number>;
  mask?: Map<NodeId, AccessPath[]>;
}

export function planMove(a: FileAnalysis, c: ContractAnalysis, fn: IrFunction, d1: D1Result, opts: MoveOptions): MoveOutcome | null {
  if (!d1.violation) return null;
  const obs = opts.obs ?? [...c.unit.assumptions.obs];
  const only = (r: MoveResult): MoveOutcome => ({ verdict: r.verdict, rounds: [r], plan: r.plan, planNote: null, residual: null });
  if (d1.byInv) return only(empty("excluded", "INV 破れで違反に倒した関数（頂点の内側の順序が問題）", obs));
  const si = d1.nusmv?.si;
  const sj = d1.nusmv?.sj;
  const built = c.built.get(fn.name);
  if (!si || !sj || !built) return only(empty("excluded", "D1 の証人（s_i, s_j）が無い", obs));
  const site = (id: NodeId) => d1.model.K.gadgets?.[id]?.site ?? id;
  const w = witnessMode() === "nusmv" ? null : violationOf({ unit: c.unit, fn, built });
  return planFrom(a, c, { unit: c.unit, fn, built }, w ?? { si: site(si), sj: site(sj) }, opts);
}

export const REPAIRED: Verdict[] = ["T0", "T1", "T2", "T3", "T4", "T5", "T6", "T7", "T8", "T9", "T10"];

export function planFrom(a: FileAnalysis, c: ContractAnalysis, ir: RoundIr, first: { si: NodeId; sj: NodeId }, opts: MoveOptions): MoveOutcome {
  const s1 = stage1(a, c, ir, first, opts);
  const classes = classify(depGraph(ir.unit, ir.fn, footprints(ir.unit), { pinAst: opts.pinAst }), (id) => {
    const s = summaryAt(summarize(ir.unit), ir.fn.nodes.find((n) => n.id === id)!);
    return !!s && s.delta.q0 !== "q0";
  });
  if (s1.report.expand) return expand(a, c, ir, s1, classes, opts);
  if (s1.report.prefetch && !opts.noBal) return prefetch(a, c, ir, s1, classes, opts);
  if (!s1.report.ok) {
    const gd = opts.noT4 ? null : guard(a, c, ir, s1, classes, opts);
    if (gd) return gd;
    const sc = opts.noStatic ? null : staticize(a, c, ir, s1, classes, opts);
    if (sc) return sc;
    const sm = opts.noSendMove ? null : sendMove(a, c, ir, s1, classes, opts);
    if (sm) return sm;
    const cs = opts.noCalleeSplit ? null : calleeSplit(a, c, ir, s1, classes, opts);
    if (cs) return cs;
    const il = opts.noInline ? null : inline(a, c, ir, s1, classes, opts);
    if (il) return il;
    const sp = opts.noSplit ? null : split(a, c, ir, s1, classes, opts);
    return sp ?? refused(s1, classes, s1.report.reason, []);
  }
  let tried: InlineResult | null | undefined;
  if (opts.t10First && !opts.noInline) {
    const il = inline(a, c, ir, s1, classes, opts);
    if (il && il.verdict === "T10") return il;
    tried = il?.inline ?? null;
  }
  const keep = (o: MoveOutcome): MoveOutcome => (tried === undefined ? o : { ...o, inline: tried });
  const plan = planRepair(a, c.front.def.name, ir.fn.name, s1);
  if (typeof plan === "string") return keep(refused(s1, classes, plan, []));
  return keep(stage2(a, c, ir, s1, plan, classes, opts));
}

function refused(s1: Stage1, classes: Classes, reason: string | null, steps: Step[], stage2 = false): MoveOutcome {
  const moved = (o: MoveOutcome) => o.rounds.some((r) => r.reordered && r.mStar.length > 0 && (r.verdict === "T0" || r.verdict === "partial"));
  const last = !stage2 && s1.outcome !== s1.first && moved(s1.outcome);
  const o = last ? s1.outcome : s1.first;
  for (const r of o.rounds) if (r.reordered && (r.verdict === "T0" || r.verdict === "partial")) steps.push({ stage: "修正", rule: "単位ごと移す", ok: true, reason: null });
  const verdict: Verdict = last ? "partial" : o.verdict;
  return { ...o, verdict, classes, repair: { ...s1.report, ok: false, reason }, steps, ...(o.residual ? { final: { by: "search" as const, violation: true, witness: o.residual } } : {}) };
}

function expand(a: FileAnalysis, c: ContractAnalysis, ir: RoundIr, s1: Stage1, classes: Classes, opts: MoveOptions): MoveOutcome {
  const steps: Step[] = [];
  const depth = opts.depth ?? 0;
  if (depth >= MAX_ROUNDS || opts.noT4) return refused(s1, classes, s1.report.reason, steps);
  const t4 = planT4(a, c, ir.fn, s1.report.expand!, { ...opts, depth });
  const out: MoveOutcome = { ...s1.first, classes, repair: s1.report, steps, t4 };
  if (t4?.ok && !t4.after) {
    steps.push({ stage: "変換", rule: "展開", ok: true, reason: null });
    return { ...out, verdict: "T4", plan: null, planNote: null };
  }
  if (t4?.after) {
    steps.push({ stage: "変換", rule: "展開", ok: true, reason: null }, ...(t4.after.steps ?? []));
    const v2: Verdict = t4.ok ? "T4" : REPAIRED.includes(t4.after.verdict) ? s1.first.verdict : t4.after.verdict;
    if (!t4.ok) steps.push({ stage: "変換", rule: "展開", ok: false, reason: t4.reason });
    return { ...out, verdict: v2, plan: t4.ok ? out.plan : null, planNote: null, ...(t4.after.final ? { final: t4.after.final } : {}) };
  }
  if (t4) steps.push({ stage: "変換", rule: "展開", ok: false, reason: t4.reason });
  return { ...refused(s1, classes, t4?.reason ?? s1.report.reason, steps), ...(t4 ? { t4 } : {}) };
}

function prefetch(a: FileAnalysis, c: ContractAnalysis, ir: RoundIr, s1: Stage1, classes: Classes, opts: MoveOptions): MoveOutcome {
  const steps: Step[] = [];
  const depth = opts.depth ?? 0;
  if (depth >= MAX_ROUNDS) return refused(s1, classes, s1.report.reason, steps);
  const bal = planBal(a, c, ir, s1, classes, { ...opts, depth });
  if (bal.ok) {
    steps.push({ stage: "変換", rule: "残高の先読み", ok: true, reason: null }, ...(bal.after?.steps ?? []));
    return { ...s1.first, classes, repair: s1.report, steps, bal, verdict: "T5", plan: null, planNote: null, ...(bal.after?.final ? { final: bal.after.final } : {}) };
  }
  steps.push({ stage: "変換", rule: "残高の先読み", ok: false, reason: bal.reason });
  return { ...refused(s1, classes, bal.reason ?? s1.report.reason, steps), bal };
}

function guard(a: FileAnalysis, c: ContractAnalysis, ir: RoundIr, s1: Stage1, classes: Classes, opts: MoveOptions): MoveOutcome | null {
  const steps: Step[] = [];
  const depth = opts.depth ?? 0;
  if (depth >= MAX_ROUNDS) return null;
  const t4 = planT4(a, c, ir.fn, null, { ...opts, depth });
  if (!t4) return null;
  const out: MoveOutcome = { ...s1.first, classes, repair: s1.report, steps, t4 };
  if (t4.ok && !t4.after) {
    steps.push({ stage: "変換", rule: "展開", ok: true, reason: null });
    return { ...out, verdict: "T4", plan: null, planNote: null };
  }
  if (t4.after) {
    steps.push({ stage: "変換", rule: "展開", ok: true, reason: null }, ...(t4.after.steps ?? []));
    const v2: Verdict = t4.ok ? "T4" : REPAIRED.includes(t4.after.verdict) ? s1.first.verdict : t4.after.verdict;
    if (!t4.ok) steps.push({ stage: "変換", rule: "展開", ok: false, reason: t4.reason });
    if (!t4.ok) return { ...refused(s1, classes, s1.report.reason, steps), t4 };
    return { ...out, verdict: v2, plan: out.plan, planNote: null, ...(t4.after.final ? { final: t4.after.final } : {}) };
  }
  steps.push({ stage: "変換", rule: "展開", ok: false, reason: t4.reason });
  return { ...refused(s1, classes, s1.report.reason, steps), t4 };
}

function split(a: FileAnalysis, c: ContractAnalysis, ir: RoundIr, s1: Stage1, classes: Classes, opts: MoveOptions): MoveOutcome | null {
  const steps: Step[] = [];
  const depth = opts.depth ?? 0;
  if (depth >= MAX_ROUNDS) return null;
  const sp = planSplit(a, c, ir, { ...opts, depth });
  if (!sp) return null;
  if (sp.ok) {
    const pre = sp.back.filter((b) => b.ok).flatMap((b) => b.pre);
    for (const rule of ["呼び先の分割", "値の記録"] as const) if (pre.includes(rule)) steps.push({ stage: "変換", rule, ok: true, reason: null });
    steps.push({ stage: "修正", rule: "外部呼び出しを後ろのループへ回す", ok: true, reason: null }, ...(sp.after?.steps ?? []));
    return { ...s1.first, classes, repair: s1.report, steps, split: sp, verdict: "T6", plan: null, planNote: null, ...(sp.after?.final ? { final: sp.after.final } : {}) };
  }
  steps.push({ stage: "修正", rule: "外部呼び出しを後ろのループへ回す", ok: false, reason: sp.reason });
  return { ...refused(s1, classes, s1.report.reason, steps), split: sp };
}

function sendMove(a: FileAnalysis, c: ContractAnalysis, ir: RoundIr, s1: Stage1, classes: Classes, opts: MoveOptions): MoveOutcome | null {
  const steps: Step[] = [];
  const depth = opts.depth ?? 0;
  if (depth >= MAX_ROUNDS) return null;
  const sm = planSendMove(a, c, ir, s1.report.reason, { ...opts, depth });
  if (!sm) return null;
  if (sm.ok) {
    for (const rule of sm.back?.pre ?? []) steps.push({ stage: "変換", rule, ok: true, reason: null });
    steps.push({ stage: "修正", rule: "送金を後ろへ回す", ok: true, reason: null }, ...(sm.after?.steps ?? []));
    return { ...s1.first, classes, repair: s1.report, steps, sendmove: sm, verdict: "T7", plan: null, planNote: null, ...(sm.after?.final ? { final: sm.after.final } : {}) };
  }
  const refusedRule = sm.back?.refused ?? "送金を後ろへ回す";
  steps.push({ stage: refusedRule === "送金を後ろへ回す" ? "修正" : "変換", rule: refusedRule, ok: false, reason: sm.reason });
  return { ...refused(s1, classes, s1.report.reason, steps), sendmove: sm };
}

function calleeSplit(a: FileAnalysis, c: ContractAnalysis, ir: RoundIr, s1: Stage1, classes: Classes, opts: MoveOptions): MoveOutcome | null {
  const steps: Step[] = [];
  const depth = opts.depth ?? 0;
  if (depth >= MAX_ROUNDS) return null;
  const cs = planCalleeSplit(a, c, ir, classes, s1.report.reason, { ...opts, depth });
  if (!cs) return null;
  if (cs.ok) {
    steps.push({ stage: "変換", rule: "呼び先の分割", ok: true, reason: null }, ...(cs.after?.steps ?? []));
    return { ...s1.first, classes, repair: s1.report, steps, calleesplit: cs, verdict: "T9", plan: null, planNote: null, ...(cs.after?.final ? { final: cs.after.final } : {}) };
  }
  steps.push({ stage: "変換", rule: "呼び先の分割", ok: false, reason: cs.reason });
  return { ...refused(s1, classes, s1.report.reason, steps), calleesplit: cs };
}

function inline(a: FileAnalysis, c: ContractAnalysis, ir: RoundIr, s1: Stage1, classes: Classes, opts: MoveOptions): MoveOutcome | null {
  const steps: Step[] = [];
  const depth = opts.depth ?? 0;
  if (depth >= MAX_ROUNDS) return null;
  const il = planInline(a, c, ir, classes, { ...opts, depth });
  if (!il) return null;
  if (il.ok) {
    steps.push({ stage: "変換", rule: "呼び出しの書き写し", ok: true, reason: null }, ...(il.after?.steps ?? []));
    return { ...s1.first, classes, repair: s1.report, steps, inline: il, verdict: "T10", plan: null, planNote: null, ...(il.after?.final ? { final: il.after.final } : {}) };
  }
  steps.push({ stage: "変換", rule: "呼び出しの書き写し", ok: false, reason: il.reason });
  return { ...refused(s1, classes, s1.report.reason, steps), inline: il };
}

function staticize(a: FileAnalysis, c: ContractAnalysis, ir: RoundIr, s1: Stage1, classes: Classes, opts: MoveOptions): MoveOutcome | null {
  const steps: Step[] = [];
  const depth = opts.depth ?? 0;
  if (depth >= MAX_ROUNDS) return null;
  const sc = planStatic(a, c, ir, classes, s1.report.reason, { ...opts, depth });
  if (!sc) return null;
  if (sc.ok) {
    steps.push({ stage: "変換", rule: "STATICCALL への書き換え", ok: true, reason: null }, ...(sc.after?.steps ?? []));
    return { ...s1.first, classes, repair: s1.report, steps, staticize: sc, verdict: "T8", plan: null, planNote: null, ...(sc.after?.final ? { final: sc.after.final } : {}) };
  }
  steps.push({ stage: "変換", rule: "STATICCALL への書き換え", ok: false, reason: sc.reason });
  return { ...refused(s1, classes, s1.report.reason, steps), staticize: sc };
}

function stage2(a: FileAnalysis, c: ContractAnalysis, ir: RoundIr, s1: Stage1, plan: RepairPlan, classes: Classes, opts: MoveOptions): MoveOutcome {
  const o = s1.outcome;
  const steps: Step[] = [];
  if (plan.saves.length > 0) steps.push({ stage: "変換", rule: "退避", ok: true, reason: null });
  if (plan.hoists.some((h) => h.how === "条件ごと移す")) steps.push({ stage: "変換", rule: "条件の取り出し", ok: true, reason: null });
  for (const r of o.rounds) if (r.reordered && r.mStar.length > 0) steps.push({ stage: "修正", rule: "単位ごと移す", ok: true, reason: null });
  if (plan.hoists.some((h) => h.how === "移す")) steps.push({ stage: "修正", rule: "移す", ok: true, reason: null });
  if (plan.hoists.some((h) => h.how === "条件ごと移す")) steps.push({ stage: "修正", rule: "条件ごと移す", ok: true, reason: null });
  if (plan.restores.length > 0) steps.push({ stage: "修正", rule: "退避・復元", ok: true, reason: null });
  const { edit, ...summary } = plan;
  const base: MoveOutcome = { ...o, steps, classes, repair: s1.report, repairPlan: summary, repairEdit: edit, plan: plan.plan, planNote: null, ...(s1.outcome !== s1.first ? { unmasked: s1.first.rounds } : {}) };
  const label = `${c.front.def.name}.${ir.fn.name}`;
  const attempt = (e: PlanEdit): { comp: Compiled } | { why: string; stack: boolean; err?: unknown } => {
    const r = reorderAst(a.compiled, [{ fn: label, outcome: { ...base, repairEdit: e } }]);
    if (r.skipped.length > 0) return { why: `AST に当てられない（${r.skipped.map((s) => s.reason).join(" / ")}）`, stack: false };
    let text: string | undefined;
    try {
      text = printSolidity(a.compiled, r.ast).get(e.file);
    } catch (x) {
      return { why: `修正を当てた AST を Solidity の文に戻せない（印字に使う solc-typed-ast の誤り: ${(x as Error).message.slice(0, 300)}）`, stack: false, err: x };
    }
    if (text === undefined) return { why: `修正を当てた ${e.file} を Solidity の文に戻せない（印字の結果に ${e.file} が無い）`, stack: false, err: new Error(`${e.file} が無い`) };
    try {
      return { comp: recompile(a.compiled, new Map([[e.file, Buffer.from(text, "utf8")]])) };
    } catch (x) {
      const msg = x instanceof CompileError ? x.messages.slice(1).join(" / ") : (x as Error).message;
      return { why: `修正を当てたソースを solc がコンパイルできない（行は修正を当てたソースの行: ${msg.slice(0, 300)}）`, stack: /Stack too deep/i.test(msg), err: x };
    }
  };
  let e = edit;
  let res = attempt(e);
  if ("why" in res && res.stack && plan.condSaves.length > 0 && !plan.condSaves.some((x) => x.sideEffect)) {
    e = { ...edit, sites: edit.sites.map((s) => ({ ...s, conds: [] })) };
    res = attempt(e);
  }
  if ("why" in res) {
    if (res.err !== undefined) throw new ToolError("段 M", res.why, res.err);
    if (plan.verdict === "T0") {
      steps.push({ stage: "修正", rule: "単位ごと移す", ok: false, reason: `終わりの確かめを回せない（${res.why}）` });
      return { ...base, verdict: "T0", final: { by: "search", violation: false, witness: null } };
    }
    return refused(s1, classes, `第 2 段を当てられない — ${res.why}`, [], true);
  }
  compiledAfter.set(e, res.comp);
  if (e !== edit) base.repairPlan = { ...summary, condSaves: [], reeval: true };
  const fc = opts.nusmv ? finalCheckEdit(a, c, ir.fn.name, e, opts.nusmv) : "NuSMV が無い";
  if (typeof fc === "string" && opts.nusmv) throw new ToolError("段 M", `修正を当てたソースで、終わりの確かめ（D1）を回せない（${fc}）`);
  if (typeof fc === "string") return { ...base, repairEdit: e, verdict: plan.verdict, final: { by: "search", violation: false, witness: null } };
  return { ...base, repairEdit: e, verdict: fc.violation ? "partial" : plan.verdict, final: fc, residual: fc.witness };
}

export interface MoveReport {
  z3: Z3Binary | null;
  noZ3: "off" | "missing" | null;
  results: Map<IrFunction, MoveOutcome>;
  nusmv?: NusmvBinary;
}
