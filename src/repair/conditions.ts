import type { SolNode } from "../frontend/solc_ast.ts";
import { child, num, parseSrc, str, typeString, walk } from "../frontend/solc_ast.ts";
import type { AccessPath, IrNode, IrUnit, NodeId } from "../ir/types.ts";
import { field, mayOverlap, showPath } from "../ir/types.ts";
import { callFootprint, footprints, summarize, summaryAt } from "../ir/summary.ts";
import type { Footprints } from "../ir/summary.ts";
import { depGraph, DATA_SPACES } from "../dep/graph.ts";
import type { DepGraph } from "../dep/graph.ts";
import { classify } from "../dep/classify.ts";
import type { Classes, Use } from "../dep/classify.ts";
import { modifierOf } from "../t4.ts";
import { astPath, findReads, pointerRebound, pureReads, Refuse, textOf } from "../t1.ts";
import type { Ctx, Read } from "../t1.ts";
import type { FileAnalysis, ContractAnalysis } from "../pipeline.ts";
import type { MoveOptions, MoveOutcome, RoundIr } from "../move.ts";
import { allIds, BLOCK_SLOT, blockSrc, crossIterOf, ownIds, runRounds, showLoc, stmtTree, TMP, violationOf } from "./sites.ts";
import type { Pos, Seq } from "./sites.ts";
import type { Stmt } from "../ir/surface.ts";

export type CondName = "同じ並び" | "前で決まる" | "前へ持っていける" | "旧値で読める" | "回をまたがない";
const NAMES: CondName[] = ["同じ並び", "前で決まる", "前へ持っていける", "旧値で読める", "回をまたがない"];

export interface CondCheck {
  n: 1 | 2 | 3 | 4 | 5;
  name: CondName;
  ok: boolean;
  by: "展開" | "読みの退避" | "条件の取り出し" | "残高の先読み" | null;
  why: string | null;
}

export interface Term {
  ifAst: number;
  neg: boolean;
  branch: NodeId;
}

export interface PairCond {
  g: NodeId;
  e: NodeId;
  use: Use;
  how: "単位ごと移す" | "移す" | "条件ごと移す" | "条件の退避" | null;
  at: number | null;
  terms: Term[];
  decls: NodeId[];
  restore: { branch: NodeId; failIdx: number } | null;
  checks: CondCheck[];
}

export interface SaveReq {
  file: string;
  at: number;
  late?: boolean;
  node: NodeId;
  locs: AccessPath[];
  reads: Read[];
  alts?: number[];
}

export interface Stage1Report {
  ok: boolean;
  reason: string | null;
  movedByUnit: number;
  conds: PairCond[];
  saves: { at: number; node: NodeId; text: string; type: string; locs: string[] }[];
  expand: NodeId | null;
  prefetch: { g: NodeId; reads: NodeId[] } | null;
  rounds: number;
}

export interface Stage1 {
  report: Stage1Report;
  outcome: MoveOutcome;
  first: MoveOutcome;
  classes: Classes;
  mask: Map<NodeId, AccessPath[]>;
  saves: SaveReq[];
  graph: DepGraph | null;
}

const MAX_ROUNDS = 8;
const VALUE_TYPE = /^(u?int\d*|bool|bytes([1-9]|[12]\d|3[0-2])|address( payable)?)$/;

const ctxMemo = new WeakMap<FileAnalysis, Map<string, Ctx>>();
function ctxOf(a: FileAnalysis, file: string): Ctx | null {
  let m = ctxMemo.get(a);
  if (!m) ctxMemo.set(a, (m = new Map()));
  if (m.has(file)) return m.get(file)!;
  const sf = a.compiled.sources.find((s) => s.name === file);
  if (!sf) return null;
  const byId = new Map<number, SolNode>();
  const parent = new Map<number, SolNode>();
  walk(sf.ast, (n, p) => {
    byId.set(n.id, n);
    if (p) parent.set(n.id, p);
  });
  const cx: Ctx = { byId, parent, buf: sf.content };
  m.set(file, cx);
  return cx;
}

function srcOfNode(byId: Map<NodeId, IrNode>, id: NodeId): IrNode["src"] {
  const n = byId.get(id);
  if (n?.src && n.src.astId >= 0) return n.src;
  if (TMP.test(id)) return byId.get(id.replace(TMP, ""))?.src ?? null;
  return null;
}

function inUnchecked(cx: Ctx, n: SolNode): boolean {
  for (let p = cx.parent.get(n.id); p; p = cx.parent.get(p.id)) if (p.nodeType === "UncheckedBlock") return true;
  return false;
}

function hasCheckedArith(n: SolNode): boolean {
  let hit = false;
  walk(n, (x) => {
    const op = str(x, "operator");
    if (x.nodeType === "BinaryOperation" && ["+", "-", "*", "**"].includes(op)) hit = true;
    if (x.nodeType === "UnaryOperation" && ["-", "++", "--"].includes(op)) hit = true;
    if (x.nodeType === "Assignment" && ["+=", "-=", "*="].includes(op)) hit = true;
  });
  return hit;
}

function whereOf(a: FileAnalysis, cx: Ctx, n: SolNode): string {
  const text = textOf(cx, n).replace(/\s+/g, " ").trim();
  const l = a.locate(n.id);
  return `\`${text.length > 60 ? `${text.slice(0, 57)}…` : text}\`（${l ? `${l.file}:${l.line}` : "位置なし"}）`;
}

function callWhere(a: FileAnalysis, cx: Ctx, n: SolNode): string {
  return whereOf(a, cx, n.nodeType === "ExpressionStatement" ? (child(n, "expression") ?? n) : n);
}

function calleeReadSite(a: FileAnalysis, unit: IrUnit, fps: Footprints, callee: string, p: AccessPath): string | null {
  const f = unit.functions.find((x) => x.name === callee);
  if (!f) return null;
  const byNode = new Map(f.nodes.map((n) => [n.id, n]));
  for (const n of f.nodes) {
    const own = [...n.reads, ...(n.plus?.reads ?? [])].some((r) => mayOverlap(r, p));
    const cf = n.kind === "CALL" && n.callee ? callFootprint(fps, unit, n) : null;
    const nested = !!cf && !cf.top && cf.reads.some((r) => mayOverlap(r, p));
    if (!own && !nested) continue;
    const src = srcOfNode(byNode, n.id);
    const cx = src ? ctxOf(a, src.file) : null;
    const st = src && cx ? cx.byId.get(src.astId) : undefined;
    if (!cx || !st) return null;
    if (nested) {
      let call: SolNode | null = null;
      walk(st, (x) => {
        const fe = x.nodeType === "FunctionCall" ? child(x, "expression") : null;
        if (!call && fe && (fe.nodeType === "Identifier" || fe.nodeType === "MemberAccess") && str(fe, fe.nodeType === "Identifier" ? "name" : "memberName") === n.callee!.name.split(".").at(-1)) call = x;
      });
      if (call) return whereOf(a, cx, call);
    }
    return callWhere(a, cx, stmtOf(cx, st));
  }
  return null;
}

function lineOf(a: FileAnalysis, n: SolNode): string {
  const l = a.locate(n.id);
  return l ? `${l.file}:${l.line}` : "位置なし";
}

function stmtOf(cx: Ctx, n: SolNode): SolNode {
  let x: SolNode = n;
  for (let p = cx.parent.get(x.id); p && !/Statement$|^Block$|^UncheckedBlock$/.test(x.nodeType); p = cx.parent.get(x.id)) x = p;
  return x;
}

export function stage1(a: FileAnalysis, c: ContractAnalysis, ir: RoundIr, first: { si: NodeId; sj: NodeId }, opts: MoveOptions): Stage1 {
  const mask = new Map<NodeId, AccessPath[]>(opts.mask ?? []);
  const saves: SaveReq[] = [];
  let w = first;
  let k = 0;
  let first0: MoveOutcome | null = null;
  for (;;) {
    const outcome = runRounds(a, c, ir, w, { ...opts, mask });
    first0 ??= outcome;
    const r = checkConditions(a, c, outcome, { ...opts, mask });
    const reportOf = (ok: boolean, reason: string | null, prefetch: Stage1Report["prefetch"] = null): Stage1 => ({
      report: {
        ok,
        reason,
        movedByUnit: outcome.rounds.filter((x) => x.reordered && (x.verdict === "T0" || x.verdict === "partial")).length,
        conds: r.conds,
        saves: saves.flatMap((s) => s.reads.map((x) => ({ at: s.at, node: s.node, text: x.text.replace(/\s+/g, " "), type: x.type, locs: s.locs.map(showPath) }))),
        expand: r.expand,
        prefetch,
        rounds: k,
      },
      outcome,
      first: first0!,
      classes: r.classes,
      mask,
      saves,
      graph: r.graph,
    });
    if (outcome.verdict === "T0-unconfirmed") return reportOf(false, "A2 を回していない（--smt off / z3 が無い）");
    if (r.expand) return reportOf(false, `g（${r.expand}）が modifier の中にある（条件 1。展開する）`);
    if (r.refused) return reportOf(false, r.refused);
    if (r.prefetch) return reportOf(false, "条件 2（前で決まる）が揃わない — 書き込みが、送金で変わったこの契約の残高を読む（残高の先読みでそろえる）", r.prefetch);
    if (r.saves.length === 0) {
      const why = placeAll(a, ir, outcome, r.graph!, saves);
      if (why && first0 !== outcome) return { ...reportOf(false, why), outcome: first0 };
      return why ? reportOf(false, why) : reportOf(true, null);
    }
    if (++k > MAX_ROUNDS) return reportOf(false, "退避する読みが決まらない");
    for (const s of r.saves) {
      mask.set(s.node, [...(mask.get(s.node) ?? []), ...s.locs]);
      for (const x of saves) {
        if (x.at !== s.at && x.reads.some((y) => s.reads.some((z) => z.node.id === y.node.id)) && !(x.alts ?? []).includes(s.at)) x.alts = [...(x.alts ?? []), s.at];
      }
      const rest = s.reads.filter((z) => !saves.some((x) => x.reads.some((y) => y.node.id === z.node.id)));
      if (rest.length > 0) saves.push(rest.length === s.reads.length ? s : { ...s, reads: rest });
    }
    w = violationOf(ir) ?? first;
  }
}

function placeAll(a: FileAnalysis, start: RoundIr, o: MoveOutcome, G: DepGraph, saves: SaveReq[]): string | null {
  const last = o.last!;
  const t0 = stmtTree(start.fn, start.built.body);
  const t1 = stmtTree(last.fn, last.built.body);
  const isLoop = (st: Stmt) => st.k === "while" || st.k === "doWhile" || st.k === "for";
  const prefix = (t: { seqs: Seq[] }, path: Pos[], common: Set<string>): Set<NodeId> => {
    const out = new Set<NodeId>();
    path.forEach((p, k) => {
      const seq = t.seqs[p.seq]!;
      for (let j = 0; j < p.i; j++) for (const id of allIds(seq.stmts[j]!)) out.add(id);
      if (k < path.length - 1) {
        const anc = seq.stmts[p.i]!;
        for (const id of ownIds(anc)) out.add(id);
        if (isLoop(anc) && !common.has(anc.id)) for (const id of allIds(anc)) out.add(id);
      }
    });
    return out;
  };
  const loopsOn = (t: { seqs: Seq[] }, path: Pos[]) =>
    new Set(
      path
        .slice(0, -1)
        .map((p) => t.seqs[p.seq]!.stmts[p.i]!)
        .filter(isLoop)
        .map((st) => st.id),
    );
  const locate = (st: Stmt): Pos | null => {
    for (const [k, q] of t1.seqs.entries()) {
      const i = q.stmts.findIndex((x) => x.id === st.id);
      if (i >= 0) return { seq: k, i };
    }
    return null;
  };
  const firstOf = (cs: Pos[][]): Pos[] | null => cs.reduce<Pos[] | null>((m, c) => (!m || c.length < m.length || (c.length === m.length && c.at(-1)!.i < m.at(-1)!.i) ? c : m), null);
  const moved = o.rounds.filter((r) => r.reordered && r.mStar.length > 0 && (r.verdict === "T0" || r.verdict === "partial"));
  for (const [i, s] of saves.entries()) {
    const cx = ctxOf(a, s.file);
    if (!cx) return `条件 4（旧値で読める）が揃わない — ソースユニット ${s.file} が無い`;
    const spots = s.reads.map((rd) => {
      const st = stmtOf(cx, rd.node);
      let ns = last.fn.nodes.filter((n) => srcOfNode(G.byId, n.id)?.astId === st.id).map((n) => n.id);
      if (ns.length === 0) ns = [s.node];
      const c0 = firstOf(ns.map((id) => t0.chain.get(id)).filter((c): c is Pos[] => !!c));
      const c1 = firstOf(ns.map((id) => t1.chain.get(id)).filter((c): c is Pos[] => !!c));
      return { rd, ns, c0, c1 };
    });
    if (spots.some((x) => !x.c0 || !x.c1)) return `条件 4（旧値で読める）が揃わない — 読みを含む ${s.node} が文の木に無い`;
    const levelOn = (c1: Pos[], pos: Pos): number => {
      const k = c1.findIndex((x) => x.seq === pos.seq);
      return k >= 0 && pos.i <= c1[k]!.i ? k : -1;
    };
    const levelOf = (pos: Pos): number => Math.min(...spots.map((x) => levelOn(x.c1!, pos)));
    const earlier = (x: Pos, y: Pos) => {
      const kx = levelOf(x);
      const ky = levelOf(y);
      return kx !== ky ? kx < ky : x.i < y.i;
    };
    let cross: { r: (typeof moved)[number]; w: (typeof moved)[number]["units"][number]; pos: Pos } | null = null;
    for (const r of moved) {
      const ig = r.units.findIndex((u) => u.id === r.g);
      const ix = r.units.findIndex((u) => u.nodes.includes(s.node));
      if (ix < 0 || ix < ig || r.mStar.includes(r.units[ix]!.id)) continue;
      const w = r.units.find((u, k) => k > ix && r.mStar.includes(u.id) && u.writes.some((p) => s.locs.some((q) => mayOverlap(p, q))));
      const pos = w ? locate(w.stmt) : null;
      if (!w || !pos || levelOf(pos) < 0) continue;
      if (!cross || earlier(pos, cross.pos)) cross = { r, w, pos };
    }
    const cands: { at: number; late: boolean; pos: Pos }[] = [];
    const groupPos = (at: number): Pos | null => {
      let base: Pos | null = null;
      for (const n of last.fn.nodes) {
        if (srcOfNode(G.byId, n.id)?.astId !== at) continue;
        const p = t1.chain.get(n.id)?.at(-1);
        if (p && (!base || p.seq < base.seq || (p.seq === base.seq && p.i < base.i))) base = p;
      }
      if (!base) {
        for (const [k, q] of t1.seqs.entries()) {
          const j = q.stmts.findIndex((st) => st.k === "block" && st.at?.astId === at);
          if (j >= 0) base = { seq: k, i: j };
        }
      }
      if (!base) return null;
      const ids = new Set<NodeId>();
      const blocks = new Set<string>();
      for (const r of moved) {
        const g = r.units.find((u) => u.id === r.g);
        if (g?.src?.astId !== at) continue;
        for (const m of r.mStar) {
          const u = r.units.find((x) => x.id === m);
          for (const id of u?.nodes ?? []) ids.add(id);
          if (u) blocks.add(u.stmt.id);
        }
      }
      const q = t1.seqs[base.seq]!;
      const j = q.stmts.findIndex((st) => blocks.has(st.id) || ownIds(st).some((id) => ids.has(id)));
      return { seq: base.seq, i: j >= 0 && j < base.i ? j : base.i };
    };
    const crossG = cross ? cross.r.units.find((u) => u.id === cross!.r.g) : undefined;
    if (cross) {
      const gp = crossG?.src ? groupPos(crossG.src.astId) : null;
      if (crossG?.src && gp) cands.push({ at: crossG.src.astId, late: false, pos: gp });
      if (cross.w.src) cands.push({ at: cross.w.src.astId, late: true, pos: cross.pos });
    } else {
      const ps = [s.at, ...(s.alts ?? [])].map((at) => ({ at, late: false, pos: groupPos(at) })).filter((x): x is { at: number; late: boolean; pos: Pos } => !!x.pos && levelOf(x.pos) >= 0);
      ps.sort((x, y) => (earlier(x.pos, y.pos) ? -1 : earlier(y.pos, x.pos) ? 1 : 0));
      if (ps[0]) cands.push(ps[0]);
    }
    const what = s.reads.map((x) => x.text.replace(/\s+/g, " ")).join(", ");
    if (cands.length === 0) return `条件 4（旧値で読める）が揃わない — 退避 ${what} の置き場所が、読みより前の、読みから見える並びに無い`;
    let why: string | null = null;
    let done = false;
    for (const cand of cands) {
      if (levelOf(cand.pos) < 0) {
        why ??= `退避 ${what} の置き場所が、読みより前の、読みから見える並びに無い`;
        continue;
      }
      const diff = new Set<NodeId>();
      for (const x of spots) {
        const path1 = [...x.c1!.slice(0, levelOn(x.c1!, cand.pos)), cand.pos];
        const common = loopsOn(t1, path1);
        const A = prefix(t0, x.c0!, common);
        const B = prefix(t1, path1, common);
        for (const id of A) if (!B.has(id)) diff.add(id);
        for (const id of B) if (!A.has(id)) diff.add(id);
        if (x.ns.length > 1) for (const id of x.ns) diff.add(id);
      }
      const between = [...diff].filter((x) => G.node.has(x));
      const top = between.find((x) => G.node.get(x)!.top);
      if (top) {
        why ??= `退避から読みまでのあいだに足跡 ⊤ の文 ${top} がある`;
        continue;
      }
      let hit: string | null = null;
      for (const x of spots) {
        const w = between.find(
          (id) => !(x.ns.length === 1 && id === x.ns[0]) && (G.node.get(id)?.writes ?? []).some((p) => (p.space === "storage" || p.space === "local") && x.rd.reads.some((q) => mayOverlap(p, q))),
        );
        if (w) {
          hit = `差し込み先から読み ${x.rd.text} までのあいだで ${w} が読む場所を書く（退避した値と読む値が食い違う）`;
          break;
        }
      }
      if (hit) {
        why ??= hit;
        continue;
      }
      let req: SaveReq[] | string;
      if (cand.late) {
        const chk = crossG?.src ? saveReq(a, last.fn, G.byId, G, [s.node], crossG.src.astId, s.file, s.locs) : "差し込み先の文が無い";
        req = typeof chk === "string" ? chk : saveReq(a, last.fn, G.byId, G, [s.node], cand.at, s.file, s.locs, [], true);
      } else req = saveReq(a, last.fn, G.byId, G, [s.node], cand.at, s.file, s.locs);
      if (typeof req === "string") {
        why ??= req;
        continue;
      }
      const next: SaveReq = { ...s, at: req[0]!.at };
      if (cand.late) next.late = true;
      else delete next.late;
      saves[i] = next;
      done = true;
      break;
    }
    if (!done) return `条件 4（旧値で読める）が揃わない — ${why}`;
  }
  return null;
}

interface CondOut {
  conds: PairCond[];
  saves: SaveReq[];
  expand: NodeId | null;
  prefetch?: { g: NodeId; reads: NodeId[] };
  refused: string | null;
  classes: Classes;
  graph: DepGraph | null;
}

const check = (n: 1 | 2 | 3 | 4 | 5, ok: boolean, by: CondCheck["by"] = null, why: string | null = null): CondCheck => ({ n, name: NAMES[n - 1]!, ok, by, why });

export function checkConditions(a: FileAnalysis, c: ContractAnalysis, o: MoveOutcome, opts: MoveOptions): CondOut {
  const last = o.last!;
  const fn = last.fn;
  const fps = footprints(last.unit);
  const sums = summarize(last.unit);
  const G = depGraph(last.unit, fn, fps, { mask: opts.mask, pinAst: opts.pinAst });
  const byId = G.byId;
  const classes = classify(G, (id) => {
    const s = summaryAt(sums, byId.get(id)!);
    return !!s && s.delta.q0 !== "q0";
  });
  const out: CondOut = { conds: [], saves: [], expand: null, refused: null, classes, graph: G };
  const obs = new Set(opts.obs ?? [...last.unit.assumptions.obs]);
  const v = a.compiled.solc.version;
  const mixedOk = v[0] === 0 && v[1] < 8;

  for (const r of o.rounds) {
    if (r.g && modifierOf(fn, r.g) && r.verdict === "excluded" && r.mStar.length > 0) {
      out.expand = r.g;
      return out;
    }
  }

  for (const r of o.rounds) {
    const g = r.units.find((u) => u.id === r.g);
    if (!g?.src) continue;
    for (const e of r.effects) {
      if (e.tier !== "T1") continue;
      for (const k of e.cut) {
        const x = r.units.find((u) => u.id === k.from);
        const edge = r.edges.find((d) => d.from === k.from && d.to === k.to);
        const W = (edge?.labels ?? []).filter((l) => l.cls === "T1" && l.path).map((l) => l.path!);
        if (!x || W.length === 0) continue;
        const req = saveReq(a, fn, byId, G, x.nodes, g.src.astId, g.src.file, W);
        if (typeof req === "string") {
          out.refused = `条件 4（旧値で読める）が揃わない — ${req}`;
          return out;
        }
        out.saves.push(...req);
      }
    }
  }
  if (out.saves.length > 0) return out;

  const pairs = classes.pairs.filter((p) => p.use !== "failSide");
  if (pairs.length === 0) {
    if (violationOf(last)) {
      const x = classes.viaCallee.length > 0 ? crossIterOf(a, last) : null;
      if (!x && classes.viaCallee.length > 0 && o.rounds.some((r) => r.reordered && r.mStar.length > 0 && (r.verdict === "T0" || r.verdict === "partial"))) return out;
      out.refused = x
        ? `条件 5（回をまたがない）が揃わない — ループ（${x.loop}）の次の回の \`${x.call}\` の中の書き込み \`${x.e}\`（${x.eAt}）が、前の回の外部呼び出し \`${x.i}\`（${x.iAt}）の後ろに来る`
        : classes.viaCallee.length > 0
          ? "条件 1（同じ並び）が揃わない — g か E が内部呼び出しの中にある（インライン化は未実装）"
          : "リスクのある対を図の上で取り出せない（違反が残っている）";
    }
    return out;
  }

  const { seqs, chain } = stmtTree(fn, last.built.body);
  const hoisted = new Set(pairs.map((p) => p.e));
  const byE = new Map<NodeId, typeof pairs>();
  for (const p of pairs) byE.set(p.e, [...(byE.get(p.e) ?? []), p]);
  const refusals: string[] = [];
  const prefetchGs = new Set<NodeId>();
  const condTmp = (e: NodeId) => TMP.test(e) && byId.get(e.replace(TMP, ""))?.kind === "BRANCH";
  for (const [e, ps] of byE) {
    if (condTmp(e)) continue;
    const pc = checkE(e, ps);
    out.conds.push(...pc.conds);
    if (pc.refused) refusals.push(pc.refused);
    for (const g of pc.prefetch ?? []) prefetchGs.add(g);
    out.saves.push(...pc.saves);
  }
  for (const [e, ps] of byE) {
    if (!condTmp(e)) continue;
    const base = e.replace(TMP, "");
    const carrier = out.conds.find((x) => x.how !== null && x.terms.some((t) => t.branch === base));
    const conds: PairCond[] = ps.map((p) => ({ g: p.g, e, use: p.use, how: null, at: carrier?.at ?? null, terms: [], decls: [], restore: null, checks: [] }));
    if (ps.some((p) => p.use === "value")) {
      for (const x of conds) x.checks.push(check(2, false, null, `E ${e} が g の結果を値として使う`));
      refusals.push(`条件 2（前で決まる）が揃わない — E ${e} が g の結果を値として使う`);
    } else if (!carrier) {
      for (const x of conds) x.checks.push(check(1, false, null, `E ${e}（if の条件の中の内部呼び出し）を前へ出す if が無い`));
      refusals.push(`条件 1（同じ並び）が揃わない — E ${e}（if の条件の中の内部呼び出し）を、条件ごと前へ出す E が無い`);
    } else {
      for (const x of conds) {
        x.how = "条件の退避";
        for (const n of [1, 2, 3, 4, 5] as const) x.checks.push(check(n, true, n === 1 ? "条件の取り出し" : null, n === 1 ? `if ${base} の条件の退避で前へ出す` : null));
      }
    }
    out.conds.push(...conds);
  }
  const modG = pairs.find((p) => modifierOf(fn, p.g));
  if (modG) {
    out.expand = modG.g;
    return out;
  }
  if (refusals.length > 0) out.refused = refusals[0]!;
  else if (prefetchGs.size > 0) {
    const g = [...prefetchGs][0]!;
    out.prefetch = { g, reads: classes.balReads[g] ?? [] };
  }
  return out;

  function checkE(
    e: NodeId,
    ps: { g: NodeId; e: NodeId; use: Use; why: string | null; bal?: boolean }[],
  ): { conds: PairCond[]; refused: string | null; saves: SaveReq[]; prefetch?: NodeId[] } {
    const worst: Use = ps.some((p) => p.use === "value") ? "value" : ps.some((p) => p.use === "flag") ? "flag" : "unused";
    const conds: PairCond[] = ps.map((p) => ({ g: p.g, e, use: p.use, how: null, at: null, terms: [], decls: [], restore: null, checks: [] }));
    const en0 = (id: NodeId) => byId.get(id)?.code ?? id;
    const fail = (n: 1 | 2 | 3 | 4 | 5, why: string, by: CondCheck["by"] = null) => {
      for (const x of conds) x.checks.push(check(n, false, by, why));
      return { conds, refused: by ? null : `条件 ${n}（${NAMES[n - 1]}）が揃わない — ${why}`, saves: [] as SaveReq[] };
    };
    const ok = (n: 1 | 2 | 3 | 4 | 5, by: CondCheck["by"] = null, why: string | null = null) => {
      for (const x of conds) x.checks.push(check(n, true, by, why));
    };

    if (worst === "value") {
      const vs = ps.filter((p) => p.use === "value");
      if (!opts.noBal && vs.every((p) => p.bal && (classes.balReads[p.g] ?? []).length > 0)) {
        for (const x of conds) x.checks.push(check(2, false, "残高の先読み", `E ${e} が、送金で変わったこの契約の残高を読む`));
        return { conds, refused: null, saves: [], prefetch: [...new Set(vs.map((p) => p.g))] };
      }
      return fail(2, `E ${e} が g の結果を値として使う（${vs[0]!.why}）。修正できない`);
    }

    const ce = chain.get(e);
    if (!ce) return fail(1, `E ${e} が文の木に無い`);
    let L = Infinity;
    const lv = new Map<NodeId, number>();
    for (const p of ps) {
      const cg = chain.get(p.g);
      if (!cg) return fail(1, `g ${p.g} が文の木に無い`);
      let k = 0;
      for (; k < Math.min(cg.length, ce.length); k++) {
        if (cg[k]!.seq !== ce[k]!.seq) return fail(5, `g ${p.g} と E ${e} が同じ文の並びに無い（別の分岐か、ループの別の回）`);
        if (cg[k]!.i !== ce[k]!.i) break;
      }
      if (k >= Math.min(cg.length, ce.length)) return fail(1, `E ${e} が g ${p.g} を含む文の中にある（g がループ・分岐の条件の中）`);
      lv.set(p.g, k);
      L = Math.min(L, k);
    }
    const seq = seqs[ce[L]!.seq]!;
    const iE = ce[L]!.i;
    let iU = Infinity;
    for (const p of ps) if (lv.get(p.g) === L) iU = Math.min(iU, chain.get(p.g)![L]!.i);
    if (iE < iU)
    return fail(5, `E ${e} が g より前にある（ループの別の回）`);
    if (iE === iU) return fail(1, `E ${e} が g を含む文の中にある`);
    const srcAt = (i: number) => srcOfNode(byId, seq.stmts[i]!.id) ?? blockSrc(a, seq.stmts[i]!);
    const astAt = (i: number) => srcAt(i)?.astId ?? -1;
    let iU0 = iU;
    while (iU0 > 0 && astAt(iU0 - 1) === astAt(iU) && astAt(iU) >= 0) iU0--;
    const at = srcAt(iU);
    if (!at) return fail(1, `差し込み先の文 ${seq.stmts[iU]!.id} に元のソースの位置が無い`);
    const cx = ctxOf(a, at.file);
    const atNode = cx?.byId.get(at.astId);
    const atParent = atNode ? cx!.parent.get(atNode.id) : undefined;
    if (!cx || !atNode || (atParent?.nodeType !== "Block" && atParent?.nodeType !== "UncheckedBlock")) {
      return fail(1, "差し込み先の文がブロックの直接の子でない（波括弧の無い分岐の本体など）");
    }
    for (const x of conds) x.at = atNode.id;

    const prefixEq = (cn: { seq: number; i: number }[]) => cn.length > L && cn.slice(0, L).every((x, k) => x.seq === ce[k]!.seq && x.i === ce[k]!.i) && cn[L]!.seq === ce[L]!.seq;
    const before = (cn: { seq: number; i: number }[]): boolean => {
      for (let k = L + 1; ; k++) {
        if (k >= cn.length) return true;
        if (k >= ce.length) return false;
        if (cn[k]!.seq !== ce[k]!.seq) return false;
        if (cn[k]!.i !== ce[k]!.i) return cn[k]!.i < ce[k]!.i;
      }
    };
    const cand: NodeId[] = [];
    for (const n of fn.nodes) {
      if (n.id === e) continue;
      const cn = chain.get(n.id);
      if (!cn || !prefixEq(cn)) continue;
      const i = cn[L]!.i;
      if (i < iU0 || i > iE) continue;
      if (i < iE || before(cn)) cand.push(n.id);
    }
    const inCand = new Set(cand);

    const flagBranches = new Set(
      ps.filter((p) => p.use === "flag").flatMap((p) => [...(fn.failEdges ?? []), ...(fn.okEdges ?? [])].filter((x) => x.call === p.g).map((x) => x.from)),
    );
    const terms: Term[] = [];
    const deps: { b: NodeId; i: number }[] = [];
    const seen = new Set<NodeId>();
    for (let todo = [e]; todo.length > 0; ) {
      const x = todo.pop()!;
      for (const d of G.cd.get(x) ?? []) {
        if (!inCand.has(d.b) || seen.has(`${d.b}#${d.i}`)) continue;
        seen.add(`${d.b}#${d.i}`);
        todo.push(d.b);
        if (!flagBranches.has(d.b)) deps.push(d);
      }
    }
    deps.sort((x, y) => (byId.get(x.b)?.src?.start ?? 0) - (byId.get(y.b)?.src?.start ?? 0));
    for (const d of deps) {
      const bn = byId.get(d.b);
      if (bn?.kind === "LOOP_HEAD") return fail(1, `E ${e} が差し込み先から E までのループ（${d.b}）の中にある`);
      const st = last.built.origin.get(d.b)?.stmt;
      const astIf = bn?.src ? cx.byId.get(bn.src.astId) : undefined;
      if (bn?.kind !== "BRANCH" || st?.k !== "if" || astIf?.nodeType !== "IfStatement") return fail(1, `E ${e} が依存する分岐 ${d.b} を条件の項にできない（try の catch 節・正規化で生えた分岐）`);
      const t = { ifAst: astIf.id, neg: d.i === 1, branch: d.b };
      const same = terms.find((x) => x.ifAst === t.ifAst);
      if (same && same.neg !== t.neg) return fail(1, `E ${e} が分岐 ${d.b} の両方の辺に依存する（条件の項にできない）`);
      if (!same) terms.push(t);
    }
    if (terms.length > 0) ok(1, "条件の取り出し", `条件の項 ${terms.length} つ`);
    else ok(1);
    ok(2);

    const tmpOf = (id: NodeId) => fn.nodes.filter((n) => n.id.startsWith(`${id}$`)).map((n) => n.id);
    const piece = new Set<NodeId>([e, ...tmpOf(e), ...terms.flatMap((t) => [t.branch, ...tmpOf(t.branch)])]);
    const others = new Set([...hoisted].filter((x) => x !== e && inCand.has(x)));
    const data = (ps2: AccessPath[]) => ps2.filter((p) => DATA_SPACES.has(p.space));
    const rangeOf = () => cand.filter((id) => !piece.has(id) && !others.has(id));
    const decls: NodeId[] = [];
    for (let changed = true; changed; ) {
      changed = false;
      const reads = [...piece].flatMap((id) => data(G.node.get(id)?.reads ?? [])).filter((p) => p.space === "local");
      for (const id of rangeOf()) {
        const n = byId.get(id)!;
        if (n.kind !== "LOCAL") continue;
        const w = data(G.node.get(id)!.writes).filter((p) => p.space === "local");
        if (w.some((q) => reads.some((r) => mayOverlap(q, r)))) {
          piece.add(id);
          for (const t of tmpOf(id)) piece.add(t);
          decls.push(id);
          changed = true;
        }
      }
    }
    const range = rangeOf();
    const innerLocal = [...piece].flatMap((id) => data(G.node.get(id)!.writes).filter((p) => p.space === "local" && id !== e));

    const isFlag = worst === "flag";
    const eStmtAst = (() => {
      const es = srcOfNode(byId, e);
      const n = es ? cx.byId.get(es.astId) : undefined;
      return n ? stmtOf(cx, n) : undefined;
    })();
    for (let k = L + 1; k < ce.length; k++) {
      if (seqs[ce[k]!.seq]!.slot !== BLOCK_SLOT) continue;
      const holder = seqs[ce[k - 1]!.seq]!.stmts[ce[k - 1]!.i]!;
      const bn = holder.at?.astId !== undefined ? cx.byId.get(holder.at.astId) : undefined;
      const un = bn?.nodeType === "UncheckedBlock";
      const what = eStmtAst ? whereOf(a, cx, eStmtAst) : `\`${en0(e)}\``;
      return fail(
        3,
        `書き込み ${what}が \`${un ? "unchecked " : ""}{ … }\`（${bn ? lineOf(a, bn) : "位置なし"}）の中にあり、ブロックごとは前へ出せない。` +
          `この文だけをブロックの外へ出すと、${un ? "算術の桁あふれの検査が変わる" : "ブロックの中で宣言した変数の見える範囲が変わる"}（ブロックを分けて包み直す修正は未実装）`,
      );
    }
    const siteUn = inUnchecked(cx, atNode);
    const copied: [string, SolNode | undefined][] = [
      ...terms.map((t): [string, SolNode | undefined] => ["複製する条件", child(cx.byId.get(t.ifAst)!, "condition") ?? undefined]),
      ...decls.map((d): [string, SolNode | undefined] => {
        const ds = srcOfNode(byId, d);
        const dn = ds ? cx.byId.get(ds.astId) : undefined;
        return ["複製する宣言", dn ? stmtOf(cx, dn) : undefined];
      }),
    ];
    for (const [what, n] of copied) {
      if (n && inUnchecked(cx, n) !== siteUn && hasCheckedArith(n)) {
        return fail(3, `${what} ${whereOf(a, cx, n)}と、前へ出す先（${lineOf(a, atNode)} の文の直前）とで、\`unchecked { … }\` の中か外かが違う（複製すると算術の桁あふれの検査が変わる）`);
      }
    }
    if (obs.has("gas") || fn.nodes.some((n) => [...n.reads, ...(n.plus?.reads ?? [])].some((p) => p.space === "gas" && p.base === "gasleft"))) {
      return fail(3, "gas を観測するか gasleft() を読む関数（文を動かすと残 gas が変わる）");
    }
    const revertWhy = (id: NodeId): string => {
      const base = id.split("$")[0]!;
      const t = terms.find((x) => x.branch === base);
      const cond = t ? child(cx.byId.get(t.ifAst)!, "condition") : null;
      const ds = decls.includes(base) ? srcOfNode(byId, base) : undefined;
      const dn = ds ? cx.byId.get(ds.astId) : undefined;
      const what =
        base === e && eStmtAst ? whereOf(a, cx, eStmtAst) : cond ? whereOf(a, cx, cond) : dn ? whereOf(a, cx, stmtOf(cx, dn)) : `\`${en0(base)}\``;
      if (!isFlag) {
        return `${what}が revert しうる。revert データを観測する（--obs に revert-data がある）ので、前へ出すと、外部呼び出しとともに revert する入力で、先に起きる revert が変わる`;
      }
      const g = ps.find((p) => p.use === "flag")!.g;
      const gs = srcOfNode(byId, g);
      const gs0 = gs ? cx.byId.get(gs.astId) : undefined;
      const gn = gs0?.nodeType === "IfStatement" ? (child(gs0, "condition") ?? gs0) : gs0;
      const gw = gn ? whereOf(a, cx, gn) : `\`${en0(g)}\``;
      return `${what}が revert しうる。元は ${gw}が成功した実行でだけ通る文なので、前へ出すと、失敗して revert しない実行でも revert するようになる`;
    };
    for (const id of piece) {
      const n = byId.get(id)!;
      const f = G.node.get(id)!;
      if (n.roles.has("Interaction")) return fail(3, `移す文 ${id} に外部呼び出しがある`);
      if (f.top) return fail(3, `移す文 ${id} の足跡が ⊤`);
      if (f.pinned) return fail(3, `移す文 ${id} を動かせない（${f.pinned}）`);
      if ((isFlag || obs.has("revert-data")) && (n.plus?.writes ?? []).some((p) => p.space === "exit")) return fail(3, revertWhy(id));
      if (obs.has("emit") && f.writes.some((p) => p.space === "out" && p.base === "emit")) return fail(3, `移す文 ${id} に観測する emit がある`);
      if (obs.has("call") && f.writes.some((p) => p.space === "out" && p.base === "call")) return fail(3, `移す文 ${id} に、外部呼び出しの順に数える呼び出しがある（public のライブラリ関数など）`);
    }
    const en = byId.get(e)!;
    if (en.kind === "CALL" && en.callee) {
      const ew = data(G.node.get(e)!.writes);
      const at = (x: NodeId): string => {
        const s0 = srcOfNode(byId, x);
        const cx0 = s0 ? ctxOf(a, s0.file) : null;
        const n0 = s0 && cx0 ? cx0.byId.get(s0.astId) : undefined;
        return n0 && cx0 ? callWhere(a, cx0, stmtOf(cx0, n0)) : `\`${en0(x)}\``;
      };
      for (const id of range) {
        const f = G.node.get(id);
        if (!f?.call || f.call.top) continue;
        const hit = f.call.reads.find((r) => ew.some((w) => mayOverlap(w, r)));
        if (!hit) continue;
        const site = calleeReadSite(a, last.unit, fps, f.call.callee, hit);
        return fail(4, `${at(id)}の中の ${site ?? `\`${f.call.callee}\``}が、${at(e)}の書く \`${showLoc(hit)}\` を読む（呼び出し先の中の読みは差し替えられない）`);
      }
    }
    if (en.kind !== "ASSIGN" && en.kind !== "UPDATE") return fail(3, `E ${e}（${en.code}）が Effect の文でない（内部呼び出しの中の Effect など）`);
    const pieceReads = [...piece].flatMap((id) => data(G.node.get(id)!.reads)).filter((r) => !innerLocal.some((q) => mayOverlap(q, r)));
    const eWrites = data(G.node.get(e)!.writes);
    const sideWrites = [...piece].filter((id) => id !== e).flatMap((id) => data(G.node.get(id)!.writes)).filter((p) => !innerLocal.some((q) => mayOverlap(q, p)));
    for (const id of range) {
      const f = G.node.get(id)!;
      if (f.top) return fail(3, `範囲の文 ${id} の足跡が ⊤`);
      const w = data(f.writes);
      const side = sideWrites.find((p) => [...data(f.reads), ...w].some((q) => mayOverlap(p, q)));
      if (side) return fail(3, `範囲の文 ${id} が、条件の副作用の書く ${showPath(side)} を読み書きする`);
      const hitR = pieceReads.find((r) => w.some((q) => mayOverlap(q, r)) && !(commutes(id, e) && eWrites.some((ew) => mayOverlap(ew, r))));
      if (hitR) return fail(3, `範囲の文 ${id} が、移す文の読む ${showPath(hitR)} を書く`);
      const hitW = eWrites.find((p) => w.some((q) => mayOverlap(p, q)));
      if (hitW && !commutes(id, e)) return fail(3, `範囲の文 ${id} と E ${e} が同じ ${showPath(hitW)} に書く`);
    }
    for (const d of decls) {
      const w = data(G.node.get(d)!.writes).filter((p) => p.space === "local");
      const re = range.find((id) => data(G.node.get(id)!.writes).some((q) => w.some((p) => mayOverlap(p, q))));
      if (re) return fail(3, `複製する宣言 ${d} の局所変数を、範囲の文 ${re} が書き換える`);
    }
    const restores = new Map<NodeId, { branch: NodeId; failIdx: number }>();
    if (isFlag) {
      const why = flagObligations(e, ps.filter((p) => p.use === "flag").map((p) => p.g), restores);
      if (why) return fail(3, why);
    }
    ok(3);

    const saves: SaveReq[] = [];
    for (const id of range) {
      const r = data(G.node.get(id)!.reads);
      const W = commutes(id, e) ? [] : eWrites.filter((p) => r.some((q) => mayOverlap(p, q)));
      if (W.length === 0) continue;
      const req = saveReq(a, fn, byId, G, [id], atNode.id, at.file, W, range);
      if (typeof req === "string") return fail(4, req);
      saves.push(...req);
    }
    if (saves.length > 0) {
      for (const x of conds) x.checks.push(check(4, false, "読みの退避", `範囲の読み ${saves.length} 個を退避する`));
    } else ok(4);
    ok(5);
    for (const x of conds) {
      x.terms = terms;
      x.decls = decls;
      x.how = terms.length > 0 ? "条件ごと移す" : "移す";
      x.restore = x.use === "flag" ? (restores.get(x.g) ?? null) : null;
    }
    return { conds, refused: null, saves };

    function commutes(id: NodeId, e2: NodeId): boolean {
      const op = (x: NodeId) => /(\+=|-=)/.exec(byId.get(x)?.code ?? "")?.[1] ?? null;
      const a1 = op(id);
      const b1 = op(e2);
      return a1 !== null && b1 !== null && (a1 === b1 || mixedOk) && !G.node.get(id)!.call;
    }

    function flagObligations(e2: NodeId, gs: NodeId[], restoresOut: Map<NodeId, { branch: NodeId; failIdx: number }>): string | null {
      const es = srcOfNode(byId, e2);
      const eAst = es && cx!.byId.get(es.astId);
      const stmt = eAst ? stmtOf(cx!, eAst) : null;
      const asg = stmt?.nodeType === "ExpressionStatement" ? child(stmt, "expression") : null;
      if (asg?.nodeType !== "Assignment") return `退避・復元の E ${e2} が代入文でない`;
      const lhs = child(asg, "leftHandSide")!;
      const ts = typeString(lhs);
      if (!VALUE_TYPE.test(ts)) return `退避・復元の E の左辺 ${textOf(cx!, lhs)} が値型でない（${ts}）`;
      let keys: AccessPath[] = [];
      try {
        const ptr = viaPointer(cx!, lhs);
        if (ptr) {
          let fnNode = cx!.parent.get(ptr.decl.id);
          while (fnNode && fnNode.nodeType !== "FunctionDefinition" && fnNode.nodeType !== "ModifierDefinition") fnNode = cx!.parent.get(fnNode.id);
          if (!fnNode) return `storage ポインタ ${str(ptr.decl, "name")} の居る関数が見つからない`;
          const rb = pointerRebound(cx!, fnNode, ptr.decl);
          if (rb) return `storage ポインタ ${str(ptr.decl, "name")} を宣言の後で指し直す（${rb}）`;
        } else {
          for (let m: SolNode | null = lhs; m; ) {
            if (m.nodeType === "IndexAccess") {
              const idx = child(m, "indexExpression");
              if (idx) keys.push(...pureReads(cx!, idx).reads);
              m = child(m, "baseExpression");
            } else if (m.nodeType === "MemberAccess") m = child(m, "expression");
            else m = null;
          }
        }
      } catch (x) {
        if (x instanceof Refuse) return x.message;
        throw x;
      }
      keys = keys.filter((p) => DATA_SPACES.has(p.space));
      const W2 = data(G.node.get(e2)!.writes);
      const movedW = [...hoisted].flatMap((x) => data(G.node.get(x)?.writes ?? []));
      for (const g of gs) {
        const gw = data(G.node.get(g)!.writes);
        const k = keys.find((p) => [...W2, ...movedW, ...gw].some((q) => mayOverlap(p, q)));
        if (k) return `左辺の添字が読む ${showPath(k)} を E か g が書く（復元が退避と別の場所を指しうる）`;
        const before = fn.nodes.find((n) => n.id !== g && n.roles.has("Interaction") && G.reach.get(n.id)?.has(g));
        if (before) return `g ${g} より前に起こりうる外部呼び出し ${before.id} がある（復元がその呼び出しの後ろの書き込みになる）`;
        const fe = (fn.failEdges ?? []).filter((x) => x.call === g);
        const branches = new Set([...fe, ...(fn.okEdges ?? []).filter((x) => x.call === g)].map((x) => x.from));
        if (branches.size !== 1 || fe.length !== 1) return `g ${g} の成否の分岐が 1 つでない（${branches.size} つ）`;
        restoresOut.set(g, { branch: fe[0]!.from, failIdx: fe[0]!.idx });
      }
      const otherW = [...hoisted].filter((x) => x !== e2).flatMap((x) => data(G.node.get(x)?.writes ?? []));
      const ow = W2.find((p) => otherW.some((q) => mayOverlap(p, q)));
      if (ow) return `退避・復元の E の書く ${showPath(ow)} を、ほかの移す文が書く`;
      return null;
    }
  }
}

function saveReq(
  a: FileAnalysis,
  fn: { nodes: IrNode[] },
  byId: Map<NodeId, IrNode>,
  G: DepGraph,
  nodes: NodeId[],
  at: number,
  file: string,
  W: AccessPath[],
  between: NodeId[] = [],
  late = false,
): SaveReq[] | string {
  const cx = ctxOf(a, file);
  if (!cx) return `ソースユニット ${file} が無い`;
  const at0 = cx.byId.get(at);
  if (!at0) return `差し込み先の文（astId ${at}）が無い`;
  const atNode = late ? stmtOf(cx, at0) : at0;
  const ancestors = new Set<number>();
  for (let p: SolNode | undefined = atNode; p; p = cx.parent.get(p.id)) ancestors.add(p.id);
  const atStart = parseSrc(atNode.src).start;
  const out: SaveReq[] = [];
  for (const id of nodes) {
    const f = G.node.get(id);
    if (f?.call && f.call.reads.some((p) => W.some((w) => mayOverlap(p, w)))) return `${id} の読みが内部呼び出し ${f.call.callee} の中にある（呼び出し先の読みは差し替えられない）`;
  }
  for (const id of nodes) {
    const s = srcOfNode(byId, id);
    if (!s || s.file !== file) return `読みを含む ${id} に、差し込み先と同じファイルの位置が無い`;
    const n = cx.byId.get(s.astId);
    if (!n) return `${id} の文が AST に無い`;
    let reads: Read[];
    try {
      reads = findReads(cx, stmtOf(cx, n), W, id);
    } catch (x) {
      if (x instanceof Refuse) return x.message;
      throw x;
    }
    if (reads.length === 0) continue;
    for (const rd of reads) {
      for (const d of late ? [] : rd.locals) {
        const scope = num(d, "scope");
        if (scope === null || !ancestors.has(scope) || parseSrc(d.src).start >= atStart) return `退避する式 ${rd.text} の局所変数 ${str(d, "name")} が差し込み先で見えていない`;
      }
      const w = between.find((x) => x !== id && (G.node.get(x)?.writes ?? []).some((p) => (p.space === "storage" || p.space === "local") && rd.reads.some((q) => mayOverlap(p, q))));
      if (w) return `差し込み先から読み ${rd.text} までのあいだで ${w} が読む場所を書く（退避した値と読む値が食い違う）`;
    }
    out.push({ file, at: atNode.id, node: id, locs: W, reads });
  }
  void fn;
  if (out.length === 0) return `${nodes.join(", ")} の中に ${W.map(showPath).join(", ")} の読みが見つからない`;
  return out;
}

interface Pointer {
  decl: SolNode;
  init: string;
  path: AccessPath;
}

const isPointerDecl = (d: SolNode | undefined): d is SolNode => {
  if (d?.nodeType !== "VariableDeclaration" || d.stateVariable === true) return false;
  const tid = (d.typeDescriptions as { typeIdentifier?: string } | undefined)?.typeIdentifier ?? "";
  return str(d, "storageLocation") === "storage" || /_storage(_ptr)?$/.test(tid);
};

function viaPointer(cx: Ctx, lhs: SolNode): Pointer | null {
  const declOf = (n: SolNode) => cx.byId.get(num(n, "referencedDeclaration") ?? -1);
  let root: SolNode = lhs;
  while (root.nodeType === "MemberAccess" || root.nodeType === "IndexAccess") root = child(root, root.nodeType === "MemberAccess" ? "expression" : "baseExpression")!;
  const lhsText = textOf(cx, lhs).replace(/\s+/g, " ");
  walk(lhs, (n) => {
    if (n !== root && n.nodeType === "Identifier" && isPointerDecl(declOf(n))) throw new Refuse(`E の左辺 ${lhsText} の添字が storage ポインタの局所変数 ${str(n, "name")} を経由する`);
  });
  const d = root.nodeType === "Identifier" ? declOf(root) : undefined;
  if (!isPointerDecl(d)) return null;
  const name = str(d, "name");
  const segs: AccessPath["path"] = [];
  for (let m = lhs; m !== root; m = child(m, "expression")!) {
    if (m.nodeType !== "MemberAccess") throw new Refuse(`E の左辺 ${lhsText} の storage ポインタ ${name} の後ろに添字がある（範囲外で revert しうる）`);
    segs.unshift(field(str(m, "memberName")));
  }
  const stmt = cx.parent.get(d.id);
  const decls = (stmt?.declarations as unknown[] | undefined) ?? [];
  const init = stmt?.nodeType === "VariableDeclarationStatement" ? child(stmt, "initialValue") : null;
  if (!init || decls.length !== 1) throw new Refuse(`E の左辺 ${lhsText} の storage ポインタ ${name} の束縛が分からない（仮引数か、初期化子の無い宣言か、組の宣言）`);
  const base = astPath(cx, init);
  const initText = textOf(cx, init).replace(/\s+/g, " ");
  if (base === "alias") throw new Refuse(`E の左辺 ${lhsText} の storage ポインタ ${name} が別の storage ポインタ（${initText}）に束縛される`);
  if (!base || typeof base !== "object" || base.space !== "storage") throw new Refuse(`E の左辺 ${lhsText} の storage ポインタ ${name} の束縛 ${initText} が状態変数の場所でない`);
  return { decl: d, init: initText, path: { ...base, path: [...base.path, ...segs] } };
}
