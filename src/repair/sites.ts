import type { Stmt } from "../ir/surface.ts";
import type { AccessPath, Gen, IrFunction, IrKind, IrNode, IrUnit, NodeId, Src } from "../ir/types.ts";
import { CHANNELS, addPath, loc, mayOverlap, showPath } from "../ir/types.ts";
import { callFootprint, footprints } from "../ir/summary.ts";
import { buildCfg } from "../ir/cfg.ts";
import type { Built } from "../ir/cfg.ts";
import { annotate } from "../ir/annotate.ts";
import { kripkeOf, searchAll, searchViolation } from "../d1.ts";
import { witnessMode } from "../errors.ts";
import { onFailBranch } from "./obstacles.ts";
import type { ContractAnalysis, FileAnalysis } from "../pipeline.ts";
import { lineIndex } from "../frontend/solc_ast.ts";
import { a2Label } from "../a2.ts";
import type { A2Env, A2Query } from "../a2.ts";
import type { Dep, Cls, Label, DepEdge, MoveUnit, Tier, Verdict, EffectResult, MovePlan, MoveResult, MoveOutcome, MoveOptions } from "../move.ts";

export interface Seq {
  owner: NodeId;
  slot: string;
  stmts: Stmt[];
}
export interface Pos {
  seq: number;
  i: number;
}

export function ownIds(s: Stmt): NodeId[] {
  if (s.k === "for") return [`${s.id}$cond`, ...(s.init ? allIds(s.init) : []), ...(s.update ? allIds(s.update) : [])];
  return [s.id];
}

export const BLOCK_SLOT = "block";

export function blockSrc(a: Pick<FileAnalysis, "locate">, s: Stmt): Src | null {
  if (s.k !== "block" || s.at?.astId === undefined) return null;
  const l = a.locate(s.at.astId);
  return l ? { file: l.file, astId: s.at.astId, start: s.at.start ?? -1, len: s.at.len ?? 0 } : null;
}

function childSeqs(s: Stmt): [NodeId, string, Stmt[]][] {
  switch (s.k) {
    case "if":
      return [
        [s.id, "then", s.thn],
        [s.id, "else", s.els],
      ];
    case "while":
    case "doWhile":
      return [[s.id, "body", s.body]];
    case "for":
      return [[`${s.id}$cond`, "body", s.body]];
    case "try":
      return [[s.id, "ok", s.ok], ...s.catches.map((c, k) => [s.id, `catch${k + 1}`, c.body] as [NodeId, string, Stmt[]])];
    case "block":
      return [[s.id, BLOCK_SLOT, s.body]];
    default:
      return [];
  }
}

export function allIds(s: Stmt): NodeId[] {
  return [...ownIds(s), ...childSeqs(s).flatMap(([, , ss]) => ss.flatMap(allIds))];
}

export function stmtTree(fn: IrFunction, body: Stmt[]): { seqs: Seq[]; chain: Map<NodeId, Pos[]> } {
  const have = new Set(fn.nodes.map((n) => n.id));
  const seqs: Seq[] = [];
  const chain = new Map<NodeId, Pos[]>();
  const visit = (owner: NodeId, slot: string, stmts: Stmt[], prefix: Pos[]) => {
    const k = seqs.length;
    seqs.push({ owner, slot, stmts });
    stmts.forEach((s, i) => {
      const p = [...prefix, { seq: k, i }];
      for (const id of ownIds(s)) if (have.has(id)) chain.set(id, p);
      for (const [o, sl, ss] of childSeqs(s)) visit(o, sl, ss, p);
    });
  };
  visit(fn.nodes[0]!.id, "body", body, []);
  return { seqs, chain };
}

const HALT = loc("halt");
const GAS = loc("gas");
const OUT_CALL_LOC = loc("out", "call");

const overlap = (a: AccessPath, b: AccessPath) => a.space === b.space && (CHANNELS.has(a.space) || mayOverlap(a, b));

export const showLoc = (p: AccessPath): string => showPath(p).replace(/:local$/, "");

const mayAlias = (p: AccessPath) => p.space === "storage" && (p.base === "*" || p.path.some((s) => s.k === "any"));

function reachFrom(s: NodeId, es: DepEdge[]): Set<NodeId> {
  const seen = new Set([s]);
  const work = [s];
  while (work.length > 0) {
    const v = work.pop()!;
    for (const e of es) {
      if (e.from === v && !seen.has(e.to)) {
        seen.add(e.to);
        work.push(e.to);
      }
    }
  }
  return seen;
}

function reachTo(t: NodeId, es: DepEdge[]): Set<NodeId> {
  const seen = new Set([t]);
  const work = [t];
  while (work.length > 0) {
    const v = work.pop()!;
    for (const e of es) {
      if (e.to === v && !seen.has(e.from)) {
        seen.add(e.from);
        work.push(e.from);
      }
    }
  }
  return seen;
}

function shortest(s: NodeId, t: NodeId, es: DepEdge[]): NodeId[] | null {
  const prev = new Map<NodeId, NodeId | null>([[s, null]]);
  const queue = [s];
  for (let h = 0; h < queue.length; h++) {
    const v = queue[h]!;
    if (v === t) break;
    for (const e of es) {
      if (e.from === v && !prev.has(e.to)) {
        prev.set(e.to, v);
        queue.push(e.to);
      }
    }
  }
  if (!prev.has(t)) return null;
  const path: NodeId[] = [];
  for (let v: NodeId | null = t; v !== null; v = prev.get(v) ?? null) path.unshift(v);
  return path;
}

export const TMP = /\$(?:t|sc)\d+$/;

const TIER_RANK: Record<Tier, number> = { T0: 0, T1: 1, obs: 2, v32: 3, top: 4, Tinf: 5 };
const LEVELS: [Tier, Cls[]][] = [
  ["T1", ["T1"]],
  ["obs", ["T1", "obs"]],
  ["v32", ["T1", "obs", "v32"]],
  ["top", ["T1", "obs", "v32", "top"]],
];

export function empty(verdict: Verdict, reason: string, obs: string[]): MoveResult {
  return {
    verdict,
    reason,
    block: null,
    g: null,
    units: [],
    edges: [],
    eAfter: [],
    effects: [],
    mStar: [],
    newOrder: null,
    plan: null,
    a2: [],
    a1Witness: null,
    obsHint: null,
    assumptions: [],
    obs,
    reordered: null,
  };
}

export interface RoundIr {
  unit: IrUnit;
  fn: IrFunction;
  built: Built;
}

export const MAX_ROUNDS = 8;

export interface Site {
  si: NodeId;
  sj: NodeId;
  key: string;
  proper: boolean;
  seq: number;
  g: number;
}

function siteOf(chain: Map<NodeId, Pos[]>, si: NodeId, sj: NodeId): Site {
  const improper = (key: string): Site => ({ si, sj, key, proper: false, seq: -1, g: -1 });
  if (si === sj) return improper(`same|${si}`);
  const ci = chain.get(si);
  const cj = chain.get(sj);
  if (!ci || !cj) return improper(`nochain|${si}`);
  for (let k = 0; k < Math.min(ci.length, cj.length); k++) {
    if (ci[k]!.seq !== cj[k]!.seq) break;
    if (ci[k]!.i !== cj[k]!.i) {
      const seq = ci[k]!.seq;
      const g = ci[k]!.i;
      const proper = cj[k]!.i > g;
      return { si, sj, key: `${seq}|${g}|${proper ? "f" : "b"}`, proper, seq, g };
    }
  }
  return improper(`unit|${si}`);
}

export function sitesOf(ir: RoundIr): Site[] {
  if (ir.unit.assumptions.onInvBreak === "conservative") {
    const inv = ir.fn.nodes.find((n) => n.invBreak);
    if (inv) return [{ si: inv.id, sj: inv.id, key: `same|${inv.id}`, proper: false, seq: -1, g: -1 }];
  }
  const K = kripkeOf(ir.unit, ir.fn);
  const site = (id: string) => K.gadgets?.[id]?.site ?? id;
  const { chain } = stmtTree(ir.fn, ir.built.body);
  const out = new Map<string, Site>();
  for (const x of searchAll(K)) {
    const s = siteOf(chain, site(x.si), site(x.sj));
    if (!out.has(s.key)) out.set(s.key, s);
  }
  const all = [...out.values()];
  const fwd = new Set(all.filter((x) => x.proper).map((x) => `${x.seq}|${x.g}`));
  const improper = all.filter((x) => !x.proper && !(x.seq >= 0 && fwd.has(`${x.seq}|${x.g}`)));
  const proper = all.filter((x) => x.proper).sort((x, y) => x.seq - y.seq || x.g - y.g);
  return [...improper, ...proper];
}

export const MAX_STEPS = 32;

export function runRounds(a: FileAnalysis, c: ContractAnalysis, start: RoundIr, first: { si: NodeId; sj: NodeId }, opts: MoveOptions): MoveOutcome {
  const applied: MoveResult[] = [];
  let ir = start;
  let stuck: MoveResult[] = [];
  for (let k = 0; ; k++) {
    let sites = sitesOf(ir);
    if (k === 0 && sites.length === 0) sites = [siteOf(stmtTree(ir.fn, ir.built.body).chain, first.si, first.sj)];
    stuck = [];
    let hit: MoveResult | null = null;
    for (const s of sites) {
      const r = planRound(a, c, ir, s.si, s.sj, opts);
      if (k < MAX_STEPS && s.proper && r.reordered && r.mStar.length > 0) {
        hit = r;
        break;
      }
      stuck.push(r);
    }
    if (!hit) break;
    applied.push(hit);
    ir = rebuildIr(a, c, ir, hit.reordered!);
  }
  const residual = applied.length > 0 ? violationOf(ir) : null;
  const rep = stuck.find((r) => r.verdict === "deferred") ?? stuck.find((r) => r.verdict !== "excluded") ?? stuck[0];
  const verdict: Verdict = applied.length > 0 ? (residual ? "partial" : "T0") : rep!.verdict;
  const combined = applied.length > 0 ? combinePlans(applied.map((r) => r.plan)) : { plan: null, note: null };
  return { verdict, rounds: [...applied, ...stuck], plan: combined.plan, planNote: combined.note, residual, last: ir };
}

function rebuildIr(a: FileAnalysis, c: ContractAnalysis, ir: RoundIr, body: Stmt[]): RoundIr {
  const gen = new Map<string, Gen>();
  for (const n of ir.fn.nodes) if (n.gen && n.gen !== "synthetic") gen.set(n.id.replace(/\$cond$/, ""), n.gen);
  const def = c.front.def;
  const b = buildCfg(ir.fn.name, body, { file: def.file ?? def.name, gen, method: ir.built.method, exit: ir.built.exit, revert: ir.built.revert });
  const libs = ir.unit.libs;
  annotate(b, { stateVars: new Set(def.stateVars), internals: new Set(def.functions.map((f) => f.name)), assumptions: ir.unit.assumptions, ...(libs ? { lib: (name: string) => libs.get(name) } : {}) }, body);
  for (const n of b.nodes) {
    const l = n.src && n.src.astId >= 0 ? a.locate(n.src.astId) : null;
    if (l && n.src) n.src.file = l.file;
  }
  const fn: IrFunction = { ...ir.fn, entry: b.entry, nodes: b.nodes, succ: b.succ };
  return { unit: { ...ir.unit, functions: ir.unit.functions.map((f) => (f === ir.fn ? fn : f)) }, fn, built: b };
}

export function violationOf(ir: RoundIr): { si: NodeId; sj: NodeId } | null {
  if (ir.unit.assumptions.onInvBreak === "conservative") {
    const inv = ir.fn.nodes.find((n) => n.invBreak);
    if (inv) return { si: inv.id, sj: inv.id };
  }
  const K = kripkeOf(ir.unit, ir.fn);
  const w = witnessOf(K);
  if (!w) return null;
  const site = (id: string) => K.gadgets?.[id]?.site ?? id;
  return { si: site(w.si), sj: site(w.sj) };
}

function witnessOf(K: ReturnType<typeof kripkeOf>): { si: string; sj: string } | null {
  const mode = witnessMode();
  if (mode !== "last" && mode !== "mid") return searchViolation(K);
  const all = searchAll(K);
  if (all.length === 0) return null;
  return mode === "last" ? all[all.length - 1]! : all[Math.floor(all.length / 2)]!;
}

export function crossIterOf(a: FileAnalysis, ir: RoundIr): { loop: string; call: string; callAt: string; e: string; eAt: string; i: string; iAt: string } | null {
  const K = kripkeOf(ir.unit, ir.fn);
  const w = witnessOf(K);
  if (!w) return null;
  const gi = K.gadgets?.[w.si];
  const gj = K.gadgets?.[w.sj];
  if (!gi || !gj || gi.site !== gj.site) return null;
  const idx = (id: string) => Number(/#g(\d+)$/.exec(id)?.[1] ?? Number.NaN);
  if (!(idx(w.sj) < idx(w.si))) return null;
  const site = ir.fn.nodes.find((n) => n.id === gi.site);
  if (!site?.src || site.src.astId < 0) return null;
  const s = site.src;
  const loop = ir.fn.nodes.find((n) => n.kind === "LOOP_HEAD" && n.src && n.src.file === s.file && s.start >= n.src.start && s.start < n.src.start + n.src.len);
  if (!loop?.src) return null;
  const at = (astId: number | undefined) => {
    const l = astId === undefined || astId < 0 ? null : a.locate(astId);
    return l ? `${l.file}:${l.line}` : "位置なし";
  };
  const inner = (c: { fn: string; node: NodeId; in?: string; via?: unknown } | undefined) => {
    let x = c as { fn: string; node: NodeId; in?: string; via?: { fn: string; node: NodeId; in?: string; via?: unknown } } | undefined;
    while (x?.via) x = x.via;
    if (!x) return null;
    const f = ir.unit.functions.find((g) => g.name === x!.fn);
    return f?.nodes.find((n) => n.id === x!.node) ?? null;
  };
  const ni = inner(gi.cause);
  const ne = inner(gj.cause);
  if (!ni || !ne) return null;
  const short = (t: string) => (t.length > 60 ? `${t.slice(0, 57)}…` : t);
  return {
    loop: at(loop.src.astId),
    call: short(site.code),
    callAt: at(s.astId),
    e: short(ne.code),
    eAt: at(ne.src?.astId),
    i: short(ni.code),
    iAt: at(ni.src?.astId),
  };
}

function planRound(a: FileAnalysis, c: ContractAnalysis, ir: RoundIr, iNode: NodeId, jNode: NodeId, opts: MoveOptions): MoveResult {
  const { unit, fn, built } = ir;
  const obs = opts.obs ?? [...unit.assumptions.obs];

  if (iNode === jNode) {
    const x = crossIterOf(a, ir);
    if (x) return empty("excluded", `ループ（${x.loop}）の中の \`${x.call}\`（${x.callAt}）で、次の回の呼び先の中の書き込みが、前の回の外部呼び出しの後ろに来る（呼び先の 1 回の中では書き込みが先）`, obs);
    return empty(fn.nodes.find((n) => n.id === iNode)?.invBreak ? "excluded" : "deferred", `s_i と s_j が同じ頂点 ${iNode} に写る（違反が内部呼び出しの中で閉じている）`, obs);
  }
  const { seqs, chain } = stmtTree(fn, built.body);
  const ci = chain.get(iNode);
  const cj = chain.get(jNode);
  if (!ci || !cj) return empty("excluded", "証人の頂点が文の木に見つからない", obs);
  let L = -1;
  for (let k = 0; k < Math.min(ci.length, cj.length); k++) {
    if (ci[k]!.seq !== cj[k]!.seq) break;
    if (ci[k]!.i !== cj[k]!.i) {
      L = k;
      break;
    }
  }
  if (L < 0) return empty("excluded", "s_i と s_j が同じ単位の中にある（ループをまたぐ違反か、分岐の条件と本体）", obs);
  const B = seqs[ci[L]!.seq]!;
  const gStmt = ci[L]!.i;
  const eStmt = cj[L]!.i;
  const block = { owner: B.owner, slot: B.slot };
  if (eStmt < gStmt) return { ...empty("excluded", "ループのバックエッジ経由の違反（P7′。B の順序で s_j が g より前）", obs), block };

  const groups: { idx: number[]; orphan: boolean }[] = [];
  let pending: number[] = [];
  B.stmts.forEach((s, i) => {
    if (TMP.test(s.id)) {
      if (i === gStmt) {
        for (const p of pending) groups.push({ idx: [p], orphan: true });
        pending = [];
        groups.push({ idx: [i], orphan: false });
      } else {
        pending.push(i);
      }
      return;
    }
    const sub = new Set(allIds(s));
    const mine = pending.filter((p) => sub.has(B.stmts[p]!.id.replace(TMP, "")));
    for (const p of pending) if (!mine.includes(p)) groups.push({ idx: [p], orphan: true });
    groups.push({ idx: [...mine, i], orphan: false });
    pending = [];
  });
  for (const p of pending) groups.push({ idx: [p], orphan: true });
  const gU = groups.findIndex((g) => g.idx.includes(gStmt));
  const eU = groups.findIndex((g) => g.idx.includes(eStmt));
  if (gU === eU) return { ...empty("excluded", "s_i と s_j が同じ単位の中にある", obs), block };

  const byId = new Map(fn.nodes.map((n) => [n.id, n]));
  const fps = footprints(unit);
  const srcFile = a.compiled.sources;
  const lineOfFile = new Map<string, (off: number) => number>();
  const linesOf = (src: Src | null): [number, number] | null => {
    if (!src || src.start < 0) return null;
    let f = lineOfFile.get(src.file);
    if (!f) {
      const sf = srcFile.find((x) => x.name === src.file);
      if (!sf) return null;
      f = lineIndex(sf.content);
      lineOfFile.set(src.file, f);
    }
    return [f(src.start), f(src.start + Math.max(0, src.len - 1))];
  };
  const haltEscapes = (n: IrNode, inUnit: Set<NodeId>) => {
    if (n.kind !== "JUMP" || (n.code !== "break" && n.code !== "continue")) return true;
    for (let p = n.parent; p !== undefined; p = byId.get(p)?.parent) {
      const q = byId.get(p);
      if (q?.kind === "LOOP_HEAD") return !inUnit.has(q.id);
    }
    return true;
  };

  const raw = groups.map((grp) => {
    const stmts = grp.idx.map((i) => B.stmts[i]!);
    const root = stmts[stmts.length - 1]!;
    const ids = stmts.flatMap(allIds).filter((id) => byId.has(id));
    const inUnit = new Set(ids);
    let reads: AccessPath[] = [];
    let writes: AccessPath[] = [];
    let top = false;
    let effect = false;
    let pinned: string | null = grp.orphan ? "正規化で生えた文（元の文が同じブロックに無い）" : null;
    const calls: MoveUnit["calls"] = [];
    let outSends = 0;
    let outOther = false;
    for (const id of ids) {
      const n = byId.get(id)!;
      if ((n.plus?.writes ?? []).some((p) => p.space === "out" && p.base === "call")) {
        if (n.sendOnly) outSends++;
        else outOther = true;
      }
      const masked = opts.mask?.get(id) ?? [];
      for (const p of n.reads) if (!masked.some((m) => mayOverlap(m, p))) reads = addPath(reads, p);
      for (const p of n.writes) writes = addPath(writes, p);
      for (const p of n.plus?.reads ?? []) reads = addPath(reads, p);
      for (const p of n.plus?.writes ?? []) if (p.space !== "halt" || haltEscapes(n, inUnit)) writes = addPath(writes, p);
      const cf = callFootprint(fps, unit, n);
      if (cf) {
        calls.push({ node: n.id, callee: n.callee!.name, reads: cf.reads, writes: cf.writes, top: cf.top });
        if (cf.top) top = true;
        for (const p of cf.reads) reads = addPath(reads, p);
        for (const p of cf.writes) writes = addPath(writes, p);
        if (cf.writes.some((p) => p.space === "storage")) effect = true;
        if (cf.writes.some((p) => p.space === "out" && p.base === "call")) outOther = true;
      }
      if (n.roles.has("Effect") || n.invBreak) effect = true;
      if (n.gen === "modifier") pinned ??= "modifier 展開由来（lock 解除を前へ出す壊す修復を避ける）";
    }
    const rootNode = byId.get(ownIds(root)[0]!);
    let src = rootNode?.src ?? null;
    if (!src && TMP.test(root.id)) src = byId.get(root.id.replace(TMP, ""))?.src ?? null;
    if (!src) src = blockSrc(a, root);
    if (!src && !pinned) pinned = "元のソースが無い";
    if (src && opts.pinAst?.has(src.astId)) pinned ??= "T4 で展開した modifier の _; の後ろの文（ロック解除を外部呼び出しの前へ出さない）";
    return {
      id: rootNode?.id ?? root.id,
      kind: rootNode?.kind ?? (root.k === "block" ? "BLOCK" : ("LOCAL" as IrKind)),
      nodes: ids,
      stmt: root,
      src,
      lines: linesOf(src),
      reads,
      writes,
      top,
      effect,
      sendOnly: outSends > 0 && !outOther,
      pinned,
      calls,
    } satisfies MoveUnit;
  });

  const O = new Set(obs);
  const gasOn = O.has("gas") || raw.some((u) => u.reads.some((p) => p.space === "gas" && p.base === "gasleft"));
  const rdOn = raw.some((u) => u.reads.some((p) => p.space === "returndata"));
  const keep = (p: AccessPath) => {
    switch (p.space) {
      case "exit":
        return O.has("revert-data");
      case "out":
        return p.base === "emit" ? O.has("emit") : O.has("call");
      case "gas":
        return gasOn;
      case "returndata":
        return rdOn;
      default:
        return true;
    }
  };
  const units: MoveUnit[] = raw.map((u) => ({
    ...u,
    reads: addPath(u.reads.filter(keep), HALT),
    writes: gasOn ? addPath(u.writes.filter(keep), GAS) : u.writes.filter(keep),
    calls: u.calls.map((x) => ({ ...x, reads: x.reads.filter(keep), writes: x.writes.filter(keep) })),
  }));
  const g = units[gU]!;

  const writesBalance = (u: MoveUnit) => u.writes.some((p) => p.space === "balance");
  const edges: DepEdge[] = [];
  for (let i = 0; i < units.length; i++) {
    for (let j = i + 1; j < units.length; j++) {
      const x = units[i]!;
      const y = units[j]!;
      if (x.top || y.top) {
        edges.push({ from: x.id, to: y.id, labels: [{ loc: "⊤", space: "top", deps: ["RAW", "WAR", "WAW"], cls: "top", a2: null, obs: [] }] });
        continue;
      }
      const m = new Map<string, { p: AccessPath; deps: Set<Dep>; src: Set<string> }>();
      const put = (p: AccessPath, dep: Dep, q: AccessPath) => {
        const k = showLoc(p);
        const e = m.get(k) ?? { p, deps: new Set<Dep>(), src: new Set<string>() };
        e.deps.add(dep);
        if (p.space === "out") e.src.add(p.base).add(q.base);
        m.set(k, e);
      };
      for (const w of x.writes) for (const r of y.reads) if (overlap(w, r)) put(w, "RAW", r);
      for (const r of x.reads) for (const w of y.writes) if (overlap(r, w)) put(w, "WAR", r);
      for (const w of x.writes) for (const v of y.writes) if (overlap(w, v)) put(w, "WAW", v);
      if (x.sendOnly && y.sendOnly) m.delete(showLoc(OUT_CALL_LOC));
      if (m.size === 0) continue;
      const labels: Label[] = [...m].map(([k, { p, deps, src }]) => {
        const ds = (["RAW", "WAR", "WAW"] as Dep[]).filter((d) => deps.has(d));
        let cls: Cls = "inf";
        let o: string[] = [];
        switch (p.space) {
          case "exit":
            cls = "obs";
            o = ["revert-data"];
            break;
          case "out":
            cls = "obs";
            o = [...src].sort();
            break;
          case "gas":
            cls = O.has("gas") ? "obs" : "inf";
            o = O.has("gas") ? ["gas"] : [];
            break;
          case "halt":
            cls = "inf";
            break;
          case "balance":
            cls = writesBalance(x) && writesBalance(y) ? "inf" : "v32";
            break;
          case "returndata":
            cls = "inf";
            break;
          case "callee":
            cls = "inf";
            break;
          default:
            cls = ds.length === 1 && ds[0] === "WAR" ? "T1" : "inf";
        }
        const a2 = p.space === "exit" ? "exit" : mayAlias(p) ? "alias" : null;
        return { loc: k, space: p.space, deps: ds, cls, a2, obs: o, path: p };
      });
      edges.push({ from: x.id, to: y.id, labels });
    }
  }

  const eAfter = units.filter((u, k) => k > gU && u.effect && !onFailBranch(fn, g, u)).map((u) => u.id);
  const assumptions = [
    ...(unit.assumptions.externalEffect === "none" ? ["A-NR"] : []),
    ...(gasOn ? [] : ["A-GAS"]),
  ];
  const base: MoveResult = {
    ...empty("excluded", "", obs),
    reason: null,
    block,
    g: g.id,
    units,
    edges,
    eAfter,
    assumptions,
  };
  if (eAfter.length === 0) return { ...base, reason: "g より後ろに Effect を含む単位が無い" };

  const fwdA1 = reachFrom(g.id, edges);
  const stuckA1 = eAfter.filter((e) => fwdA1.has(e));
  const a1Witness = stuckA1.length > 0 ? shortest(g.id, stuckA1[0]!, edges) : null;
  const cand = edges.filter((e) => e.labels.every((l) => l.a2 !== null));
  const relevant: DepEdge[] = [];
  if (stuckA1.length > 0 && cand.length > 0) {
    const without = edges.filter((e) => !cand.includes(e));
    const reachWithout = reachFrom(g.id, without);
    for (const e of stuckA1) {
      if (reachWithout.has(e)) continue;
      const back = reachTo(e, edges);
      for (const ce of cand) if (fwdA1.has(ce.from) && back.has(ce.to) && !relevant.includes(ce)) relevant.push(ce);
    }
  }
  const env: A2Env = { a, fn, units, g: gU, block, z3: opts.z3, name: opts.name ?? fn.name };
  const unitOf = new Map(units.map((u) => [u.id, u]));
  const queries: A2Query[] = [];
  const unasked: DepEdge[] = [];
  for (const ce of relevant.slice(0, 24)) {
    const qs = ce.labels.map((l) => a2Label(env, unitOf.get(ce.from)!, unitOf.get(ce.to)!, l));
    queries.push(...qs);
    if (opts.z3 && qs.every((q) => q.answer === "unsat")) ce.removedByA2 = true;
    if (!opts.z3 && qs.every((q) => q.answer === "skipped" && q.promising)) unasked.push(ce);
  }
  const live = edges.filter((e) => !e.removedByA2);

  const decided = decide(units, gU, eAfter, live);
  const res: MoveResult = {
    ...base,
    verdict: decided.verdict,
    effects: decided.effects,
    mStar: decided.mStar,
    a2: queries,
    a1Witness: queries.length > 0 ? a1Witness : null,
  };
  const pinnedIn = decided.mStar.map((id) => unitOf.get(id)!).find((u) => u.pinned);
  if (pinnedIn) {
    return { ...res, verdict: "excluded", reason: `動かせない単位 ${pinnedIn.id} が M* に入る（${pinnedIn.pinned}）`, mStar: decided.mStar };
  }
  const fromModifier = (id: NodeId) => byId.get(id)?.gen === "modifier" || byId.get(id.replace(TMP, ""))?.gen === "modifier";
  if (decided.mStar.length > 0 && g.nodes.some(fromModifier)) {
    return { ...res, verdict: "excluded", reason: `g（${g.id}）が modifier 展開由来で、移動先が modifier の本体の中になる`, mStar: decided.mStar };
  }

  if (!opts.z3 && unasked.length > 0 && decided.verdict !== "T0") {
    const hyp = decide(units, gU, eAfter, live.filter((e) => !unasked.includes(e)));
    if (hyp.verdict === "T0") {
      return { ...res, verdict: "T0-unconfirmed", reason: "A2 を回していない（--smt off / z3 が無い）", mStar: hyp.mStar, a1Witness };
    }
  }

  if (decided.verdict === "obs" && !opts.obs) {
    const drop = [...new Set(decided.effects.flatMap((e) => e.dropObs))].sort();
    const again = planRound(a, c, ir, iNode, jNode, { ...opts, obs: obs.filter((o) => !drop.includes(o)) });
    res.obsHint = { drop, verdict: again.verdict, mStar: again.mStar };
  }

  if (res.verdict === "T0" || res.verdict === "partial") {
    const mSet = new Set(res.mStar);
    const order = [
      ...units.slice(0, gU).map((_, k) => k),
      ...units.map((u, k) => (k > gU && mSet.has(u.id) ? k : -1)).filter((k) => k >= 0),
      gU,
      ...units.map((u, k) => (k > gU && !mSet.has(u.id) ? k : -1)).filter((k) => k >= 0),
    ];
    res.newOrder = order.map((k) => units[k]!.id);
    res.plan = planOf(a, g, units.filter((u) => mSet.has(u.id)));
    res.reordered = replaceSeq(built.body, ci[L]!.seq, order.flatMap((k) => groups[k]!.idx.map((i) => B.stmts[i]!)));
  }
  return res;
}

function replaceSeq(body: Stmt[], target: number, list: Stmt[]): Stmt[] {
  let k = 0;
  const visit = (stmts: Stmt[]): Stmt[] => {
    const me = k++;
    if (me === target) return list;
    return stmts.map((s): Stmt => {
      switch (s.k) {
        case "if": {
          const thn = visit(s.thn);
          return { ...s, thn, els: visit(s.els) };
        }
        case "while":
        case "doWhile":
        case "for":
          return { ...s, body: visit(s.body) };
        case "try": {
          const ok = visit(s.ok);
          return { ...s, ok, catches: s.catches.map((c) => ({ ...c, body: visit(c.body) })) };
        }
        case "block":
          return { ...s, body: visit(s.body) };
        default:
          return s;
      }
    });
  };
  return visit(body);
}

function combinePlans(plans: (MovePlan | null)[]): { plan: MovePlan | null; note: string | null } {
  if (plans.some((p) => p === null)) return { plan: null, note: "移動計画を出せないラウンドがある（元のソースの位置が無い単位）" };
  const ps = plans as MovePlan[];
  if (new Set(ps.map((p) => p.file)).size > 1) return { plan: null, note: "ラウンドの移動が複数のファイルにまたがる" };
  return { plan: { file: ps[0]!.file, moved: ps.flatMap((p) => p.moved) }, note: null };
}

function decide(units: MoveUnit[], gU: number, eAfter: NodeId[], D: DepEdge[]): { verdict: Verdict; effects: EffectResult[]; mStar: NodeId[] } {
  const g = units[gU]!.id;
  const fwd = reachFrom(g, D);
  const free = eAfter.filter((e) => !fwd.has(e));
  const stuck = eAfter.filter((e) => fwd.has(e));

  const anc = new Set<NodeId>();
  for (const e of free) for (const x of reachTo(e, D)) anc.add(x);
  const mStar = units.slice(gU + 1).filter((u) => anc.has(u.id)).map((u) => u.id);

  const effects: EffectResult[] = eAfter.map((e) => {
    if (!fwd.has(e)) return { unit: e, tier: "T0", witness: null, cut: [], dropObs: [] };
    let prev = D;
    for (const [tier, cut] of LEVELS) {
      const next = D.filter((d) => !d.labels.every((l) => cut.includes(l.cls)));
      if (!reachFrom(g, next).has(e)) {
        const f = reachFrom(g, prev);
        const b = reachTo(e, prev);
        const removed = prev.filter((d) => !next.includes(d) && f.has(d.from) && b.has(d.to));
        const dropObs = tier === "obs" ? [...new Set(removed.flatMap((d) => d.labels.flatMap((l) => l.obs)))].sort() : [];
        return { unit: e, tier, witness: shortest(g, e, prev), cut: removed.map((d) => ({ from: d.from, to: d.to })), dropObs };
      }
      prev = next;
    }
    return { unit: e, tier: "Tinf", witness: shortest(g, e, prev), cut: [], dropObs: [] };
  });

  let verdict: Verdict;
  if (stuck.length === 0) verdict = "T0";
  else if (free.length > 0) verdict = "partial";
  else {
    const worst = effects.reduce<Tier>((w, e) => (TIER_RANK[e.tier] > TIER_RANK[w] ? e.tier : w), "T0");
    verdict = worst === "v32" || worst === "top" ? "none" : (worst as Verdict);
  }
  return { verdict, effects, mStar };
}

function planOf(_a: FileAnalysis, g: MoveUnit, moved: MoveUnit[]): MovePlan | null {
  const gs = g.src;
  if (!gs || gs.start < 0 || moved.some((u) => !u.src || u.src.start < 0 || u.src.file !== gs.file)) return null;
  return { file: gs.file, moved: moved.map((u) => ({ unit: u.id, lines: u.lines })) };
}
