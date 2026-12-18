import type { ContractDef, Expr, FnDef } from "./ir/surface.ts";
import { flattenStmts, subExprs } from "./ir/surface.ts";
import { FULL_N, MODIFIERS_ONLY_N, NO_N, nonAtomic, normalizeFunction } from "./ir/normalize.ts";
import type { NormOptions } from "./ir/normalize.ts";
import { buildCfg } from "./ir/cfg.ts";
import type { Built } from "./ir/cfg.ts";
import { annotate, INTERACTIONS_NARROW, INTERACTIONS_WIDE } from "./ir/annotate.ts";
import { flagEdges, resultEdges } from "./ir/failure.ts";
import type { AnnCtx } from "./ir/annotate.ts";
import type { Assumptions, Creation, FailEdge, IrFunction, IrNode, IrUnit, LibCallee, LibResolver, NodeId, RetExempt } from "./ir/types.ts";
import { primaryRole } from "./ir/types.ts";
import { gadgetOf, projectCreation, summarize, summaryAt } from "./ir/summary.ts";
import type { Cause, Summaries } from "./ir/summary.ts";
import { compile } from "./frontend/solc.ts";
import type { Compiled } from "./frontend/solc.ts";
import { toSurface } from "./frontend/to_surface.ts";
import { quietContracts } from "./quiet.ts";
import type { FrontendContract, FrontendResult, FrontErratum } from "./frontend/to_surface.ts";

export { FULL_N, INTERACTIONS_NARROW, INTERACTIONS_WIDE, MODIFIERS_ONLY_N, NO_N };
export type { NormOptions };

export const DEFAULT_ASSUMPTIONS: Assumptions = {
  externalEffect: "none",
  cdg: "revert-aware",
  obs: ["assign", "call", "revert", "return"],
  check: "O1",
  interactions: INTERACTIONS_WIDE,
  onInvBreak: "conservative",
  inlineAsm: "opaque-write",
  interproc: "summary",
};

export interface BuildOptions {
  norm?: NormOptions;
  assumptions?: Partial<Assumptions>;
  entry?: string;
  creations?: Map<number, Creation>;
  lib?: LibResolver;
  quiet?: Set<number>;
}

export interface BuildResult {
  unit: IrUnit;
  built: Map<string, Built>;
  failed: { fn: string; error: string }[];
}

const slug = (s: string) => s.replace(/[^A-Za-z0-9]/g, "");

export function buildIr(contract: ContractDef, opts: BuildOptions = {}): BuildResult {
  const norm = opts.norm ?? FULL_N;
  const assumptions: Assumptions = { ...DEFAULT_ASSUMPTIONS, ...(opts.assumptions ?? {}) };
  const entryName = opts.entry ?? contract.functions[0]?.name;
  const libs = new Map<string, LibCallee>();
  const lib: LibResolver | undefined = opts.lib
    ? (name) => {
        const r = opts.lib!(name);
        if (r !== undefined && typeof r !== "string") libs.set(name, r);
        return r;
      }
    : undefined;
  const ctx: AnnCtx = {
    stateVars: new Set(contract.stateVars),
    internals: new Set(contract.functions.map((f) => f.name)),
    assumptions,
    ...(opts.creations ? { created: new Set(opts.creations.keys()) } : {}),
    ...(lib ? { lib } : {}),
    ...(opts.quiet ? { quiet: opts.quiet } : {}),
  };

  const unit: IrUnit = {
    name: contract.name,
    functions: [],
    assumptions,
    errata: [],
    ...(opts.creations && opts.creations.size > 0 ? { creations: opts.creations } : {}),
    ...(opts.lib ? { libs } : {}),
  };
  const built = new Map<string, Built>();
  const failed: { fn: string; error: string }[] = [];

  for (const fn of contract.functions) {
    try {
      const isEntry = fn.name === entryName;
      const n = normalizeFunction(fn, contract, norm);
      for (const e of n.errata) unit.errata.push({ fn: fn.name, node: e.node, what: e.what });

      for (const bad of nonAtomic(n.body, ctx.stateVars)) {
        unit.errata.push({ fn: fn.name, node: bad.id, what: `正規形に反する: ${bad.why}` });
      }

      const b = buildCfg(fn.name, n.body, {
        file: contract.file ?? contract.name,
        gen: n.gen,
        method: isEntry ? "METHOD" : `M_${slug(fn.name)}`,
        exit: isEntry ? "EXIT" : `${slug(fn.name)}_EXIT`,
        revert: isEntry ? "REVERT" : `${slug(fn.name)}_REVERT`,
      });
      const a = annotate(b, ctx, n.body);
      for (const e of a.errata) unit.errata.push({ fn: fn.name, node: e.node, what: e.what });

      const irFn: IrFunction = {
        name: fn.name,
        params: fn.params,
        ...(fn.paramLoc ? { paramLoc: fn.paramLoc } : {}),
        entry: b.entry,
        exit: b.exit,
        revert: b.revert,
        nodes: b.nodes,
        succ: b.succ,
        expandedModifiers: n.expandedModifiers,
        ...(() => {
          const fe = flagEdges(b, ctx.stateVars, fn.params);
          const re = resultEdges(b, ctx.stateVars, fn.params);
          return { failEdges: fe.fail, okEdges: fe.ok, ...(re.length > 0 ? { retEdges: re } : {}) };
        })(),
      };

      const breaks = b.nodes.filter((x) => x.invBreak);
      if (breaks.length > 0 && assumptions.onInvBreak === "exclude") {
        unit.errata.push({
          fn: fn.name,
          what: `INV 破れ ${breaks.length} 件のため解析対象から外した`,
        });
        continue;
      }
      unit.functions.push(irFn);
      built.set(fn.name, b);
    } catch (e) {
      failed.push({ fn: fn.name, error: e instanceof Error ? e.message : String(e) });
    }
  }

  return { unit, built, failed };
}

export interface InvReport {
  fn: string;
  effectful: IrNode[];
  compound: IrNode[];
  branchesAtStmtLevel: boolean;
}

export function checkInv(unit: IrUnit): InvReport[] {
  return unit.functions.map((fn) => ({
    fn: fn.name,
    effectful: fn.nodes.filter((n) => n.invBreak),
    compound: fn.nodes.filter((n) => n.roles.size > 1 && !n.invBreak),
    branchesAtStmtLevel: fn.nodes.every(
      (n) => (fn.succ[n.id] ?? []).length <= 1 || ["BRANCH", "LOOP_HEAD", "CHECK", "CALL"].includes(n.kind),
    ),
  }));
}

export const fnOf = (unit: IrUnit, name: string): IrFunction | undefined =>
  unit.functions.find((f) => f.name === name);

export const matchesFn = (name: string, query: string): boolean =>
  name === query || name.split("(")[0] === query;

export interface KripkeLike {
  name: string;
  init: string;
  states: string[];
  succ: Record<string, string[]>;
  label: Record<string, string[]>;
  gadgets?: Record<string, { site: string; cause: Cause | undefined }>;
  calls?: { site: string; fail: string }[];
  fails?: Record<string, { from: string; idx: number }>;
}

export function toKripke(
  fn: IrFunction,
  opts: { conservative?: boolean; summaries?: Summaries; failEdges?: FailEdge[]; retExempt?: RetExempt[] } = {},
): KripkeLike {
  const states = fn.nodes.map((n) => n.id);
  const succ: Record<string, string[]> = {};
  for (const [a, bs] of Object.entries(fn.succ)) succ[a] = [...bs];
  const label: Record<string, string[]> = {};
  for (const n of fn.nodes) {
    if (opts.conservative && n.invBreak) {
      label[n.id] = ["Interaction", "Effect"];
      continue;
    }
    const r = primaryRole(n);
    if (r === "Interaction" || r === "Effect") label[n.id] = [r];
  }

  const gadgets: NonNullable<KripkeLike["gadgets"]> = {};
  for (const n of opts.summaries ? fn.nodes : []) {
    const s = summaryAt(opts.summaries!, n);
    if (!s) continue;
    const g = gadgetOf(s);
    if (g.returns && g.labels.length === 0) continue;
    const ids = g.labels.length > 0 ? g.labels.map((_, k) => `${n.id}#g${k + 1}`) : [`${n.id}#rv`];
    for (const a of Object.keys(succ)) succ[a] = succ[a]!.map((b) => (b === n.id ? ids[0]! : b));
    ids.forEach((id, k) => {
      succ[id] = [ids[k + 1] ?? (g.returns ? n.id : fn.revert)];
      const l = g.labels[k];
      if (l) label[id] = [l.label];
      gadgets[id] = { site: n.id, cause: l?.cause };
    });
    states.splice(states.indexOf(n.id), 0, ...ids);
  }

  const calls: NonNullable<KripkeLike["calls"]> = [];
  const fails: NonNullable<KripkeLike["fails"]> = {};
  const atomOf = new Map<NodeId, string>();
  const exempts: { call: NodeId; from: NodeId; idx: number }[] = [...(opts.failEdges ?? []), ...(opts.retExempt ?? [])];
  for (const f of exempts) {
    let site = f.call;
    let l = label[site] ?? [];
    if (!l.includes("Interaction")) {
      const gid = Object.keys(gadgets).find((id) => gadgets[id]!.site === f.call && (label[id] ?? []).includes("Interaction"));
      if (gid) {
        site = gid;
        l = label[gid]!;
      }
    }
    if (!l.includes("Interaction") || l.includes("Effect")) continue;
    const to = succ[f.from]?.[f.idx];
    if (to === undefined) continue;
    let atom = atomOf.get(site);
    if (!atom) {
      atom = `Fail_${atomOf.size + 1}`;
      atomOf.set(site, atom);
      calls.push({ site, fail: atom });
    }
    const id = `${f.from}#f${f.idx}`;
    if (!fails[id]) {
      succ[f.from]![f.idx] = id;
      succ[id] = [to];
      label[id] = [];
      fails[id] = { from: f.from, idx: f.idx };
      states.splice(states.indexOf(f.from) + 1, 0, id);
    }
    if (!label[id]!.includes(atom)) label[id]!.push(atom);
  }

  for (const s of states) if (!succ[s] || succ[s]!.length === 0) succ[s] = [s];
  return {
    name: fn.name,
    init: fn.nodes[0]?.id ?? "METHOD",
    states,
    succ,
    label,
    ...(Object.keys(gadgets).length > 0 ? { gadgets } : {}),
    ...(calls.length > 0 ? { calls, fails } : {}),
  };
}

export interface AnalyzeOptions {
  norm?: NormOptions;
  assumptions?: Partial<Assumptions>;
  solc?: string;
  contract?: string;
  fn?: string;
}

export interface ContractAnalysis {
  front: FrontendContract;
  unit: IrUnit;
  built: Map<string, Built>;
  failed: { fn: string; error: string }[];
  inv: InvReport[];
}

export interface FileAnalysis {
  compiled: Compiled;
  norm: NormOptions;
  contracts: ContractAnalysis[];
  frontErrata: FrontErratum[];
  locate: FrontendResult["locate"];
  copies?: import("./copies.ts").CopyRows;
}

function newTargets(fns: FnDef[], modifiers: ContractDef["modifiers"] = []): Map<number, Set<string>> {
  const out = new Map<number, Set<string>>();
  const exprsOf = (e: Expr | undefined) => (e ? subExprs(e) : []);
  for (const f of [...fns, ...modifiers.map((m) => ({ ...m, name: `modifier ${m.name}` }))]) {
    const roots = [...(("modifiers" in f && f.modifiers) || []).flatMap((u) => u.args)];
    for (const s of flattenStmts(f.body)) {
      if ("e" in s) roots.push(...(s.e ? [s.e] : []));
      if (s.k === "emit") roots.push(...s.args);
    }
    for (const x of roots.flatMap(exprsOf)) {
      if (x.k === "call" && x.callee.k === "new" && x.callee.id !== undefined) {
        const set = out.get(x.callee.id) ?? new Set<string>();
        set.add(f.name);
        out.set(x.callee.id, set);
      }
    }
  }
  return out;
}

function creationBlocker(unit: IrUnit, failed: { fn: string }[], front: FrontendResult, contract: string): string | null {
  if (!unit.functions.some((f) => f.name === "<create>")) return failed.some((f) => f.fn === "<create>") ? "<create> の CFG 構成に失敗した" : "<create> が無い";
  interface Site { u: IrUnit; lib?: string; reach: Set<string> }
  const sites = new Map<string, Site>([["", { u: unit, reach: new Set(["<create>"]) }]]);
  const work: [string, string][] = [["", "<create>"]];
  while (work.length > 0) {
    const [key, name] = work.pop()!;
    const site = sites.get(key)!;
    const f = site.u.functions.find((x) => x.name === name);
    for (const n of f?.nodes ?? []) {
      const c = n.callee && !n.roles.has("Interaction") ? n.callee.name : undefined;
      if (c === undefined) continue;
      const l = site.u.functions.some((x) => x.name === c) ? undefined : site.u.libs?.get(c);
      const k = l ? l.contract : key;
      const callee = l ? l.fn.name : c;
      if (!sites.has(k)) sites.set(k, { u: l!.unit, lib: l!.contract, reach: new Set() });
      const s2 = sites.get(k)!;
      if (s2.reach.has(callee)) continue;
      s2.reach.add(callee);
      work.push([k, callee]);
    }
  }
  const main = sites.get("")!.reach;
  const label = (s: Site, fn: string) => (s.lib ? `${s.lib}.${fn}` : fn);
  const bad = failed.find((f) => main.has(f.fn));
  if (bad) return `${bad.fn} の CFG 構成に失敗した`;
  for (const s of sites.values()) {
    const un = summarize(s.u).unresolved.find((u) => s.reach.has(u.fn));
    if (un) return `${label(s, un.fn)} に本体の無い内部呼び出し ${un.callee} がある`;
  }
  for (const s of sites.values()) {
    const asm = s.u.errata.find((e) => s.reach.has(e.fn) && e.what.startsWith("インラインアセンブリ"));
    if (asm) return `${label(s, asm.fn)} にインラインアセンブリがある`;
  }
  for (const s of sites.values()) {
    const un2 = front.errata.find((e) => e.severity === "unsupported" && e.contract === (s.lib ?? contract) && e.fn !== undefined && s.reach.has(e.fn));
    if (un2) return `${label(s, un2.fn!)} にフロントエンドが写せない構文がある（${un2.what}）`;
  }
  return null;
}

export function uncountedNote(u: NonNullable<IrNode["uncounted"]>[number], at: { file: string; line: number } | null): string {
  const where = at ? `（${at.file}:${at.line}）` : "";
  const ctor = u.news.filter((x) => !x.init);
  const init = u.news.filter((x) => x.init);
  const show = (xs: typeof u.news) => xs.map((x) => `\`new ${x.contract}(…)\`（${x.file}:${x.line}）`).join("・");
  const writes = [ctor.length > 0 ? `コンストラクタの ${show(ctor)}` : "", init.length > 0 ? `宣言の初期値の ${show(init)}` : ""].filter((x) => x).join("と");
  const names = u.contracts.map((x) => `\`${x}\``).join("・");
  return (
    `\`${u.v}.${u.name}(…)\`${where}を、違反の外部呼び出しに数えなかった — 状態変数 \`${u.v}\` への書き込みは、${writes}だけで、` +
    `${names} のコードには外の契約を呼び出す命令が無いので、呼び出した先からこの契約へ入り直せない`
  );
}

export function analyzeCompiled(compiled: Compiled, opts: AnalyzeOptions = {}): FileAnalysis {
  const front = toSurface(compiled);
  const norm = opts.norm ?? FULL_N;
  const contracts: ContractAnalysis[] = [];
  const summarizeNew = (opts.assumptions?.interproc ?? DEFAULT_ASSUMPTIONS.interproc) === "summary";
  const keptIds = new Set(front.contracts.flatMap((c) => c.kept.flatMap((k) => k.ids)));
  const q = summarizeNew ? quietContracts(compiled, front, keptIds) : null;
  if (q?.error) {
    const kc = front.contracts.find((c) => c.kept.length > 0)!;
    front.errata.push({
      file: kc.file,
      severity: "approx",
      what: `この契約が作った契約（${[...new Set(kc.kept.flatMap((k) => k.names))].map((x) => `\`${x}\``).join("・")} など）のコードを確かめられない（${q.error}）。作った契約への呼び出しは、違反の外部呼び出しに数えた`,
    });
  }
  const base = { norm, ...(opts.assumptions ? { assumptions: opts.assumptions } : {}), ...(q && q.quiet.size > 0 ? { quiet: q.quiet } : {}) };

  const made = new Map<number, Creation | null>();
  const blockers = new Map<number, string>();

  const built = new Map<FrontendContract, BuildResult | null>();

  const libsByName = new Map<string, FrontendContract[]>();
  for (const c of front.contracts) if (c.kind === "library") libsByName.set(c.def.name, [...(libsByName.get(c.def.name) ?? []), c]);
  const resolveLib: LibResolver = (name) => {
    const dot = name.indexOf(".");
    if (dot <= 0) return undefined;
    const L = name.slice(0, dot);
    const f = name.slice(dot + 1);
    const cands = libsByName.get(L);
    if (!cands) return undefined;
    if (cands.length > 1) return `同じ名前のライブラリ ${L} が 2 つ以上ある`;
    const fc = cands[0]!;
    if (built.has(fc) && built.get(fc) === null) return "ライブラリどうしの呼び出しが循環している";
    const r = unitOf(fc);
    if (!r) return "ライブラリどうしの呼び出しが循環している";
    const fn = r.unit.functions.find((x) => x.name === f);
    if (!fn) return `ライブラリ ${L} の unit に関数 ${f} が無い`;
    const vis = fc.fns.find((m) => m.name === f)?.visibility;
    return { contract: L, unit: r.unit, fn, external: vis === "public" || vis === "external" };
  };
  const creationsFor = (targets: Map<number, Set<string>>): Map<number, Creation> => {
    const out = new Map<number, Creation>();
    for (const id of targets.keys()) {
      const c = creationOf(id);
      if (c) out.set(id, c);
    }
    return out;
  };
  const creationOf = (id: number): Creation | null => {
    if (made.has(id)) return made.get(id)!;
    made.set(id, null);
    const fc = front.contracts.find((c) => c.astId === id);
    if (!fc?.def.creation) {
      blockers.set(id, fc ? "生成コードが無い" : "解析対象のソースに無い");
      return null;
    }
    const all = [...fc.def.creation, ...fc.def.functions];
    const def: ContractDef = { ...fc.def, functions: all };
    const { unit, failed } = buildIr(def, { ...base, entry: "<create>", creations: creationsFor(newTargets(all, fc.def.modifiers)), lib: resolveLib });
    const why = creationBlocker(unit, failed, front, fc.def.name);
    if (why) {
      blockers.set(id, why);
      return null;
    }
    const c: Creation = { contract: fc.def.name, summary: projectCreation(fc.def.name, summarize(unit).byFn.get("<create>")!), unit };
    made.set(id, c);
    return c;
  };

  const unitOf = (fc: FrontendContract): BuildResult | null => {
    if (built.has(fc)) return built.get(fc)!;
    built.set(fc, null);
    const entry = opts.fn ? fc.def.functions.find((f) => matchesFn(f.name, opts.fn!))?.name : undefined;
    const targets = summarizeNew ? newTargets(fc.def.functions, fc.def.modifiers) : new Map<number, Set<string>>();
    const r = buildIr(fc.def, {
      ...base,
      ...(entry ? { entry } : {}),
      ...(summarizeNew ? { creations: creationsFor(targets) } : {}),
      lib: resolveLib,
    });
    for (const [id, fns] of targets) {
      const why = blockers.get(id);
      if (!why) continue;
      for (const fn of fns) r.unit.errata.push({ fn, what: `new ${front.contracts.find((c) => c.astId === id)?.def.name ?? `#${id}`} の生成コードを要約できない（${why}）。従来どおり Interaction とした` });
    }
    for (const f of r.unit.functions) {
      for (const n of f.nodes) {
        if (!n.src || n.src.astId < 0) continue;
        const loc = front.locate(n.src.astId);
        if (loc) n.src.file = loc.file;
      }
    }
    for (const f of r.unit.functions) {
      const seen = new Set<string>();
      for (const n of f.nodes) {
        for (const u of n.uncounted ?? []) {
          const at = u.at ?? (n.src && n.src.astId >= 0 ? front.locate(n.src.astId) : null);
          const what = uncountedNote(u, at);
          if (seen.has(what)) continue;
          seen.add(what);
          r.unit.errata.push({ fn: f.name, what });
        }
      }
    }
    built.set(fc, r);
    return r;
  };

  for (const fc of front.contracts) {
    if (opts.contract && fc.def.name !== opts.contract) continue;
    const r = unitOf(fc);
    if (!r) continue;
    contracts.push({ front: fc, unit: r.unit, built: r.built, failed: r.failed, inv: checkInv(r.unit) });
  }
  return { compiled, norm, contracts, frontErrata: front.errata, locate: front.locate };
}

export function analyzeFile(path: string, opts: AnalyzeOptions = {}): FileAnalysis {
  return analyzeCompiled(compile(path, opts.solc ? { solc: opts.solc } : {}), opts);
}
