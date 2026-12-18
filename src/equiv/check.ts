import { createHash } from "node:crypto";
import { existsSync, mkdirSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { hasBitwuzla, runEquivalence, type HevmBinary, type HevmProfile, type HevmRun } from "../backend/hevm.ts";
import { bytecodes, CompileError, recompile, showVersion, type Bytecode } from "../frontend/solc.ts";
import type { D1Report } from "../d1.ts";
import type { FixedPlan } from "../output.ts";
import type { FileAnalysis } from "../pipeline.ts";
import { baseKeys, cecLiteral, FIX_WORDS, findDynParams, REC_ADDR, stubSources, type DynParam, type FixedParam, type SelSite, type StubResult, type VaSite, type WrapCheck, type WrapUnchecked } from "./stub.ts";
import { loopRerunSources, type LoopNote } from "./loops.ts";
import { s3RerunSources, type S3Kind, type S3Note } from "./s3.ts";
import { STEP_KEY, stepSources, type SplitSite } from "./steps.ts";
import { ARR_BOUND, ARR_NONE, arrPass, reachesArrayUse, type ArrPass, type ArrSite } from "./arrays.ts";
import { balanceUse, boundEntrySources, checkClosed, closedArgFns, compilePairs, entriesOf, entryPair, index, linNames, reachOf, refusals, selfCallSites, wrapUse, type ClosedMode, type Info, type PairBin, type SelfSite, type WrapUse } from "./pairs.ts";
import { revertNorm, type RevertNormSide } from "./revert_norm.ts";
import type { Compiled } from "../frontend/solc.ts";
import { faultArrFail, faultBodyFail, faultZ3Unknown } from "../errors.ts";
import { attachBodies, bodylessWhy, liveBodies } from "./bodies.ts";
import { stripMeta } from "./meta.ts";
import { branchPairs, branchShape, ifAt, type BranchCasePair } from "./branch.ts";

export type EquivVerdict = "equivalent" | "equivalent-bounded" | "unchanged" | "out-of-scope" | "not-equivalent" | "unknown" | "killed" | "error";

export interface EquivEntry {
  key: string;
  changed: boolean;
  reaches: string[];
  verdict: EquivVerdict;
  bounds: string[];
  reason: string | null;
  ms: number;
  peakGb: number | null;
  md5: { orig: string; fixed: string } | null;
  revertNorm: { orig: RevertNormSide; fixed: RevertNormSide } | null;
  log: string | null;
  setting: HevmSetting | null;
  first: EquivFirst | null;
  wrap: WrapKind | null;
  touches: string[];
  xfer: "real" | "erase" | null;
  balance: string[];
  loops?: LoopNote[];
  s3?: { applied: S3Kind[]; sites: S3Note[]; why: string | null };
  hint?: "bitwuzla";
  arr?: { applied: boolean; why: string | null; rerun?: "plain" };
  closedArgs: { mode: "calldata" | "drop"; fns: string[] } | null;
  split?: { fn: string | null; step: SplitRun | null; swap: SplitRun | null; opaque: SplitSite[]; why: string | null };
  branch?: { at: string | null; then: BranchCase | null; else: BranchCase | null; why: string | null };
}

export interface SplitRun {
  verdict: EquivVerdict;
  reason: string | null;
  ms: number;
  peakGb: number | null;
  log: string;
}

export interface BranchCase {
  same: boolean;
  run: SplitRun | null;
}

export function buildPairs(
  keys: string[],
  wholeOf: (k: string, side: "O" | "F") => Compiled,
  base: { O: Compiled; F: Compiled },
  contract: string,
): { pO: Map<string, string>[]; pF: Map<string, string>[]; bO: PairBin[]; bF: PairBin[]; modes: ClosedMode[]; fns: string[][] } {
  const fns = keys.map((k) => [...new Set([...closedArgFns(wholeOf(k, "O"), contract, k), ...closedArgFns(wholeOf(k, "F"), contract, k)])]);
  const modes: ClosedMode[] = fns.map((x) => (x.length > 0 ? "calldata" : "none"));
  const make = (i: number) => {
    const k = keys[i]!;
    return { o: entryPair(wholeOf(k, "O"), contract, k, modes[i]), f: entryPair(wholeOf(k, "F"), contract, k, modes[i]) };
  };
  const ps = keys.map((_, i) => make(i));
  const bO = compilePairs(base.O, ps.map((p) => p.o), contract);
  const bF = compilePairs(base.F, ps.map((p) => p.f), contract);
  const bad = (i: number) => !!(bO[i]!.error || !bO[i]!.runtime || bF[i]!.error || !bF[i]!.runtime);
  for (const next of ["drop", "none"] as const) {
    const redo = keys.map((_, i) => i).filter((i) => modes[i] !== "none" && bad(i));
    if (redo.length === 0) break;
    for (const i of redo) {
      modes[i] = next;
      ps[i] = make(i);
    }
    const rO = compilePairs(base.O, redo.map((i) => ps[i]!.o), contract);
    const rF = compilePairs(base.F, redo.map((i) => ps[i]!.f), contract);
    redo.forEach((i, j) => {
      bO[i] = rO[j]!;
      bF[i] = rF[j]!;
    });
  }
  return { pO: ps.map((p) => p.o), pF: ps.map((p) => p.f), bO, bF, modes, fns };
}

const closedArgsOf = (mode: ClosedMode, fns: string[]): EquivEntry["closedArgs"] => (mode === "none" || fns.length === 0 ? null : { mode, fns });

function splitResultText(sp: NonNullable<EquivEntry["split"]>): string {
  const v = (r: SplitRun | null): string => (!r ? "回していない" : runText(r));
  const parts = [`1 回分の対は${v(sp.step)}`];
  if (sp.step) parts.push(`回の入れ替えの対は${v(sp.swap)}`);
  if (sp.why) parts.push(`回せなかった理由: ${sp.why}`);
  return parts.join("、");
}

const runText = (r: SplitRun): string =>
  r.verdict === "equivalent"
    ? "同値"
    : r.verdict === "not-equivalent"
      ? "同値でない"
      : r.verdict === "killed"
        ? `上限で止めた（${r.reason ?? "理由なし"}）`
        : r.verdict === "unknown"
          ? "判定なし"
          : "hevm が判定を出さずに終わった";

export function branchResultText(br: NonNullable<EquivEntry["branch"]>): string {
  if (!br.then && !br.else) return `if 文で 2 つの場合に分けられなかった: ${br.why ?? "理由なし"}`;
  const c = (x: BranchCase | null): string => (!x ? "作っていない" : x.same ? "元と修正後のバイトコードが同じ" : x.run ? runText(x.run) : "回していない");
  const parts = [`条件が成り立つ場合は${c(br.then)}`, `成り立たない場合は${c(br.else)}`];
  if (br.why) parts.push(`回せなかった理由: ${br.why}`);
  return `if 文${br.at ? `（${br.at}）` : ""}で 2 つの場合に分けて比べた: ${parts.join("、")}`;
}

export type HevmSetting = HevmProfile | `${HevmProfile}+bitwuzla`;

export type WrapKind = "checked" | "not-needed" | "none";

export function entryWrap(o: WrapUse, f: WrapUse): { wrap: WrapKind; touches: string[] } {
  if (!o.reaches && !f.reaches) return { wrap: "none", touches: [] };
  const touches = [...new Set([...o.touches, ...f.touches])].sort();
  return { wrap: touches.length > 0 ? "checked" : "not-needed", touches };
}

export interface EquivFirst {
  verdict: EquivVerdict;
  reason: string | null;
  ms: number;
  peakGb: number | null;
  log: string;
}

export interface EquivRepaired {
  fn: string;
  rows: string[];
  entries: string[];
  verdict: EquivVerdict;
  bounds: string[];
}

export interface EquivContract {
  contract: string;
  kind: "contract" | "library";
  inScope: boolean;
  verdict: EquivVerdict;
  create: EquivVerdict | null;
  bounds: string[];
  functions: string[];
  reason: string | null;
  ms: number;
  peakGb: number | null;
  entries: EquivEntry[];
  repaired: EquivRepaired[];
}

export interface EquivReport {
  hevm: { path: string; version: string } | null;
  skipped: { kind: "off" | "no-fix" | "unrepaired" | "no-hevm" | "stub-compile" | "error" | "tool-error"; text: string } | null;
  stubs: {
    calls: { orig: number; fixed: number };
    blockValues: { orig: number; fixed: number };
    refused: string[];
    fixed: FixedParam[];
    checks: { orig: WrapCheck[]; fixed: WrapCheck[] };
    unchecked: { orig: WrapUnchecked[]; fixed: WrapUnchecked[] };
    va: { orig: VaSite[]; fixed: VaSite[] };
    sel?: { orig: SelSite[]; fixed: SelSite[] };
    dropEmit?: { orig: SelSite[]; fixed: SelSite[] };
    lenDec?: { orig: SelSite[]; fixed: SelSite[] };
    constKey?: { orig: SelSite[]; fixed: SelSite[] };
    env?: { orig: SelSite[]; fixed: SelSite[] };
  };
  arrays?: { map: ArrSite[]; check: ArrSite[]; kept: ArrSite[]; why: string | null };
  bodies?: EquivBodies;
  uncovered?: string[];
  contracts: EquivContract[];
  files: string[];
  ok: boolean;
}

export interface EquivBodies {
  contracts: string[];
  fns: string[];
  abstract: string[];
  missing: { contract: string; why: string }[];
  failed: string | null;
}

export function skippedReport(kind: "off" | "no-fix" | "no-hevm" | "tool-error", text: string, bin: HevmBinary | null = null): EquivReport {
  return {
    hevm: bin ? { path: bin.path, version: bin.version } : null,
    skipped: { kind, text },
    stubs: { calls: { orig: 0, fixed: 0 }, blockValues: { orig: 0, fixed: 0 }, refused: [], fixed: [], checks: { orig: [], fixed: [] }, unchecked: { orig: [], fixed: [] }, va: { orig: [], fixed: [] } },
    contracts: [],
    files: [],
    ok: false,
  };
}

export function needsRerun(run: HevmRun): boolean {
  return run.verdict === "unknown" && run.warnings.length > 0 && run.warnings.every((w) => w.includes("Max iterations reached"));
}

export async function runEntry(
  bin: HevmBinary, aHex: string, bHex: string,
  opts: { outPath: string; rerunPath: string; memLimitGb: number | null; timeLimitS: number | null; solver?: "bitwuzla" },
): Promise<{ run: HevmRun; first: HevmRun | null; setting: HevmProfile }> {
  const limits = { memLimitGb: opts.memLimitGb, timeLimitS: opts.timeLimitS, ...(opts.solver ? { solver: opts.solver } : {}) };
  const run = await runEquivalence(bin, aHex, bHex, { create: false, profile: "default", outPath: opts.outPath, ...limits });
  if (!needsRerun(run)) return { run, first: null, setting: "default" };
  const again = await runEquivalence(bin, aHex, bHex, { create: false, profile: "ask0-naive", outPath: opts.rerunPath, ...limits });
  return { run: again, first: run, setting: "ask0-naive" };
}

const GOOD = new Set<EquivVerdict>(["equivalent", "equivalent-bounded"]);
const ORDER: EquivVerdict[] = ["not-equivalent", "error", "killed", "unknown"];

export function combineVerdicts(vs: EquivVerdict[]): EquivVerdict {
  if (vs.length === 0) return "unchanged";
  if (vs.every((v) => v === "equivalent")) return "equivalent";
  if (vs.every((v) => GOOD.has(v))) return "equivalent-bounded";
  return ORDER.find((o) => vs.includes(o)) ?? "unknown";
}
const isHex = (h: string) => /^[0-9a-fA-F]*$/.test(h) && h.length % 2 === 0;
const md5 = (s: string) => createHash("md5").update(s).digest("hex");
const safe = (s: string) => s.replace(/[^A-Za-z0-9_.-]/g, "_");

function clearEquiv(dir: string): void {
  if (!existsSync(dir)) return;
  for (const f of readdirSync(dir)) if (f.endsWith(".sol") || f.endsWith(".bin") || f.endsWith(".out") || f === "md5.txt") rmSync(join(dir, f));
}

function mergeRefused(orig: string[], fixed: string[]): string[] {
  const body = (s: string) => s.replace(/^\S+:\d+ /, "");
  const seen = new Set(orig.map(body));
  return [...orig, ...fixed.filter((s) => !seen.has(body(s)))];
}

export interface RepairScope {
  contracts: Set<string>;
  unrepaired: string[];
  ambiguous: string[];
}

export function defRows(a: FileAnalysis, plan: FixedPlan): { row: string; owner: string; name: string }[] {
  const out: { row: string; owner: string; name: string }[] = [];
  for (const row of plan.fns) {
    const k = row.indexOf(".");
    const cn = row.slice(0, k);
    const fname = row.slice(k + 1);
    const m = a.contracts.find((x) => x.front.def.name === cn)?.front.fns.find((x) => x.name === fname);
    if (!m) continue;
    let name = fname;
    if (m.definedIn !== cn || m.superCopy) {
      const m2 = a.contracts.find((x) => x.front.def.name === m.definedIn)?.front.fns.find((x) => x.astId === m.astId && !x.superCopy);
      name = m2 ? m2.name : fname.replace(/^<super [^.]*\.(.*?)(#\d+)?>$/, "$1");
    }
    out.push({ row, owner: m.definedIn, name });
  }
  return out;
}

export function undeployedOf(a: FileAnalysis, plan: FixedPlan, scope: RepairScope, c: Compiled, raw: Map<string, Bytecode>): string[] {
  const lin = (k: string): string[] => {
    try {
      return linNames(c, k);
    } catch {
      return [];
    }
  };
  const deployed = [...raw].filter(([, b]) => b.runtime !== "").map(([k]) => k);
  const covered = new Set(deployed.flatMap(lin));
  const loose = new Set(defRows(a, plan).map((d) => d.owner).filter((o) => !covered.has(o)));
  if (loose.size === 0) return [];
  return [...scope.contracts].filter((k) => (raw.get(k)?.runtime ?? "") === "" && lin(k).some((n) => loose.has(n))).sort();
}

export function repairScope(a: FileAnalysis, d1: D1Report | undefined, plan: FixedPlan): RepairScope {
  const contracts = new Set<string>();
  const unrepaired: string[] = [];
  const ambiguous: string[] = [];
  if (!d1) return { contracts, unrepaired, ambiguous };
  const ds = defRows(a, plan);
  if (ds.length > 0) {
    for (const c of a.contracts) {
      const key = `${c.front.file}:${c.front.def.name}`;
      let lin: string[];
      try {
        lin = linNames(a.compiled, key);
      } catch {
        continue;
      }
      if (ds.some((d) => lin.includes(d.owner))) contracts.add(key);
    }
  }
  const done = new Set(plan.fns);
  for (const c of a.contracts) {
    const count = new Map<string, number>();
    for (const fn of c.unit.functions) count.set(fn.name, (count.get(fn.name) ?? 0) + 1);
    for (const fn of c.unit.functions) {
      if (!d1.results.get(fn)?.violation) continue;
      const name = `${c.front.def.name}.${fn.name}`;
      if (done.has(name)) contracts.add(`${c.front.file}:${c.front.def.name}`);
      const over = (count.get(fn.name) ?? 0) > 1;
      if ((over || !done.has(name)) && !unrepaired.includes(name)) unrepaired.push(name);
      if (over && done.has(name) && !ambiguous.includes(name)) ambiguous.push(name);
    }
  }
  return { contracts, unrepaired, ambiguous };
}

export type StubBoth =
  | { so: StubResult; sf: StubResult; stO: Map<string, Bytecode>; stF: Map<string, Bytecode>; no: StubResult; nf: StubResult }
  | { skipped: { kind: "stub-compile" | "error"; text: string }; so?: StubResult; sf?: StubResult };

type StubOne =
  | { so: StubResult; sf: StubResult; stO: Map<string, Bytecode>; stF: Map<string, Bytecode> }
  | { skipped: { kind: "stub-compile"; text: string }; so: StubResult; sf: StubResult };

const isStackTooDeep = (e: CompileError) => e.messages.some((m) => m.includes("Stack too deep"));

export function inlineFns(dpO: DynParam[], dpF: DynParam[]): { inline: Set<string>; notRO: string[] } {
  const key = (p: DynParam) => `${p.contract}|${p.sig}`;
  const bad = [...dpO, ...dpF].filter((p) => !p.readOnly);
  const badFns = new Set(bad.map(key));
  return {
    inline: new Set(dpO.filter((p) => !p.decl && !badFns.has(key(p))).map(key)),
    notRO: [...new Set(bad.map((p) => `${p.contract.split(":").pop()}.${p.func} の ${p.param}`))],
  };
}

function stubOne(orig: Compiled, fixed: Compiled, dpO: DynParam[], dpF: DynParam[], wrap: boolean, xfer = false): StubOne {
  const r = stubOneSel(orig, fixed, dpO, dpF, wrap, xfer, true);
  if (!("skipped" in r)) return r;
  const hit = (s: StubResult) => s.sel.length + s.dropEmit.length + s.lenDec.length + s.constKey.length + s.env.length > 0;
  if (!hit(r.so) && !hit(r.sf)) return r;
  return stubOneSel(orig, fixed, dpO, dpF, wrap, xfer, false);
}
function stubOneSel(orig: Compiled, fixed: Compiled, dpO: DynParam[], dpF: DynParam[], wrap: boolean, xfer: boolean, sel: boolean): StubOne {
  const asBuf = (m: Map<string, string>) => new Map([...m].map(([k, v]) => [k, Buffer.from(v, "utf8")]));
  const attempt = (inline: Set<string>) => {
    const so = stubSources(orig, { params: dpO, inline }, { wrap, xfer, sel, dropEmit: sel, lenDec: sel, constKey: sel, env: sel });
    const sf = stubSources(fixed, { params: dpF, inline }, { wrap, xfer, sel, dropEmit: sel, lenDec: sel, constKey: sel, env: sel });
    try {
      return { so, sf, stO: bytecodes(orig, asBuf(so.sources)), stF: bytecodes(fixed, asBuf(sf.sources)) };
    } catch (e) {
      if (!(e instanceof CompileError)) throw e;
      return { so, sf, error: e };
    }
  };
  const fail = (a: { so: StubResult; sf: StubResult; error: CompileError }, extra = "") => {
    const va = a.so.va.length + a.sf.va.length > 0 ? `（可変引数の形にしたハッシュ: 元 ${a.so.va.length}・修正後 ${a.sf.va.length}）` : "";
    return `stub を当てた後のソースをコンパイルできない${extra}${va}: ${a.error.messages.slice(1).join(" / ") || a.error.message}`;
  };
  const first = attempt(new Set());
  if (!("error" in first)) return first;
  if (dpO.length === 0 || !isStackTooDeep(first.error)) return { skipped: { kind: "stub-compile", text: fail(first) }, so: first.so, sf: first.sf };
  const { inline, notRO } = inlineFns(dpO, dpF);
  const list = `使う場所ごとの形にできない引数: ${notRO.join("、")}`;
  if (inline.size === 0 && notRO.length > 0) return { skipped: { kind: "stub-compile", text: fail(first, `（Stack too deep。${list}）`) }, so: first.so, sf: first.sf };
  const second = attempt(inline);
  if (!("error" in second)) return second;
  const extra =
    notRO.length === 0
      ? "（使う場所ごとの形にした後も）"
      : isStackTooDeep(second.error)
        ? `（Stack too deep。読むだけの引数だけの関数を使う場所ごとの形にした後も残る。${list}）`
        : `（読むだけの引数だけの関数を使う場所ごとの形にした後。${list}）`;
  return { skipped: { kind: "stub-compile", text: fail(second, extra) }, so: second.so, sf: second.sf };
}

export function stubBoth(orig: Compiled, fixed: Compiled, inScope: Set<string>, xfer = false): StubBoth {
  const dpO = findDynParams(orig, inScope);
  const dpF = findDynParams(fixed, inScope);
  const keys = (d: DynParam[]) => d.map((p) => `${p.contract.split(":").pop()}.${p.sig} の ${p.param}`);
  const kO = keys(dpO);
  const kF = keys(dpF);
  if (kO.join("\n") !== kF.join("\n")) {
    const only = [...kO.filter((k) => !kF.includes(k)).map((k) => `元だけ: ${k}`), ...kF.filter((k) => !kO.includes(k)).map((k) => `修正後だけ: ${k}`)];
    return { skipped: { kind: "error", text: `固定長で受ける引数が元と修正後で違う（${only.join("、") || "順が違う"}）` } };
  }
  const w = stubOne(orig, fixed, dpO, dpF, true, xfer);
  if ("skipped" in w) return w;
  const p = stubOne(orig, fixed, dpO, dpF, false, xfer);
  if ("skipped" in p) return { skipped: { kind: p.skipped.kind, text: `${p.skipped.text}（折り返しの検査を入れないソース）` }, so: w.so, sf: w.sf };
  return { so: w.so, sf: w.sf, stO: w.stO, stF: w.stF, no: p.so, nf: p.sf };
}

export type SolverHint = Record<string, Record<string, "bitwuzla" | "z3">>;

export async function checkEquivalence(a: FileAnalysis, plan: FixedPlan, bin: HevmBinary, equivDir: string, limits: { memLimitGb: number | null; timeLimitS: number | null }, scope: RepairScope, obs: readonly string[] = ["assign", "call", "revert", "return"], hint: SolverHint = {}): Promise<EquivReport> {
  const n2x = !obs.includes("revert-data");
  const report: EquivReport = {
    hevm: { path: bin.path, version: bin.version },
    skipped: null,
    stubs: { calls: { orig: 0, fixed: 0 }, blockValues: { orig: 0, fixed: 0 }, refused: [], fixed: [], checks: { orig: [], fixed: [] }, unchecked: { orig: [], fixed: [] }, va: { orig: [], fixed: [] } },
    contracts: [],
    files: [],
    ok: false,
  };
  mkdirSync(equivDir, { recursive: true });
  clearEquiv(equivDir);
  const put = (name: string, text: string) => {
    writeFileSync(join(equivDir, name), text);
    report.files.push(`equiv/${name}`);
  };

  let orig = a.compiled;
  let fixed: Compiled, rawO: Map<string, Bytecode>, rawF: Map<string, Bytecode>;
  try {
    fixed = recompile(orig, new Map([...plan.sources].map(([k, v]) => [k, Buffer.from(v, "utf8")])));
    rawO = bytecodes(orig, new Map());
    rawF = bytecodes(fixed, new Map());
  } catch (e) {
    if (!(e instanceof CompileError)) throw e;
    report.skipped = { kind: "tool-error", text: `修復済みソースを solc ${showVersion(orig.solc.version)} でコンパイルできない（行は修復済みソースの行: ${e.messages.slice(1).join(" / ").slice(0, 400)}）` };
    return report;
  }
  const asBuf0 = (m: Map<string, string>) => new Map([...m].map(([k, v]) => [k, Buffer.from(v, "utf8")]));
  let bodyFns: string[] = [];
  const und = undeployedOf(a, plan, scope, orig, rawO);
  if (und.length > 0) {
    const ao = attachBodies(orig, und);
    const af = attachBodies(fixed, und);
    const bodies: EquivBodies = { contracts: [], fns: ao.fns, abstract: ao.abstract, missing: [], failed: null };
    report.bodies = bodies;
    let use: { o: Compiled; f: Compiled; rO: Map<string, Bytecode>; rF: Map<string, Bytecode> } | null = null;
    if (faultBodyFail()) bodies.failed = "テスト用の切り替え（CEIMEND_FAULT=hevm-body-fail）";
    else if (ao.fns.join("\n") !== af.fns.join("\n") || ao.abstract.join("\n") !== af.abstract.join("\n"))
      bodies.failed = `元と修正後で、本体を付けた関数が違う（元: ${[...ao.fns, ...ao.abstract].join("、") || "なし"}、修正後: ${[...af.fns, ...af.abstract].join("、") || "なし"}）`;
    else if (ao.fns.length + ao.abstract.length > 0) {
      try {
        const o = recompile(a.compiled, asBuf0(ao.sources));
        const f = recompile(a.compiled, asBuf0(af.sources));
        use = { o, f, rO: bytecodes(o, new Map()), rF: bytecodes(f, new Map()) };
      } catch (e) {
        if (!(e instanceof CompileError)) throw e;
        bodies.failed = `本体を付けた写しを solc ${showVersion(orig.solc.version)} でコンパイルできない（${e.messages.slice(1).join(" / ").slice(0, 300)}）`;
      }
      if (use) {
        const moved = [
          ...[...rawO].filter(([k, b]) => b.runtime !== "" && stripMeta(use!.rO.get(k)?.runtime ?? "") !== stripMeta(b.runtime)).map(([k]) => `元の ${k}`),
          ...[...rawF].filter(([k, b]) => b.runtime !== "" && stripMeta(use!.rF.get(k)?.runtime ?? "") !== stripMeta(b.runtime)).map(([k]) => `修正後の ${k}`),
        ];
        if (moved.length > 0) {
          bodies.failed = `本体を付けると、配置される契約のバイトコードが変わる（${moved.join("、")}）`;
          use = null;
        }
      }
      if (use && !und.some((k) => (use!.rO.get(k)?.runtime ?? "") !== "" && (use!.rF.get(k)?.runtime ?? "") !== "")) use = null;
    }
    if (use) {
      orig = use.o;
      fixed = use.f;
      rawO = use.rO;
      rawF = use.rF;
    }
    for (const k of und) {
      if (use && (rawO.get(k)?.runtime ?? "") !== "" && (rawF.get(k)?.runtime ?? "") !== "") bodies.contracts.push(k);
      else bodies.missing.push({ contract: k, why: bodies.failed ?? bodylessWhy(orig, k) });
    }
    bodyFns = bodies.contracts.length > 0 ? ao.fns : [];
  }
  const targetsOf = (m: Map<string, Bytecode>) => [...m].filter(([, b]) => b.runtime !== "").map(([k]) => k).sort();
  const targets = targetsOf(rawO);
  const targetsF = targetsOf(rawF);
  if (targets.join("\n") !== targetsF.join("\n")) {
    const only = [...targets.filter((t) => !targetsF.includes(t)).map((t) => `元だけ: ${t}`), ...targetsF.filter((t) => !targets.includes(t)).map((t) => `修正後だけ: ${t}`)];
    report.skipped = { kind: "error", text: `対象の契約が元と修正後で違う（${only.join("、")}）` };
    return report;
  }

  const inScope = targets.filter((t) => scope.contracts.has(t));
  if (inScope.length === 0) {
    const miss = (report.bodies?.missing ?? []).map((m) => `${m.contract.slice(m.contract.lastIndexOf(":") + 1)}: ${m.why}`);
    report.skipped = { kind: "error", text: `修正の対象の契約が、比べるバイトコードの中に無い（対象: ${[...scope.contracts].join("、") || "なし"}）${miss.length > 0 ? `。本体の無い関数に空の本体を付けても比べられない（${miss.join("、")}）` : ""}` };
    return report;
  }

  const cec = cecLiteral(orig);
  if (cec) {
    report.skipped = { kind: "error", text: `${cec.unit}:${cec.line} に、比べに使う番地 ${REC_ADDR} と同じアドレスの字面があるので比べない` };
    return report;
  }

  const st = stubBoth(orig, fixed, scope.contracts);
  if (st.so && st.sf) {
    report.stubs = {
      calls: { orig: st.so.calls.length, fixed: st.sf.calls.length },
      blockValues: { orig: st.so.blockValues, fixed: st.sf.blockValues },
      refused: mergeRefused(st.so.refused, st.sf.refused),
      fixed: st.so.fixed,
      checks: { orig: st.so.checks, fixed: st.sf.checks },
      unchecked: { orig: st.so.unchecked, fixed: st.sf.unchecked },
      va: { orig: st.so.va, fixed: st.sf.va },
      sel: { orig: st.so.sel, fixed: st.sf.sel },
      dropEmit: { orig: st.so.dropEmit, fixed: st.sf.dropEmit },
      lenDec: { orig: st.so.lenDec, fixed: st.sf.lenDec },
      constKey: { orig: st.so.constKey, fixed: st.sf.constKey },
      env: { orig: st.so.env, fixed: st.sf.env },
    };
  }
  if ("skipped" in st) {
    report.skipped = st.skipped;
    return report;
  }
  const { so, sf, stO, no, nf } = st;
  for (const s of orig.sources) {
    put(`${safe(s.name)}.orig.sol`, so.sources.get(s.name)!);
    put(`${safe(s.name)}.fixed.sol`, sf.sources.get(s.name)!);
  }
  const asBuf = (m: Map<string, string>) => new Map([...m].map(([k, v]) => [k, Buffer.from(v, "utf8")]));
  let cO: Compiled, cF: Compiled, nO: Compiled, nF: Compiled;
  try {
    cO = recompile(orig, asBuf(so.sources));
    cF = recompile(orig, asBuf(sf.sources));
    nO = recompile(orig, asBuf(no.sources));
    nF = recompile(orig, asBuf(nf.sources));
  } catch (e) {
    if (!(e instanceof CompileError)) throw e;
    report.skipped = { kind: "tool-error", text: `stub を当てたソースをコンパイルし直せない: ${e.messages.slice(1).join(" / ").slice(0, 400)}` };
    return report;
  }
  const sitesO = n2x ? selfCallSites(cO, orig) : new Map<number, SelfSite[]>();
  const sitesF = n2x ? selfCallSites(cF, fixed) : new Map<number, SelfSite[]>();
  const selfHits = (o: Set<number> | undefined, f: Set<number> | undefined): string[] => {
    const show = (sites: Map<number, SelfSite[]>, ids: Set<number> | undefined) =>
      [...(ids ?? [])]
        .flatMap((id) => sites.get(id) ?? [])
        .sort((a, b) => a.unit.localeCompare(b.unit) || a.line - b.line)
        .map((s) => `${s.unit}:${s.line} ${s.what}`);
    return mergeRefused([...new Set(show(sitesO, o))], [...new Set(show(sitesF, f))]);
  };
  const hO = new Set(so.helpers);
  const hF = new Set(sf.helpers);
  let xv: { cO: Compiled; cF: Compiled; nO: Compiled; nF: Compiled } | string | null = null;
  const xferVariant = (): { cO: Compiled; cF: Compiled; nO: Compiled; nF: Compiled } => {
    if (xv === null) {
      const sx = stubBoth(orig, fixed, scope.contracts, true);
      if ("skipped" in sx) xv = `送金を実際に行う stub を当てたソースを作れない（${sx.skipped.text}）`;
      else {
        try {
          xv = { cO: recompile(orig, asBuf(sx.so.sources)), cF: recompile(orig, asBuf(sx.sf.sources)), nO: recompile(orig, asBuf(sx.no.sources)), nF: recompile(orig, asBuf(sx.nf.sources)) };
        } catch (e) {
          if (!(e instanceof CompileError)) throw e;
          xv = `送金を実際に行う stub を当てたソースをコンパイルし直せない: ${e.messages.slice(1).join(" / ").slice(0, 300)}`;
        }
      }
    }
    if (typeof xv === "string") throw new Error(xv);
    return xv;
  };
  type ArrWhole = { cO: Compiled; cF: Compiled; nO: Compiled; nF: Compiled; hO: Set<string>; hF: Set<string> };
  const IO = index(orig), IF = index(fixed);
  const awNames = (c: Compiled) => [...index(c).byId.values()].filter((n) => n.nodeType === "FunctionDefinition" && String(n.name).startsWith("__ceiAw_")).map((n) => String(n.name));
  let arrSrc: { o: Compiled; f: Compiled } | string | null = null;
  const arrBase = (): { o: Compiled; f: Compiled } | string => {
    if (arrSrc !== null) return arrSrc;
    if (faultArrFail()) arrSrc = "テスト用の切り替え（CEIMEND_FAULT=hevm-arr-fail）";
    else {
      const p: ArrPass = arrPass(orig, fixed);
      if (!p.orig || !p.fixed) arrSrc = p.why ?? "配列を書き換えられない";
      else {
        try {
          arrSrc = { o: recompile(orig, asBuf(p.orig)), f: recompile(orig, asBuf(p.fixed)) };
        } catch (e) {
          if (!(e instanceof CompileError)) throw e;
          arrSrc = `配列を書き換えたソースを solc がコンパイルできない（${e.messages.slice(1).join(" / ").slice(0, 300)}）`;
        }
      }
      report.arrays = { map: p.map, check: p.check, kept: p.kept, why: null };
    }
    if (typeof arrSrc === "string") report.arrays = { map: [], check: [], kept: report.arrays?.kept ?? [], why: arrSrc };
    return arrSrc;
  };
  const arrWholes = new Map<boolean, ArrWhole | string>();
  const arrVariant = (xfer: boolean): ArrWhole | string => {
    const had = arrWholes.get(xfer);
    if (had !== undefined) return had;
    const b = arrBase();
    let v: ArrWhole | string;
    if (typeof b === "string") v = b;
    else {
      const sx = stubBoth(b.o, b.f, scope.contracts, xfer);
      if ("skipped" in sx) v = `配列を書き換えたソースに stub を当てられない（${sx.skipped.text.slice(0, 300)}）`;
      else {
        try {
          const wO = recompile(orig, asBuf(sx.so.sources)), wF = recompile(orig, asBuf(sx.sf.sources));
          v = {
            cO: wO,
            cF: wF,
            nO: recompile(orig, asBuf(sx.no.sources)),
            nF: recompile(orig, asBuf(sx.nf.sources)),
            hO: new Set([...sx.so.helpers, ...awNames(wO)]),
            hF: new Set([...sx.sf.helpers, ...awNames(wF)]),
          };
          if (!xfer)
            for (const u of orig.sources) {
              put(`${safe(u.name)}.arr.orig.sol`, sx.so.sources.get(u.name)!);
              put(`${safe(u.name)}.arr.fixed.sol`, sx.sf.sources.get(u.name)!);
            }
        } catch (e) {
          if (!(e instanceof CompileError)) throw e;
          v = `配列を書き換えて stub を当てたソースをコンパイルし直せない（${e.messages.slice(1).join(" / ").slice(0, 300)}）`;
        }
      }
      if (typeof v === "string" && report.arrays) report.arrays.why = report.arrays.why ?? v;
    }
    arrWholes.set(xfer, v);
    return v;
  };
  const stubArr = (o: Compiled, f: Compiled, xfer: boolean): StubBoth => {
    const p = arrPass(o, f);
    if (!p.orig || !p.fixed) return p.why === ARR_NONE ? stubBoth(o, f, scope.contracts, xfer) : { skipped: { kind: "error", text: p.why ?? "配列を書き換えられない" } };
    return stubBoth(recompile(orig, asBuf(p.orig)), recompile(orig, asBuf(p.fixed)), scope.contracts, xfer);
  };
  const rawKey = (keys: string[], key: string): string | null => {
    if (keys.includes(key)) return key;
    const name = key.replace(/\(.*$/, "");
    const arity = (x: string) => (x.includes("()") ? 0 : x.replace(/^[^(]*\(|\)$/g, "").split(",").length);
    const same = keys.filter((x) => x.replace(/\(.*$/, "") === name && arity(x) === arity(key));
    return same.length === 1 ? same[0]! : null;
  };
  const arrBoundOf = (ws: Compiled[], t: string, k: string): string[] =>
    ws.some((w) => {
      const I = index(w);
      return [...(reachOf(w, t, new Set()).reach.get(k) ?? [])].some((id) => String(I.byId.get(id)?.name ?? "").startsWith("__ceiAw_"));
    })
      ? [ARR_BOUND]
      : [];
  const stem = (t: string) => {
    const i = t.lastIndexOf(":");
    return `${safe(t.slice(0, i))}.${safe(t.slice(i + 1))}`;
  };
  const refuse = (text: string, kind: "error" | "tool-error" = "error"): EquivReport => {
    const last = report.contracts[report.contracts.length - 1];
    if (last?.inScope) {
      last.verdict = "error";
      last.create = last.kind === "library" ? null : "error";
      last.reason = text;
    }
    report.skipped = { kind, text };
    report.ok = false;
    return report;
  };

  const reasonOf = (r: HevmRun): string | null => {
    if (r.verdict === "unknown") return r.warnings.join(" / ") || "may not（理由の行なし）";
    if (r.verdict === "killed") return r.killReason;
    if (r.verdict === "error") return `hevm が判定を出さずに終わった（終了コード ${r.exit ?? "なし"}、シグナル ${r.signal ?? "なし"}）`;
    return null;
  };
  const bases = baseKeys(orig);
  const boundsOf = (t: string, key: string) => {
    const fn = key.replace(/\(.*$/, "");
    return so.fixed.filter((f) => f.func === fn && bases.get(t)?.has(f.contract)).map((f) => `${f.func} の ${f.param}: ${f.type} を ${f.bytes} バイトに固定`);
  };
  const md5Lines: string[] = [];
  for (const t of targets) {
    const kind: EquivContract["kind"] = rawO.get(t)!.kind === "library" ? "library" : "contract";
    const isIn = scope.contracts.has(t);
    const cname = t.slice(t.lastIndexOf(":") + 1);
    const entry: EquivContract = {
      contract: t,
      kind,
      inScope: isIn,
      verdict: "out-of-scope",
      create: kind === "library" ? null : "out-of-scope",
      bounds: [],
      functions: [],
      reason: null,
      ms: 0,
      peakGb: null,
      entries: [],
      repaired: [],
    };
    if (!isIn) {
      report.contracts.push(entry);
      continue;
    }
    report.contracts.push(entry);
    if (!isHex(stO.get(t)!.runtime)) return refuse(`${cname}: stub を当てた後のランタイムが 16 進として読めない（ライブラリの番地が埋まっていない）`);

    const kO = [...entriesOf(cO, t).keys()];
    const kF = [...entriesOf(cF, t).keys()];
    if (kO.join("\n") !== kF.join("\n")) {
      const only = [...kO.filter((k) => !kF.includes(k)).map((k) => `元だけ: ${k}`), ...kF.filter((k) => !kO.includes(k)).map((k) => `修正後だけ: ${k}`)];
      return refuse(`${cname}: 入口の一覧が元と修正後で違う（${only.join("、") || "順が違う"}）`);
    }
    const ownRows = plan.fns.filter((x) => x.startsWith(`${cname}.`)).map((x) => x.slice(cname.length + 1));
    const repairedNames = new Set(ownRows.filter((x) => !x.startsWith("<super ")));
    const rowsOf = new Map<string, string[]>();
    const lin = linNames(cO, t);
    for (const d of defRows(a, plan)) {
      if (!lin.includes(d.owner)) continue;
      repairedNames.add(d.name);
      rowsOf.set(d.name, [...(rowsOf.get(d.name) ?? []), d.row]);
    }
    const r = reachOf(cO, t, repairedNames);
    const rF = reachOf(cF, t, repairedNames);
    const selfOf = new Map(r.changed.map((k) => [k, selfHits(r.reach.get(k), rF.reach.get(k))] as const));
    const bodyOf = new Map<string, string[]>();
    if (bodyFns.length > 0) {
      const RO = reachOf(orig, t, new Set()).reach, RF = reachOf(fixed, t, new Set()).reach;
      const LO = liveBodies(orig, t, bodyFns), LF = liveBodies(fixed, t, bodyFns);
      const hit = (R: Map<string, Set<number>>, L: Map<number, { fn: string }>, k: string) => {
        const rk = rawKey([...R.keys()], k);
        return rk === null ? [] : [...R.get(rk)!].filter((id) => L.has(id)).map((id) => L.get(id)!.fn);
      };
      const label = (fn: string) => [...LO.values()].find((x) => x.fn === fn)?.label ?? [...LF.values()].find((x) => x.fn === fn)!.label;
      for (const k of r.changed) {
        const fns = [...new Set([...hit(RO, LO, k), ...hit(RF, LF, k)])].sort();
        if (fns.length > 0) bodyOf.set(k, fns.map(label));
      }
    }
    const why = [...new Set([...refusals(cO, t, r.ctor), ...refusals(cF, t, rF.ctor)])];
    if (why.length > 0) return refuse(`${cname}: ${why.join(" / ")}`);

    const wraps = new Map(r.changed.map((k) => [k, entryWrap(wrapUse(cO, r.reach.get(k) ?? new Set(), hO), wrapUse(cF, rF.reach.get(k) ?? new Set(), hF))] as const));
    const bals = new Map(r.changed.map((k) => [k, [...new Set([...balanceUse(cO, r.reach.get(k) ?? new Set(), hO), ...balanceUse(cF, rF.reach.get(k) ?? new Set(), hF)])].sort()] as const));
    const arrNote = new Map<string, { applied: boolean; why: string | null }>();
    const arrOn = new Set<string>();
    const wraps0 = new Map(wraps);
    let av: ArrWhole | null = null, avx: ArrWhole | null = null;
    {
      const RO = reachOf(orig, t, new Set()).reach, RF = reachOf(fixed, t, new Set()).reach;
      const hit = (I: Info, R: Map<string, Set<number>>, k: string) => {
        const rk = rawKey([...R.keys()], k);
        return rk !== null && reachesArrayUse(I, R.get(rk)!);
      };
      const want = r.changed.filter((k) => hit(IO, RO, k) || hit(IF, RF, k));
      if (want.length > 0) {
        let why: string | null = null;
        if (!n2x) why = "revert データを比べるので、配列を書き換えない";
        else {
          const get = (x: boolean): ArrWhole | null => {
            const v = arrVariant(x);
            if (typeof v === "string") why = why ?? v;
            return typeof v === "string" ? null : v;
          };
          av = get(false);
          if (av && want.some((k) => bals.get(k)!.length > 0)) {
            avx = get(true);
            if (!avx) av = null;
          }
          for (const v of [av, avx]) {
            if (!v || why) continue;
            const kA = [...entriesOf(v.cO, t).keys()], kAF = [...entriesOf(v.cF, t).keys()];
            if (kA.join("\n") !== kO.join("\n") || kAF.join("\n") !== kO.join("\n")) why = "配列を書き換えると、入口の一覧が変わる";
            else {
              const wA = [...new Set([...refusals(v.cO, t, reachOf(v.cO, t, repairedNames).ctor), ...refusals(v.cF, t, reachOf(v.cF, t, repairedNames).ctor)])];
              if (wA.length > 0) why = `配列を書き換えたソースが、比べられない形になる（${wA.join(" / ").slice(0, 300)}）`;
            }
          }
          if (why) av = avx = null;
        }
        if (av) {
          const rA = reachOf(av.cO, t, repairedNames), rAF = reachOf(av.cF, t, repairedNames);
          for (const k of want) {
            arrOn.add(k);
            wraps.set(k, entryWrap(wrapUse(av.cO, rA.reach.get(k) ?? new Set(), av.hO), wrapUse(av.cF, rAF.reach.get(k) ?? new Set(), av.hF)));
          }
        }
        for (const k of want) arrNote.set(k, { applied: arrOn.has(k), why: arrOn.has(k) ? null : why });
      }
    }
    const whole = (k: string, side: "O" | "F"): Compiled => {
      const checked = wraps.get(k)!.wrap === "checked";
      const x = bals.get(k)!.length > 0;
      const v = arrOn.has(k) ? (x ? avx! : av!) : x ? xferVariant() : { cO, cF, nO, nF };
      return side === "O" ? (checked ? v.cO : v.nO) : checked ? v.cF : v.nF;
    };
    const plainWrap = (k: string) => wraps0.get(k)!;
    const plainWhole = (k: string, side: "O" | "F"): Compiled => {
      const checked = plainWrap(k).wrap === "checked";
      const v = bals.get(k)!.length > 0 ? xferVariant() : { cO, cF, nO, nF };
      return side === "O" ? (checked ? v.cO : v.nO) : checked ? v.cF : v.nF;
    };
    let pO: Map<string, string>[], pF: Map<string, string>[], bO: PairBin[], bF: PairBin[], closedModes: ClosedMode[], closedFns: string[][];
    try {
      ({ pO, pF, bO, bF, modes: closedModes, fns: closedFns } = buildPairs(r.changed, whole, { O: cO, F: cF }, t));
    } catch (e) {
      return refuse(`${cname}: 入口ごとの対を作れない（${(e as Error).message}）`, "tool-error");
    }
    {
      const redo: number[] = [];
      for (let i = 0; i < r.changed.length; i++) {
        const k = r.changed[i]!;
        if (!arrOn.has(k)) continue;
        let why: string | null = null;
        for (const [side, b] of [["元", bO[i]!], ["修正後", bF[i]!]] as const) {
          if (why) break;
          if (b.error || !b.runtime) why = `配列を書き換えた入口の対（${side}）がコンパイルできない（${(b.error ?? "バイトコードが無い").slice(0, 300)}）`;
          else if (checkClosed(b.ast, t, k).length > 0) why = `配列を書き換えた入口の対（${side}）に、閉じた関数への参照が残る`;
        }
        if (!why) continue;
        arrOn.delete(k);
        wraps.set(k, wraps0.get(k)!);
        arrNote.set(k, { applied: false, why });
        redo.push(i);
      }
      if (redo.length > 0) {
        try {
          const q = buildPairs(redo.map((i) => r.changed[i]!), whole, { O: cO, F: cF }, t);
          redo.forEach((i, j) => {
            pO[i] = q.pO[j]!;
            pF[i] = q.pF[j]!;
            bO[i] = q.bO[j]!;
            bF[i] = q.bF[j]!;
            closedModes[i] = q.modes[j]!;
            closedFns[i] = q.fns[j]!;
          });
        } catch (e) {
          return refuse(`${cname}: 入口ごとの対を作れない（${(e as Error).message}）`, "tool-error");
        }
      }
    }
    for (let i = 0; i < r.changed.length; i++) {
      const k = r.changed[i]!;
      for (const [side, b] of [["元", bO[i]!], ["修正後", bF[i]!]] as const) {
        if (b.error || !b.runtime) return refuse(`${cname}: 入口 ${k} の対（${side}）がコンパイルできない: ${b.error ?? "バイトコードが無い"}`, "tool-error");
        const left = checkClosed(b.ast, t, k);
        if (left.length > 0) return refuse(`${cname}: 入口 ${k} の対（${side}）に、閉じた関数への参照が残る（${left.join("、")}）`);
      }
    }

    const ids = new Map(Object.entries(rawO.get(t)!.methodIdentifiers).map(([sig, sel]) => [`0x${sel}`, sig]));
    const reasons: string[] = [];
    const byKey = new Map<string, EquivEntry>();
    for (const [k] of entriesOf(cO, t)) {
      const e: EquivEntry = { key: k, changed: false, reaches: r.reaches.get(k) ?? [], verdict: "unchanged", bounds: [], reason: null, ms: 0, peakGb: null, md5: null, revertNorm: null, log: null, setting: null, first: null, wrap: null, touches: [], xfer: null, balance: [], closedArgs: null };
      byKey.set(k, e);
      entry.entries.push(e);
    }
    for (let i = 0; i < r.changed.length; i++) {
      const k = r.changed[i]!;
      const e = byKey.get(k)!;
      const o = bO[i]!.runtime, f = bF[i]!.runtime;
      const base = `${stem(t)}.${safe(k)}`;
      if (arrNote.has(k)) e.arr = arrNote.get(k)!;
      const isArr = arrOn.has(k);
      let arrB: string[] = isArr ? arrBoundOf([whole(k, "O"), whole(k, "F")], t, k) : [];
      let plainRerun = false;
      e.closedArgs = closedArgsOf(closedModes[i]!, closedFns[i]!);
      for (const u of orig.sources) {
        put(`${base}.${safe(u.name)}.orig.sol`, pO[i]!.get(u.name)!);
        put(`${base}.${safe(u.name)}.fixed.sol`, pF[i]!.get(u.name)!);
      }
      put(`${base}.orig.bin`, o);
      put(`${base}.fixed.bin`, f);
      const self = n2x ? (selfOf.get(k) ?? []) : [];
      const body = bodyOf.get(k) ?? [];
      if (body.length > 0 || self.length > 0) {
        md5Lines.push(`${t} ${k} orig ${md5(o)} fixed ${md5(f)}`);
        e.changed = true;
        e.md5 = { orig: md5(o), fixed: md5(f) };
        e.bounds = [...boundsOf(t, k), ...arrB];
        e.verdict = "error";
        e.reason =
          body.length > 0
            ? `本体の無い関数 ${body.join("、")} を、この入口から呼ぶ。比べるために付けた空の本体はいつも既定の値（false・0 など）を返すので、その答えで分かれる所の修正を比べられない`
            : `N2x（revert データをそろえて比べる）を当てられない: この入口から、自身のコードを入れ子で走らせうる、stub に置き換えなかった呼び出しに届く（${self.join("、")}）。--obs に revert-data を入れれば今の比べ方で回す`;
        e.wrap = wraps.get(k)!.wrap;
        e.touches = wraps.get(k)!.touches;
        e.balance = bals.get(k)!;
        e.xfer = e.balance.length > 0 ? "real" : "erase";
        reasons.push(`${k}: ${e.reason}`);
        continue;
      }
      let ho = o, hf = f, norm = "";
      if (n2x) {
        const ro = revertNorm(o, bO[i]!.sourceMap);
        const rf = revertNorm(f, bF[i]!.sourceMap);
        if (!ro.ok || !rf.ok) {
          md5Lines.push(`${t} ${k} orig ${md5(o)} fixed ${md5(f)}`);
          e.changed = true;
          e.md5 = { orig: md5(o), fixed: md5(f) };
          e.bounds = [...boundsOf(t, k), ...arrB];
          e.verdict = "error";
          e.reason = `N2x の範囲を確かめられない（${[!ro.ok ? `元: ${ro.reason}` : "", !rf.ok ? `修正後: ${rf.reason}` : ""].filter(Boolean).join("、")}）`;
          e.wrap = wraps.get(k)!.wrap;
          e.touches = wraps.get(k)!.touches;
          e.balance = bals.get(k)!;
          e.xfer = e.balance.length > 0 ? "real" : "erase";
          reasons.push(`${k}: ${e.reason}`);
          continue;
        }
        ho = ro.hex;
        hf = rf.hex;
        put(`${base}.orig.n2x.bin`, ho);
        put(`${base}.fixed.n2x.bin`, hf);
        norm = ` n2x orig ${ro.md5} fixed ${rf.md5}`;
        e.revertNorm = { orig: { n: ro.n, replaced: ro.replaced, md5: ro.md5 }, fixed: { n: rf.n, replaced: rf.replaced, md5: rf.md5 } };
      }
      md5Lines.push(`${t} ${k} orig ${md5(o)} fixed ${md5(f)}${norm}`);
      const log = `${base}.out`;
      const rerunLog = `${base}.rerun.out`;
      const solver = hint[cname]?.[k] === "bitwuzla" && hasBitwuzla() ? ("bitwuzla" as const) : undefined;
      const withSolver = (p: HevmProfile): HevmSetting => (solver ? `${p}+bitwuzla` : p);
      const r0 = await runEntry(bin, ho, hf, { outPath: join(equivDir, log), rerunPath: join(equivDir, rerunLog), ...limits, solver });
      let { run, first } = r0;
      let setting: HevmSetting = withSolver(r0.setting);
      report.files.push(`equiv/${log}`);
      if (first) report.files.push(`equiv/${rerunLog}`);
      const runs: HevmRun[] = first ? [first, run] : [run];
      let lastLog = first ? rerunLog : log;
      let extra: string[] = [];
      const decided = (x: HevmRun) => x.verdict === "equivalent" || x.verdict === "not-equivalent";
      const z3Decided = (x: HevmRun) => decided(x) && (!!solver || !faultZ3Unknown(`${cname}.${k}`));
      let pair = { ho, hf };
      let profile: HevmProfile = r0.setting;
      let loopNotes: LoopNote[] = [];
      if (!z3Decided(run)) {
        let wO = whole(k, "O"), wF = whole(k, "F");
        let loopBounds: string[] = [];
        let summarized = 0;
        let lr = loopRerunSources(orig, fixed, t, k);
        const noCalldata = (why: string): boolean => {
          if (lr.calldata.length === 0) return false;
          why = why.replace(/\n[\s\S]*?(?=）$)/, "");
          lr = loopRerunSources(orig, fixed, t, k, 2, { calldata: false, why });
          return true;
        };
        const dropLoops = (why: string) => {
          loopNotes = loopNotes.map((x) => (x.kind === "kept" ? x : { ...x, kind: "kept" as const, why }));
          loopBounds = [];
          summarized = 0;
        };
        let arrRerun = isArr;
        const loopWholes = (useArr: boolean): void => {
          wO = useArr ? whole(k, "O") : plainWhole(k, "O");
          wF = useArr ? whole(k, "F") : plainWhole(k, "F");
          loopNotes = lr.notes;
          loopBounds = [];
          summarized = 0;
          if (!(lr.orig && lr.fixed)) return;
          try {
            const lO = recompile(orig, asBuf(lr.orig)), lF = recompile(orig, asBuf(lr.fixed));
            const st2 = useArr ? stubArr(lO, lF, bals.get(k)!.length > 0) : stubBoth(lO, lF, scope.contracts, bals.get(k)!.length > 0);
            if ("skipped" in st2) {
              if (noCalldata(`、ループを書き換えた後のソースに stub を当てられない（${st2.skipped.text.slice(0, 200)}）`)) return loopWholes(useArr);
              dropLoops(`ループを書き換えた後のソースに stub を当てられない（${st2.skipped.text.slice(0, 200)}）`);
            } else {
              const checked = (useArr ? wraps.get(k)! : plainWrap(k)).wrap === "checked";
              wO = recompile(orig, asBuf((checked ? st2.so : st2.no).sources));
              wF = recompile(orig, asBuf((checked ? st2.sf : st2.nf).sources));
              loopBounds = lr.bounds;
              summarized = lr.summarized;
            }
          } catch (x) {
            if (!(x instanceof CompileError)) throw x;
            const msg = x.messages.slice(1).join(" / ").slice(0, 200);
            if (noCalldata(`、ループを書き換えた後のソースがコンパイルできない（${msg}）`)) return loopWholes(useArr);
            dropLoops(`ループを書き換えた後のソースがコンパイルできない（${msg}）`);
            wO = useArr ? whole(k, "O") : plainWhole(k, "O");
            wF = useArr ? whole(k, "F") : plainWhole(k, "F");
          }
        };
        const applied = () => summarized > 0 || loopBounds.length > 0;
        for (;;) {
          arrRerun = isArr;
          loopWholes(isArr);
          let bo = boundEntrySources(wO, t, k);
          let bf = boundEntrySources(wF, t, k);
          if (isArr && ((bo && bf) || loopBounds.length > 0)) {
            arrRerun = false;
            loopWholes(false);
            bo = boundEntrySources(wO, t, k);
            bf = boundEntrySources(wF, t, k);
          }
          const argBound = !!(bo && bf);
          if (!(argBound || applied())) break;
          let ran = false;
          let pairErr = false;
          let pairWhy = "";
          try {
            const xwO = argBound ? recompile(wO, asBuf(bo!.sources)) : wO;
            const xwF = argBound ? recompile(wF, asBuf(bf!.sources)) : wF;
            const qb = buildPairs([k], (_k, side) => (side === "O" ? xwO : xwF), { O: xwO, F: xwF }, t);
            const qO = qb.pO[0]!, qF = qb.pF[0]!;
            const xO = qb.bO[0], xF = qb.bF[0];
            pairErr = !xO || !xF || !!xO.error || !!xF.error;
            pairWhy = String(xO?.error ?? xF?.error ?? "").slice(0, 200);
            if (xO && xF && !xO.error && !xF.error && xO.runtime && xF.runtime) {
              let bho = xO.runtime, bhf = xF.runtime;
              let okNorm = true;
              if (n2x) {
                const ro = revertNorm(bho, xO.sourceMap);
                const rf = revertNorm(bhf, xF.sourceMap);
                okNorm = ro.ok && rf.ok;
                if (ro.ok && rf.ok) {
                  bho = ro.hex;
                  bhf = rf.hex;
                }
              }
              if (okNorm) {
                const tag = applied() ? "loop" : "bounded";
                const prof: HevmProfile = argBound || loopBounds.length > 0 ? "bounded" : "summary";
                for (const u of orig.sources) {
                  put(`${base}.${tag}.${safe(u.name)}.orig.sol`, qO.get(u.name) ?? "");
                  put(`${base}.${tag}.${safe(u.name)}.fixed.sol`, qF.get(u.name) ?? "");
                }
                put(`${base}.${tag}.orig.bin`, bho);
                put(`${base}.${tag}.fixed.bin`, bhf);
                const bl = `${base}.${tag}.out`;
                const r2 = await runEquivalence(bin, bho, bhf, { create: false, profile: prof, outPath: join(equivDir, bl), ...limits, ...(solver ? { solver } : {}) });
                report.files.push(`equiv/${bl}`);
                runs.push(r2);
                first = first ?? run;
                run = r2;
                setting = withSolver(prof);
                profile = prof;
                lastLog = bl;
                extra = [...loopBounds, ...(argBound ? bo!.bounds : [])];
                pair = { ho: bho, hf: bhf };
                e.closedArgs = closedArgsOf(qb.modes[0]!, qb.fns[0]!);
                if (isArr) arrB = arrRerun ? arrBoundOf([xwO, xwF], t, k) : [];
                if (isArr && !arrRerun) plainRerun = true;
                ran = true;
              }
            }
          } catch (x) {
            if (!(x instanceof CompileError)) throw x;
            pairErr = true;
            pairWhy = x.messages.slice(1).join(" / ").slice(0, 200);
          }
          if (!ran && pairErr && noCalldata(`、ループを書き換えた後の入口の対を作れない${pairWhy ? `（${pairWhy}）` : ""}`)) continue;
          if (!ran && applied()) dropLoops("ループを書き換えた後の入口の対を作れない");
          break;
        }
      }
      if (!solver && !z3Decided(run) && hasBitwuzla()) {
        const zl = `${base}.bitwuzla.out`;
        const r3 = await runEquivalence(bin, pair.ho, pair.hf, { create: false, profile, solver: "bitwuzla", outPath: join(equivDir, zl), ...limits });
        report.files.push(`equiv/${zl}`);
        runs.push(r3);
        first = first ?? run;
        run = r3;
        setting = `${profile}+bitwuzla`;
        lastLog = zl;
      }
      let s3: EquivEntry["s3"];
      if (!z3Decided(run)) {
        const sr = n2x ? s3RerunSources(orig, fixed, t, k) : null;
        if (!n2x) s3 = { applied: [], sites: [], why: "revert データを比べるので回さない" };
        else if (sr?.orig && sr.fixed) {
          s3 = { applied: sr.applied, sites: sr.sites, why: null };
          const cut = (x: string) => x.slice(0, 200);
          try {
            const s3O = recompile(orig, asBuf(sr.orig)), s3F = recompile(orig, asBuf(sr.fixed));
            const st3 = isArr ? stubArr(s3O, s3F, bals.get(k)!.length > 0) : stubBoth(s3O, s3F, scope.contracts, bals.get(k)!.length > 0);
            if ("skipped" in st3) s3.why = `書き換えた後のソースに stub を当てられない（${cut(st3.skipped.text)}）`;
            else {
              const checked = wraps.get(k)!.wrap === "checked";
              const sO = recompile(orig, asBuf((checked ? st3.so : st3.no).sources));
              const sF = recompile(orig, asBuf((checked ? st3.sf : st3.nf).sources));
              const qb = buildPairs([k], (_k, side) => (side === "O" ? sO : sF), { O: sO, F: sF }, t);
              const xO = qb.bO[0], xF = qb.bF[0];
              const ro = xO && xF && !xO.error && !xF.error && xO.runtime && xF.runtime ? revertNorm(xO.runtime, xO.sourceMap) : null;
              const rf = ro && xF?.runtime ? revertNorm(xF.runtime, xF.sourceMap) : null;
              if (!ro) s3.why = `書き換えた後の入口の対がコンパイルできない（${cut(xO?.error ?? xF?.error ?? "")}）`;
              else if (!ro.ok || !rf?.ok) s3.why = "書き換えた後の対で、revert データをそろえる範囲を確かめられない";
              else {
                for (const u of orig.sources) {
                  put(`${base}.s3.${safe(u.name)}.orig.sol`, qb.pO[0]!.get(u.name) ?? "");
                  put(`${base}.s3.${safe(u.name)}.fixed.sol`, qb.pF[0]!.get(u.name) ?? "");
                }
                put(`${base}.s3.orig.bin`, ro.hex);
                put(`${base}.s3.fixed.bin`, rf.hex);
                const sl = `${base}.s3.out`;
                const bw = hasBitwuzla();
                const r4 = await runEquivalence(bin, ro.hex, rf.hex, { create: false, profile: "s3", outPath: join(equivDir, sl), ...limits, ...(bw ? { solver: "bitwuzla" as const } : {}) });
                report.files.push(`equiv/${sl}`);
                runs.push(r4);
                first = first ?? run;
                run = r4;
                setting = bw ? "s3+bitwuzla" : "s3";
                lastLog = sl;
                extra = sr.bounds;
                e.closedArgs = closedArgsOf(qb.modes[0]!, qb.fns[0]!);
                if (isArr) arrB = arrBoundOf([sO, sF], t, k);
                plainRerun = false;
              }
            }
          } catch (x) {
            if (!(x instanceof CompileError)) throw x;
            s3.why = `書き換えた後のソースがコンパイルできない（${cut(x.messages.slice(1).join(" / "))}）`;
          }
        }
      }
      let split: EquivEntry["split"];
      if (!z3Decided(run)) {
        const ss = stepSources(orig, fixed, t, k);
        if (!ss.ok && ss.absent) split = undefined;
        else if (!n2x) split = { fn: ss.fn, step: null, swap: null, opaque: [], why: "revert データを比べるので回さない" };
        else if (!ss.ok) split = { fn: ss.fn, step: null, swap: null, opaque: [], why: ss.why };
        else {
          const sp: NonNullable<EquivEntry["split"]> = { fn: ss.fn, step: null, swap: null, opaque: ss.opaque, why: null };
          split = sp;
          const cut = (x: string) => x.slice(0, 200);
          const bw = hasBitwuzla();
          const ws: Compiled[] = [];
          let lastRun: HevmRun | null = null;
          let lastPair: ReturnType<typeof buildPairs> | null = null;
          for (const [part, p, label] of [["step", ss.step, "1 回分の対"], ["swap", ss.swap, "回の入れ替えの対"]] as const) {
            const tag = part === "step" ? "step-a" : "step-b";
            try {
              const xO = recompile(orig, asBuf(p.orig)), xF = recompile(orig, asBuf(p.fixed));
              const st2 = isArr ? stubArr(xO, xF, bals.get(k)!.length > 0) : stubBoth(xO, xF, scope.contracts, bals.get(k)!.length > 0);
              if ("skipped" in st2) {
                sp.why = `${label}のソースに stub を当てられない（${cut(st2.skipped.text)}）`;
                break;
              }
              const checked = wraps.get(k)!.wrap === "checked";
              const sO = recompile(orig, asBuf((checked ? st2.so : st2.no).sources));
              const sF = recompile(orig, asBuf((checked ? st2.sf : st2.nf).sources));
              const qb = buildPairs([STEP_KEY], (_k, side) => (side === "O" ? sO : sF), { O: sO, F: sF }, t);
              const xb = qb.bO[0], yb = qb.bF[0];
              const ro = xb && yb && !xb.error && !yb.error && xb.runtime && yb.runtime ? revertNorm(xb.runtime, xb.sourceMap) : null;
              const rf = ro && yb?.runtime ? revertNorm(yb.runtime, yb.sourceMap) : null;
              if (!ro) {
                sp.why = `${label}がコンパイルできない（${cut(xb?.error ?? yb?.error ?? "")}）`;
                break;
              }
              if (!ro.ok || !rf?.ok) {
                sp.why = `${label}で、revert データをそろえる範囲を確かめられない`;
                break;
              }
              for (const u of orig.sources) {
                put(`${base}.${tag}.${safe(u.name)}.orig.sol`, qb.pO[0]!.get(u.name) ?? "");
                put(`${base}.${tag}.${safe(u.name)}.fixed.sol`, qb.pF[0]!.get(u.name) ?? "");
              }
              put(`${base}.${tag}.orig.bin`, ro.hex);
              put(`${base}.${tag}.fixed.bin`, rf.hex);
              const sl = `${base}.${tag}.out`;
              const rr = await runEquivalence(bin, ro.hex, rf.hex, { create: false, profile: "split", outPath: join(equivDir, sl), ...limits, ...(bw ? { solver: "bitwuzla" as const } : {}) });
              report.files.push(`equiv/${sl}`);
              runs.push(rr);
              sp[part] = { verdict: rr.verdict, reason: reasonOf(rr), ms: rr.ms, peakGb: rr.peakGb, log: `equiv/${sl}` };
              ws.push(sO, sF);
              lastRun = rr;
              lastPair = qb;
              if (rr.verdict !== "equivalent") break;
            } catch (x) {
              if (!(x instanceof CompileError)) throw x;
              sp.why = `${label}のソースがコンパイルできない（${cut(x.messages.slice(1).join(" / "))}）`;
              break;
            }
          }
          if (sp.step?.verdict === "equivalent" && sp.swap?.verdict === "equivalent" && lastRun && lastPair) {
            first = first ?? run;
            run = lastRun;
            setting = bw ? "split+bitwuzla" : "split";
            lastLog = sp.swap.log.slice("equiv/".length);
            extra = [];
            e.closedArgs = closedArgsOf(lastPair.modes[0]!, lastPair.fns[0]!);
            if (isArr) arrB = arrBoundOf(ws, t, STEP_KEY);
            plainRerun = false;
          }
        }
      }
      const splitDecided = split?.step?.verdict === "equivalent" && split.swap?.verdict === "equivalent";
      let branch: EquivEntry["branch"];
      if (!z3Decided(run) && !splitDecided) {
        const sh = branchShape(bO[i]!.ast, bF[i]!.ast, t, k, selfOf.get(k) ?? []);
        if (!sh.ok && sh.absent) branch = undefined;
        else if (!sh.ok) branch = { at: null, then: null, else: null, why: sh.why };
        else {
          let bp: ReturnType<typeof branchPairs>;
          try {
            bp = branchPairs({ sources: pO[i]!, ast: bO[i]!.ast }, { sources: pF[i]!, ast: bF[i]!.ast }, cO, cF, t, sh.ifs);
          } catch (x) {
            bp = { ok: false, why: `if 文の枝を閉じたソースを作れない（${String((x as Error).message).split("\n")[0]!.slice(0, 200)}）` };
          }
          if (!bp.ok) branch = { at: null, then: null, else: null, why: bp.why };
          else {
            const br: NonNullable<EquivEntry["branch"]> = { at: ifAt(orig, t, k, bp.j, sh.ifs.length), then: null, else: null, why: null };
            branch = br;
            let diff: BranchCasePair | null = null;
            for (const c of bp.cases) {
              const tag = `branch-${c.keep}`;
              for (const u of orig.sources) {
                put(`${base}.${tag}.${safe(u.name)}.orig.sol`, c.orig.sources.get(u.name) ?? "");
                put(`${base}.${tag}.${safe(u.name)}.fixed.sol`, c.fixed.sources.get(u.name) ?? "");
              }
              put(`${base}.${tag}.orig.bin`, c.orig.bin.runtime);
              put(`${base}.${tag}.fixed.bin`, c.fixed.bin.runtime);
              br[c.keep] = { same: c.same, run: null };
              if (!c.same) diff = c;
            }
            const d = diff!;
            const tag = `branch-${d.keep}`;
            let dho = d.orig.bin.runtime, dhf = d.fixed.bin.runtime;
            if (n2x) {
              const ro = revertNorm(dho, d.orig.bin.sourceMap);
              const rf = revertNorm(dhf, d.fixed.bin.sourceMap);
              if (!ro.ok || !rf.ok) br.why = `${d.keep === "then" ? "条件が成り立つ" : "成り立たない"}場合の対で、revert データをそろえる範囲を確かめられない`;
              else {
                dho = ro.hex;
                dhf = rf.hex;
                put(`${base}.${tag}.orig.n2x.bin`, dho);
                put(`${base}.${tag}.fixed.n2x.bin`, dhf);
              }
            }
            if (!br.why) {
              const bl = `${base}.${tag}.out`;
              const bw = hasBitwuzla();
              const rb = await runEquivalence(bin, dho, dhf, { create: false, profile: "branch", outPath: join(equivDir, bl), ...limits, ...(bw ? { solver: "bitwuzla" as const } : {}) });
              report.files.push(`equiv/${bl}`);
              runs.push(rb);
              br[d.keep] = { same: false, run: { verdict: rb.verdict, reason: reasonOf(rb), ms: rb.ms, peakGb: rb.peakGb, log: `equiv/${bl}` } };
              if (rb.verdict === "equivalent") {
                first = first ?? run;
                run = rb;
                setting = bw ? "branch+bitwuzla" : "branch";
                lastLog = bl;
                extra = [];
                e.closedArgs = closedArgsOf(closedModes[i]!, closedFns[i]!);
                arrB = isArr ? arrBoundOf([whole(k, "O"), whole(k, "F")], t, k) : [];
                plainRerun = false;
              }
            }
          }
        }
      }
      const branchDecided = branch?.then?.run?.verdict === "equivalent" || branch?.else?.run?.verdict === "equivalent";
      e.changed = true;
      e.log = `equiv/${lastLog}`;
      e.md5 = { orig: md5(o), fixed: md5(f) };
      e.bounds = [...(splitDecided ? [] : boundsOf(t, k)), ...arrB, ...extra];
      e.verdict = run.verdict === "equivalent" && e.bounds.length > 0 ? "equivalent-bounded" : run.verdict;
      e.ms = run.ms;
      e.peakGb = run.peakGb;
      e.reason = reasonOf(run);
      if (split && !splitDecided && !branchDecided) {
        e.reason = [e.reason, `ループを分けた修正を 2 つの小さな対で比べた: ${splitResultText(split)}`].filter(Boolean).join(" / ");
      }
      if (branch && !branchDecided) e.reason = [e.reason, branchResultText(branch)].filter(Boolean).join(" / ");
      e.setting = setting;
      e.first = first ? { verdict: first.verdict, reason: reasonOf(first), ms: first.ms, peakGb: first.peakGb, log: `equiv/${log}` } : null;
      e.wrap = (plainRerun ? plainWrap(k) : wraps.get(k)!).wrap;
      e.touches = (plainRerun ? plainWrap(k) : wraps.get(k)!).touches;
      if (plainRerun) e.arr = { applied: false, why: null, rerun: "plain" };
      e.balance = bals.get(k)!;
      e.xfer = e.balance.length > 0 ? "real" : "erase";
      if (loopNotes.length > 0) e.loops = loopNotes;
      if (s3) e.s3 = s3;
      if (split) e.split = split;
      if (branch) e.branch = branch;
      if (solver) e.hint = solver;
      if (e.reason) reasons.push(`${k}: ${e.reason}`);
      for (const x of runs) {
        entry.ms += x.ms;
        if (x.peakGb !== null) entry.peakGb = Math.max(entry.peakGb ?? 0, x.peakGb);
      }
      if (run.verdict === "not-equivalent") for (const fn of run.selectors.length > 0 ? run.selectors.map((sel) => ids.get(sel) ?? sel) : [k]) {
        if (!entry.functions.includes(fn)) entry.functions.push(fn);
      }
    }

    const changedEntries = entry.entries.filter((e) => e.changed);
    for (const fn of [...repairedNames].sort()) {
      const name = `${cname}.${fn}`;
      const es = changedEntries.filter((e) => e.reaches.includes(name));
      const rows = [...new Set([...(plan.fns.includes(name) ? [name] : []), ...(rowsOf.get(fn) ?? [])])];
      const item = { entries: es.map((e) => e.key), verdict: combineVerdicts(es.map((e) => e.verdict)), bounds: [...new Set(es.flatMap((e) => e.bounds))], rows };
      entry.repaired.push({ fn: name, ...item });
      for (const row of rows) if (row.startsWith(`${cname}.<super `)) entry.repaired.push({ fn: row, ...item });
    }
    entry.verdict = combineVerdicts(changedEntries.map((e) => e.verdict));
    entry.bounds = [...new Set(changedEntries.flatMap((e) => e.bounds))];
    entry.create = kind === "library" ? null : "unchanged";
    entry.reason = reasons.length > 0 ? reasons.join(" / ") : null;
  }
  put("md5.txt", md5Lines.join("\n") + (md5Lines.length ? "\n" : ""));

  const rowsIn = new Set(report.contracts.filter((x) => x.inScope).flatMap((x) => x.repaired.flatMap((y) => y.rows)));
  const namesIn = new Set(report.contracts.filter((x) => x.inScope).map((x) => x.contract.slice(x.contract.lastIndexOf(":") + 1)));
  report.uncovered = plan.fns.filter((f) => !rowsIn.has(f) && !namesIn.has(f.slice(0, f.indexOf("."))));
  report.ok = report.contracts.filter((x) => x.inScope).every((x) => GOOD.has(x.verdict) || x.verdict === "unchanged") && report.uncovered.length === 0;
  return report;
}
