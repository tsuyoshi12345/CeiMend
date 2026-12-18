import { readFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { parseArgs } from "node:util";
import { findNusmv, NusmvError } from "./src/backend/nusmv.ts";
import type { NusmvBinary } from "./src/backend/nusmv.ts";
import { findZ3, Z3Error } from "./src/backend/z3.ts";
import { findHevm, HevmError } from "./src/backend/hevm.ts";
import type { HevmBinary } from "./src/backend/hevm.ts";
import { checkEquivalence, repairScope, skippedReport } from "./src/equiv/check.ts";
import type { EquivReport, SolverHint } from "./src/equiv/check.ts";
import { fault, faultNotEquivalent, faultUnknown, messageOf, toFnError, whereOf, witnessMode } from "./src/errors.ts";
import type { FnError, Outcome, Remake, Stage } from "./src/errors.ts";
import type { Z3Binary } from "./src/backend/z3.ts";
import { CompileError } from "./src/frontend/solc.ts";
import { timed, timedAsync } from "./src/timing.ts";
import { checkD1, modelOf } from "./src/d1.ts";
import type { D1Report } from "./src/d1.ts";
import type { Assumptions, IrFunction } from "./src/ir/types.ts";
import { planMove, REPAIRED } from "./src/move.ts";
import type { MoveReport } from "./src/move.ts";
import { buildFixed, DEFAULT_OBS, DEFAULT_OUT, outcomesOf, runName, writeOutputs } from "./src/output.ts";
import type { Emit, FixedPlan } from "./src/output.ts";
import type { Recheck } from "./src/recheck.ts";
import { markCopies } from "./src/copies.ts";
import type { FileAnalysis } from "./src/pipeline.ts";
import { analyzeFile, FULL_N, INTERACTIONS_NARROW, INTERACTIONS_WIDE, MODIFIERS_ONLY_N, NO_N } from "./src/pipeline.ts";
import { renderJson, renderMermaid, renderSummary, renderText, selected } from "./src/render.ts";

const USAGE = `使い方: node ceimend.ts <file.sol> [オプション]

  --contract <名前>                       対象の契約
  --function <名前>                       対象の関数（オーバーロードは name でも name(型,…) でも可）
  --norm full|modifiers|none              段 N の正規化（既定 full）
  --interactions wide|narrow              Interaction 集合。wide は transfer / send を含む（既定 wide）
  --check O1|O2|O5                        Check の外延（既定 O1）
  --interproc summary|none                内部呼び出し。summary は callee を D1 のサマリ δ に畳む（既定）、none は関数内だけで判定
  --solc <版|パス>                        solc を固定する（既定は pragma から選ぶ。環境変数 CEIMEND_SOLC でも可）
  --format summary|text|json|mermaid|smv  標準出力の形式（既定 summary = D1 の判定一覧と保存先）
  --no-d1                                 D1 = EF(Interaction ∧ EX EF Effect) の NuSMV 判定を回さない（段 M も回らない）
  --nusmv <パス>                          NuSMV を固定する（既定は CEIMEND_NUSMV → PATH → ~/.local/opt/NuSMV-*/bin）
  --no-move                               段 M（移動判定）と A2 を回さない
  --obs <並び>                            観測モデル（既定 assign,call,revert,return。ほかに revert-data / emit / gas）。revert は revert するか
                                          （段 M では効かない）、revert-data は revert データ（入れると exit の辺を張り、hevm の段で
                                          revert データをそろえない）。段 M の辺の張り方と hevm の段の比べ方を変える
  --smt auto|off                          A2（z3 による辺の精密化）。auto は z3 が見つかれば使う（既定 auto）
  --z3 <パス>                             z3 を固定する（既定は CEIMEND_Z3 → PATH）
  --emit ast|none                         修復済みソースを fixed/ に出す（既定 ast）。
                                          ast = 生 AST を編集して solc-typed-ast で Solidity に戻す（通常のコメントは /// になり、文と一緒に動く）
  --equiv auto|off                        hevm の段（既定 auto）。auto は修復済みソースができたら元と修正後の契約を hevm equivalence で比べ、
                                          通らない関数の修正を外して比べ直し、通った関数の修正だけを fixed/ に書く。off は比べずに fixed/ に書く
  --hevm <パス>                           hevm を固定する（既定は CEIMEND_HEVM → PATH → ~/.local/bin）
  --hevm-mem <GB>                         hevm と z3 のメモリの上限。超えたら止めて「メモリの上限」と報告する（既定は上限なし）
  --hevm-time <秒>                        hevm の 1 回の比較（入口ごと）の時間の上限。超えたら止めて「時間の上限」と報告する（既定は上限なし）
  --hevm-solver-hint <JSON>               テスト用: 前の実行で判定を出したソルバの記録（{"契約名": {"入口": "bitwuzla" | "z3"}}。入口は
                                          report.json の equivalence.contracts[].entries[].key）。bitwuzla の入口は z3 を回さずに最初から
                                          bitwuzla で回す（回し方の順は同じ。判定が出なくても z3 ではやり直さない）
  --out <フォルダ>                        出力先（既定 output/）。中に <入力ファイル名>/ を作る
  -h, --help                              この説明

出力フォルダの中身: report.txt / report.json / cfg.mmd / smv/<契約>.<関数>.smv / nusmv/<契約>.<関数>.out
  / validate/<契約>.<関数>.smv と .out（判定の前に SMV ≅ K を NuSMV で確かめた記録）
  / move/<契約>.<関数>.mmd（段 M の依存 DAG）/ smt/<契約>.<関数>.<n>.smt2 と .out（A2 で z3 に渡した問い）
  / fixed/<ソースユニット名>（T0〜T5 で直り、hevm の段を通った関数の修復を AST の編集で当てた修復済みソース。断った・エラーの関数は
    元のまま。partial は出さない。--emit。--equiv off なら hevm の段を通さずに書く）
  / equiv/（hevm の段の記録: stub を当てたソース・バイトコード・hevm の出力・md5.txt）
  / errors/<契約>.<関数>.txt（エラーのスタックトレース。エラーがあったときだけ）`;

function fail(msg: string): never {
  console.error(msg);
  process.exit(1);
}

function parse() {
  try {
    return parseArgs({
      allowPositionals: true,
      allowNegative: true,
      options: {
        contract: { type: "string" },
        function: { type: "string" },
        norm: { type: "string", default: "full" },
        interactions: { type: "string", default: "wide" },
        check: { type: "string", default: "O1" },
        interproc: { type: "string", default: "summary" },
        solc: { type: "string" },
        format: { type: "string", default: "summary" },
        d1: { type: "boolean", default: true },
        nusmv: { type: "string" },
        move: { type: "boolean", default: true },
        obs: { type: "string", default: DEFAULT_OBS },
        smt: { type: "string", default: "auto" },
        z3: { type: "string" },
        emit: { type: "string", default: "ast" },
        equiv: { type: "string", default: "auto" },
        hevm: { type: "string" },
        "hevm-mem": { type: "string" },
        "hevm-time": { type: "string" },
        "hevm-solver-hint": { type: "string" },
        out: { type: "string" },
        help: { type: "boolean", short: "h" },
      },
    });
  } catch (e) {
    fail(`${(e as Error).message}\n\n${USAGE}`);
  }
}

const { values: v, positionals } = parse();
try {
  witnessMode();
} catch (e) {
  fail((e as Error).message);
}
if (v.help) {
  console.log(USAGE);
  process.exit(0);
}
if (positionals.length !== 1) fail(USAGE);

const NORMS = { full: FULL_N, modifiers: MODIFIERS_ONLY_N, none: NO_N };
const norm = NORMS[v.norm as keyof typeof NORMS];
if (!norm) fail(`--norm は full / modifiers / none のいずれか（指定: ${v.norm}）`);
if (v.interactions !== "wide" && v.interactions !== "narrow") fail(`--interactions は wide / narrow のいずれか（指定: ${v.interactions}）`);
if (!["O1", "O2", "O5"].includes(v.check!)) fail(`--check は O1 / O2 / O5 のいずれか（指定: ${v.check}）`);
if (v.interproc !== "summary" && v.interproc !== "none") fail(`--interproc は summary / none のいずれか（指定: ${v.interproc}）`);
if (!["summary", "text", "json", "mermaid", "smv"].includes(v.format!)) {
  fail(`--format は summary / text / json / mermaid / smv のいずれか（指定: ${v.format}）`);
}
const OBS = ["assign", "call", "revert", "revert-data", "return", "emit", "gas"];
const obs = v.obs!.split(",").map((x) => x.trim()).filter((x) => x !== "");
const badObs = obs.filter((x) => !OBS.includes(x));
if (badObs.length > 0) fail(`--obs は ${OBS.join(" / ")} のカンマ区切り（指定: ${v.obs}）`);
if (v.smt !== "auto" && v.smt !== "off") fail(`--smt は auto / off のいずれか（指定: ${v.smt}）`);
if (!["ast", "none"].includes(v.emit!)) fail(`--emit は ast / none のいずれか（指定: ${v.emit}）`);
if (v.equiv !== "auto" && v.equiv !== "off") fail(`--equiv は auto / off のいずれか（指定: ${v.equiv}）`);
const hevmMem = v["hevm-mem"] === undefined ? null : Number(v["hevm-mem"]);
if (hevmMem !== null && !(Number.isFinite(hevmMem) && hevmMem > 0)) fail(`--hevm-mem は正の数（GB）（指定: ${v["hevm-mem"]}）`);
const hevmTime = v["hevm-time"] === undefined ? null : Number(v["hevm-time"]);
if (hevmTime !== null && !(Number.isFinite(hevmTime) && hevmTime > 0)) fail(`--hevm-time は正の数（秒）（指定: ${v["hevm-time"]}）`);
const solverHint: SolverHint = (() => {
  const p = v["hevm-solver-hint"];
  if (p === undefined) return {};
  let j: unknown;
  try {
    j = JSON.parse(readFileSync(p, "utf8"));
  } catch (e) {
    fail(`--hevm-solver-hint の JSON を読めない（${p}: ${(e as Error).message}）`);
  }
  const ok =
    !!j && typeof j === "object" && !Array.isArray(j) &&
    Object.values(j as object).every((m) => !!m && typeof m === "object" && !Array.isArray(m) && Object.values(m as object).every((s) => s === "bitwuzla" || s === "z3"));
  if (!ok) fail(`--hevm-solver-hint は {"契約名": {"入口": "bitwuzla" | "z3"}} の形の JSON（指定: ${p}）`);
  return j as SolverHint;
})();

const assumptions: Partial<Assumptions> = {
  interactions: v.interactions === "narrow" ? INTERACTIONS_NARROW : INTERACTIONS_WIDE,
  check: v.check as Assumptions["check"],
  interproc: v.interproc,
  obs: obs as Assumptions["obs"],
};
const filter = { ...(v.contract ? { contract: v.contract } : {}), ...(v.function ? { fn: v.function } : {}) };

function nusmvOrWarn(): NusmvBinary | undefined {
  if (v.nusmv || process.env.CEIMEND_NUSMV) return findNusmv(v.nusmv);
  try {
    return findNusmv();
  } catch (e) {
    if (!(e instanceof NusmvError)) throw e;
    console.error(`警告: ${e.message}。D1 は飛ばして残りを書き出す`);
    return undefined;
  }
}

function z3OrWarn(): Z3Binary | null {
  if (v.z3 || process.env.CEIMEND_Z3) return findZ3(v.z3);
  try {
    return findZ3();
  } catch (e) {
    if (!(e instanceof Z3Error)) throw e;
    console.error(`警告: ${e.message}。A2（z3 による精密化）は飛ばす`);
    return null;
  }
}

function hevmOrWarn(): HevmBinary | null {
  const bin = findHevm(v.hevm);
  if (!bin) console.error("警告: hevm が見つからない（--hevm / CEIMEND_HEVM / PATH / ~/.local/bin のいずれにも無い）。hevm の段は飛ばし、fixed/ は書かない");
  return bin;
}

let place: { stage: Stage | "入力の読み込み" | "書き出し"; fn: string | null } = { stage: "入力の読み込み", fn: null };
const GOOD = new Set(["equivalent", "equivalent-bounded", "unchanged"]);
const VERDICT_WORD: Record<string, string> = { "not-equivalent": "同値でない", unknown: "判定なし", killed: "止めた", error: "判定を出せない" };

function failingOf(
  plan: FixedPlan,
  equiv: EquivReport,
  ambiguous: string[],
  remade: ReadonlySet<string> = new Set(),
): { failed: Map<string, Outcome>; errs: FnError[]; again: boolean; undecided: Set<string>; failEntries: Map<string, Set<string>> } {
  const failed = new Map<string, Outcome>();
  const errs: FnError[] = [];
  const failEntries = new Map<string, Set<string>>();
  const unknownOnly = new Set<string>();
  const decided = new Set<string>();
  const toolKind = (k: string | undefined) => k === "tool-error" || k === "stub-compile";
  const fail = (fns: string[], isErr: boolean, text: string) => {
    if (fns.length === 0) return;
    if (isErr) errs.push({ stage: "hevm の段", contract: null, fn: null, fns, message: text, where: null, stack: null, trace: text });
    else for (const fn of fns) failed.set(fn, { kind: "refused", stage: "hevm の段", reason: text });
  };
  const result = () => ({
    failed,
    errs,
    again: failed.size > 0 || errs.length > 0,
    undecided: new Set([...unknownOnly].filter((f) => failed.has(f) && !decided.has(f) && !errs.some((x) => x.fns.includes(f)))),
    failEntries,
  });
  const refusedC = equiv.skipped ? equiv.contracts.filter((x) => x.inScope && x.verdict === "error" && x.reason === equiv.skipped!.text) : [];
  if (equiv.skipped && refusedC.length === 0) {
    fail(plan.fns, toolKind(equiv.skipped.kind), equiv.skipped.text);
    return { ...result(), again: false };
  }
  for (const x of refusedC) {
    const cname = x.contract.slice(x.contract.lastIndexOf(":") + 1);
    const fns = plan.fns.filter((f) => f.startsWith(`${cname}.`));
    fns.forEach((f) => decided.add(f));
    fail(fns, toolKind(equiv.skipped?.kind), x.reason ?? equiv.skipped?.text ?? "hevm の段で断った");
  }
  for (const x of equiv.contracts.filter((y) => y.inScope && !refusedC.includes(y))) {
    const cname = x.contract.slice(x.contract.lastIndexOf(":") + 1);
    for (const r of x.repaired) {
      const rows = r.rows.filter((f) => plan.fns.includes(f));
      if (rows.length === 0) continue;
      const ne = faultNotEquivalent(r.fn);
      const un = !ne && faultUnknown(r.fn, rows.some((f) => remade.has(f)));
      if (GOOD.has(r.verdict) && !ne && !un) continue;
      const es = x.entries.filter((e) => e.changed && r.entries.includes(e.key) && (!GOOD.has(e.verdict) || ne || un));
      const crashed = es.filter((e) => e.verdict === "error" && (e.reason ?? "").startsWith("hevm が判定を出さずに終わった"));
      const word = (v: string) => VERDICT_WORD[v] ?? v;
      const eWord = (v: string) => (ne ? "同値でない" : un ? "判定なし" : word(v));
      const head = ne ? "同値でない（CEIMEND_FAULT）" : un ? "判定なし（CEIMEND_FAULT）" : word(r.verdict);
      const text = `hevm で${head}（${es.map((e) => `入口 ${e.key} ${eWord(e.verdict)}${e.reason && !un ? `（${e.reason.replace(/\s+/g, " ").slice(0, 200)}）` : ""}`).join("、") || "入口なし"}）`;
      for (const f of rows) {
        const s = failEntries.get(f) ?? new Set<string>();
        for (const e of es) s.add(`${x.contract} ${e.key}`);
        failEntries.set(f, s);
        if (es.length > 0 && !ne && crashed.length === 0 && es.every((e) => un || e.verdict === "unknown" || e.verdict === "killed")) unknownOnly.add(f);
        else decided.add(f);
      }
      const own = rows.filter((f) => f.startsWith(`${cname}.`));
      const others = rows.filter((f) => !f.startsWith(`${cname}.`) && !failed.has(f));
      const textOther = `${text}（契約 \`${cname}\` の入口。この関数の本体を \`${cname}\` が実行する）`;
      if (crashed.length > 0) {
        fail(own, true, text);
        fail(others, true, textOther);
      } else {
        fail(own, false, text);
        fail(others, false, textOther);
      }
    }
  }
  for (const fn of equiv.uncovered ?? []) {
    if (!plan.fns.includes(fn) || failed.has(fn)) continue;
    const cname = fn.slice(0, fn.indexOf("."));
    const miss = (equiv.bodies?.missing ?? []).find((m) => m.contract.slice(m.contract.lastIndexOf(":") + 1) === cname);
    decided.add(fn);
    fail([fn], false, `hevm の段でどの入口からも比べていない: 契約 \`${cname}\` は配置されず（バイトコードが無い）、継承する配置される契約もファイルに無い${miss ? `（本体の無い関数に空の本体を付けても比べられない: ${miss.why}）` : ""}`);
  }
  for (const fn of ambiguous)
    if (plan.fns.includes(fn) && !failed.has(fn)) {
      decided.add(fn);
      fail([fn], false, "同じ契約に同じ名前の関数が 2 つ以上あり、hevm の関数ごとの判定を名前で結び付けられない");
    }
  return result();
}

function remakeTargets(
  undecided: ReadonlySet<string>,
  sel: { c: FileAnalysis["contracts"][number]; fn: IrFunction }[],
  move: MoveReport,
  rechecked: ReadonlyMap<string, Recheck>,
  remakes: ReadonlyMap<string, Remake>,
): { c: FileAnalysis["contracts"][number]; fn: IrFunction; name: string; from: string; fromRecheck: boolean }[] {
  const out: { c: FileAnalysis["contracts"][number]; fn: IrFunction; name: string; from: string; fromRecheck: boolean }[] = [];
  for (const { c, fn } of sel) {
    const name = `${c.front.def.name}.${fn.name}`;
    if (!undecided.has(name) || remakes.has(name)) continue;
    const m = move.results.get(fn);
    const rc = rechecked.get(name);
    const own = m && (REPAIRED as string[]).includes(m.verdict);
    const v = own ? m!.verdict : rc?.result === "repaired" ? (rc.move?.verdict ?? null) : null;
    if (v === "T1" || v === "T2" || v === "T3") out.push({ c, fn, name, from: v, fromRecheck: !own });
  }
  return out;
}

function keepOf(made: string[], failed: ReadonlyMap<string, Outcome>, failEntries: ReadonlyMap<string, Set<string>>): Set<string> {
  const keep = new Set<string>(made);
  if (made.length === 0) return keep;
  const E = new Set(made.flatMap((n) => [...(failEntries.get(n) ?? [])]));
  for (const g of failed.keys()) {
    const s = failEntries.get(g);
    if (s && s.size > 0 && [...s].every((e) => E.has(e))) keep.add(g);
  }
  return keep;
}

const errors: FnError[] = [];
try {
  place = { stage: "入力の読み込み", fn: null };
  const a = timed("入力の読み込み", null, null, () => analyzeFile(positionals[0]!, { norm, assumptions, ...(v.solc ? { solc: v.solc } : {}), ...filter }));
  let sel = selected(a, filter);
  if ((v.contract || v.function) && sel.filter((x) => !x.meta?.superCopy).length === 0) {
    const names = selected(a).filter((x) => !x.meta?.superCopy).map(({ c, fn }) => `${c.front.def.name}.${fn.name}`);
    fail(`該当する契約・関数が無い（${v.contract ?? "*"}.${v.function ?? "*"}）。候補: ${names.join(", ") || "なし"}`);
  }

  let d1: D1Report | undefined;
  place = { stage: "D1", fn: null };
  const bin = v.d1 ? nusmvOrWarn() : undefined;
  if (bin) {
    d1 = { bin, results: new Map() };
    for (const { c, fn } of sel) {
      const name = `${c.front.def.name}.${fn.name}`;
      place = { stage: "D1", fn: name };
      try {
        fault("d1", name);
        d1.results.set(fn, timed("D1", name, null, () => checkD1(c.unit, fn, bin, name)));
      } catch (e) {
        errors.push(toFnError("D1", c.front.def.name, fn.name, e));
      }
    }
  }

  a.copies = timed("写しの選び直し", null, null, () => markCopies(a, d1, new Set(errors.filter((x) => x.stage === "D1" && x.fn).map((x) => `${x.contract}.${x.fn}`))));
  sel = selected(a, filter);

  let move: MoveReport | undefined;
  if (d1 && v.move && [...d1.results.values()].some((r) => r.violation)) {
    const z3 = v.smt === "auto" ? z3OrWarn() : null;
    move = { z3, noZ3: z3 ? null : v.smt === "off" ? "off" : "missing", results: new Map(), nusmv: bin };
    for (const { c, fn } of sel) {
      const r = d1.results.get(fn);
      if (!r) continue;
      const name = `${c.front.def.name}.${fn.name}`;
      place = { stage: "段 M", fn: name };
      try {
        fault("move", name);
        const m = timed("段 M", name, null, () => planMove(a, c, fn, r, { z3, nusmv: bin, name }));
        if (m) move.results.set(fn, m);
      } catch (e) {
        errors.push(toFnError("段 M", c.front.def.name, fn.name, e));
      }
    }
  }

  const settings = { norm: v.norm!, interactions: v.interactions!, check: v.check!, interproc: v.interproc!, obs: obs.join(","), emit: v.emit!, equiv: v.equiv! };
  const dir = resolve(v.out ?? DEFAULT_OUT, runName(a.compiled.entry, filter, settings));

  const exclude = new Set<string>();
  const removed = new Map<string, Outcome>();
  const planned = new Set<string>();
  const rechecked = new Map<string, Recheck>();
  const remakes = new Map<string, Remake>();
  const remakeFirst = new Map<string, ReturnType<MoveReport["results"]["get"]>>();
  const repairing = () =>
    move ? sel.filter(({ fn }) => (REPAIRED as string[]).includes(move!.results.get(fn)?.verdict ?? "")).map(({ c, fn }) => `${c.front.def.name}.${fn.name}`).filter((x) => !exclude.has(x)) : [];
  let plan: FixedPlan = { sources: new Map(), fns: [], emit: v.emit as Emit, note: null, errors: [], refused: [] };
  let equiv: EquivReport = skippedReport("no-fix", "fixed/ に出す関数が無い");
  for (let round = 0; ; round++) {
    place = { stage: "修復済みソースの組み立て", fn: null };
    try {
      fault("fixed");
      plan = timed("修復済みソースの組み立て", null, round, () => buildFixed(a, filter, move, v.emit as Emit, undefined, exclude));
    } catch (e) {
      errors.push(toFnError("修復済みソースの組み立て", null, null, e, repairing()));
      plan = { sources: new Map(), fns: [], emit: v.emit as Emit, note: null, errors: [], refused: [] };
    }
    for (const x of plan.errors) if (!errors.some((y) => y.message === x.message && y.stage === x.stage && y.fn === x.fn)) errors.push(x);
    for (const fn of plan.fns) planned.add(fn);
    for (const rc of plan.rechecks ?? []) rechecked.set(rc.fn, rc);

    const scope = repairScope(a, d1, plan);
    if (v.equiv === "off") equiv = skippedReport("off", "hevm の段を止めた（--equiv off）。fixed/ は確かめずに書く");
    else if (plan.sources.size === 0) {
      if (round === 0) equiv = skippedReport("no-fix", "fixed/ に出す関数が無い");
    } else {
      place = { stage: "hevm の段", fn: null };
      const hb = hevmOrWarn();
      if (!hb) equiv = skippedReport("no-hevm", "hevm が無いので確かめていない");
      else {
        try {
          fault("equiv");
          equiv = await timedAsync("hevm の段", null, round, () => checkEquivalence(a, plan, hb, join(dir, "equiv"), { memLimitGb: hevmMem, timeLimitS: hevmTime }, scope, obs, solverHint));
        } catch (e) {
          const er = toFnError("hevm の段", null, null, e, plan.fns);
          errors.push(er);
          equiv = skippedReport("tool-error", `hevm の段でエラー: ${er.message}`, hb);
          break;
        }
      }
    }
    if (v.equiv === "off" || plan.sources.size === 0 || equiv.skipped?.kind === "no-hevm") break;
    const { failed, errs, again, undecided, failEntries } = failingOf(plan, equiv, scope.ambiguous, new Set(remakes.keys()));
    const made: string[] = [];
    if (again && move && d1) {
      for (const t of remakeTargets(undecided, sel, move, rechecked, remakes)) {
        place = { stage: "段 M", fn: t.name };
        const base = { fn: t.name, from: t.from, fromRecheck: t.fromRecheck, round: round + 1, why: (failed.get(t.name) as { reason?: string } | undefined)?.reason ?? "" };
        try {
          const o = timed("段 M の作り直し", t.name, round, () => planMove(a, t.c, t.fn, d1.results.get(t.fn)!, { z3: move.z3, nusmv: bin, name: t.name, t10First: true }));
          if (o && o.verdict === "T10" && o.inline?.ok) {
            if (!remakeFirst.has(t.name)) remakeFirst.set(t.name, move.results.get(t.fn));
            move.results.set(t.fn, o);
            remakes.set(t.name, { ...base, move: o, result: "repaired", reason: null });
            made.push(t.name);
          } else {
            const why = o?.inline && !o.inline.ok ? o.inline.reason : null;
            remakes.set(t.name, { ...base, round, move: o ?? null, result: "no-t10", reason: why ?? "違反の外部呼び出しが、関数の本体に直接書いた内部の関数の呼び出しの文 `f(…);` の中に無い（書き写す呼び出しが無い）" });
          }
        } catch (e) {
          const er = toFnError("段 M", t.c.front.def.name, t.fn.name, e);
          errors.push(er);
          remakes.set(t.name, { ...base, round, move: null, result: "error", reason: er.message });
        }
      }
    }
    const keep = keepOf(made, failed, failEntries);
    for (const [fn, o] of failed) if (!keep.has(fn)) removed.set(fn, o);
    errors.push(...errs);
    if (!again || round > plan.fns.length + remakes.size) break;
    const before = exclude.size;
    for (const fn of [...failed.keys(), ...errs.flatMap((x) => x.fns)]) if (!keep.has(fn)) exclude.add(fn);
    if ((exclude.size === before && made.length === 0) || (equiv.skipped && !equiv.contracts.some((x) => x.inScope && x.verdict === "error"))) break;
  }

  for (const [name, rm] of remakes) {
    if (rm.result !== "repaired") continue;
    const er = errors.find((x) => x.fns.includes(name));
    const rf = removed.get(name) ?? plan.refused.find((x) => x.fn === name);
    if (er) Object.assign(rm, { result: "error", reason: er.message });
    else if (!plan.fns.includes(name))
      Object.assign(rm, { result: "refused", reason: rf && "reason" in rf ? rf.reason : "作り直した修正を、修復済みソースの組み立てで当てられなかった" });
  }
  for (const { c, fn } of sel) {
    const name = `${c.front.def.name}.${fn.name}`;
    if (!remakeFirst.has(name) || !move) continue;
    const first = remakeFirst.get(name);
    if (first) move.results.set(fn, first);
    else move.results.delete(fn);
  }

  for (const fn of planned) {
    if (plan.fns.includes(fn) || removed.has(fn) || errors.some((x) => x.fns.includes(fn)) || rechecked.has(fn)) continue;
    removed.set(fn, { kind: "refused", stage: "hevm の段", reason: "hevm で通らない関数を外して組み立て直したときに、一緒に外れた（同じ修正を当てる継承の写しなど）" });
  }

  place = { stage: "書き出し", fn: null };
  const extra = { outcomes: outcomesOf(a, filter, d1, move, plan, equiv, errors, removed), errors, rechecks: [...rechecked.values()], remakes: [...remakes.values()] };
  const saved = timed("書き出し", null, null, () => writeOutputs(a, filter, d1, dir, move, plan, equiv, extra));

  const smvText = () =>
    sel.map(({ c, fn }) => d1?.results.get(fn)?.model.smv ?? modelOf(c.unit, fn, `${c.front.def.name}.${fn.name}`).smv).join("\n");
  const out = timed("要約の表示", null, null, () =>
    v.format === "text"
      ? renderText(a, filter, d1, move, equiv, extra)
      : v.format === "json"
        ? renderJson(a, filter, d1, move, equiv, plan, extra)
        : v.format === "mermaid"
          ? renderMermaid(a, filter)
          : v.format === "smv"
            ? smvText()
            : renderSummary(a, filter, d1, saved, move, equiv, extra),
  );
  console.log(out);
  if (v.format !== "summary") console.error(`保存先: ${saved.shown}`);
  if (a.contracts.some((c) => c.failed.length > 0) || errors.length > 0) process.exitCode = 1;
} catch (e) {
  if (e instanceof CompileError && place.stage === "入力の読み込み") fail(e.messages.join("\n"));
  console.error(`★ ${place.stage}${place.fn ? `（${place.fn}）` : ""}で止まった: ${messageOf(e)}${whereOf(e) ? `（${whereOf(e)}）` : ""}`);
  if (e instanceof CompileError) fail(e.messages.join("\n"));
  if (e instanceof NusmvError) fail(`${e.message}${e.raw ? `\n─── NuSMV の出力 ───\n${e.raw}` : ""}`);
  if (e instanceof Z3Error) fail(e.message);
  if (e instanceof HevmError) fail(e.message);
  throw e;
}
