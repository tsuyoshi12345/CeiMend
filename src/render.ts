import type { EquivContract, EquivEntry, EquivFirst, EquivReport } from "./equiv/check.ts";
import { ARR_BOUND } from "./equiv/arrays.ts";
import type { FnMeta } from "./frontend/to_surface.ts";
import { showVersion } from "./frontend/solc.ts";
import type { ContractAnalysis, FileAnalysis } from "./pipeline.ts";
import { FULL_N, MODIFIERS_ONLY_N, NO_N, matchesFn } from "./pipeline.ts";
import type { KripkeLike } from "./pipeline.ts";
import type { D1Report, D1Result } from "./d1.ts";
import type { IrFunction, IrNode, IrUnit } from "./ir/types.ts";
import { backEdges, edgeCount, primaryRole, showPath } from "./ir/types.ts";
import { libraryCalls, showDelta, summarize } from "./ir/summary.ts";
import type { LibraryCall } from "./ir/summary.ts";
import { riskOf, unitOfContract } from "./risk.ts";
import type { RiskReport } from "./risk.ts";
import type { DepEdge, MoveOutcome, MoveReport, MoveResult, MoveUnit, Tier, Verdict } from "./move.ts";
import type { Saved } from "./output.ts";
import type { Remake, RunExtra } from "./errors.ts";
import type { Recheck } from "./recheck.ts";
import { relatedText } from "./copies.ts";
import { REPAIRED, showLoc } from "./move.ts";

export type Format = "text" | "json" | "mermaid";

export interface Filter {
  contract?: string;
  fn?: string;
}

export function normName(a: FileAnalysis): string {
  const s = JSON.stringify(a.norm);
  if (s === JSON.stringify(FULL_N)) return "full";
  if (s === JSON.stringify(MODIFIERS_ONLY_N)) return "modifiers";
  if (s === JSON.stringify(NO_N)) return "none";
  return s;
}

export interface Selected {
  c: ContractAnalysis;
  fn: IrFunction;
  meta: FnMeta | undefined;
}

export function selected(a: FileAnalysis, f: Filter = {}): Selected[] {
  const out: Selected[] = [];
  for (const c of a.contracts) {
    if (f.contract && c.front.def.name !== f.contract) continue;
    for (const fn of c.unit.functions) {
      if (f.fn && !matchesFn(fn.name, f.fn)) continue;
      const meta = c.front.fns.find((m) => m.name === fn.name);
      if (meta?.superCopy && a.copies && !a.copies.shown.has(fn)) continue;
      out.push({ c, fn, meta });
    }
  }
  return out;
}

const isTerminal = (n: IrNode) => n.kind === "METHOD" || n.kind === "EXIT" || n.kind === "REVERT";

const lineOf = (a: FileAnalysis, n: IrNode): number | null =>
  n.src && n.src.astId >= 0 ? (a.locate(n.src.astId)?.line ?? null) : null;

const vw = (s: string) => [...s].reduce((n, ch) => n + (/[　-ヿ一-鿿＀-｠★↺]/.test(ch) ? 2 : 1), 0);
const pad = (s: string, w: number) => s + " ".repeat(Math.max(0, w - vw(s)));
const clip = (s: string, w: number) => (s.length > w ? `${s.slice(0, w - 1)}…` : s);

function table(head: string[], rows: string[][], indent = "  "): string[] {
  const w = head.map((h, i) => Math.max(vw(h), ...rows.map((r) => vw(r[i] ?? ""))) + 2);
  const fmt = (cs: string[]) => indent + cs.map((c, i) => (i === cs.length - 1 ? c : pad(c, w[i]!))).join("");
  return [fmt(head), ...rows.map(fmt)];
}

const roleText = (n: IrNode) =>
  isTerminal(n) ? "—" : [...n.roles].join("+") + (n.invBreak ? " ★INV" : "");

export function libraryCallText(x: LibraryCall): string {
  const d = x.delta ? `δ q0→${x.delta.q0 ?? "⊥"}, q1→${x.delta.q1 ?? "⊥"}。` : "";
  const fp = x.footprint.top
    ? "足跡 ⊤"
    : `足跡 読む ${x.footprint.reads.map(showLoc).join(" ") || "—"} / 書く ${x.footprint.writes.map(showLoc).join(" ") || "—"}`;
  return `ライブラリの呼び出し [${x.node}] ${x.callee}（${x.external ? "public。" : ""}${d}${fp}）`;
}

function locOf(a: FileAnalysis, unit: IrUnit, fn: IrFunction, K?: KripkeLike): (id: string) => string {
  const find = (f: string, id: string, c?: string) => unitOfContract(unit, c)?.functions.find((x) => x.name === f)?.nodes.find((n) => n.id === id);
  const at = (n: IrNode | undefined) => {
    const line = n ? lineOf(a, n) : null;
    return line !== null ? ` 行${line}` : n?.gen ? ` ${n.gen}` : "";
  };
  return (id) => {
    const f = K?.fails?.[id];
    if (f) return `${at(find(fn.name, f.from))} の失敗枝（${(K!.label[id] ?? []).join(", ")}）`;
    const g = K?.gadgets?.[id];
    if (!g) return at(find(fn.name, id));
    const hops: string[] = [];
    let last = `${fn.name}|${g.site}`;
    for (let c = g.cause; c; c = c.via) {
      const fname = c.in ? `${c.in}.${c.fn}` : c.fn;
      if (`${fname}|${c.node}` === last) continue;
      last = `${fname}|${c.node}`;
      hops.push(`${fname}${at(find(c.fn, c.node, c.in)) || ` ${c.node}`}`);
    }
    return `${at(find(fn.name, g.site))}${hops.map((h) => ` → ${h}`).join("")}`;
  };
}

function d1Brief(a: FileAnalysis, unit: IrUnit, fn: IrFunction, r: D1Result): string {
  const inv = r.byInv ? "（INV 破れ）" : "";
  if (!r.nusmv) return `D1: ${r.violation ? "違反" : "遵守"}${inv || "（Interaction なし）"}`;
  if (!r.nusmv.viol) return `D1: ${r.violation ? "違反" : "遵守"}${inv}`;
  const at = locOf(a, unit, fn, r.model.K);
  return `D1: 違反${inv}  s_i ${r.nusmv.si}${at(r.nusmv.si!)} → s_j ${r.nusmv.sj}${at(r.nusmv.sj!)}`;
}

export function renderSummary(
  a: FileAnalysis,
  f: Filter,
  d1: D1Report | undefined,
  saved: Saved,
  move?: MoveReport,
  equiv?: EquivReport,
  extra?: RunExtra,
): string {
  const L: string[] = [];
  L.push(
    `${a.compiled.entry}  solc ${showVersion(a.compiled.solc.version)}  正規化 ${normName(a)}  ` +
      (d1 ? d1.bin.banner.replace(/ \(.*$/, "") : "D1 は未実行") +
      z3Banner(move),
  );
  const sel = selected(a, f);
  const names = sel.map(({ c, fn }) => `${c.front.def.name}.${fn.name}`);
  const w = Math.max(0, ...names.map(vw));
  sel.forEach(({ c, fn, meta }, i) => {
    const r = d1?.results.get(fn);
    const o = extra?.outcomes.get(fn);
    L.push(`  ${pad(names[i]!, w)}  ${r ? d1Brief(a, c.unit, fn, r) : o?.kind === "error" && o.stage === "D1" ? "D1: エラー" : "D1: 未実行"}`);
    const rel = a.copies?.related.get(fn);
    if (rel) L.push(`  ${" ".repeat(w)}  ${relatedText(rel)}`);
    const m = move?.results.get(fn);
    if (m) L.push(`  ${" ".repeat(w)}  ${moveBrief(fn, m)}`);
    const rc = recheckOf(extra, names[i]!);
    if (rc) L.push(`  ${" ".repeat(w)}  ${recheckBrief(rc)}`);
    const rm = remakeOf(extra, names[i]!);
    if (rm) L.push(`  ${" ".repeat(w)}  ${remakeBrief(rm)}`);
    if (o?.kind === "error") L.push(`  ${" ".repeat(w)}  ★ エラー（${o.stage}）: ${o.message}${o.where ? `（${o.where}）` : ""}`);
    const risk = o?.kind === "repaired" ? null : riskOf(a, c, fn, meta, r, m);
    if (risk) L.push(`  ${" ".repeat(w)}  ${riskBrief(risk)}`);
  });
  for (const c of a.contracts) {
    for (const x of c.failed) {
      if (f.fn && !matchesFn(x.fn, f.fn)) continue;
      L.push(`  ★ ${c.front.def.name}.${x.fn}: CFG 構成に失敗 — ${x.error}`);
    }
  }
  if (extra) L.push(...outcomeLines(a, f, extra, true));
  if (sel.length === 0) L.push("  （該当する関数が無い）");
  const validated = d1 ? [...d1.results.values()].filter((r) => r.validation).length : 0;
  if (validated > 0) L.push(`  SMV ≅ K: 判定の前に NuSMV で確認済み（NuSMV に回した ${validated} 本）`);
  L.push("");
  L.push(`保存先: ${saved.shown}`);
  L.push(
    `  ${saved.files.filter((x) => !x.includes("/")).join(" / ")} / smv/ ${saved.smv} 本 / nusmv/ ${saved.nusmv} 本 / validate/ ${saved.validate} 本` +
      (move ? ` / move/ ${saved.move} 本 / smt/ ${saved.smt} 本` : ""),
  );
  const fx = saved.fixed;
  if (fx.files > 0) {
    const own = fx.fns.filter((x) => !fx.via.includes(x));
    L.push(`  fixed/ ${fx.files} ファイル（--emit ${fx.emit}）: ${own.join(", ")} の修復（単位ごと移す・読みの退避・移す・条件ごと移す・退避・復元、T4 は modifier の展開）を当てたもの`);
    if (fx.via.length > 0) L.push(`    呼び出し先の修正で違反が無くなった関数（本体は書き換えていない）: ${fx.via.join(", ")}`);
    if (fx.emit === "ast") L.push("    AST を編集して書き戻したので、ファイル全体が再整形され、コメントは結び付いた文・宣言と一緒に動いている（行末のコメントは、その行の上に移る）");
  }
  if (fx.note) L.push(`  fixed/ に出せなかったもの: ${fx.note}`);
  if (equiv) L.push(...equivSummary(equiv));
  if (fx.withheld) L.push(`  fixed/ を書かなかった（${fx.fns.join(", ")} の修復）: ${fx.withheld}`);
  return L.join("\n");
}

const sec = (ms: number) => `${(ms / 1000).toFixed(1)} s`;

function boundsText(b: string[], short: boolean): string {
  if (!short) return b.join("、");
  const loops = b.filter((x) => x.includes("（ループ ") || x === ARR_BOUND);
  const strs = b.filter((x) => !x.includes("（ループ ") && x !== ARR_BOUND);
  const first = strs[0]?.split(":")[0] ?? "";
  const s = strs.length > 0 ? `string・bytes の引数を 160 バイトに固定（${first}${strs.length > 1 ? ` ほか ${strs.length - 1} 個` : ""}）` : "";
  return [s, ...loops].filter(Boolean).join("、");
}

function firstText(f: EquivFirst): string {
  return `1 回目 ${verdictWord(f.verdict, [], [], true)} ${sec(f.ms)}`;
}

function verdictWord(v: string, bounds: string[], functions: string[] = [], short = false): string {
  switch (v) {
    case "equivalent":
      return "同値";
    case "equivalent-bounded":
      return `同値（範囲つき: ${boundsText(bounds, short)}）`;
    case "unchanged":
      return "変わらない（直した関数に届かない。hevm にかけていない）";
    case "out-of-scope":
      return "修正の対象外（hevm にかけていない）";
    case "not-equivalent":
      return `同値でない${functions.length > 0 ? `（反例: ${functions.join(", ")}）` : ""}`;
    case "unknown":
      return "判定不能";
    case "killed":
      return "止めた";
    default:
      return "誤り";
  }
}

function equivVerdictText(x: EquivContract, short = false): string {
  return verdictWord(x.verdict, x.bounds, x.functions, short);
}

function equivCreateText(x: EquivContract): string {
  if (x.create === null) return "作成時のコードは比べない（ライブラリ）";
  if (x.create === "out-of-scope") return "—";
  if (x.create === "unchanged") return "作成時は変わらない（コンストラクタが直した関数に届かない）";
  if (x.create === "unknown") return "作成時も比べていない";
  return "作成時は誤り";
}

const WRAP_PREMISE = "前提（keccak の値 + 定数は折り返さない）";

const N2X_NAME = "revert データをそろえて比べた（REVERT → INVALID）";

function bodyLines(e: EquivReport, short: boolean, indent: string): string[] {
  const b = e.bodies;
  const L: string[] = [];
  if (b && b.contracts.length > 0) {
    const per = b.contracts.map((k) => {
      const n = k.slice(k.lastIndexOf(":") + 1);
      const own = b.fns.filter((f) => f.startsWith(`${n}.`)).map((f) => f.slice(n.length + 1));
      const what = own.length === 0 ? "基底の契約の宣言に付けた" : short ? `${own[0]!.replace(/\(.*$/, "")}${own.length > 1 ? ` ほか ${own.length - 1}` : ""}` : own.join(", ");
      return `${n}（${what}${b.abstract.includes(n) ? "、abstract を外した" : ""}）`;
    });
    L.push(`${indent}${BODY_NAME}: ${per.join("、")}${short ? "" : `。付けた関数: ${b.fns.join(", ") || "なし"}`}。fixed/ は元の宣言のまま`);
  }
  for (const m of b?.missing ?? []) L.push(`${indent}本体の無い関数に空の本体を付けても比べられない契約: ${m.contract.slice(m.contract.lastIndexOf(":") + 1)} — ${m.why}`);
  if ((e.uncovered ?? []).length > 0) L.push(`${indent}どの入口からも比べていない直した関数: ${e.uncovered!.join(", ")}`);
  return L;
}
const BODY_NAME = "本体の無い関数に空の本体を付けて比べた契約";
const VA_NAME = "可変引数の形にしたハッシュ（solc 0.4 の keccak256(abi.encodePacked(..)) → keccak256(..)）";
const SEL_NAME = "分岐のない選びにした三項演算子（c ? a : b → a・b を両方計算して c で選ぶ）";
const DROP_NAME = "消した emit（hevm の段はログを比べない）";
const LEN_NAME = "ループの無い形にした長さを 1 減らす文（a.length-- → 長さを書き、消える要素の slot だけを 0 にする）";
const CK_NAME = "鍵が定数の mapping の要素の読み（m[定数] → 位置を計算して読む関数の呼び出し。値は変わらない）";
const ARR_NAME = "storage の動的配列の書き換え（配列の要素・push・pop・長さの書き込みに届く入口の対だけ。配列の要素の位置がほかの場所と重なる見かけの反例を除く）";
const ENV_NAME = "記号のアドレスの残高・コードの長さ・ハッシュの読み（両側で共通の値。外部呼び出し・送金の後は別の値になりうる。自分自身の残高は本当の値）";
const XFER_NAME = "送金を実際に行う stub で比べた";

function wrapLines(e: EquivReport): string[] {
  const ck = e.stubs.checks ?? { orig: [], fixed: [] };
  const un = e.stubs.unchecked ?? { orig: [], fixed: [] };
  if (ck.orig.length + ck.fixed.length + un.orig.length + un.fixed.length === 0) return [];
  const L = [`  ${WRAP_PREMISE}の検査（mapping の struct・固定長配列の要素の位置が 2^256 − 256 以上なら両側で revert）:`];
  for (const [side, xs] of [["元", ck.orig], ["修正後", ck.fixed]] as const) {
    for (const x of xs) {
      const where = x.kind === "start" ? `${x.fn} の先頭` : x.kind === "hoisted" ? `${x.fn} の先頭へ引き上げ（${x.from.join(", ")} から）` : `触れるところ（${x.fn}）`;
      L.push(`    ${side} ${x.at} ${where}: ${x.text}（${x.mapping}、${x.slots} slot）`);
    }
  }
  for (const [side, xs] of [["元", un.orig], ["修正後", un.fixed]] as const) for (const x of xs) L.push(`    検査していない（${side}）: ${x.at} ${x.text} — ${x.why}`);
  return L;
}

function equivSummary(e: EquivReport): string[] {
  if (e.skipped?.kind === "no-fix") return [];
  const head = `  hevm${e.hevm ? ` ${e.hevm.version}` : ""}:`;
  if (e.skipped) return [`${head} ${e.skipped.text}`];
  const L = [head];
  const names = e.contracts.map((x) => x.contract.split(":").pop()!);
  const w = Math.max(0, ...names.map(vw));
  e.contracts.forEach((x, i) => {
    if (!x.inScope) {
      L.push(`    ${pad(names[i]!, w)}  修正の対象外`);
      return;
    }
    const t = x.ms > 0 ? `（${sec(x.ms)}${x.peakGb !== null ? `、最大 ${x.peakGb} GB` : ""}）` : "";
    const why = x.reason && !x.entries.some((y) => y.changed) && x.verdict === "unknown" ? ` — ${x.reason}` : "";
    L.push(`    ${pad(names[i]!, w)}  ${equivVerdictText(x, true)}、${equivCreateText(x)}${t}${why}`);
    for (const y of x.entries.filter((y) => y.changed)) {
      const ty = y.ms > 0 ? `（${y.first || y.hint ? `${settingShort(y.setting, y.hint)}、` : ""}${sec(y.ms)}${y.peakGb !== null ? `、最大 ${y.peakGb} GB` : ""}${y.first ? `。${firstText(y.first)}` : ""}）` : "";
      L.push(`      入口 ${y.key}: ${verdictWord(y.verdict, y.bounds, [], true)}${ty}${y.reason ? ` — ${y.reason}` : ""}`);
    }
    const un = x.entries.filter((y) => !y.changed).length;
    if (un > 0) L.push(`      変わらない入口 ${un}（hevm にかけていない）`);
  });
  L.push(...bodyLines(e, true, "    "));
  for (const r of e.stubs.refused) L.push(`    stub に置き換えなかった形: ${r}`);
  const ck = e.stubs.checks ?? { orig: [], fixed: [] };
  const un = e.stubs.unchecked ?? { orig: [], fixed: [] };
  if (ck.orig.length + ck.fixed.length + un.orig.length + un.fixed.length > 0) {
    const ws = e.contracts.flatMap((x) => x.entries).map((y) => y.wrap ?? null);
    const ins = ws.filter((w) => w === "checked").length;
    const outs = ws.filter((w) => w === "not-needed").length;
    L.push(`    ${WRAP_PREMISE}の検査: 元 ${ck.orig.length} / 修正後 ${ck.fixed.length}、検査していない ${un.orig.length + un.fixed.length}、検査を入れた入口 ${ins}・入れない入口 ${outs}`);
  }
  const va = e.stubs.va ?? { orig: [], fixed: [] };
  if (va.orig.length + va.fixed.length > 0) L.push(`    ${VA_NAME}: 元 ${va.orig.length} / 修正後 ${va.fixed.length}`);
  const sel = e.stubs.sel ?? { orig: [], fixed: [] };
  if (sel.orig.length + sel.fixed.length > 0) L.push(`    ${SEL_NAME}: 元 ${sel.orig.length} / 修正後 ${sel.fixed.length}`);
  const de = e.stubs.dropEmit ?? { orig: [], fixed: [] };
  if (de.orig.length + de.fixed.length > 0) L.push(`    ${DROP_NAME}: 元 ${de.orig.length} / 修正後 ${de.fixed.length}`);
  const ld = e.stubs.lenDec ?? { orig: [], fixed: [] };
  if (ld.orig.length + ld.fixed.length > 0) L.push(`    ${LEN_NAME}: 元 ${ld.orig.length} / 修正後 ${ld.fixed.length}`);
  const cko = e.stubs.constKey ?? { orig: [], fixed: [] };
  if (cko.orig.length + cko.fixed.length > 0) L.push(`    ${CK_NAME}: 元 ${cko.orig.length} / 修正後 ${cko.fixed.length}`);
  const env = e.stubs.env ?? { orig: [], fixed: [] };
  if (env.orig.length + env.fixed.length > 0) L.push(`    ${ENV_NAME}: 元 ${env.orig.length} / 修正後 ${env.fixed.length}`);
  const ar = e.contracts.flatMap((x) => x.entries ?? []).filter((y) => y.arr);
  if (ar.length > 0) {
    const on = ar.filter((y) => y.arr!.applied).length;
    const a = e.arrays ?? { map: [], check: [], kept: [], why: null };
    L.push(`    ${ARR_NAME}: 入口 ${on}（mapping と長さの変数に替えた宣言 ${a.map.length}、範囲の確かめを入れた配列の式 ${a.check.length}）${ar.length > on ? `、書き換えずに比べた入口 ${ar.length - on}` : ""}`);
  }
  const real = e.contracts.flatMap((x) => x.entries ?? []).filter((y) => y.xfer === "real");
  if (real.length > 0) L.push(`    ${XFER_NAME}: 入口 ${real.length}（この契約の残高を読む関数（自分自身でありうるアドレスの残高の読みを含む）に届く入口。宛先がこの契約自身の送金は比べから外す）`);
  const rn = e.contracts.flatMap((x) => x.entries ?? []).filter((y) => y.revertNorm);
  if (rn.length > 0) {
    const a = rn.reduce((s, y) => s + y.revertNorm!.orig.replaced, 0);
    const b = rn.reduce((s, y) => s + y.revertNorm!.fixed.replaced, 0);
    L.push(`    ${N2X_NAME}: 入口 ${rn.length}、元 ${a} か所 / 修正後 ${b} か所`);
  }
  return L;
}

function equivLines(e: EquivReport): string[] {
  if (e.skipped?.kind === "no-fix") return [];
  const L = ["", `════ hevm の段${e.hevm ? `  hevm ${e.hevm.version}（${e.hevm.path}）` : ""}`];
  L.push(`  stub に置き換えた呼び出し: 元 ${e.stubs.calls.orig} / 修正後 ${e.stubs.calls.fixed}、ブロックの値: 元 ${e.stubs.blockValues.orig} / 修正後 ${e.stubs.blockValues.fixed}`);
  if (e.skipped) {
    L.push(`  ${e.skipped.text}`);
    return L;
  }
  for (const r of e.stubs.refused) L.push(`  stub に置き換えなかった形（置き換えずに hevm にかけた）: ${r}`);
  for (const f of e.stubs.fixed ?? []) L.push(`  固定長で受けた引数: ${f.contract.split(":").pop()}.${f.func} の ${f.param}（${f.type} → bytes32[${f.bytes / 32}]、${f.mode === "local" ? "本体の先頭で組み立て" : "使う場所ごとに組み立て"}）`);
  const va = e.stubs.va ?? { orig: [], fixed: [] };
  for (const [side, xs] of [["元", va.orig], ["修正後", va.fixed]] as const) for (const x of xs) L.push(`  可変引数の形にしたハッシュ（${side}）: ${x.at} ${x.text}`);
  const sel = e.stubs.sel ?? { orig: [], fixed: [] };
  for (const [side, xs] of [["元", sel.orig], ["修正後", sel.fixed]] as const) for (const x of xs) L.push(`  ${SEL_NAME}（${side}）: ${x.at} ${x.text}`);
  const de = e.stubs.dropEmit ?? { orig: [], fixed: [] };
  for (const [side, xs] of [["元", de.orig], ["修正後", de.fixed]] as const) for (const x of xs) L.push(`  ${DROP_NAME}（${side}）: ${x.at} ${x.text}`);
  const ld = e.stubs.lenDec ?? { orig: [], fixed: [] };
  for (const [side, xs] of [["元", ld.orig], ["修正後", ld.fixed]] as const) for (const x of xs) L.push(`  ${LEN_NAME}（${side}）: ${x.at} ${x.text}`);
  const cko = e.stubs.constKey ?? { orig: [], fixed: [] };
  for (const [side, xs] of [["元", cko.orig], ["修正後", cko.fixed]] as const) for (const x of xs) L.push(`  ${CK_NAME}（${side}）: ${x.at} ${x.text}`);
  const env = e.stubs.env ?? { orig: [], fixed: [] };
  for (const [side, xs] of [["元", env.orig], ["修正後", env.fixed]] as const) for (const x of xs) L.push(`  ${ENV_NAME}（${side}）: ${x.at} ${x.text}`);
  if (e.arrays) {
    for (const x of e.arrays.map) L.push(`  ${ARR_NAME}（mapping と長さの変数に替えた宣言）: ${x.at} ${x.text}`);
    for (const x of e.arrays.check) L.push(`  ${ARR_NAME}（長さと位置の範囲の確かめを入れた配列の式）: ${x.at} ${x.text}`);
    for (const x of e.arrays.kept) L.push(`  ${ARR_NAME}（そのままにした配列の式）: ${x.at} ${x.text}${x.why ? ` — ${x.why}` : ""}`);
    if (e.arrays.why) L.push(`  ${ARR_NAME}: 書き換えた対を作れなかった — ${e.arrays.why}`);
  }
  L.push(...bodyLines(e, false, "  "));
  L.push(...wrapLines(e));
  for (const x of e.contracts) {
    if (!x.inScope) {
      L.push(`  ${x.contract}（${x.kind === "library" ? "ライブラリ" : "契約"}）: 修正の対象外（D1 で違反の関数が無い。hevm にかけていない）`);
      continue;
    }
    L.push(`  ${x.contract}（${x.kind === "library" ? "ライブラリ" : "契約"}）: ${equivVerdictText(x)}、${equivCreateText(x)}${x.ms > 0 ? `（${sec(x.ms)}）` : ""}`);
    for (const y of x.entries.filter((y) => y.changed)) {
      L.push(`    入口 ${y.key}（届く直した関数: ${y.reaches.join(", ")}）: ${verdictWord(y.verdict, y.bounds)}${y.ms > 0 ? `（${sec(y.ms)}）` : ""}`);
      if (y.wrap === "checked") L.push(`      折り返しの検査: 入れた（触れた普通の状態変数: ${y.touches.join(", ")}）`);
      else if (y.wrap === "not-needed") L.push("      折り返しの検査: 入れない（普通の状態変数に触れない）");
      if (y.xfer === "real") L.push(`      送金: 実際に行う stub で比べた（この契約の残高を読む関数: ${y.balance.join(", ")}。宛先がこの契約自身の送金は両側で revert）`);
      if (y.closedArgs) L.push(`      閉じた入口の引数: ${y.closedArgs.mode === "calldata" ? "calldata にした" : "消した（calldata では対がコンパイルできない）"}（${y.closedArgs.fns.join(", ")}）`);
      if (y.arr?.rerun === "plain") L.push("      配列: 回数・長さを固定した回し直しは、storage の動的配列を書き換えない対で比べた");
      else if (y.arr) L.push(y.arr.applied ? "      配列: storage の動的配列を書き換えた対で比べた" : `      配列: storage の動的配列を書き換えた対を作れなかったので、書き換えずに比べた${y.arr.why ? ` — ${y.arr.why}` : ""}`);
      if (y.revertNorm) L.push(`      ${N2X_NAME}: 元 ${y.revertNorm.orig.replaced} か所 / 修正後 ${y.revertNorm.fixed.replaced} か所（自身のコードの命令 元 ${y.revertNorm.orig.n} / 修正後 ${y.revertNorm.fixed.n}）`);
      if (y.reason) L.push(`      理由: ${y.reason}`);
      for (const lp of y.loops ?? []) L.push(`      ループ ${lp.fn}（${lp.unit}:${lp.line}）: ${loopKindText(lp.kind)}${lp.why ? ` — ${lp.why}` : ""}`);
      if (y.s3) {
        const parts = (["arr", "len", "dw", "uf"] as const)
          .map((k) => [k, y.s3!.sites.filter((x) => x.kind === k)] as const)
          .filter(([, xs]) => xs.length > 0)
          .map(([k, xs]) => `${S3_KIND_TEXT[k]} ${xs.map((x) => `${x.text}（${x.at}）`).join("、")}`);
        L.push(`      最後の回し直し: ${y.s3.why ? `回さなかった — ${y.s3.why}${parts.length > 0 ? `（${parts.join("。")}）` : ""}` : parts.join("。")}`);
      }
      if (y.split) L.push(`      ループを分けた修正の 2 つの対${y.split.fn ? `（${y.split.fn}）` : ""}: ${splitText(y.split)}`);
      if (y.branch) L.push(`      if 文で分けた 2 つの場合${y.branch.at ? `（${y.branch.at}）` : ""}: ${branchText(y.branch)}`);
      if (y.log) L.push(`      hevm の出力: ${y.log}`);
      if (y.hint && !y.first) L.push(`      設定: ${settingLong(y.setting, y.hint)}`);
      if (y.first) {
        L.push(`      設定: ${settingLong(y.setting, y.hint)}`);
        L.push(`      回し直す前: ${firstText(y.first)}${y.first.reason ? ` — ${y.first.reason}` : ""}`);
        L.push(`      回し直す前の hevm の出力: ${y.first.log}`);
      }
    }
    const un = x.entries.filter((y) => !y.changed).map((y) => y.key);
    if (un.length > 0) L.push(`    変わらない入口（直した関数に届かない。hevm にかけていない）: ${un.join(", ")}`);
    for (const r of x.repaired) L.push(`    直した関数 ${r.fn}: ${verdictWord(r.verdict, r.bounds)}（入口: ${r.entries.join(", ") || "なし"}）`);
  }
  L.push(`  同値と確かめられた: ${e.ok ? "はい（fixed/ を書く）" : "いいえ（fixed/ を書かない）"}`);
  return L;
}

function d1Lines(a: FileAnalysis, unit: IrUnit, fn: IrFunction, r: D1Result | undefined): string[] {
  if (!r) return [];
  const at = locOf(a, unit, fn, r.model.K);
  const verdict = r.violation ? "違反" : "遵守";
  const inv = r.byInv
    ? `  INV 破れ ${fn.nodes.filter((n) => n.invBreak).map((n) => n.id).join(", ")}（I と Effect の同居。式の外で違反）`
    : "";
  if (!r.nusmv) return [`  D1: ${verdict}（Interaction なし。NuSMV に回していない）${inv}`];
  const x = r.nusmv;
  const head = `  D1: ${verdict}  NuSMV: ${x.specs[0]!.text} が${x.viol ? "偽" : "真"}（${x.ms} ms）${inv}`;
  const v = r.validation;
  const checked = v ? [`    SMV ≅ K: NuSMV で確認済み（到達可能 ${v.reachable} 状態、spec ${v.specs} 本、${v.ms} ms）`] : [];
  if (!x.viol) return [head, ...checked];
  const i = x.path.indexOf(x.si!);
  const j = x.path.indexOf(x.sj!, i + 1);
  const steps = x.path.map((id, k) => (k === i ? `${id}[Interaction${at(id)}]` : k === j ? `${id}[Effect${at(id)}]` : id));
  return [
    head,
    ...checked,
    `    証人: ${steps.join(" → ")}`,
    `    s_i = ${x.si}${at(x.si!)}  s_j = ${x.sj}${at(x.sj!)}（修復で移動すべき文）`,
  ];
}

export function renderText(a: FileAnalysis, f: Filter = {}, d1?: D1Report, move?: MoveReport, equiv?: EquivReport, extra?: RunExtra): string {
  const L: string[] = [];
  L.push(
    `${a.compiled.entry}  solc ${showVersion(a.compiled.solc.version)}（${a.compiled.solc.origin}）  正規化 ${normName(a)}` +
      (d1 ? `  D1: ${d1.bin.banner}（${d1.bin.origin}）` : "") +
      z3Banner(move),
  );
  const sel = selected(a, f);
  for (const { c, fn, meta } of sel) {
    const back = new Set(backEdges(fn).map(([x, y]) => `${x}→${y}`));
    L.push("");
    L.push(
      `════ ${c.front.def.name}.${fn.name}` +
        (meta
          ? `  (${meta.kind}, ${meta.visibility}, ${meta.stateMutability})  ${meta.file}:${meta.line}` +
            (meta.superCopy ? `  継承元 ${meta.definedIn}（super・契約の名前で呼ぶ基底の関数を、${c.front.def.name} の中の関数として読み直したもの）` : meta.definedIn !== c.front.def.name ? `  継承元 ${meta.definedIn}` : "")
          : ""),
    );
    L.push(
      `  頂点 ${fn.nodes.length} / 辺 ${edgeCount(fn)} / バックエッジ ${back.size}` +
        (fn.expandedModifiers.length > 0 ? `  modifier 展開: ${fn.expandedModifiers.join(", ")}` : ""),
    );
    L.push(
      ...table(
        ["id", "kind", "role", "行", "code", "reads", "writes"],
        fn.nodes.map((n) => [
          n.id,
          n.kind,
          roleText(n),
          String(lineOf(a, n) ?? n.gen ?? ""),
          clip(isTerminal(n) && n.kind !== "METHOD" ? "" : n.code, 48),
          clip(n.reads.map(showPath).join(" ") || "—", 40),
          n.writes.map(showPath).join(" ") || "—",
        ]),
      ),
    );
    L.push("  辺:");
    for (const n of fn.nodes) {
      const ss = fn.succ[n.id] ?? [];
      if (ss.length > 0) L.push(`    ${n.id} → ${ss.map((s) => (back.has(`${n.id}→${s}`) ? `${s} ↺` : s)).join(", ")}`);
    }
    if (c.unit.assumptions.interproc === "summary") {
      const sums = summarize(c.unit);
      const s = sums.byFn.get(fn.name);
      if (s) L.push(`  サマリ δ（段 O）: ${showDelta(s)}`);
      for (const u of sums.unresolved.filter((x) => x.fn === fn.name)) {
        L.push(`  未解決の内部呼び出し [${u.node}] ${u.callee}（本体が無いので恒等として扱った）`);
      }
      for (const x of libraryCalls(c.unit, fn)) L.push(`  ${libraryCallText(x)}`);
    }
    L.push(...d1Lines(a, c.unit, fn, d1?.results.get(fn)));
    const rel = a.copies?.related.get(fn);
    if (rel) L.push(`  ${relatedText(rel)}`);
    const m = move?.results.get(fn);
    if (m) L.push(...moveLines(fn, m));
    const rc = recheckOf(extra, `${c.front.def.name}.${fn.name}`);
    if (rc) L.push(...recheckLines(rc));
    const rm = remakeOf(extra, `${c.front.def.name}.${fn.name}`);
    if (rm) L.push(...remakeLines(rm));
    const risk = extra?.outcomes.get(fn)?.kind === "repaired" ? null : riskOf(a, c, fn, meta, d1?.results.get(fn), m);
    if (risk) L.push(...riskLines(risk));
    const errs = c.unit.errata.filter((e) => e.fn === fn.name);
    if (errs.length > 0) {
      L.push("  errata:");
      for (const e of errs) L.push(`    ${e.node ? `[${e.node}] ` : ""}${e.what}`);
    }
  }

  for (const c of a.contracts) {
    for (const x of c.failed) {
      if (f.fn && !matchesFn(x.fn, f.fn)) continue;
      L.push(`\n★ ${c.front.def.name}.${x.fn}: CFG 構成に失敗 — ${x.error}`);
    }
  }
  const fe = a.frontErrata.filter(
    (e) => (!f.contract || !e.contract || e.contract === f.contract) && (!f.fn || !e.fn || matchesFn(e.fn, f.fn)),
  );
  if (fe.length > 0) {
    L.push("\nフロントエンドの errata:");
    for (const e of fe) {
      const where = e.contract ? ` ${e.contract}${e.fn ? `.${e.fn}` : ""}` : "";
      L.push(`  [${e.severity}] ${e.file}:${e.line ?? "?"}${where} ${e.what}`);
    }
  }
  if (sel.length === 0) L.push("\n（該当する関数が無い）");
  if (extra) {
    const ol = outcomeLines(a, f, extra, false);
    if (ol.length > 0) L.push("", "直した・断った・エラー:", ...ol);
  }
  if (equiv) L.push(...equivLines(equiv));
  return L.join("\n");
}

function outcomeLines(a: FileAnalysis, f: Filter, extra: RunExtra, short: boolean): string[] {
  const L: string[] = [];
  for (const x of extra.errors) {
    const who = x.fn ? `${x.contract}.${x.fn}` : `ファイルの単位${x.fns.length > 0 ? `（当てていた関数: ${x.fns.join(", ")}）` : ""}`;
    if (short && x.fn) continue;
    L.push(`  ★ エラー（${x.stage}）${who}: ${x.message}${x.where ? `（${x.where}）` : ""}${x.stack ? `  スタック: ${x.stack}` : ""}`);
  }
  for (const { c, fn } of selected(a, f)) {
    const o = extra.outcomes.get(fn);
    if (!o || o.kind === "repaired") continue;
    const name = `${c.front.def.name}.${fn.name}`;
    if (o.kind === "error") {
      if (!short) L.push(`  エラー（${o.stage}）${name}: ${o.message}${o.where ? `（${o.where}）` : ""}${o.stack ? `  スタック: ${o.stack}` : ""}`);
      continue;
    }
    if (o.stage === "hevm の段") L.push(`  hevm で通らなかったので修正を断った: ${name}（${o.reason}）`);
    else if (!short) L.push(`  修正を断った（${o.stage}）${name}: ${o.reason}`);
  }
  return L;
}

function riskLines(risk: RiskReport): string[] {
  return [
    `  リスク評価（修復できなかった${risk.kind === "constructor" ? "コンストラクタ" : "関数"}）:`,
    ...table(["項目", "評価"], risk.items.map((x) => [x.item, x.value]), "    "),
  ];
}

function riskBrief(risk: RiskReport): string {
  const v = (k: string) => risk.items.find((x) => x.item === k)?.value.replace(/（.*$/, "") ?? "?";
  const self =
    risk.kind === "constructor"
      ? "成り立たない"
      : `成り立ちうる（呼び先 ${risk.sites.map((s) => ["attacker", "replaceable", "unknown"].includes(s.target.kind) ? "攻撃者が選べる" : "選べない").filter((x, i, xs) => xs.indexOf(x) === i).join("・") || "?"}、ガード ${risk.guard.length > 0 ? "あり" : "なし"}）`;
  return `リスク評価: 自己再入 ${self} / delegatecall ${v("delegatecall")} / サービス妨害 ${v("サービス妨害")}`;
}

export function renderJson(a: FileAnalysis, f: Filter = {}, d1?: D1Report, move?: MoveReport, equiv?: EquivReport, fixed?: { fns: string[]; note: string | null }, extra?: RunExtra): string {
  const d1Of = (fn: IrFunction) => {
    const r = d1?.results.get(fn);
    return r
      ? {
          violation: r.violation,
          byInv: r.byInv,
          skipped: r.skipped,
          nusmv: r.nusmv,
          validation: r.validation ? { specs: r.validation.specs, reachable: r.validation.reachable, ms: r.validation.ms } : null,
          gadgets: r.model.K.gadgets ?? null,
          calls: r.model.K.calls ?? null,
          fails: r.model.K.fails ?? null,
        }
      : null;
  };
  const obj = {
    file: a.compiled.entry,
    solc: { version: showVersion(a.compiled.solc.version), path: a.compiled.solc.path },
    ...(d1 ? { nusmv: { version: d1.bin.banner, path: d1.bin.path } } : {}),
    ...(move ? { z3: move.z3 ? { version: move.z3.version, path: move.z3.path } : null } : {}),
    norm: normName(a),
    assumptions: a.contracts[0]?.unit.assumptions ?? null,
    functions: selected(a, f).map(({ c, fn, meta }) => ({
      contract: c.front.def.name,
      meta: meta ?? null,
      ...fn,
      nodes: fn.nodes.map((n) => ({ ...n, line: lineOf(a, n) })),
      backEdges: backEdges(fn),
      errata: c.unit.errata.filter((e) => e.fn === fn.name),
      ...(c.unit.assumptions.interproc === "summary"
        ? {
            summary: summarize(c.unit).byFn.get(fn.name) ?? null,
            unresolvedCalls: summarize(c.unit).unresolved.filter((u) => u.fn === fn.name),
            libraryCalls: libraryCalls(c.unit, fn),
          }
        : {}),
      ...(d1 ? { d1: d1Of(fn) } : {}),
      ...(a.copies?.related.has(fn) ? { related: a.copies.related.get(fn) } : {}),
      ...(move ? { move: move.results.has(fn) ? moveJson(move.results.get(fn)!) : null } : {}),
      ...(move ? { risk: extra?.outcomes.get(fn)?.kind === "repaired" ? null : riskOf(a, c, fn, meta, d1?.results.get(fn), move.results.get(fn)) } : {}),
      ...(extra ? { recheck: recheckJson(recheckOf(extra, `${c.front.def.name}.${fn.name}`)) } : {}),
      ...(extra ? { remake: remakeJson(remakeOf(extra, `${c.front.def.name}.${fn.name}`)) } : {}),
      ...(extra ? { outcome: extra.outcomes.get(fn) ?? null } : {}),
    })),
    failed: a.contracts.flatMap((c) => c.failed.map((x) => ({ contract: c.front.def.name, ...x }))),
    frontErrata: a.frontErrata,
    warnings: a.compiled.warnings,
    ...(fixed ? { fixed: { fns: fixed.fns, note: fixed.note } } : {}),
    ...(equiv ? { equivalence: equiv } : {}),
    ...(extra ? { errors: extra.errors.map(({ trace: _t, ...x }) => x) } : {}),
  };
  return JSON.stringify(obj, (_k, v) => (v instanceof Set ? [...v] : v), 2);
}

const mid = (s: string) => s.replace(/[^A-Za-z0-9_]/g, "_");
const esc = (s: string) => s.replace(/"/g, "#quot;").replace(/</g, "#lt;").replace(/>/g, "#gt;");

export function renderMermaid(a: FileAnalysis, f: Filter = {}): string {
  const L = ["flowchart TD"];
  const edges: string[] = [];
  const classes: Record<string, string[]> = { interaction: [], effect: [], check: [], inv: [], terminal: [] };
  for (const { c, fn } of selected(a, f)) {
    const pre = mid(`${c.front.def.name}_${fn.name}`);
    const nid = (id: string) => `${pre}__${mid(id)}`;
    L.push(`  subgraph ${pre}["${esc(`${c.front.def.name}.${fn.name}`)}"]`);
    for (const n of fn.nodes) {
      const label = esc(n.kind === "METHOD" ? fn.name : isTerminal(n) ? n.kind : clip(n.code, 60));
      const shape = isTerminal(n)
        ? `(["${label}"])`
        : n.kind === "BRANCH" || n.kind === "LOOP_HEAD" || n.kind === "CHECK"
          ? `{"${label}"}`
          : `["${label}"]`;
      L.push(`    ${nid(n.id)}${shape}`);
      const r = primaryRole(n);
      if (n.invBreak) classes.inv!.push(nid(n.id));
      else if (r === "Interaction") classes.interaction!.push(nid(n.id));
      else if (r === "Effect") classes.effect!.push(nid(n.id));
      else if (r === "Check") classes.check!.push(nid(n.id));
      else if (isTerminal(n)) classes.terminal!.push(nid(n.id));
    }
    L.push("  end");
    for (const n of fn.nodes) {
      for (const s of fn.succ[n.id] ?? []) edges.push(`  ${nid(n.id)} ${s === fn.revert ? "-.->" : "-->"} ${nid(s)}`);
    }
  }
  L.push(...edges);
  L.push(
    "  classDef interaction fill:#fde2e2,stroke:#c0392b,color:#000",
    "  classDef effect fill:#dfe9fb,stroke:#2c5aa0,color:#000",
    "  classDef check fill:#fff3cd,stroke:#b7950b,color:#000",
    "  classDef inv fill:#f5d0fe,stroke:#86198f,color:#000",
    "  classDef terminal fill:#eeeeee,stroke:#777777,color:#000",
  );
  for (const [k, ids] of Object.entries(classes)) if (ids.length > 0) L.push(`  class ${ids.join(",")} ${k}`);
  return L.join("\n");
}

function z3Banner(move: MoveReport | undefined): string {
  if (!move) return "";
  if (move.z3) return `  z3 ${move.z3.version}`;
  return move.noZ3 === "off" ? "  A2 なし（--smt off）" : "  A2 なし（z3 が見つからない）";
}

const lineText = (ls: [number, number] | null) => (ls ? (ls[0] === ls[1] ? `行${ls[0]}` : `行${ls[0]}–${ls[1]}`) : "");

function unitAt(fn: IrFunction, u: MoveUnit | undefined): string {
  if (!u) return "";
  const where = u.lines ? ` ${lineText(u.lines)}` : "";
  const call = u.calls.find((c) => c.node === u.id);
  if (call) return `${where} → ${call.callee}`;
  const inner = u.nodes.filter((id) => id !== u.id && fn.nodes.find((n) => n.id === id)?.roles.has("Effect"));
  return `${where}${inner.length > 0 ? `（${inner.join(", ")} を含む）` : ""}`;
}

function rangeText(us: { lines: [number, number] | null }[]): string {
  const ls = us.map((u) => u.lines).filter((l): l is [number, number] => l !== null).sort((x, y) => x[0] - y[0]);
  if (ls.length === 0) return "（行不明）";
  const contiguous = ls.every((l, i) => i === 0 || l[0] === ls[i - 1]![1] + 1);
  return contiguous ? lineText([ls[0]![0], ls[ls.length - 1]![1]]) : ls.map(lineText).join(", ");
}

const labelsText = (e: DepEdge | undefined) => (e ? e.labels.map((l) => `${l.deps.join("/")} ${l.loc}`).join(", ") : "?");

function pathText(r: MoveResult, path: string[]): string {
  let s = path[0] ?? "";
  for (let k = 1; k < path.length; k++) {
    s += ` ─${labelsText(r.edges.find((e) => e.from === path[k - 1] && e.to === path[k]))}→ ${path[k]}`;
  }
  return s;
}

const TIER_TEXT: Record<Tier, string> = {
  T0: "T0",
  T1: "T1 候補",
  obs: "観測次第",
  v32: "階層の候補なし（g が書いた残高を読む）",
  top: "階層の候補なし（足跡 ⊤: 中身の分からない呼び出し）",
  Tinf: "T∞",
};

const OBS_WHAT: Record<string, string> = {
  "revert-data": "revert データ",
  call: "外部呼び出しの順序",
  emit: "ログの順序",
  gas: "残 gas",
};

const loopKindText = (k: string): string => (k === "summarized" ? "要約して比べた" : k === "bounded" ? "配列の長さを固定して比べた" : "そのまま比べた（要約しない）");

const S3_KIND_TEXT: Record<"arr" | "len" | "dw" | "uf", string> = {
  arr: "配列を mapping と長さの変数に替えた",
  len: "ループに入るときの配列の長さを 1 に固定した",
  dw: "配列の要素の位置が 2^256 を越えないことを確かめた",
  uf: "掛け算・割り算の関数を、引数だけで答えが決まる中身の無い関数にした",
};

function splitText(sp: NonNullable<EquivEntry["split"]>): string {
  if (!sp.step) return `回さなかった — ${sp.why ?? "理由なし"}`;
  const v = (r: NonNullable<typeof sp.step> | null): string =>
    !r ? "回していない" : `${r.verdict === "equivalent" ? "同値" : r.verdict === "not-equivalent" ? "同値でない" : r.verdict === "killed" ? "上限で止めた" : r.verdict === "unknown" ? "判定なし" : "hevm のエラー"}（${sec(r.ms)}、${r.log}）`;
  const parts = [`1 回分の対（元 = 呼び先 1 回、修正後 = 書き込みの部分の後に送金の部分）は${v(sp.step)}`, `回の入れ替えの対（送金の部分と次の回の書き込みの部分の順を入れ替える）は${v(sp.swap)}`];
  if (sp.why) parts.push(`回せなかった理由: ${sp.why}`);
  if (sp.opaque.length > 0) parts.push(`中身の無い関数に替えた掛け算・割り算: ${sp.opaque.map((x) => `${x.side === "orig" ? "元" : "修正後"} ${x.text}（${x.at}）`).join("、")}`);
  return parts.join("。");
}

function branchText(br: NonNullable<EquivEntry["branch"]>): string {
  if (!br.then && !br.else) return `分けなかった — ${br.why ?? "理由なし"}`;
  const c = (x: NonNullable<typeof br.then> | null): string =>
    !x
      ? "作っていない"
      : x.same
        ? "元と修正後のバイトコードが同じ（hevm を回さない）"
        : !x.run
          ? "回していない"
          : `${x.run.verdict === "equivalent" ? "同値" : x.run.verdict === "not-equivalent" ? "同値でない" : x.run.verdict === "killed" ? "上限で止めた" : x.run.verdict === "unknown" ? "判定なし" : "hevm のエラー"}（${sec(x.run.ms)}、${x.run.log}）`;
  const parts = [`条件が成り立つ場合だけを残した対は${c(br.then)}`, `成り立たない場合だけを残した対は${c(br.else)}`];
  if (br.why) parts.push(`回せなかった理由: ${br.why}`);
  return parts.join("。");
}

const profileOf = (st: string | null): string => (st ?? "default").replace(/\+bitwuzla$/, "");
const settingShort = (st: string | null, hint?: string): string =>
  hint
    ? `記録したソルバ ${hint} で${profileOf(st) === "default" ? "回した" : `、${settingShort(profileOf(st))}`}`
    : st === "ask0-naive"
    ? "ask0+Naive で回し直した"
    : st === "bounded"
      ? "ループの回数を固定して回し直した"
      : st === "summary"
        ? "ループを要約して回し直した"
        : st === "s3" || st === "s3+bitwuzla"
          ? `配列・ループ・掛け算を書き換え、${st === "s3" ? "" : "bitwuzla "}4 本のソルバで回し直した`
        : st === "split" || st === "split+bitwuzla"
          ? `ループを分けた修正を、1 回分と回の入れ替えの 2 つの対で${st === "split" ? "" : " bitwuzla で"}比べた`
        : st === "branch" || st === "branch+bitwuzla"
          ? `if 文で 2 つの場合に分けて${st === "branch" ? "" : " bitwuzla で"}比べた`
        : st?.endsWith("+bitwuzla")
          ? `${st.startsWith("bounded") ? "ループの回数を固定し、" : st.startsWith("summary") ? "ループを要約し、" : ""}bitwuzla で回し直した`
          : "回し直した";
const settingLong = (st: string | null, hint?: string): string =>
  hint
    ? `${profileOf(st) === "default" ? "既定の設定" : settingLong(profileOf(st))}。どの回も、記録したソルバ ${hint} で回した（--hevm-solver-hint。z3 は回していない）`
    : st === "ask0-naive"
    ? "ask0+Naive で回し直した（--ask-smt-iterations 0 --loop-detection-heuristic Naive。1 回目が打ち切りの警告だけの unknown）"
    : st === "bounded"
      ? "ループの回数を固定した対で回し直した（入口の関数の for 文の上限の引数・配列の長さを固定。--ask-smt-iterations 5。前の回で判定が出なかった）"
      : st === "summary"
        ? "ループを要約した対で回し直した（元と修正後で同じ形のループを、両側で同じ外部呼び出し 1 つに置き換えた。前の回で判定が出なかった）"
        : st === "split" || st === "split+bitwuzla"
          ? `ループを分けた修正を、入口の対の代わりに 2 つの小さな対で比べた（1 回分の対: 元 = 呼び先 1 回、修正後 = 書き込みの部分の後に送金の部分。回の入れ替えの対: 送金の部分と次の回の書き込みの部分の順を入れ替える。両方が同値なので、どの長さのループでも同値。2 つの対の中では、掛け算・割り算を、演算子・型・checked かごとに中身の無い関数にした。${st === "split" ? "z3" : "--solver bitwuzla"}。前の回で判定が出なかった）`
        : st === "branch" || st === "branch+bitwuzla"
          ? `入口の関数の if 文で、入口の対を 2 つの場合の対（条件が成り立つ場合だけを残した対・成り立たない場合だけを残した対。残さない枝は両側で revert にした）に分けて比べた（片方の場合は元と修正後のバイトコードが同じ、もう片方の場合は ${st === "branch" ? "z3" : "--solver bitwuzla"} で同値なので、入口は同値。前の回で判定が出なかった）`
        : st === "s3" || st === "s3+bitwuzla"
          ? `配列・ループ・掛け算を書き換えた対で、最後に回し直した（状態変数の配列を mapping と長さの変数に替え、storage の配列の長さで回るループに入るときの長さを 1 に固定し、mapping の値の配列の要素の位置を確かめ、SafeMath の形の掛け算・割り算を中身の無い関数にした。${st === "s3" ? "z3" : "--solver bitwuzla"} --num-solvers 4。前の回で判定が出なかった）`
        : st?.endsWith("+bitwuzla")
          ? `${st.startsWith("bounded") ? "ループの回数を固定した対を、" : st.startsWith("summary") ? "ループを要約した対を、" : ""}bitwuzla で回し直した（--solver bitwuzla。z3 で判定が出なかった）`
          : `回し直した（${st ?? "?"}）`;

export const VERDICT_TEXT: Record<Verdict, string> = {
  T0: "T0",
  "T0-unconfirmed": "T0 候補（A2 未確認）",
  partial: "部分",
  T1: "T1 候補（読みの退避）",
  T2: "T2（退避・復元）",
  T3: "T3（前へ出す）",
  T4: "T4（modifier 展開）",
  T5: "T5（残高の先読み）",
  T6: "T6（ループの分割）",
  T7: "T7（送金の並べ替え）",
  T8: "T8（STATICCALL への書き換え）",
  T9: "T9（呼び先の分割）",
  T10: "T10（呼び出しの書き写し）",
  obs: "観測次第",
  none: "階層の候補なし",
  Tinf: "T∞",
  deferred: "保留（呼び先を直した後で見直す）",
  excluded: "対象外",
};

const byA2 = (rs: MoveResult[]) => rs.some((r) => r.edges.some((e) => e.removedByA2));
const verdictText = (v: Verdict, rs: MoveResult[]) => (v === "T0" && byA2(rs) ? "T0（A2 で確認）" : VERDICT_TEXT[v]);
const DONE: Partial<Record<Verdict, string>> = { T1: "T1（読みの退避）", T2: "T2（退避・復元）", T3: "T3（前へ出す）" };
const splitDone = (o: MoveOutcome) => `T6（ループの分割 + ${o.split?.then ?? "並べ替えなし"}）`;
const t4Done = (o: MoveOutcome): string => `T4（modifier 展開 + ${o.t4?.after?.verdict === "T6" && o.t4.after.split?.ok ? splitDone(o.t4.after) : (o.t4?.then ?? "並べ替えなし")}）`;
const balDone = (o: MoveOutcome) => `T5（残高の先読み + ${o.bal?.then ?? "並べ替えなし"}）`;
const sendMoveDone = (o: MoveOutcome) => `T7（送金の並べ替え + ${o.sendmove?.then ?? "並べ替えなし"}）`;
const staticDone = (o: MoveOutcome): string =>
  `T8（STATICCALL への書き換え + ${o.staticize?.after?.verdict === "T6" && o.staticize.after.split?.ok ? splitDone(o.staticize.after) : (o.staticize?.then ?? "並べ替えなし")}）`;
const calleeSplitDone = (o: MoveOutcome) => `T9（呼び先の分割 + ${o.calleesplit?.then ?? "並べ替えなし"}）`;
const inlineDone = (o: MoveOutcome) => `T10（呼び出しの書き写し + ${o.inline?.then ? (DONE[o.inline.then] ?? o.inline.then) : "並べ替えなし"}）`;
const doneLabel = (o: MoveOutcome) =>
  o.repairPlan && DONE[o.verdict]
    ? DONE[o.verdict]
    : o.verdict === "T4" && o.t4?.ok
      ? t4Done(o)
      : o.verdict === "T5" && o.bal?.ok
        ? balDone(o)
        : o.verdict === "T6" && o.split?.ok
          ? splitDone(o)
          : o.verdict === "T7" && o.sendmove?.ok
            ? sendMoveDone(o)
            : o.verdict === "T8" && o.staticize?.ok
              ? staticDone(o)
              : o.verdict === "T9" && o.calleesplit?.ok
                ? calleeSplitDone(o)
                : o.verdict === "T10" && o.inline?.ok
                  ? inlineDone(o)
                  : undefined;
const stepsText = (o: MoveOutcome): string | null => {
  const ok = (o.steps ?? []).filter((x) => x.ok);
  return ok.some((x) => x.rule !== "単位ごと移す") ? ok.map((x) => x.rule).join(" → ") : null;
};
const partialAfterSteps = (o: MoveOutcome): string | null => {
  const st = o.verdict === "partial" ? stepsText(o) : null;
  if (!st) return null;
  const w = o.final?.witness ?? o.residual;
  return `移動: ${VERDICT_TEXT.partial}  ${st} を当てても違反が残る${w ? `（s_i ${w.si} → s_j ${w.sj}）` : ""}。書き換えは出さない`;
};
const outcomeText = (o: MoveOutcome) => doneLabel(o) ?? verdictText(o.verdict, o.rounds);

function movedText(r: MoveResult): string {
  const unit = new Map(r.units.map((u) => [u.id, u]));
  return `${rangeText(r.mStar.map((id) => unit.get(id)!))} → ${lineText((r.g && unit.get(r.g)?.lines) || null)} の直前`;
}

function roundBrief(fn: IrFunction, r: MoveResult): string {
  const unit = new Map(r.units.map((u) => [u.id, u]));
  const stuck = r.effects.filter((e) => e.tier !== "T0");
  const head = verdictText(r.verdict, [r]);
  switch (r.verdict) {
    case "T0":
      return `${head}  ${movedText(r)}`;
    case "T0-unconfirmed":
      return `${head}  z3 で確かめるまで移動計画は出さない`;
    case "partial":
      return `${head}  ${movedText(r)}（${stuck.map((e) => `${e.unit}${unitAt(fn, unit.get(e.unit))}`).join(", ")} は動かせない）`;
    case "T2":
    case "T3":
    case "T4":
    case "T5":
    case "T6":
    case "T7":
    case "T8":
      return head;
    case "T1": {
      const e = stuck.find((x) => x.tier === r.verdict) ?? stuck[0];
      const cut = e?.cut.map((c) => `${c.from} → ${c.to} の ${labelsText(r.edges.find((d) => d.from === c.from && d.to === c.to))}`).join("、");
      return `${head}  ${cut ?? ""} を読みの退避で切る`;
    }
    case "obs":
      return r.obsHint ? `${head}  --obs から ${r.obsHint.drop.join(", ")} を外すと ${VERDICT_TEXT[r.obsHint.verdict]}` : head;
    case "none":
      return `${head}（${stuck.some((e) => e.tier === "top") ? "足跡 ⊤" : "g が書いた残高を読む"}）`;
    case "Tinf": {
      const e = stuck.find((x) => x.tier === "Tinf");
      return `${head}  並べ替えでは修復できない${e?.witness ? `（${pathText(r, e.witness)}）` : ""}`;
    }
    case "deferred":
      return `${head}  ${r.reason}`;
    case "excluded":
      return `${head}（${r.reason}）`;
  }
}

function moveBrief(fn: IrFunction, o: MoveOutcome): string {
  const after = partialAfterSteps(o);
  if (after) return after;
  if (o.verdict === "T4" && o.t4?.ok) return `移動: ${t4Done(o)}  ${t4What(o)}`;
  if (o.verdict === "T5" && o.bal?.ok) return `移動: ${balDone(o)}  ${balWhat(o)}`;
  if (o.verdict === "T6" && o.split?.ok) return `移動: ${splitDone(o)}  ${splitWhat(o)}`;
  if (o.verdict === "T7" && o.sendmove?.ok) return `移動: ${sendMoveDone(o)}  ${sendMoveWhat(o)}`;
  if (o.verdict === "T8" && o.staticize?.ok) return `移動: ${staticDone(o)}  ${staticWhat(o)}`;
  if (o.verdict === "T9" && o.calleesplit?.ok) return `移動: ${calleeSplitDone(o)}  ${calleeSplitWhat(o)}`;
  if (o.verdict === "T10" && o.inline?.ok) return `移動: ${inlineDone(o)}  ${inlineWhat(o)}`;
  const base = o.repairPlan && DONE[o.verdict] ? stage2Brief(o) : roundsBrief(fn, o);
  const why = o.repair && !o.repair.ok && o.repair.reason && o.verdict !== "excluded" && o.verdict !== "deferred" ? `（直さない: ${o.repair.reason}）` : "";
  return o.t4 && !o.t4.ok ? `${base}（modifier 展開を出さない: ${o.t4.reason}）` : `${base}${why}`;
}

function t4What(o: MoveOutcome): string {
  const t = o.t4!;
  const then = t.then ? `してから ${t.then}` : "しただけで D1 が遵守";
  return `modifier ${t.inlined.join(", ")} を本体へ展開${then}${t.kept.length > 0 ? `。${t.kept.join(", ")} は残す` : ""}${t.pinned.length > 0 ? `。_; の後ろの文 ${t.pinned.length} つは動かさない` : ""}`;
}

function balWhat(o: MoveOutcome): string {
  const b = o.bal!;
  return b.then ? `送金の後の残高の読みを前もって計算した値に差し替え、確かめの文を 1 つ足してから ${b.then}` : "送金の後の残高の読みを差し替えただけで D1 が遵守";
}

function splitWhat(o: MoveOutcome): string {
  const sp = o.split!;
  const where = sp.loops.map((l) => (l.line === null ? "ループ" : `ループ（行 ${l.line}）`)).join("・");
  const copied = sp.loops.filter((l) => !l.wide).reduce((n, l) => n + l.copied.length, 0);
  const passed = sp.loops.filter((l) => l.wide).reduce((n, l) => n + l.copied.length, 0);
  const note = [copied > 0 ? `宣言 ${copied} つを後ろのループへ書き写し` : "", passed > 0 ? `値 ${passed} つを配列で後ろのループへ渡し` : ""].filter(Boolean).join("、");
  const cs = sp.loops.filter((l) => l.callee).map((l) => `\`${l.callee!.name}\``);
  const how = `${where}${cs.length > 0 ? `の呼び先 ${[...new Set(cs)].join("・")} を 2 つの関数に分け、` : "を、"}外部呼び出しを除いた前のループと、外部呼び出しの後ろのループに分け${note ? `（${note}）` : ""}`;
  return sp.then ? `${how}てから ${sp.then}` : `${how}ただけで D1 が遵守`;
}

function sendMoveWhat(o: MoveOutcome): string {
  const sm = o.sendmove!;
  const ln = (x: number | null | undefined) => (x === null || x === undefined ? "" : `（行 ${x}）`);
  const how = `送金${ln(sm.moved?.from)}を先頭の送金${ln(sm.moved?.before)}の前へ出し、書き込み${ln(sm.write)}を送金の前に、成功したときの値で書き（失敗したときは戻してやり直す）`;
  return sm.then ? `${how}てから ${sm.then}` : `${how}ただけで D1 が遵守`;
}

function staticWhat(o: MoveOutcome): string {
  const sc = o.staticize!;
  const lines = [...new Set(sc.calls.map((k) => k.line).filter((x): x is number => x !== null))];
  const how = `view の呼び出し ${sc.calls.length} つ${lines.length > 0 ? `（行 ${lines.join("・")}）` : ""}を STATICCALL で呼ぶ関数に書き換え`;
  return sc.then ? `${how}てから ${sc.then === "T6" && sc.after?.split?.ok ? splitDone(sc.after) : sc.then}` : `${how}ただけで D1 が遵守`;
}

function stage2Brief(o: MoveOutcome): string {
  const p = o.repairPlan!;
  const n = (x: number, s: string) => (x > 0 ? [`${s} ${x}`] : []);
  const unit = o.rounds.filter((r) => r.reordered && r.mStar.length > 0).length;
  const parts = [
    ...n(p.saves.length, "読みの退避"),
    ...n(unit, "単位ごと移す"),
    ...n(p.hoists.filter((h) => h.how === "移す").length, "移す"),
    ...n(p.hoists.filter((h) => h.how === "条件ごと移す").length, "条件ごと移す"),
    ...n(p.restores.length, "退避・復元"),
  ];
  return `移動: ${doneLabel(o)}  ${parts.join("・")}`;
}

const isApplied = (r: MoveResult) => !!r.reordered && r.mStar.length > 0 && (r.verdict === "T0" || r.verdict === "partial");
const stuckRep = (o: MoveOutcome): MoveResult | undefined => {
  const stuck = o.rounds.filter((r) => !isApplied(r));
  return stuck.find((r) => r.verdict === "deferred") ?? stuck.find((r) => r.verdict !== "excluded") ?? stuck[0];
};

function roundsBrief(fn: IrFunction, o: MoveOutcome): string {
  if (o.rounds.length === 1) return `移動: ${roundBrief(fn, o.rounds[0]!)}`;
  const moves = o.rounds.filter(isApplied).map(movedText).join("、");
  if (o.verdict === "T0") return `移動: ${verdictText("T0", o.rounds)}  ${moves}（差し込み先 ${o.rounds.length}）`;
  const rep = stuckRep(o) ?? o.rounds[o.rounds.length - 1]!;
  if (moves === "") return `移動: ${roundBrief(fn, rep)}（差し込み先 ${o.rounds.length}）`;
  return `移動: 部分  ${moves}（動かなかった差し込み先 ${o.rounds.filter((r) => !isApplied(r)).length}: ${roundBrief(fn, rep)}）`;
}

function roundHead(r: MoveResult, label?: string): string {
  const stuck = r.effects.filter((e) => e.tier !== "T0");
  const free = r.effects.filter((e) => e.tier === "T0");
  const blockName = r.block ? (r.block.slot === "body" ? r.block.owner : `${r.block.owner} の ${r.block.slot}`) : "";
  const size = r.units.length > 0 ? `  ブロック ${blockName}  単位 ${r.units.length}  辺 ${r.edges.length}` : "";
  let head = label ?? verdictText(r.verdict, [r]);
  if (r.verdict === "partial") head += `  動かせる Effect ${free.length} / 動かせない Effect ${stuck.length}`;
  if (r.verdict === "Tinf") head += "  並べ替えでは修復できない";
  if (r.verdict === "obs") {
    const drop = [...new Set(stuck.flatMap((e) => e.dropObs))];
    head += `  ${drop.map((o) => OBS_WHAT[o] ?? o).join("・")}を観測するので動かせない`;
  }
  if (r.verdict === "excluded" || r.verdict === "deferred") head += label ? `  元の判定: ${VERDICT_TEXT[r.verdict]}（${r.reason}）` : `  ${r.reason}`;
  return head + size;
}

function roundBody(fn: IrFunction, r: MoveResult): string[] {
  const L: string[] = [];
  if (!r.g) return L;
  const unit = new Map(r.units.map((u) => [u.id, u]));
  const at = (id: string) => `${id}${unitAt(fn, unit.get(id))}`;
  const stuck = r.effects.filter((e) => e.tier !== "T0");
  const free = r.effects.filter((e) => e.tier === "T0");
  const g = unit.get(r.g)!;

  L.push(`    g = ${at(r.g)}  E_after = {${r.eAfter.map(at).join(", ")}}`);
  for (const u of r.units.filter((x) => r.eAfter.includes(x.id) || x.id === r.g)) {
    for (const c of u.calls) {
      const rs = c.reads.map(showLoc).join(" ") || "—";
      const ws = c.writes.map(showLoc).join(" ") || "—";
      L.push(`    ${c.node} の足跡（段 O⁺）: ${c.top ? "⊤（本体が無いか、中身が分からない）" : `読む ${rs}  書く ${ws}`}`);
    }
  }

  const asked = r.a2.filter((q) => q.answer !== "unsupported");
  if (asked.length > 0 && r.a1Witness) L.push(`    A1: ${pathText(r, r.a1Witness)} で届く`);
  for (const q of asked) {
    const edge = r.edges.find((e) => e.from === q.from && e.to === q.to);
    const pc = q.pc.length > 0 ? `経路条件 ${q.pc.map((p) => `${p.unit}: ${p.text}`).join(", ")}` : "経路条件なし";
    const what = q.kind === "exit" ? `${q.from} と ${q.to} がともに revert する状態` : `${q.from} と ${q.to} の ${q.loc} の添字が一致する状態`;
    if (q.answer === "sat") L.push(`    A2: ${what}がある`, `        （z3 sat。${q.desc.join(" / ")}。${pc}）→ 辺は残る`);
    else if (q.answer === "unsat") {
      L.push(`    A2: ${what}は無い`, `        （z3 unsat。${pc}）→ ${edge?.removedByA2 ? `辺 ${q.from} → ${q.to} を消す` : "このラベルは消えるが、ほかのラベルで辺は残る"}`);
    } else if (q.answer === "skipped") {
      if (q.promising) L.push(`    A2 を回していない: ${q.from} → ${q.to} の ${q.loc} は${pc} のもとで消えうる`);
    } else L.push(`    A2: ${what}があるか z3 が答えられない（${q.answer}）→ 辺は残る`);
  }

  if (r.verdict === "T0") {
    L.push("    g から届く Effect: なし");
    L.push(`    M* = {${r.mStar.join(", ")}}  移動: ${movedText(r)}`);
  } else if (r.verdict === "T0-unconfirmed") {
    L.push(`    z3 で確かめれば M* = {${r.mStar.join(", ")}} を${lineText(g.lines)} の直前へ移せる見込み。移動計画は出さない（--smt auto で z3 を使う）`);
  } else if (r.verdict === "partial") {
    L.push(`    ${free.map((e) => e.unit).join(", ")}: T0  M* = {${r.mStar.join(", ")}}  移動: ${movedText(r)}`);
  }

  for (const e of stuck) {
    const w = e.witness ? `証人: ${pathText(r, e.witness)}` : "";
    if (r.verdict === "partial" || stuck.length > 1) L.push(`    ${e.unit}: ${TIER_TEXT[e.tier]}${w ? `  ${w}` : ""}`);
    else if (w) L.push(`    ${w}`);
    if (e.tier === "T1") {
      const cuts = e.cut.map((c) => `${c.from} → ${c.to}（${labelsText(r.edges.find((d) => d.from === c.from && d.to === c.to))}）`);
      L.push(`    ${e.tier} で切れる辺: ${cuts.join(", ")} → 読みを退避して除くと ${e.unit} に届かない（条件 4。第 1 段）`);
    }
    if (e.tier === "Tinf" && e.witness) {
      const why: string[] = [];
      for (let k = 1; k < e.witness.length; k++) {
        const d = r.edges.find((x) => x.from === e.witness![k - 1] && x.to === e.witness![k]);
        for (const l of d?.labels.filter((x) => x.cls === "inf") ?? []) {
          const note =
            l.space === "balance"
              ? "送金どうしの残高の取り合い"
              : d!.from === r.g && l.deps.includes("RAW") && (l.space === "local" || l.space === "returndata")
                ? "g の戻り値"
                : "";
          why.push(`${d!.from} → ${d!.to} ${l.deps.join("/")} ${l.loc}${note ? `（${note}）` : ""}`);
        }
      }
      if (why.length > 0) L.push(`    切れない辺: ${why.join(", ")}`);
    }
    if (e.tier === "obs" && r.obsHint) {
      const hint = r.obsHint;
      const mv =
        hint.verdict === "T0" || hint.verdict === "partial"
          ? `（M* = {${hint.mStar.join(", ")}}、${rangeText(hint.mStar.map((id) => unit.get(id)!))} → ${lineText(g.lines)} の直前）`
          : "";
      L.push(`    --obs から ${hint.drop.join(", ")} を外すと ${VERDICT_TEXT[hint.verdict]}${mv}`);
    }
  }
  if (r.verdict === "partial") {
    L.push(`    部分修復の後も D1 は違反のまま（${stuck.map((e) => e.unit).join(", ")} が g の後ろに残る）`);
  }
  if (r.newOrder) L.push(`    新しい順序: ${r.newOrder.join(" ")}`);
  return L;
}

function moveLines(fn: IrFunction, o: MoveOutcome): string[] {
  const st = (o.steps ?? []).map((x) => `${x.rule}${x.ok ? "" : `（断った: ${x.reason}）`}`).join(" → ");
  const fin = o.final ? `終わりの確かめ（exempt の D1、${o.final.by === "nusmv" ? "NuSMV" : "探索"}）: ${o.final.violation ? `違反（s_i ${o.final.witness?.si ?? "?"} → s_j ${o.final.witness?.sj ?? "?"}）` : "遵守"}` : null;
  const before = o.unmasked
    ? ["  読みの退避の前の差し込み先:", ...o.unmasked.flatMap((r, k) => [`    [${k + 1}] ${roundHead(r)}`, ...roundBody(fn, r).map((l) => `  ${l}`)])]
    : [];
  return [...before, ...siteLines(fn, o), ...stageLines(o), ...(o.t4 ? t4Lines(o) : []), ...(o.bal ? balLines(o) : []), ...(o.split ? splitLines(o) : []), ...(o.sendmove ? sendMoveLines(o) : []), ...(o.staticize ? staticLines(o) : []), ...(o.calleesplit ? calleeSplitLines(o) : []), ...(o.inline ? inlineLines(o) : []), ...(st ? [`    列: ${st}`] : []), ...(fin ? [`    ${fin}`] : [])];
}

function siteLines(fn: IrFunction, o: MoveOutcome): string[] {
  const first = o.rounds[0]!;
  const tail = (first.verdict === "excluded" || first.verdict === "deferred") && o.rounds.length === 1 ? [] : [`    仮定: ${first.assumptions.join(", ") || "なし"}  観測: ${first.obs.join(", ")}`];
  if (o.rounds.length === 1) return [`  移動（段 M）: ${roundHead(first, doneLabel(o))}`, ...roundBody(fn, first), ...tail];
  const L = [`  移動（段 M）: ${outcomeText(o)}  差し込み先 ${o.rounds.length}（外部呼び出しの後ろに書き込みが来る対を関数全体から集め、文の並びごとにまとめた。移動を当てたものが先、動かなかったものが後）`];
  o.rounds.forEach((r, k) => {
    L.push(`    [${k + 1}] ${roundHead(r)}`);
    L.push(...roundBody(fn, r).map((l) => `  ${l}`));
  });
  if (!REPAIRED.includes(o.verdict) && o.residual) L.push(`    単位ごと移した後も D1 は違反のまま（s_i ${o.residual.si} → s_j ${o.residual.sj}）`);
  if (o.planNote) L.push(`    移動計画は出さない: ${o.planNote}`);
  return [...L, ...tail];
}

function stageLines(o: MoveOutcome): string[] {
  const L: string[] = [];
  const r = o.repair;
  if (r) {
    const pairs = o.classes?.pairs ?? [];
    if (pairs.length > 0) L.push(`    対の分類: ${pairs.map((x) => `${x.g}→${x.e} ${USE_TEXT[x.use]}`).join(", ")}`);
    L.push(`    第 1 段: ${r.ok ? "条件がすべて揃った" : r.expand ? `展開が要る（g ${r.expand} が modifier の中）` : r.prefetch ? `残高の先読みが要る（g ${r.prefetch.g} の後で、この契約の残高を読む）` : `揃わない — ${r.reason}`}`);
    for (const c of r.conds) {
      const by = [...new Set(c.checks.filter((k) => k.ok && k.by).map((k) => k.by))];
      const bad = c.checks.filter((k) => !k.ok);
      L.push(`      ${c.g} → ${c.e}（${USE_TEXT[c.use]}）: ${c.how ?? "揃わない"}${by.length > 0 ? `  そろえる変換: ${by.join("・")}` : ""}`);
      for (const k of bad) L.push(`        条件 ${k.n}（${k.name}）: ${k.why}`);
    }
    if (r.saves.length > 0) L.push(`      読みの退避: ${[...new Set(r.saves.map((x) => `${x.text}（${x.locs.join(", ")}）`))].join(", ")}`);
  }
  const p = o.repairPlan;
  if (p) {
    L.push(`    第 2 段:${p.reeval ? "（Stack too deep のため、条件を退避せず評価し直す形にした）" : ""}`);
    for (const s of p.saves) L.push(`      読みの退避: ${s.type} ${s.name} = ${s.expr};`);
    for (const s of p.condSaves) L.push(`      条件の退避: bool ${s.name} = ${s.expr};`);
    for (const s of p.snaps) L.push(`      退避・復元の退避: ${s.type} ${s.name} = ${s.expr};`);
    for (const h of p.hoists) L.push(`      ${h.how}: ${h.guard ? `if (${h.guard}) { ${h.text} }` : h.text}（${lineText(h.lines)}）`);
    for (const x of p.restores) L.push(`      復元: ${lineText(x.lines)} の if の失敗の側の先頭に ${x.names.join(", ")}`);
  }
  return L;
}

const USE_TEXT: Record<string, string> = { unused: "使わない", flag: "成否だけ", value: "値", failSide: "失敗の側" };

function t4Lines(o: MoveOutcome): string[] {
  const t = o.t4!;
  const L: string[] = [];
  if (t.ok) L.push(`    T4: ${t4What(o)}（AST の編集。--emit ast）`);
  else L.push(`    T4: modifier 展開を出さない — ${t.reason}`);
  if (t.inlined.length > 0) L.push(`      展開: ${t.inlined.join(", ")}${t.kept.length > 0 ? `  残す: ${t.kept.join(", ")}` : ""}`);
  for (const x of t.pinned) L.push(`      動かさない（_; の後ろ）: ${x}`);
  if (t.after) L.push(`      展開したソースの段 M: ${outcomeText(t.after)}${(t.after.repair?.reason ?? t.after.rounds.at(-1)?.reason) ? `（${t.after.repair?.reason ?? t.after.rounds.at(-1)!.reason}）` : ""}`);
  if (t.after?.split) L.push("      （次の T6 の節の行番号は、展開したソースの行）", ...splitLines(t.after).map((l) => `  ${l}`));
  if (t.checks.length > 0) L.push("      確かめたこと:", ...t.checks.map((c) => `        ・${c}`));
  return L;
}

function balLines(o: MoveOutcome): string[] {
  const b = o.bal!;
  const L: string[] = [];
  if (b.ok) L.push(`    T5: ${balWhat(o)}（AST の編集。--emit ast）`);
  else L.push(`    T5: 残高の先読みを出さない — ${b.reason}`);
  for (const x of b.added) L.push(`      足した文: ${x}`);
  if (b.after) L.push(`      差し替えたソースの段 M: ${outcomeText(b.after)}${(b.after.repair?.reason ?? b.after.rounds.at(-1)?.reason) ? `（${b.after.repair?.reason ?? b.after.rounds.at(-1)!.reason}）` : ""}`);
  if (b.checks.length > 0) L.push("      確かめたこと:", ...b.checks.map((c) => `        ・${c}`));
  return L;
}

function splitLines(o: MoveOutcome): string[] {
  const sp = o.split!;
  const L: string[] = [];
  if (sp.ok) L.push(`    T6: ${splitWhat(o)}（AST の編集。--emit ast）`);
  else L.push(`    T6: ループの分割を出さない — ${sp.reason}`);
  for (const l of sp.loops) {
    L.push(`      分けたループ${l.line === null ? "" : `（行 ${l.line}）`}:`);
    if (l.callee) {
      const k = l.callee;
      L.push(`        呼び先を分けた: \`${k.name}\`${k.line === null ? "" : `（行 ${k.line}）`}を、外部呼び出しの前までの \`${k.effects}\` と、外部呼び出しからの \`${k.send}\` に分けて足した（元の \`${k.name}\` は残す）`);
      if (k.moved.length > 0) L.push(`        後ろの関数の先頭へ移した view の検査: ${k.moved.map((s) => s.replace(/\s+/g, " ")).join(" ")}`);
    }
    L.push(`        前のループ: ${l.front.join(" ")}`);
    L.push(`        後ろのループ: ${l.back.join(" ")}`);
    if (l.copied.length > 0) L.push(`        ${l.wide ? "配列で後ろのループへ渡した値" : "後ろのループへ書き写した宣言"}: ${l.copied.map((c) => `${c.from} → ${c.to}`).join("、")}`);
    if (l.dropped.length > 0) L.push(`        前のループから消した宣言: ${l.dropped.join(" ")}`);
  }
  if (sp.after) L.push(`      分けたソースの段 M: ${outcomeText(sp.after)}${(sp.after.repair?.reason ?? sp.after.rounds.at(-1)?.reason) && !REPAIRED.includes(sp.after.verdict) ? `（${sp.after.repair?.reason ?? sp.after.rounds.at(-1)!.reason}）` : ""}`);
  if (sp.checks.length > 0) L.push("      確かめたこと:", ...sp.checks.map((c) => `        ・${c}`));
  return L;
}

function staticLines(o: MoveOutcome): string[] {
  const sc = o.staticize!;
  const L: string[] = [];
  if (sc.ok) L.push(`    T8: ${staticWhat(o)}（AST の編集。--emit ast）`);
  else L.push(`    T8: STATICCALL への書き換えを出さない — ${sc.reason}`);
  for (const k of sc.calls) L.push(`      ${k.line === null ? "" : `行 ${k.line}: `}\`${k.text}\` → \`${k.helper}(…)\``);
  if (sc.after) L.push(`      書き換えたソースの段 M: ${outcomeText(sc.after)}${(sc.after.repair?.reason ?? sc.after.rounds.at(-1)?.reason) && !REPAIRED.includes(sc.after.verdict) ? `（${sc.after.repair?.reason ?? sc.after.rounds.at(-1)!.reason}）` : ""}`);
  if (sc.after?.split) L.push("      （次の T6 の節の行番号は、書き換えたソースの行）", ...splitLines(sc.after).map((l) => `  ${l}`));
  if (sc.checks.length > 0) L.push("      確かめたこと:", ...sc.checks.map((c) => `        ・${c}`));
  return L;
}

function calleeSplitWhat(o: MoveOutcome): string {
  const cs = o.calleesplit!;
  const how = `呼び先 \`${cs.callee ?? "?"}\`（行 ${cs.call ?? "?"} の呼び出し）を書き込みの部分と送金の部分の 2 つの関数に分けて、元の位置で続けて呼ぶ`;
  return cs.then ? `${how}ようにしてから ${cs.then}` : `${how}ようにしただけで D1 が遵守`;
}

function calleeSplitLines(o: MoveOutcome): string[] {
  const cs = o.calleesplit!;
  const L: string[] = [];
  if (cs.ok) L.push(`    T9: ${calleeSplitWhat(o)}（AST の編集。--emit ast）`);
  else L.push(`    T9: 呼び先の分割を出さない — ${cs.reason}`);
  if (cs.helpers.length > 0) L.push(`      足した関数: ${cs.helpers.map((h) => `\`${h}\``).join("・")}`);
  if (cs.after) L.push(`      分けたソースの段 M: ${outcomeText(cs.after)}${(cs.after.repair?.reason ?? cs.after.rounds.at(-1)?.reason) && !REPAIRED.includes(cs.after.verdict) ? `（${cs.after.repair?.reason ?? cs.after.rounds.at(-1)!.reason}）` : ""}`);
  if (cs.checks.length > 0) L.push("      確かめたこと:", ...cs.checks.map((c) => `        ・${c}`));
  return L;
}

function inlineWhat(o: MoveOutcome): string {
  const il = o.inline!;
  const calls = il.calls && il.calls.length > 0 ? il.calls : [{ callee: il.callee ?? "?", call: il.call ?? 0 }];
  const how = `呼び出し ${calls.map((x) => `\`${x.callee}(…)\`（行 ${x.call || "?"}）`).join("・")}を呼び先の本体で書き写し`;
  return il.then ? `${how}、書き写したソースの段 M が ${DONE[il.then] ?? il.then} で直した` : `${how}ただけで D1 が遵守`;
}

function inlineLines(o: MoveOutcome): string[] {
  const il = o.inline!;
  const L: string[] = [];
  if (il.ok) L.push(`    T10: ${inlineWhat(o)}（AST の編集。--emit ast）`);
  else L.push(`    T10: 呼び出しの書き写しを出さない — ${il.reason}`);
  for (const b of il.baseSplits ?? []) L.push(`      基底の関数の分割: \`${b.contract}.${b.fn}\`（行 ${b.line}）を \`${b.effects}\`・\`${b.send}\` に分けた${b.pass.length > 0 ? `（渡す局所変数 ${b.pass.map((x) => `\`${x}\``).join("・")}）` : ""}`);
  for (const f of il.ifSplits ?? []) L.push(`      if の分割: 行 ${f.line} の if の条件を \`${f.cond}\` に退避し、2 つの if に分けた${f.hoisted.length > 0 ? `（前に出した宣言 ${f.hoisted.map((x) => `\`${x}\``).join("・")}）` : ""}`);
  if (il.after) L.push(`      書き写したソースの段 M: ${outcomeText(il.after)}${(il.after.repair?.reason ?? il.after.rounds.at(-1)?.reason) && !REPAIRED.includes(il.after.verdict) ? `（${il.after.repair?.reason ?? il.after.rounds.at(-1)!.reason}）` : ""}`);
  if (il.checks.length > 0) L.push("      確かめたこと:", ...il.checks.map((c) => `        ・${c}`));
  return L;
}

function sendMoveLines(o: MoveOutcome): string[] {
  const sm = o.sendmove!;
  const L: string[] = [];
  if (sm.ok) L.push(`    T7: ${sendMoveWhat(o)}（AST の編集。--emit ast）`);
  else L.push(`    T7: 送金の並べ替えを出さない — ${sm.reason}`);
  if (sm.after) L.push(`      並べ替えたソースの段 M: ${outcomeText(sm.after)}${(sm.after.repair?.reason ?? sm.after.rounds.at(-1)?.reason) && !REPAIRED.includes(sm.after.verdict) ? `（${sm.after.repair?.reason ?? sm.after.rounds.at(-1)!.reason}）` : ""}`);
  if (sm.checks.length > 0) L.push("      確かめたこと:", ...sm.checks.map((c) => `        ・${c}`));
  return L;
}

function recheckOf(extra: RunExtra | undefined, name: string): Recheck | undefined {
  return extra?.rechecks?.find((x) => x.fn === name);
}

const calleeNames = (xs: string[]) => xs.map((x) => x.slice(x.indexOf(".") + 1)).join("・");

function recheckMoveText(o: MoveOutcome): string {
  const why = o.repair?.reason ?? o.rounds.at(-1)?.reason;
  return `${outcomeText(o)}${why && !REPAIRED.includes(o.verdict) ? `（${why}）` : ""}`;
}

function recheckBrief(rc: Recheck): string {
  if (rc.result === "comply") return `見直し: 呼び出し先 ${calleeNames(rc.callees)} の修正で違反が無くなった（この関数の本体は書き換えない）`;
  if (rc.result === "repaired") return `見直し: 呼び出し先 ${calleeNames(rc.callees)} を直したソースで段 M をやり直して直した（${rc.move ? recheckMoveText(rc.move) : "?"}）`;
  return `見直し: ${rc.reason ?? "直せない"}`;
}

function recheckLines(rc: Recheck): string[] {
  const head: Record<Recheck["result"], string> = {
    comply: "直した（呼び出し先の修正で違反が無くなった。この関数の本体は書き換えない）",
    repaired: "直した（呼び出し先を直したソースで段 M をやり直した）",
    refused: "断った",
    skipped: "見直さずに断った（直らない呼び出し先がある）",
  };
  const L = [`  呼び出し元の見直し: ${head[rc.result]}${rc.round !== null ? `（${rc.round} 回目）` : ""}`];
  L.push(`    待った呼び出し先: ${calleeNames(rc.callees)}${rc.blockedBy.length > 0 ? `（直らなかった: ${calleeNames(rc.blockedBy)}）` : ""}`);
  if (rc.move) L.push(`    呼び出し先を直したソースの段 M: ${recheckMoveText(rc.move)}`);
  if (rc.move?.verdict === "T6" && rc.move.split?.ok) L.push("      （次の T6 の節の行番号は、呼び出し先を直したソースの行）", ...splitLines(rc.move).map((l) => `  ${l}`));
  if (rc.reason) L.push(`    理由: ${rc.reason}`);
  return L;
}

function recheckJson(rc: Recheck | undefined) {
  return rc ? { ...rc, move: rc.move ? moveJson(rc.move) : null } : null;
}

function remakeOf(extra: RunExtra | undefined, name: string): Remake | undefined {
  return extra?.remakes?.find((x) => x.fn === name);
}

const REMAKE_HEAD: Record<Remake["result"], string> = {
  repaired: "直した",
  refused: "作り直した修正も hevm の段で外した",
  "no-t10": "呼び出しを書き写す形（T10）で作り直せなかったので、修正を外した",
  error: "作り直しの途中でエラーになったので、修正を外した",
};

function remakeBrief(rm: Remake): string {
  const to = rm.result === "repaired" || rm.result === "refused" ? ` → T10（${REMAKE_HEAD[rm.result]}）` : `: ${REMAKE_HEAD[rm.result]}`;
  return `作り直し: hevm で判定が出なかった ${rm.from} の修正${to}${rm.reason && rm.result !== "refused" ? `（理由: ${rm.reason}）` : ""}`;
}

function remakeLines(rm: Remake): string[] {
  const src = rm.fromRecheck ? "（呼び出し元の見直しで直した）" : "";
  const L = [`  作り直し: ${REMAKE_HEAD[rm.result]}`];
  const made = rm.result === "repaired" || rm.result === "refused";
  L.push(`    hevm で判定が出なかったので、${rm.from} の修正${src}を外す前に、呼び出しを書き写す形（T10）で作り直${made ? `した（${rm.round + 1} 回目の hevm の段で比べた）` : "そうとした"}`);
  if (rm.why) L.push(`    判定が出なかった比べ: ${rm.why}`);
  if (rm.move?.inline) L.push(...inlineLines(rm.move).map((l) => `  ${l}`));
  if (rm.reason) L.push(`    理由: ${rm.reason}`);
  return L;
}

function remakeJson(rm: Remake | undefined) {
  return rm ? { ...rm, move: rm.move ? moveJson(rm.move) : null } : null;
}

function roundJson(r: MoveResult) {
  const firstStuck = r.effects.find((e) => e.witness);
  return {
    verdict: r.verdict,
    reason: r.reason,
    block: r.block,
    g: r.g,
    units: r.units.map((u) => ({
      id: u.id,
      kind: u.kind,
      lines: u.lines,
      nodes: u.nodes,
      reads: u.reads.map(showLoc),
      writes: u.writes.map(showLoc),
      top: u.top,
      effect: u.effect,
      pinned: u.pinned,
      calls: u.calls.map((c) => ({ ...c, reads: c.reads.map(showLoc), writes: c.writes.map(showLoc) })),
    })),
    edges: r.edges.flatMap((e) =>
      e.labels.map((l) => ({ from: e.from, to: e.to, loc: l.loc, dep: l.deps.join("/"), cls: l.cls, ...(e.removedByA2 ? { removedByA2: true } : {}) })),
    ),
    eAfter: r.eAfter,
    effects: r.effects,
    mStar: r.mStar,
    newOrder: r.newOrder,
    plan: r.plan,
    witness: firstStuck?.witness ?? null,
    a2: r.a2.map(({ smt: _smt, raw: _raw, ...q }) => q),
    obsHint: r.obsHint,
    assumptions: r.assumptions,
    obs: r.obs,
  };
}

function backJson(a: MoveOutcome) {
  return {
    ...(a.split ? { split: { ok: a.split.ok, reason: a.split.reason, then: a.split.then, loops: a.split.loops, checks: a.split.checks, back: a.split.back } } : {}),
    ...(a.sendmove ? { sendmove: { ok: a.sendmove.ok, reason: a.sendmove.reason, moved: a.sendmove.moved, write: a.sendmove.write, then: a.sendmove.then, checks: a.sendmove.checks, back: a.sendmove.back } } : {}),
  };
}

function moveJson(o: MoveOutcome) {
  const t4 = o.t4 && {
    ok: o.t4.ok,
    reason: o.t4.reason,
    inlined: o.t4.inlined,
    kept: o.t4.kept,
    then: o.t4.then,
    pinned: o.t4.pinned,
    unpinned: o.t4.unpinned,
    checks: o.t4.checks,
    edit: o.t4.edit,
    after: o.t4.after && { verdict: o.t4.after.verdict, repair: o.t4.after.repair ? { ok: o.t4.after.repair.ok, reason: o.t4.after.repair.reason, sites: o.t4.after.rounds.map(roundJson) } : null, ...backJson(o.t4.after) },
  };
  const bal = o.bal && {
    ok: o.bal.ok,
    reason: o.bal.reason,
    then: o.bal.then,
    added: o.bal.added,
    checks: o.bal.checks,
    edit: o.bal.edit,
    after: o.bal.after && { verdict: o.bal.after.verdict, repair: o.bal.after.repair ? { ok: o.bal.after.repair.ok, reason: o.bal.after.repair.reason, sites: o.bal.after.rounds.map(roundJson) } : null, ...backJson(o.bal.after) },
  };
  const split = o.split && {
    ok: o.split.ok,
    reason: o.split.reason,
    loops: o.split.loops,
    then: o.split.then,
    checks: o.split.checks,
    back: o.split.back,
    edit: o.split.edit,
    after: o.split.after && { verdict: o.split.after.verdict, repair: o.split.after.repair ? { ok: o.split.after.repair.ok, reason: o.split.after.repair.reason, sites: o.split.after.rounds.map(roundJson) } : null },
  };
  const sendmove = o.sendmove && {
    ok: o.sendmove.ok,
    reason: o.sendmove.reason,
    moved: o.sendmove.moved,
    write: o.sendmove.write,
    then: o.sendmove.then,
    checks: o.sendmove.checks,
    back: o.sendmove.back,
    edit: o.sendmove.edit,
    after: o.sendmove.after && { verdict: o.sendmove.after.verdict, repair: o.sendmove.after.repair ? { ok: o.sendmove.after.repair.ok, reason: o.sendmove.after.repair.reason, sites: o.sendmove.after.rounds.map(roundJson) } : null },
  };
  const staticize = o.staticize && {
    ok: o.staticize.ok,
    reason: o.staticize.reason,
    then: o.staticize.then,
    calls: o.staticize.calls,
    helpers: o.staticize.helpers,
    checks: o.staticize.checks,
    edit: o.staticize.edit && { file: o.staticize.edit.file, contract: o.staticize.edit.contract, fnName: o.staticize.edit.fnName, fnId: o.staticize.edit.fnId, contractId: o.staticize.edit.contractId, calls: o.staticize.edit.calls },
    after: o.staticize.after && {
      verdict: o.staticize.after.verdict,
      repair: o.staticize.after.repair ? { ok: o.staticize.after.repair.ok, reason: o.staticize.after.repair.reason, sites: o.staticize.after.rounds.map(roundJson) } : null,
      ...backJson(o.staticize.after),
    },
  };
  const calleesplit = o.calleesplit && {
    ok: o.calleesplit.ok,
    reason: o.calleesplit.reason,
    callee: o.calleesplit.callee,
    call: o.calleesplit.call,
    helpers: o.calleesplit.helpers,
    then: o.calleesplit.then,
    checks: o.calleesplit.checks,
    edit: o.calleesplit.edit,
    after: o.calleesplit.after && { verdict: o.calleesplit.after.verdict, repair: o.calleesplit.after.repair ? { ok: o.calleesplit.after.repair.ok, reason: o.calleesplit.after.repair.reason, sites: o.calleesplit.after.rounds.map(roundJson) } : null },
  };
  const inline = o.inline && {
    ok: o.inline.ok,
    reason: o.inline.reason,
    callee: o.inline.callee,
    call: o.inline.call,
    calls: o.inline.calls,
    renamed: o.inline.renamed,
    baseSplits: o.inline.baseSplits,
    ifSplits: o.inline.ifSplits,
    then: o.inline.then,
    checks: o.inline.checks,
    edit: o.inline.edit,
    after: o.inline.after && { verdict: o.inline.after.verdict, repair: o.inline.after.repair ? { ok: o.inline.after.repair.ok, reason: o.inline.after.repair.reason, sites: o.inline.after.rounds.map(roundJson) } : null },
  };
  const p = o.repairPlan;
  return {
    verdict: o.verdict,
    plan: o.plan,
    planNote: o.planNote,
    residual: o.residual,
    t4,
    bal,
    split,
    ...(sendmove ? { sendmove } : {}),
    ...(staticize ? { staticize } : {}),
    ...(calleesplit ? { calleesplit } : {}),
    ...(inline ? { inline } : {}),
    steps: o.steps ?? [],
    final: o.final ?? null,
    classes: o.classes ?? null,
    repair: {
      ok: o.repair?.ok ?? false,
      reason: o.repair?.reason ?? null,
      expand: o.repair?.expand ?? null,
      prefetch: o.repair?.prefetch ?? null,
      sites: o.rounds.map(roundJson),
      unmasked: o.unmasked?.map(roundJson) ?? null,
      conds: o.repair?.conds ?? [],
      reads: o.repair?.saves ?? [],
      saves: p?.saves ?? [],
      condSaves: p?.condSaves ?? [],
      snaps: p?.snaps ?? [],
      hoists: p?.hoists ?? [],
      restores: p?.restores ?? [],
      reeval: p?.reeval ?? false,
    },
  };
}

export function renderMoveMermaid(name: string, fn: IrFunction, o: MoveOutcome): string {
  const L = ["flowchart LR", `  %% ${name}: 移動判定 ${outcomeText(o)}`];
  const styles: string[] = [];
  const cls: Record<string, string[]> = { g: [], eff: [], mv: [] };
  let edgeNo = 0;
  o.rounds.forEach((r, k) => {
    const nid = (id: string) => mid(`r${k + 1}_${id}`);
    const unit = new Map(r.units.map((u) => [u.id, u]));
    L.push(`  subgraph R${k + 1}["${esc(`差し込み先 ${k + 1}: ${VERDICT_TEXT[r.verdict]}${r.reason ? `（${r.reason}）` : ""}`)}"]`);
    for (const u of r.units) {
      const role = u.id === r.g ? " · g" : r.mStar.includes(u.id) ? " · M*" : r.eAfter.includes(u.id) ? " · E_after" : "";
      L.push(`    ${nid(u.id)}["${esc(`${u.id}${role}`)}<br/>${esc(`${u.kind}${unitAt(fn, unit.get(u.id))}`)}"]`);
    }
    const wit = new Set<string>();
    for (const e of r.effects) for (let j = 1; j < (e.witness?.length ?? 0); j++) wit.add(`${e.witness![j - 1]}→${e.witness![j]}`);
    for (const e of r.edges) {
      const text = esc(labelsText(e) + (e.removedByA2 ? "（A2 で消去）" : ""));
      L.push(`    ${nid(e.from)} ${e.removedByA2 ? "-.->" : "-->"}|"${text}"| ${nid(e.to)}`);
      if (wit.has(`${e.from}→${e.to}`)) styles.push(`  linkStyle ${edgeNo} stroke:#c0392b,stroke-width:2px`);
      edgeNo++;
    }
    L.push("  end");
    if (r.g) cls.g!.push(nid(r.g));
    cls.eff!.push(...r.eAfter.filter((id) => !r.mStar.includes(id)).map(nid));
    cls.mv!.push(...r.mStar.map(nid));
  });
  L.push(...styles);
  L.push(
    "  classDef g fill:#e3ecf8,stroke:#1d5db0,color:#000",
    "  classDef eff fill:#f7eadb,stroke:#9a5410,color:#000",
    "  classDef mv fill:#dff1e6,stroke:#1f7a48,color:#000",
  );
  for (const [c, ids] of Object.entries(cls)) if (ids.length > 0) L.push(`  class ${ids.join(",")} ${c}`);
  return L.join("\n");
}
