import type { SolNode } from "./frontend/solc_ast.ts";
import { child, isNode, nodesOf, parseSrc, str, typeString, walk } from "./frontend/solc_ast.ts";
import { runStandardJson } from "./frontend/solc.ts";
import { helperName, helperSource, VIEW_TYPES, viewHelperOf } from "./frontend/view_helper.ts";
import type { ViewHelperSpec } from "./frontend/view_helper.ts";
import type { IrNode, NodeId } from "./ir/types.ts";
import type { Classes } from "./dep/classify.ts";
import type { StaticEdit } from "./emit/static_ast.ts";
import { keccak256 } from "./equiv/stub.ts";
import { analyzeCompiled } from "./pipeline.ts";
import type { ContractAnalysis, FileAnalysis } from "./pipeline.ts";
import { planFrom, violationOf } from "./move.ts";
import type { MoveOptions, MoveOutcome, RoundIr, Verdict } from "./move.ts";
import { TMP } from "./repair/sites.ts";
import { inlineSources } from "./t4.ts";
import { Refuse, refuse, textOf } from "./t1.ts";
import type { Ctx } from "./t1.ts";
import { VERDICT_TEXT } from "./render.ts";

export interface StaticResult {
  ok: boolean;
  reason: string | null;
  then: Verdict | null;
  calls: { line: number | null; text: string; helper: string }[];
  helpers: string[];
  checks: string[];
  edit: StaticEdit | null;
  after: MoveOutcome | null;
}

type Progress = Omit<StaticResult, "ok" | "reason" | "edit">;

const DONE: Verdict[] = ["T0", "T1", "T2", "T3", "T6"];
const DONE_TEXT: Partial<Record<Verdict, string>> = { T0: "T0", T1: "T1（読みの退避）", T2: "T2（退避・復元）", T3: "T3（前へ出す）", T6: "T6（ループの分割）" };

const VERSIONS = new Set(["0.4.24", "0.4.25", "0.4.26"]);

export function planStatic(a: FileAnalysis, c: ContractAnalysis, ir: RoundIr, classes: Classes, reason: string | null, opts: MoveOptions): StaticResult | null {
  if (!reason || !reason.startsWith("条件 2")) return null;
  const v = a.compiled.solc.version;
  if (v[0] !== 0 || v[1] >= 5) return null;
  const st: Progress = { then: null, calls: [], helpers: [], checks: [], after: null };
  try {
    const edit = build(a, c, ir, classes, opts, st);
    if (!edit) return null;
    return { ok: true, reason: null, ...st, edit };
  } catch (e) {
    if (!(e instanceof Refuse)) throw e;
    return { ok: false, reason: e.message, ...st, edit: null };
  }
}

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

const isOption = (n: SolNode | null): boolean => {
  const ex = n?.nodeType === "FunctionCall" ? child(n, "expression") : null;
  return ex?.nodeType === "MemberAccess" && (ex.memberName === "value" || ex.memberName === "gas") && String((child(ex, "expression")?.typeDescriptions as { typeIdentifier?: string } | undefined)?.typeIdentifier ?? "").startsWith("t_function");
};

interface ExtCall {
  node: SolNode;
  member: SolNode;
  base: SolNode;
  name: string;
  type: string;
  options: boolean;
}
function extCallOf(n: SolNode): ExtCall | null {
  if (n.nodeType !== "FunctionCall" || str(n, "kind") !== "functionCall" || isOption(n)) return null;
  let x = child(n, "expression");
  let options = false;
  while (x && isOption(x)) {
    options = true;
    x = child(child(x, "expression")!, "expression");
  }
  if (x?.nodeType !== "MemberAccess") return null;
  const base = child(x, "expression");
  if (!base || !typeString(base).startsWith("contract ")) return null;
  if (base.nodeType === "Identifier" && (base.name === "this" || base.name === "super")) return null;
  const type = typeString(x);
  if (!/ external/.test(type) || !type.startsWith("function (")) return null;
  return { node: n, member: x, base, name: str(x, "memberName"), type, options };
}

function sigOfType(t: string): { view: boolean; params: string[]; rets: string[] } | null {
  const m = /^function \(([^)]*)\)((?: \w+)*) external(?: returns \(([^)]*)\))?$/.exec(t);
  if (!m) return null;
  const abi = (x: string) => (x.startsWith("contract ") ? "address" : x);
  const list = (s: string | undefined) => (s ? s.split(",").map((x) => abi(x.trim())).filter(Boolean) : []);
  const mods = (m[2] ?? "").trim().split(/\s+/);
  return { view: mods.includes("view") || mods.includes("pure") || mods.includes("constant"), params: list(m[1]), rets: list(m[3]) };
}

const selectorOf = (sig: string): string => Buffer.from(keccak256(Buffer.from(sig, "utf8")).slice(0, 4)).toString("hex");

function build(a: FileAnalysis, c: ContractAnalysis, ir: RoundIr, classes: Classes, opts: MoveOptions, st: Progress): StaticEdit | null {
  const fn = ir.fn;
  const byIr = new Map<NodeId, IrNode>(fn.nodes.map((n) => [n.id, n]));
  const srcOf = (id: NodeId): IrNode["src"] => {
    const n = byIr.get(id);
    if (n?.src && n.src.astId >= 0) return n.src;
    const base = byIr.get(id.replace(TMP, ""));
    return base?.src && base.src.astId >= 0 ? base.src : null;
  };

  const sources = new Set<NodeId>();
  for (const p of classes.pairs) {
    if (p.use !== "value") continue;
    const later = p.why ? /^後ろの呼び出し (\S+) の結果に依存/.exec(p.why) : null;
    sources.add(later ? later[1]! : p.g);
  }
  if (sources.size === 0) return null;
  const calls: ExtCall[] = [];
  let file: string | null = null;
  let ctx: Ctx | null = null;
  let fnDef: SolNode | null = null;
  for (const id of sources) {
    const s = srcOf(id);
    if (!s) return null;
    const cx = ctxOf(a, s.file);
    if (!cx || (file !== null && file !== s.file)) return null;
    file = s.file;
    ctx = cx;
    const found: ExtCall[] = [];
    let other = false;
    for (const n of cx.byId.values()) {
      if (n.nodeType !== "FunctionCall" || typeof n.src !== "string") continue;
      const r = parseSrc(n.src);
      if (r.start < s.start || r.start + r.len > s.start + s.len) continue;
      const ec = extCallOf(n);
      if (ec) {
        const sig = sigOfType(ec.type);
        if (!sig?.view) other = true;
        else found.push(ec);
        continue;
      }
      const ex = child(n, "expression");
      if (str(n, "kind") === "functionCall" && ex && !isOption(n) && /external/.test(typeString(ex)) && !extCallOf(n)) other = true;
      if (ex?.nodeType === "MemberAccess" && ["call", "send", "transfer", "delegatecall", "callcode"].includes(str(ex, "memberName")) && typeString(child(ex, "expression")).startsWith("address")) other = true;
    }
    if (other || found.length === 0) return null;
    for (const f of found) {
      let p: SolNode | undefined = f.node;
      while (p && p.nodeType !== "FunctionDefinition" && p.nodeType !== "ModifierDefinition") p = cx.parent.get(p.id);
      if (!p || p.nodeType !== "FunctionDefinition") return null;
      if (fnDef && fnDef.id !== p.id) return null;
      fnDef = p;
      if (!calls.some((x) => x.node.id === f.node.id)) calls.push(f);
    }
  }
  if (!file || !ctx || !fnDef || calls.length === 0) return null;
  calls.sort((x, y) => parseSrc(x.node.src as string).start - parseSrc(y.node.src as string).start);

  const text = (n: SolNode) => textOf(ctx!, n).replace(/\s+/g, " ").trim();
  const at = (n: SolNode) => {
    const l = a.locate(n.id);
    return l ? `（${l.file}:${l.line}）` : "";
  };
  const short = (s: string) => (s.length > 70 ? `${s.slice(0, 67)}…` : s);
  const say = (n: SolNode) => `\`${short(text(n))}\`${at(n)}`;

  const vs = a.compiled.solc.version.join(".");
  if (!VERSIONS.has(vs)) {
    refuse(`${say(calls[0]!.node)}を STATICCALL で呼ぶ関数に書き換えない — solc ${vs} では、元の呼び出しと同じ確かめ（呼び先のコードの有無・失敗の転送・戻りデータの長さ）を書く形を確かめていない（0.4.24〜0.4.26 だけ）`);
  }
  const specs = new Map<string, ViewHelperSpec>();
  const edits: StaticEdit["calls"] = [];
  for (const k of calls) {
    if (k.options) refuse(`${say(k.node)}は \`.gas(..)\`・\`.value(..)\` が付いているので、STATICCALL で呼ぶ関数に書き換えない`);
    let effect: SolNode | null = null;
    walk(k.base, (n) => {
      if (effect) return;
      if ((n.nodeType === "FunctionCall" && str(n, "kind") === "functionCall") || n.nodeType === "Assignment" || (n.nodeType === "UnaryOperation" && ["++", "--", "delete"].includes(str(n, "operator")))) effect = n;
    });
    if (effect) refuse(`${say(k.node)}は、呼び先の式 \`${short(text(k.base))}\` が ${say(effect)}を含むので、STATICCALL で呼ぶ関数に書き換えない（呼び先の式は、変数・型の変換だけ）`);
    const sig = sigOfType(k.type)!;
    const bad = [...sig.params, ...sig.rets].find((t) => !VIEW_TYPES.has(t));
    if (bad) refuse(`${say(k.node)}は ${bad} を${sig.rets.includes(bad) ? "返す" : "引数に取る"}ので、STATICCALL で呼ぶ関数に書き換えない（uint256・int256・bytes32・address・契約型だけ）`);
    if (sig.rets.length !== 1) refuse(`${say(k.node)}は戻り値が ${sig.rets.length} つなので、STATICCALL で呼ぶ関数に書き換えない（1 つだけ）`);
    const selector = selectorOf(`${k.name}(${sig.params.join(",")})`);
    const name = helperName(selector, k.name);
    const spec: ViewHelperSpec = { name, fn: k.name, selector, params: sig.params, ret: sig.rets[0]! };
    const prev = specs.get(name);
    if (prev && JSON.stringify(prev) !== JSON.stringify(spec)) refuse(`${say(k.node)}と同じセレクタで、引数・戻り値の型の違う呼び出しがある`);
    specs.set(name, spec);
    edits.push({ callId: k.node.id, helper: name });
  }
  const source = ctx.buf.toString("utf8");
  for (const name of specs.keys()) {
    if (new RegExp(`(?<![A-Za-z0-9_$])${name}(?![A-Za-z0-9_$])`).test(source)) {
      const own = [...ctx.byId.values()].find((n) => n.nodeType === "FunctionDefinition" && n.name === name);
      if (!own || !viewHelperOf(own)) refuse(`足す関数の名前 \`${name}\` が、ソースに既にある`);
    }
  }

  const tpl = `pragma solidity ${vs};\ncontract __ceiTemplate {\n${[...specs.values()].map(helperSource).join("")}}\n`;
  const out = runStandardJson(a.compiled.solc, { "__ceiTemplate.sol": tpl }, { "*": { "": ["ast"] } });
  const tAst = out.sources?.["__ceiTemplate.sol"]?.ast;
  if (!tAst) refuse(`STATICCALL で呼ぶ関数の雛形を solc ${vs} でコンパイルできない（${out.errorTexts.join(" / ").slice(0, 300)}）`);
  const helpers: StaticEdit["helpers"] = [];
  walk(tAst!, (n) => {
    if (n.nodeType !== "FunctionDefinition") return;
    const sp = viewHelperOf(n);
    if (sp && specs.has(sp.name)) helpers.push({ name: sp.name, node: n });
  });
  if (helpers.length !== specs.size) refuse("STATICCALL で呼ぶ関数の雛形が、見分ける形と食い違う（CeiMend の内部の不整合）");

  let owner: SolNode | undefined = fnDef;
  while (owner && owner.nodeType !== "ContractDefinition") owner = ctx.parent.get(owner.id);
  if (!owner) refuse("呼び出しのある関数を定義した契約が見つからない");
  const contract = c.front.def.name;
  const edit: StaticEdit = { file, contract, fnName: fn.name, fnId: fnDef.id, contractId: owner!.id, calls: edits, helpers };
  st.calls = calls.map((k, i) => ({ line: a.locate(k.node.id)?.line ?? null, text: text(k.node), helper: edits[i]!.helper }));
  st.helpers = [...specs.keys()];
  st.checks.push(
    `書き込みが戻り値を使う ${calls.map((k) => say(k.node)).join("・")}を、STATICCALL で呼ぶ関数（${[...specs.keys()].map((x) => `\`${x}\``).join("・")}）の呼び出しに書き換えた。` +
      "呼び先が view を守る限り元の呼び出しと同じに動き、呼び先が状態を書く（入り直して書くことを含む）と、その呼び出しが失敗して revert する（元のソースは続く）",
  );

  const p = inlineSources(a.compiled, [], a.locate, [], [], [], [edit]);
  if (typeof p === "string") refuse(p);
  const comp = (p as Exclude<typeof p, string>).comp;
  const a2 = analyzeCompiled(comp, { norm: a.norm, assumptions: c.unit.assumptions, contract });
  const c2 = a2.contracts.find((x) => x.front.def.name === contract);
  const fn2 = c2?.unit.functions.find((f) => f.name === fn.name);
  const built = fn2 && c2!.built.get(fn2.name);
  if (!c2 || !fn2 || !built) return refuse(`STATICCALL で呼ぶ関数に書き換えたソースで、関数 \`${fn.name}\` を解析できない`);
  const r2: RoundIr = { unit: c2.unit, fn: fn2, built };
  const w = violationOf(r2);
  if (!w) {
    st.then = null;
    st.checks.push("書き換えただけで CEI の違反が無くなった（並べ替えは要らない）");
    return edit;
  }
  const o2 = planFrom(a2, c2, r2, w, { ...opts, noT4: true, noBal: true, noStatic: true, depth: (opts.depth ?? 0) + 1 });
  st.after = o2;
  st.then = o2.verdict;
  if (!DONE.includes(o2.verdict)) {
    const why = o2.repair?.reason ?? o2.rounds.at(-1)?.reason ?? null;
    const sp = o2.split && !o2.split.ok && o2.split.reason ? `。ループの分割も試した（位置は書き換えたソースのもの）: ${o2.split.reason}` : "";
    refuse(`STATICCALL で呼ぶ関数に書き換えた後も、書き込みを外部呼び出しの前へ動かせない（書き換えたソースでの判定: ${VERDICT_TEXT[o2.verdict]}${why ? `。${why}` : ""}${sp}）`);
  }
  st.checks.push(`書き換えたソースで直した: ${DONE_TEXT[o2.verdict] ?? VERDICT_TEXT[o2.verdict]}`);
  return edit;
}
