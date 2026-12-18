import { checkD1 } from "./d1.ts";
import { attachComments } from "./emit/comments.ts";
import { printSolidity } from "./emit/print.ts";
import { applyT4, named } from "./emit/t4_ast.ts";
import type { Locate, T4Applied, T4Edit } from "./emit/t4_ast.ts";
import { applyBal } from "./emit/bal_ast.ts";
import type { BalEdit } from "./emit/bal_ast.ts";
import { applySplit } from "./emit/split_ast.ts";
import type { SplitEdit } from "./emit/split_ast.ts";
import { applySendMove } from "./emit/sendmove_ast.ts";
import type { SendMoveEdit } from "./emit/sendmove_ast.ts";
import { applyStatic } from "./emit/static_ast.ts";
import type { StaticEdit } from "./emit/static_ast.ts";
import { applyCalleeSplit } from "./emit/calleesplit_ast.ts";
import type { CalleeSplitEdit } from "./emit/calleesplit_ast.ts";
import { applyInline } from "./emit/inline_ast.ts";
import type { InlineEdit } from "./emit/inline_ast.ts";
import { CompileError, recompile, showVersion } from "./frontend/solc.ts";
import type { Compiled } from "./frontend/solc.ts";
import type { SolNode } from "./frontend/solc_ast.ts";
import { child, indexById, isNode, nodesOf, parseSrc, str, typeString, walk } from "./frontend/solc_ast.ts";
import { sigOf, superTargetIn } from "./frontend/to_surface.ts";
import { VERDICT_TEXT } from "./render.ts";
import { summarize, summaryAt } from "./ir/summary.ts";
import type { IrFunction, IrNode, NodeId } from "./ir/types.ts";
import { analyzeCompiled } from "./pipeline.ts";
import type { ContractAnalysis, FileAnalysis } from "./pipeline.ts";
import { planFrom, violationOf } from "./move.ts";
import type { MoveOptions, MoveOutcome, RoundIr, Verdict } from "./move.ts";
import { Refuse, refuse } from "./t1.ts";
import { ToolError } from "./errors.ts";

export interface T4Result {
  ok: boolean;
  reason: string | null;
  inlined: string[];
  kept: string[];
  then: Verdict | null;
  pinned: string[];
  unpinned: string[];
  checks: string[];
  edit: T4Edit | null;
  after: MoveOutcome | null;
}

type Progress = Omit<T4Result, "ok" | "reason" | "edit">;

const DONE: Verdict[] = ["T0", "T1", "T2", "T3", "T6"];
const TMP = /\$(?:t|sc)\d+$/;

export function modifierOf(fn: IrFunction, id: string | null): string | null {
  const p = `${fn.name}$`;
  if (!id || !id.startsWith(p)) return null;
  const m = id.slice(p.length).split("$")[0]!;
  return fn.expandedModifiers.includes(m) ? m : null;
}

export function planT4(a: FileAnalysis, c: ContractAnalysis, fn: IrFunction, g: NodeId | null, opts: MoveOptions): T4Result | null {
  if (g !== null && !modifierOf(fn, g)) return null;
  if (g === null && !fn.nodes.some((n) => n.gen === "modifier" && n.roles.has("Effect") && modifierOf(fn, n.id))) return null;
  const st: Progress = { inlined: [], kept: [], then: null, pinned: [], unpinned: [], checks: [], after: null };
  try {
    const edit = build(a, c, fn, g, opts, st);
    if (!edit) return null;
    return { ok: true, reason: null, ...st, edit };
  } catch (e) {
    if (!(e instanceof Refuse)) throw e;
    return { ok: false, reason: e.message, ...st, edit: null };
  }
}

export function findFunction(comp: Compiled, contract: string, fnName: string, show?: { fn: string; contract: string }): { file: string; node: SolNode } {
  const hits: { file: string; node: SolNode }[] = [];
  const isCtor = (x: SolNode) => x.kind === "constructor" || x.isConstructor === true;
  for (const sf of comp.sources) {
    walk(sf.ast, (n) => {
      if (n.nodeType !== "ContractDefinition" || n.name !== contract) return;
      for (const x of nodesOf(n, "nodes")) {
        if (x.nodeType === "FunctionDefinition" && (fnName === "constructor" ? isCtor(x) : x.name === fnName && !isCtor(x))) hits.push({ file: sf.name, node: x });
      }
    });
  }
  const f = show?.fn ?? `\`${fnName}\``;
  const k = show?.contract ?? `\`${contract}\``;
  if (hits.length === 0 && fnName.startsWith("<super "))
    refuse(`関数 ${f}は、契約 ${k}が super（か契約の名前）で呼ぶ基底の契約の関数で、契約 ${k}の中に書かれていない。modifier の書き写しは、関数を書いた契約で行う`);
  if (hits.length === 0) refuse(`関数 ${f}は契約 ${k}の中に書かれていない（基底の契約から受け継いだ関数）。modifier の書き写しは、関数を書いた契約で行う`);
  if (hits.length > 1) refuse(`契約 ${k}に同じ名前の関数 ${f}が 2 つ以上あり（多重定義）、どれに書き写すかを決められない`);
  return hits[0]!;
}

const stmtsOf = (block: unknown): SolNode[] => (isNode(block) && Array.isArray(block.statements) ? (block.statements as unknown[]).filter(isNode) : []);

const namer = (locate: Locate) => {
  const seen = new Set<string>();
  return (name: string, astId?: number | null): string => {
    if (seen.has(name)) return `\`${name}\``;
    seen.add(name);
    return named(locate, name, astId);
  };
};

const linOf = (cd: SolNode, byId: Map<number, SolNode>): SolNode[] =>
  (Array.isArray(cd.linearizedBaseContracts) ? (cd.linearizedBaseContracts as unknown[]) : []).flatMap((id) => {
    const b = typeof id === "number" ? byId.get(id) : undefined;
    return b?.nodeType === "ContractDefinition" ? [b] : [];
  });

const contractIdOf = (comp: Compiled, fnId: number): number | undefined => {
  let out: number | undefined;
  for (const sf of comp.sources) {
    walk(sf.ast, (n) => {
      if (n.nodeType === "ContractDefinition" && nodesOf(n, "nodes").some((x) => x.id === fnId)) out = n.id;
    });
  }
  return out;
};

function guardVarOf(def: SolNode, byId: Map<number, SolNode>): number | null {
  const ss = stmtsOf(def.body);
  const at = ss.findIndex((x) => x.nodeType === "PlaceholderStatement");
  if (at < 0 || ss.length - at - 1 !== 1 || at < 1) return null;
  const setOf = (x: SolNode, value: "true" | "false"): number | null => {
    const e = x.nodeType === "ExpressionStatement" ? child(x, "expression") : null;
    if (e?.nodeType !== "Assignment" || str(e, "operator") !== "=") return null;
    const l = child(e, "leftHandSide");
    const r = child(e, "rightHandSide");
    if (l?.nodeType !== "Identifier" || r?.nodeType !== "Literal" || str(r, "value") !== value) return null;
    const d = typeof l.referencedDeclaration === "number" ? byId.get(l.referencedDeclaration) : undefined;
    return d?.nodeType === "VariableDeclaration" && d.stateVariable === true && typeString(d) === "bool" ? d.id : null;
  };
  const X = setOf(ss[at + 1]!, "false");
  if (X === null) return null;
  let sets = 0;
  for (const x of ss.slice(0, at)) {
    if (setOf(x, "true") === X) {
      sets++;
      continue;
    }
    const e = x.nodeType === "ExpressionStatement" ? child(x, "expression") : null;
    const f = e?.nodeType === "FunctionCall" ? child(e, "expression") : null;
    if (f?.nodeType !== "Identifier" || (str(f, "name") !== "require" && str(f, "name") !== "assert")) return null;
    let ok = true;
    for (const arg of nodesOf(e!, "arguments")) {
      walk(arg, (n) => {
        if (n.nodeType === "Identifier" && n.referencedDeclaration !== X) ok = false;
        if (n.nodeType === "FunctionCall" || n.nodeType === "MemberAccess" || n.nodeType === "IndexAccess") ok = false;
      });
    }
    if (!ok) return null;
  }
  return sets === 1 ? X : null;
}

const isValueParam = (q: SolNode) => str(q, "storageLocation") === "default" && /^(address( payable)?|bool|u?int\d*|bytes\d+|enum .+|contract .+)$/.test(typeString(q));

function build(a: FileAnalysis, c: ContractAnalysis, fn: IrFunction, g: string | null, opts: MoveOptions, st: Progress): T4Edit | null {
  const { checks } = st;
  const contract = c.front.def.name;
  const v = a.compiled.solc.version;
  const say = () => namer(a.locate);
  const n0 = say();
  const fnShown = n0(fn.name, c.front.fns.find((m) => m.name === fn.name)?.astId);
  const { file, node: fnNode } = findFunction(a.compiled, contract, fn.name, { fn: fnShown, contract: n0(contract, c.front.astId) });
  if (fnNode.isConstructor === true || fnNode.kind === "constructor") {
    refuse("コンストラクタには書き写さない（基底の契約のコンストラクタを呼ぶ順と modifier の順が絡み、書き写すと実行の順が変わりうる）");
  }
  const byId = indexById(a.compiled.sources.map((s) => s.ast));
  const fileOfId = new Map<number, string>();
  for (const sf of a.compiled.sources) walk(sf.ast, (n) => void fileOfId.set(n.id, sf.name));

  const header = nodesOf(fnNode, "modifiers").map((inv) => {
    const name = str(child(inv, "modifierName") ?? inv, "name");
    const ref = child(inv, "modifierName")?.referencedDeclaration;
    const def = typeof ref === "number" ? byId.get(ref) : undefined;
    return { inv, name, def: def?.nodeType === "ModifierDefinition" ? def : null };
  });
  const mod = (name: string, ns = say()) => ns(name, header.find((h) => h.name === name)?.def?.id);
  const names = header.map((h) => h.name);
  const twice = names.find((x, i) => names.indexOf(x) !== i);
  if (twice) refuse(`関数に同じ modifier ${mod(twice)}が 2 回付いていて、書き写す modifier を 1 つに決められない`);
  const split = (def: SolNode) => {
    const ss = stmtsOf(def.body);
    const at = ss.findIndex((s) => s.nodeType === "PlaceholderStatement");
    return { ss, at };
  };

  const byNode = new Map(fn.nodes.map((n) => [n.id, n]));
  const sideOf = (n: IrNode): { mod: string; pre: boolean } | null => {
    const m = modifierOf(fn, n.id);
    if (!m) return null;
    const base = byNode.get(n.id.replace(TMP, "").replace(/\$cond$/, "")) ?? n;
    const h = header.find((x) => x.name === m);
    if (!h?.def) return null;
    const src = base.src;
    if (!src || src.astId < 0) return refuse(`modifier ${mod(m)}の中の文（CeiMend の内部の番号 ${n.id}）が、ソースのどこにあるか分からない`);
    const { ss, at } = split(h.def);
    const i = ss.findIndex((s) => {
      const p = parseSrc(s.src);
      return p.start <= src.start && src.start < p.start + p.len;
    });
    if (at < 0) {
      return refuse(`modifier ${mod(m)}の \`_;\`（関数の本体が実行される位置）が if やループの中にあり、書き写せない（関数の本体が条件つきで、または何回も実行される形になる）`);
    }
    if (i < 0) return refuse(`modifier ${mod(m)}の中の文（CeiMend の内部の番号 ${n.id}）が、modifier の本体のどの文に含まれるか分からない`);
    return { mod: m, pre: i < at };
  };
  if (g !== null) {
    const gNode = byNode.get(g);
    const gSide = gNode ? sideOf(gNode) : null;
    if (!gSide) refuse(`違反の起点の外部呼び出し（CeiMend の内部の番号 ${g}）が、どの modifier の中にあるか分からない`);
    if (!gSide!.pre) {
      refuse(`違反の起点の外部呼び出しが、modifier ${mod(gSide!.mod)}の \`_;\` の後ろ（関数の本体より後に実行される所）にある。書き写しは \`_;\` より前の外部呼び出しだけを扱う`);
    }
  }
  const sums = summarize(c.unit);
  const calleeInteraction = (n: IrNode) => {
    const d = summaryAt(sums, n)?.delta.q0;
    return d === "q1" || d === "q2";
  };
  const preMods = new Set<string>();
  for (const n of fn.nodes) {
    if (!n.roles.has("Interaction") && !calleeInteraction(n)) continue;
    const s = sideOf(n);
    if (s?.pre) preMods.add(s.mod);
  }
  const calls = fn.nodes.filter((n) => n.roles.has("Interaction") || calleeInteraction(n)).map((n) => n.id);
  const afterCall = new Set<string>();
  for (const stack = [...calls]; stack.length > 0; ) {
    const x = stack.pop()!;
    for (const y of fn.succ[x] ?? []) {
      if (afterCall.has(y)) continue;
      afterCall.add(y);
      stack.push(y);
    }
  }
  const guardMods = new Set<string>();
  for (const n of fn.nodes) {
    if (n.gen !== "modifier" || !n.roles.has("Effect") || !afterCall.has(n.id)) continue;
    const m = modifierOf(fn, n.id);
    const h = m ? header.find((x) => x.name === m) : undefined;
    if (!m || !h?.def || guardVarOf(h.def, byId) === null) continue;
    const side = sideOf(n);
    if (side && !side.pre) guardMods.add(m);
  }
  if (g === null && guardMods.size === 0) return null;
  const k = header.findIndex((h) => preMods.has(h.name) || guardMods.has(h.name));
  if (k < 0) refuse("modifier の中の外部呼び出し処理が見つからない");
  const inline = header.slice(k);
  st.inlined = inline.map((h) => h.name);
  st.kept = header.slice(0, k).map((h) => h.name);
  {
    const ns = say();
    const outer = mod(header[k]!.name, ns);
    const all = inline.map((h) => mod(h.name, ns)).join("・");
    const kept = header.slice(0, k).map((h) => mod(h.name, ns)).join("・");
    const why = preMods.has(header[k]!.name) ? "`_;` より前で外部呼び出しをする" : "再入ガードの形で、`_;` の後ろのロック解除が外部呼び出しの後ろで実行される";
    checks.push(`書き写す modifier: 関数に付いた modifier のうち、${why}いちばん外側の ${outer}から内側すべて（${all}）${kept ? `。外側の ${kept}は書き写さずに残す` : ""}`);
  }

  const fnBody = isNode(fnNode.body) ? (fnNode.body as SolNode) : null;
  if (!fnBody) refuse(`関数 ${say()(fn.name, fnNode.id)}に本体（\`{ … }\`）が無い`);
  const has = (root: SolNode | null, type: string) => {
    let hit = false;
    if (root) walk(root, (n) => void (hit ||= n.nodeType === type));
    return hit;
  };
  const decls = (root: SolNode | null): { name: string; id: number }[] => {
    const out: { name: string; id: number }[] = [];
    if (root) walk(root, (n) => void (n.nodeType === "VariableDeclaration" && str(n, "name") && out.push({ name: str(n, "name"), id: n.id })));
    return out;
  };
  let anyPost = false;
  const taken = new Map<string, { what: "関数" | "modifier"; name: string; id: number }>();
  for (const x of [...decls(child(fnNode, "parameters")), ...decls(child(fnNode, "returnParameters")), ...decls(fnBody)]) {
    taken.set(x.name, { what: "関数", name: fn.name, id: fnNode.id });
  }
  const contractsAll: SolNode[] = [];
  for (const sf of a.compiled.sources) walk(sf.ast, (n) => void (n.nodeType === "ContractDefinition" && contractsAll.push(n)));
  const ownerOf = (d: SolNode) => contractsAll.find((cd) => nodesOf(cd, "nodes").some((x) => x.id === d.id)) ?? null;
  const C = ownerOf(fnNode);
  const heirs = C ? contractsAll.filter((d) => linOf(d, byId).some((b) => b.id === C.id)) : [];
  const supers: NonNullable<T4Edit["supers"]> = [];
  const superChecks: string[] = [];
  const argNames = new Map<number, { param: number; name: string }[]>();
  for (const h of inline) {
    if (!h.def) {
      const at = a.locate(h.inv.id);
      refuse(`関数に付いた \`${h.name}(…)\`${at ? `（付けている所 ${at.file}:${at.line}）の` : " の"} modifier の定義が見つからない`);
    }
    const def = h.def!;
    if (fileOfId.get(def.id) !== file) refuse(`modifier ${mod(h.name)}は関数と別のファイルに書かれている。書き写しは、同じファイルの中でだけ行う`);
    const args = Array.isArray(h.inv.arguments) ? (h.inv.arguments as unknown[]).filter(isNode) : [];
    const params = nodesOf(child(def, "parameters") ?? def, "parameters");
    if (args.length !== params.length) refuse(`modifier ${mod(h.name)}に渡した値の数（${args.length}）が、引数の数（${params.length}）と合わない`);
    const refParam = params.find((q) => !isValueParam(q));
    if (refParam) {
      const ns = say();
      refuse(`modifier ${mod(h.name, ns)}は、値でない引数 ${ns(str(refParam, "name"), refParam.id)}（配列・struct・文字列）を受け取る。引数を受け取る modifier の書き写しは、値の引数だけを扱う`);
    }
    argNames.set(h.def!.id, params.map((q) => ({ param: q.id, name: str(q, "name") })));
    if (def.virtual === true || (def.overrides !== undefined && def.overrides !== null)) {
      refuse(`modifier ${mod(h.name)}は virtual か override で、派生の契約で定義し直せる。どの定義を書き写すかが継承で変わる`);
    }
    const M = ownerOf(def);
    const body = child(def, "body");
    if (M && C && M.id !== C.id && body) {
      const found: { ident: SolNode; parent: SolNode | null }[] = [];
      walk(body, (n, parent) => {
        if (n.nodeType !== "Identifier" || str(n, "name") !== "super") return;
        const ts = typeString(n);
        if (ts.startsWith("contract super ") || ts.startsWith("type(contract super ")) found.push({ ident: n, parent });
      });
      for (const { ident, parent: ma } of found) {
        const ns = say();
        const mS = mod(h.name, ns);
        if (ma?.nodeType !== "MemberAccess" || child(ma, "expression")?.id !== ident.id) {
          refuse(`modifier ${mS}の中で super を、\`super.関数名(…)\` で関数を呼ぶ形でなく使っているので、書き換え先を決められず、本体へ書き写さない`);
        }
        const f = str(ma!, "memberName");
        const ref = typeof ma!.referencedDeclaration === "number" ? byId.get(ma!.referencedDeclaration) : undefined;
        if (ref?.nodeType !== "FunctionDefinition") refuse(`modifier ${mS}の中の \`super.${f}\` が関数を指していないので、書き換え先を決められず、本体へ書き写さない`);
        const targets = heirs.map((d) => ({ d, t: superTargetIn(linOf(d, byId), M, ref!) }));
        const lost = targets.find((x) => !x.t);
        if (lost) refuse(`modifier ${mS}の中の \`super.${f}(…)\` が呼ぶ関数を、契約 ${ns(str(lost.d, "name"), lost.d.id)}の継承の並びの中に見つけられないので、本体へ書き写さない`);
        if (targets.length === 0) refuse(`modifier ${mS}の中の \`super.${f}(…)\` が呼ぶ関数を、関数 ${ns(fn.name, fnNode.id)}を使う契約の中に見つけられないので、本体へ書き写さない`);
        const T = targets[0]!.t!;
        const B = ownerOf(T);
        const Bn = B ? str(B, "name") : "?";
        const other = targets.find((x) => x.t!.id !== T.id);
        if (other) {
          const B2 = ownerOf(other.t!);
          refuse(
            `modifier ${mS}の中の \`super.${f}(…)\` が呼ぶ関数が、関数 ${ns(fn.name, fnNode.id)}を使う契約によって違う（${ns(str(targets[0]!.d, "name"), targets[0]!.d.id)}では ` +
              `${ns(`${Bn}.${f}`, T.id)}、${ns(str(other.d, "name"), other.d.id)}では ${ns(`${B2 ? str(B2, "name") : "?"}.${f}`, other.t!.id)}）。` +
              "1 つの呼び出しに書き換えられないので、本体へ書き写さない（そのまま書き写すと super の指す先が変わる）",
          );
        }
        if (!B || contractsAll.filter((x) => str(x, "name") === Bn).length !== 1) {
          refuse(`modifier ${mS}の中の \`super.${f}(…)\` が呼ぶ関数の契約の名前 ${ns(Bn, B?.id)}が、ソースの中に 2 つ以上あるので、\`${Bn}.${f}(…)\` と書き換えられず、本体へ書き写さない`);
        }
        supers.push({ ident: ident.id, contract: Bn, contractId: B!.id });
        const who = heirs.map((d) => ns(str(d, "name"), d.id)).join("・");
        superChecks.push(
          `super の書き換え: modifier ${mS}の中の \`super.${f}(…)\` を \`${Bn}.${f}(…)\` にした（関数 ${ns(fn.name, fnNode.id)}を使う契約 ${who}` +
            `${heirs.length > 1 ? "のどれでも" : "で"}、super が呼ぶのは ${ns(`${Bn}.${f}`, T.id)}）`,
        );
      }
    }
    let placeholders = 0;
    walk(def, (n) => void (n.nodeType === "PlaceholderStatement" && placeholders++));
    const { ss, at } = split(def);
    if (placeholders !== 1 || at < 0) {
      refuse(`modifier ${mod(h.name)}の \`_;\` が 1 つでないか、if やループの中にあり、書き写せない（関数の本体が 2 回、または条件つきで実行される形になる）`);
    }
    if (has(body, "Return")) refuse(`modifier ${mod(h.name)}の中に return があり、書き写せない（return で関数の本体を飛ばす形になる）`);
    if (at < ss.length - 1) anyPost = true;
    const seen = new Set<string>();
    for (const x of decls(body)) {
      if (seen.has(x.name)) continue;
      seen.add(x.name);
      const other = taken.get(x.name);
      if (other) {
        const ns = say();
        const otherS = `${other.what === "modifier" ? " modifier" : "関数"} ${ns(other.name, other.id)}`;
        refuse(`書き写すと、局所変数 ${ns(x.name, x.id)}の名前が重なる（modifier ${mod(h.name, ns)}と${otherS}の両方が宣言している）`);
      }
      taken.set(x.name, { what: "modifier", name: h.name, id: def.id });
    }
  }
  if (anyPost && has(fnBody, "Return")) {
    refuse("書き写す modifier に `_;` の後ろの文があり、関数の本体に return がある。今は return の後も `_;` の後ろの文が実行されるが、書き写すと return で飛ばされてしまう");
  }
  checks.push("書き写せない形に当たらない: 引数は値だけ・`_;` は if やループの外に 1 つ・return が無い・局所変数の名前が重ならない");
  checks.push(...superChecks);
  const source = a.compiled.sources.find((sf) => sf.name === file)?.content.toString("utf8") ?? "";
  const inSource = (name: string) => new RegExp(`(?<![A-Za-z0-9_$])${name.replace(/[$]/g, "\\$")}(?![A-Za-z0-9_$])`).test(source);
  const argEdits = new Map<number, { param: number; newName: string }[]>();
  for (const h of inline) {
    const ps = argNames.get(h.def!.id) ?? [];
    if (ps.length === 0) continue;
    argEdits.set(
      h.def!.id,
      ps.map((q) => {
        let name = `${h.name}_${q.name}`;
        for (let i = 2; inSource(name) || taken.has(name); i++) name = `${h.name}_${q.name}${i}`;
        taken.set(name, { what: "modifier", name: h.name, id: h.def!.id });
        return { param: q.param, newName: name };
      }),
    );
    const ns = say();
    checks.push(`引数: modifier ${mod(h.name, ns)}に渡した値は、modifier に入る位置で局所変数（${argEdits.get(h.def!.id)!.map((x) => `\`${x.newName}\``).join("・")}）に置いた（Solidity は modifier の引数を、入る時に 1 回だけ計算する）`);
  }


  const edit: T4Edit = {
    file,
    contract,
    fnName: fn.name,
    fnId: fnNode.id,
    mods: inline.map((h) => ({
      invocation: h.inv.id,
      def: h.def!.id,
      ...(argEdits.has(h.def!.id) ? { args: argEdits.get(h.def!.id)! } : {}),
      ...(guardVarOf(h.def!, byId) !== null ? { free: true } : {}),
    })),
    ...(supers.length > 0 ? { supers } : {}),
  };
  const p = inlineSources(a.compiled, [edit], a.locate);
  if (typeof p === "string") refuse(p);
  const P = p as Inlined;
  st.pinned = P.pinText;
  st.unpinned = P.freeText;
  if (P.freeText.length > 0) {
    const ns = say();
    const who = inline.filter((h) => guardVarOf(h.def!, byId) !== null).map((h) => mod(h.name, ns)).join("・");
    checks.push(
      `再入ガード: modifier ${who}は再入ガードの形（\`_;\` の前で bool の状態変数を検査して true にし、後ろで false に戻す）なので、書き写したロック解除 ` +
        `${P.freeText.map((x) => `\`${x}\``).join("・")}は、外部呼び出しの前へ動かしてよい文として扱う。動かした修復済みソースでは、この関数の外部呼び出しの間、再入ガードがかからない`,
    );
  }
  checks.push(
    `書き写し: modifier の文を関数の本体へ書き写したソースを作り、solc ${showVersion(v)} でコンパイルし直した` +
      `${P.pin.size > 0 ? `。\`_;\` の後ろから来た文 ${P.pin.size} つは動かさない（再入ガードの解除を外部呼び出しの前へ出さないため）` : ""}`,
  );

  const reanalyze = (comp: Compiled) => {
    const a2 = analyzeCompiled(comp, { norm: a.norm, assumptions: c.unit.assumptions, contract });
    const c2 = a2.contracts.find((x) => x.front.def.name === contract);
    const fn2 = c2?.unit.functions.find((f) => f.name === fn.name);
    const built = fn2 && c2!.built.get(fn2.name);
    if (!c2 || !fn2 || !built) return refuse(`modifier を書き写したソースで、関数 ${say()(fn.name, fnNode.id)}を解析できない`);
    return { a2, c2, fn2, ir: { unit: c2.unit, fn: fn2, built } as RoundIr };
  };
  const r2 = reanalyze(P.comp);
  const w = violationOf(r2.ir);
  if (!w) {
    st.then = null;
    checks.push("書き写しただけで CEI の違反が無くなった（並べ替えは要らない）");
    return edit;
  }
  const o2 = planFrom(r2.a2, r2.c2, r2.ir, w, { ...opts, noT4: true, noBal: true, pinAst: P.pin, depth: (opts.depth ?? 0) + 1 });
  st.after = o2;
  st.then = o2.verdict;
  if (!DONE.includes(o2.verdict)) {
    const why = o2.repair?.reason ?? o2.rounds.at(-1)?.reason ?? null;
    refuse(`modifier を書き写した後も、書き込みを外部呼び出しの前へ動かせない（書き写したソースでの判定: ${VERDICT_TEXT[o2.verdict]}${why ? `。${why}` : ""}）`);
  }
  checks.push(`書き写したソースで直した: ${VERDICT_TEXT[o2.verdict]}`);

  return edit;
}

export interface Inlined {
  comp: Compiled;
  pin: Set<number>;
  pinText: string[];
  freeText: string[];
}

export function carryPins(from: Compiled, pin: ReadonlySet<number>, to: Compiled): Set<number> {
  const out = new Set<number>();
  if (pin.size === 0) return out;
  const bodies = (comp: Compiled) => {
    const m = new Map<string, SolNode[]>();
    for (const sf of comp.sources) {
      walk(sf.ast, (cd) => {
        if (cd.nodeType !== "ContractDefinition") return;
        for (const x of nodesOf(cd, "nodes")) {
          if (x.nodeType !== "FunctionDefinition") continue;
          const key = `${sf.name}|${str(cd, "name")}|${str(x, "name")}|${str(x, "kind")}|${sigOf(x)}`;
          m.set(key, stmtsOf(x.body));
        }
      });
    }
    return m;
  };
  const b1 = bodies(from);
  const b2 = bodies(to);
  for (const [key, ss] of b1) {
    const tt = b2.get(key);
    ss.forEach((s, i) => {
      if (!pin.has(s.id)) return;
      const t = tt?.[tt.length - (ss.length - i)];
      if (t) out.add(t.id);
    });
  }
  return out;
}

function checkSupers(comp: Compiled, comp2: Compiled, e: T4Edit, fn2: SolNode): string | null {
  const byId1 = indexById(comp.sources.map((s) => s.ast));
  const byId2 = indexById(comp2.sources.map((s) => s.ast));
  const parent = new Map<number, SolNode>();
  for (const sf of comp.sources) walk(sf.ast, (n, p) => void (p && typeof n.id === "number" && parent.set(n.id, p)));
  const want = new Map<string, { B: string; f: string; sig: string; n: number }>();
  for (const s of e.supers ?? []) {
    const ma = parent.get(s.ident);
    const ref = ma && typeof ma.referencedDeclaration === "number" ? byId1.get(ma.referencedDeclaration) : undefined;
    if (!ma || ref?.nodeType !== "FunctionDefinition") return `書き換える super（CeiMend の内部の番号 ${s.ident}）が \`super.関数名\` の形でない（内部の不整合）`;
    const sig = sigOf(ref);
    const key = `${s.contract}|${sig}`;
    const w = want.get(key) ?? { B: s.contract, f: str(ma, "memberName"), sig, n: 0 };
    w.n++;
    want.set(key, w);
  }
  const count = (body: SolNode | null, byId: Map<number, SolNode>, B: string, sig: string) => {
    let n = 0;
    if (body) {
      walk(body, (m) => {
        if (m.nodeType !== "MemberAccess") return;
        const ex = child(m, "expression");
        const cd = ex?.nodeType === "Identifier" && typeof ex.referencedDeclaration === "number" ? byId.get(ex.referencedDeclaration) : undefined;
        if (cd?.nodeType !== "ContractDefinition" || str(cd, "name") !== B) return;
        const fd = typeof m.referencedDeclaration === "number" ? byId.get(m.referencedDeclaration) : undefined;
        if (fd?.nodeType === "FunctionDefinition" && sigOf(fd) === sig && nodesOf(cd, "nodes").some((x) => x.id === fd.id)) n++;
      });
    }
    return n;
  };
  const fn1 = byId1.get(e.fnId);
  for (const w of want.values()) {
    const before = count(fn1 ? child(fn1, "body") : null, byId1, w.B, w.sig);
    const after = count(child(fn2, "body"), byId2, w.B, w.sig);
    if (after - before !== w.n) return `本体へ書き写した後のソースで、書き換えた \`${w.B}.${w.f}(…)\` が、super が呼んでいた関数を指していないので、書き写さない`;
  }
  return null;
}

export function inlineSources(comp: Compiled, edits: T4Edit[], locate: Locate, bals: BalEdit[] = [], splits: SplitEdit[] = [], moves: SendMoveEdit[] = [], statics: StaticEdit[] = [], cuts: CalleeSplitEdit[] = [], inlines: InlineEdit[] = []): Inlined | string {
  const ast = new Map(comp.sources.map((s) => [s.name, structuredClone(s.ast)]));
  attachComments(comp, ast);
  const counts = new Map<T4Edit, T4Applied>();
  for (const e of edits) {
    const r = applyT4(ast, e, locate);
    if (typeof r === "string") return `関数 ${named(locate, e.fnName, e.fnId)}に modifier を書き写せない（${r}）`;
    counts.set(e, r);
  }
  for (const e of bals) {
    const r = applyBal(ast, e);
    if (r) return `関数 ${named(locate, e.fnName, e.fnId)}の残高の読みを、前もって計算した値に差し替えられない（${r}）`;
  }
  for (const e of splits) {
    const r = applySplit(ast, e);
    if (r) return `関数 ${named(locate, e.fnName, e.fnId)}のループを分けられない（${r}）`;
  }
  for (const e of moves) {
    const r = applySendMove(ast, e);
    if (r) return `関数 ${named(locate, e.fnName, e.fnId)}の送金を並べ替えられない（${r}）`;
  }
  for (const e of statics) {
    const r = applyStatic(ast, e);
    if (r) return `関数 ${named(locate, e.fnName, e.fnId)}の view の呼び出しを、STATICCALL で呼ぶ関数に書き換えられない（${r}）`;
  }
  for (const e of cuts) {
    const r = applyCalleeSplit(ast, e);
    if (r) return `関数 ${named(locate, e.fnName, e.fnId)}の呼び先を 2 つの関数に分けられない（${r}）`;
  }
  for (const e of inlines) {
    const r = applyInline(ast, e);
    if (r) return `関数 ${named(locate, e.fnName, e.fnId)}の呼び出しを書き写せない（${r}）`;
  }
  const whats = [edits.length > 0 ? "modifier を書き写し" : "", bals.length > 0 ? "残高の読みを差し替え" : "", splits.length > 0 ? "ループを分け" : "", moves.length > 0 ? "送金を並べ替え" : "", statics.length > 0 ? "view の呼び出しを STATICCALL で呼ぶ関数に書き換え" : "", cuts.length > 0 ? "呼び先を 2 つの関数に分け" : "", inlines.length > 0 ? "呼び出しを書き写し" : ""].filter(Boolean);
  const what = `${whats.join("、")}たソース`;
  const after = edits.length > 0 ? "書き写した後" : bals.length > 0 ? "差し替えた後" : splits.length > 0 ? "分けた後" : moves.length > 0 ? "並べ替えた後" : "書き換えた後";
  let printed: Map<string, string>;
  try {
    printed = printSolidity(comp, ast);
  } catch (x) {
    throw new ToolError("段 M", `${what}を、Solidity の文に戻せない（印字に使う solc-typed-ast の誤り: ${(x as Error).message.slice(0, 300)}）`, x);
  }
  const files = [...new Set([...edits.map((e) => e.file), ...bals.map((e) => e.file), ...splits.map((e) => e.file), ...moves.map((e) => e.file), ...statics.map((e) => e.file), ...cuts.map((e) => e.file), ...inlines.map((e) => e.file)])];
  const replace = new Map(files.map((f) => [f, Buffer.from(printed.get(f) ?? "", "utf8")]));
  let comp2: Compiled;
  try {
    comp2 = recompile(comp, replace);
  } catch (x) {
    const why = x instanceof CompileError ? x.messages.slice(1).join(" / ").slice(0, 300) : (x as Error).message;
    throw new ToolError("段 M", `${what}を solc ${showVersion(comp.solc.version)} でコンパイルできない（${after}のソースでの solc の誤り。行は${after}のソースの行: ${why}）`, x);
  }
  const pin = new Set<number>();
  const pinText: string[] = [];
  const freeText: string[] = [];
  for (const e of edits) {
    const post = counts.get(e)!.post;
    if (post === 0 && !e.supers?.length) continue;
    let fnNode: SolNode;
    try {
      fnNode = findFunction(comp2, e.contract, e.fnName).node;
    } catch (x) {
      throw new ToolError("段 M", `modifier を書き写したソースで、契約 ${named(locate, e.contract, contractIdOf(comp, e.fnId))}の関数 ${named(locate, e.fnName, e.fnId)}が見つからない（${(x as Error).message}）`, x);
    }
    if (e.supers?.length) {
      const bad = checkSupers(comp, comp2, e, fnNode);
      if (bad) return bad;
    }
    if (post === 0) continue;
    const sf = comp2.sources.find((s) => s.name === e.file)!;
    const free = counts.get(e)!.free;
    stmtsOf(fnNode.body)
      .slice(-post)
      .forEach((s, i) => {
        const { start, len } = parseSrc(s.src);
        const text = sf.content.subarray(start, start + len).toString("utf8").replace(/\s+/g, " ");
        if (free[i]) {
          freeText.push(text);
          return;
        }
        pin.add(s.id);
        pinText.push(text);
      });
  }
  return { comp: comp2, pin, pinText, freeText };
}
