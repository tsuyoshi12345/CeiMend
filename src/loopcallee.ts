import type { SolNode } from "./frontend/solc_ast.ts";
import { child, isNode, nodesOf, parseSrc, str, walk } from "./frontend/solc_ast.ts";
import type { AccessPath, IrFunction, IrNode, IrUnit } from "./ir/types.ts";
import { mayOverlap } from "./ir/types.ts";
import { callGraph, footprints, sccs, summarize, summaryAt } from "./ir/summary.ts";
import { depGraph } from "./dep/graph.ts";
import { backFail } from "./repair/back.ts";
import type { BackCond, BackNo } from "./repair/back.ts";
import { TMP } from "./repair/sites.ts";
import type { Ctx } from "./t1.ts";

export interface LoopCalleePlan {
  stmtId: number;
  callId: number;
  fnId: number;
  contractId: number;
  fName: string;
  cut: number;
  ret: boolean;
  moved: number[];
  pass: { decl: number; name: string; type: string; ref: boolean }[];
  movedText: string[];
}

export interface LoopCalleeCx {
  ctx: Ctx;
  file: string;
  unit: IrUnit;
  fnDef: SolNode;
  loopVar: number;
  say: (n: SolNode) => string;
  at: (n: SolNode) => string;
  short: (s: string) => string;
  text: (n: SolNode) => string;
}

const stmtsOf = (block: unknown): SolNode[] => (isNode(block) && Array.isArray(block.statements) ? (block.statements as unknown[]).filter(isNode) : []);
const tid = (n: SolNode | null | undefined): string => String((n?.typeDescriptions as { typeIdentifier?: string } | undefined)?.typeIdentifier ?? "");
const VALUE = /^t_(uint|int|address|bool|bytes\d|enum|contract)/;
const isViewCall = (n: SolNode) => n.nodeType === "FunctionCall" && tid(child(n, "expression")).startsWith("t_function_external_view");
const hasView = (n: SolNode) => {
  let y = false;
  walk(n, (x) => void (y ||= isViewCall(x)));
  return y;
};
const requireArg = (s: SolNode): SolNode | null => {
  const e = s.nodeType === "ExpressionStatement" ? child(s, "expression") : null;
  const f = e?.nodeType === "FunctionCall" ? child(e, "expression") : null;
  if (f?.nodeType !== "Identifier" || str(f, "name") !== "require" || (typeof f.referencedDeclaration === "number" && f.referencedDeclaration >= 0)) return null;
  return nodesOf(e!, "arguments")[0] ?? null;
};
export const isViewRequire = (s: SolNode): boolean => {
  const c = requireArg(s);
  return !!c && hasView(c);
};

export function planLoopCallee(cx: LoopCalleeCx, loop: SolNode, stmt: SolNode): LoopCalleePlan | BackNo | null {
  const { ctx, unit } = cx;
  const e = stmt.nodeType === "ExpressionStatement" ? child(stmt, "expression") : null;
  const isAssign = e?.nodeType === "Assignment" && str(e, "operator") === "=";
  const call = isAssign ? child(e!, "rightHandSide") : e;
  const lhs = isAssign ? child(e!, "leftHandSide") : null;
  const fRef = call?.nodeType === "FunctionCall" && str(call, "kind") === "functionCall" ? child(call, "expression") : null;
  const f = fRef?.nodeType === "Identifier" && typeof fRef.referencedDeclaration === "number" ? ctx.byId.get(fRef.referencedDeclaration) : undefined;
  if (!call || f?.nodeType !== "FunctionDefinition") return null;
  const fName = str(f, "name");
  const B = ctx.parent.get(f.id);
  const fAt = cx.at(f);
  const head = `呼び先 \`${fName}\`${fAt}を分けられない: `;
  const no = (cond: BackCond | null, why: string): BackNo => backFail(cond, head + why);
  const body = child(loop, "body");
  if (stmtsOf(body).length !== 1 || stmtsOf(body)[0] !== stmt) return no(null, `ループの本体に、呼び出しの文 ${cx.say(stmt)}のほかの文がある`);

  let C: SolNode | undefined = cx.fnDef;
  while (C && C.nodeType !== "ContractDefinition") C = ctx.parent.get(C.id);
  if (B?.nodeType !== "ContractDefinition" || !C) return no(null, "呼び先が、このファイルの契約の関数でない");
  const lin = Array.isArray(C.linearizedBaseContracts) ? (C.linearizedBaseContracts as number[]) : [];
  if (B.id !== C.id && !lin.includes(B.id)) return no(null, "呼び先が、呼び出し元の契約とその基底の契約のどちらにも無い");
  if (str(B, "contractKind") === "library") return no(null, "呼び先がライブラリの関数");
  const fBody = child(f, "body");
  if (!fBody) return no(null, "呼び先に本体が無い");
  if (nodesOf(f, "modifiers").length > 0) return no(null, "呼び先に modifier が付いている");
  if (f.virtual === true) return no(null, "呼び先が virtual で、派生の契約が上書きすると、分けた関数と動きが変わる");
  const sig = (x: SolNode) => `${str(x, "name")}(${nodesOf(child(x, "parameters") ?? {}, "parameters").map(tid).join(",")})`;
  for (const D of ctx.byId.values()) {
    if (D.nodeType !== "ContractDefinition" || D.id === B.id) continue;
    const dl = Array.isArray(D.linearizedBaseContracts) ? (D.linearizedBaseContracts as number[]) : [];
    if (dl.includes(B.id) && nodesOf(D, "nodes").some((m) => m.nodeType === "FunctionDefinition" && m.id !== f.id && sig(m) === sig(f))) {
      return no(null, `契約 \`${str(D, "name")}\` が呼び先を上書きする（分けた関数と動きが変わる）`);
    }
  }
  if (str(f, "stateMutability") === "payable") return no(null, "呼び先が payable（分けた internal の関数は ether を受け取れない）");
  if (str(f, "kind") && str(f, "kind") !== "function") return no(null, "呼び先がふつうの関数でない（コンストラクタ・fallback・receive）");
  const fs = stmtsOf(fBody);
  const rps = nodesOf(child(f, "returnParameters") ?? {}, "parameters");
  if (rps.length > 1) return no(null, "呼び先が 2 つ以上の値を返す");
  let bad: string | null = null;
  walk(fBody, (n) => {
    if (bad) return;
    if (n.nodeType === "InlineAssembly") bad = "呼び先にインラインアセンブリがある";
    else if (n.nodeType === "MemberAccess" && child(n, "expression")?.nodeType === "Identifier" && str(child(n, "expression")!, "name") === "super") bad = "呼び先が `super` を使う";
    else if (n.nodeType === "Return" && n !== fs.at(-1)) bad = `呼び先が途中で return する${cx.at(n)}`;
    else if (n.nodeType === "Identifier" && rps.some((r) => r.id === n.referencedDeclaration)) bad = `呼び先が、名前付きの戻り値 \`${str(n, "name")}\` に本体で書く`;
  });
  if (bad) return no(null, bad);
  const last = fs.at(-1);
  const ret = rps.length === 1;
  if (ret && !(last?.nodeType === "Return" && isNode(last.expression))) return no(null, "呼び先が、本体の最後の `return 式;` で値を返さない");
  if (lhs && !ret) return no(null, "呼び先が値を返さない");
  const cg = callGraph(unit);
  const caller = str(cx.fnDef, "name");
  for (const comp of sccs(unit.functions.map((x) => x.name), cg)) {
    const loopy = comp.length > 1 || (comp.length === 1 && cg.get(comp[0]!)?.has(comp[0]!));
    if (loopy && (comp.includes(fName) || comp.includes(caller))) return no(null, `呼び先が、再帰の輪（${comp.map((x) => `\`${x}\``).join("・")}）にある`);
  }

  const fIr: IrFunction | undefined = unit.functions.find((x) => x.name === fName);
  if (!fIr) return no(null, "呼び先の解析が見つからない");
  const sums = summarize(unit);
  const interacts = (n: IrNode) => n.roles.has("Interaction") || (n.kind === "CALL" && ["q1", "q2"].includes(summaryAt(sums, n)?.delta.q0 ?? "q0"));
  const byIr = new Map(fIr.nodes.map((n) => [n.id, n]));
  const srcOf = (n: IrNode) => {
    if (n.src && n.src.astId >= 0) return n.src;
    const base = byIr.get(n.id.replace(TMP, ""));
    return base?.src && base.src.astId >= 0 ? base.src : null;
  };
  const ranges = fs.map((s) => parseSrc(String(s.src)));
  const topOf = (n: IrNode): number => {
    const x = srcOf(n);
    if (!x) return -1;
    return ranges.findIndex((r) => x.start >= r.start && x.start < r.start + r.len);
  };
  let cut = Infinity;
  for (const n of fIr.nodes) {
    if (!interacts(n)) continue;
    const k = topOf(n);
    if (k < 0) return no(null, "呼び先の外部呼び出しが、本体のどの文にあるか分からない");
    cut = Math.min(cut, k);
  }
  if (!Number.isFinite(cut)) return null;
  if (cut === 0) return no(null, "呼び先の最初の文が外部呼び出しを持つ（書き込みの部分が無い）");
  const G = depGraph(unit, fIr, footprints(unit), {});
  const front = fIr.nodes.filter((n) => topOf(n) >= 0 && topOf(n) < cut);
  const back = fIr.nodes.filter((n) => topOf(n) >= cut);
  const foot = (ns: IrNode[]) => ns.map((n) => ({ n, f: G.node.get(n.id) })).filter((x): x is { n: IrNode; f: NonNullable<typeof x.f> } => !!x.f);
  const topN = foot(fIr.nodes).find((x) => x.f.top);
  if (topN) return no(null, `呼び先の \`${cx.short(topN.n.code)}\` が、中身の分からない呼び出しを含む`);
  const wSend = foot(back).find((x) => x.f.effect);
  if (wSend) return no("B1", `呼び先の外部呼び出しの後ろに、storage への書き込み \`${cx.short(wSend.n.code)}\` が残る`);
  const data = (p: AccessPath) => p.space === "storage" || p.space === "transient" || p.space === "balance";
  const frontW = foot(front).flatMap((x) => x.f.writes.filter(data).map((w) => ({ n: x.n, w })));
  const backW = foot(back).flatMap((x) => x.f.writes.filter(data).map((w) => ({ n: x.n, w })));
  for (const x of foot(back)) {
    const hit = frontW.find(({ w }) => x.f.reads.filter(data).some((r) => mayOverlap(w, r)));
    if (hit) return no("B4", `呼び先の外部呼び出しの後ろの \`${cx.short(x.n.code)}\` が、前の部分の書き込み \`${cx.short(hit.n.code)}\` の書く場所を読む（分けると、すべての回の書き込みの後の値を読む）`);
  }
  for (const x of foot(front)) {
    const hit = backW.find(({ w }) => x.f.reads.filter(data).some((r) => mayOverlap(w, r)));
    if (hit) return no("B2", `呼び先の前の部分の \`${cx.short(x.n.code)}\` が、外部呼び出しの後ろの \`${cx.short(hit.n.code)}\` の書く場所を読む（分けると、前の回の外部呼び出しの前の値を読む）`);
  }

  const params = new Set(nodesOf(child(f, "parameters") ?? {}, "parameters").map((p) => p.id));
  const assigned = new Set<number>();
  walk(fBody, (n) => {
    const l = n.nodeType === "Assignment" ? child(n, "leftHandSide") : n.nodeType === "UnaryOperation" && ["++", "--", "delete"].includes(str(n, "operator")) ? child(n, "subExpression") : null;
    let root = l;
    while (root && (root.nodeType === "IndexAccess" || root.nodeType === "MemberAccess")) root = child(root, root.nodeType === "IndexAccess" ? "baseExpression" : "expression");
    if (root?.nodeType === "Identifier" && typeof root.referencedDeclaration === "number") assigned.add(root.referencedDeclaration);
  });
  const frontStores = frontW.filter(({ w }) => w.space === "storage" || w.space === "transient");
  const moved: number[] = [];
  const movedText: string[] = [];
  for (let k = 0; k < cut; k++) {
    const s = fs[k]!;
    if (!hasView(s)) continue;
    const c = requireArg(s);
    if (!c || !hasView(c)) return no("B3", `${cx.say(s)}が、view の呼び出しの答えを使う（分けると、前の回の外部呼び出しより先に呼ぶことになる。前提に頼る修正は出さない）`);
    let why: string | null = null;
    walk(c, (n) => {
      if (why) return;
      if (n.nodeType === "FunctionCall" && !isViewCall(n) && str(n, "kind") !== "typeConversion") why = `\`${cx.short(cx.text(n))}\` を呼ぶ`;
      if (n.nodeType !== "Identifier" || typeof n.referencedDeclaration !== "number" || n.referencedDeclaration < 0) return;
      const d = ctx.byId.get(n.referencedDeclaration);
      if (!d || d.nodeType !== "VariableDeclaration") return;
      if (params.has(d.id)) {
        if (assigned.has(d.id)) why = `引数 \`${str(d, "name")}\` を呼び先の中で書き換える`;
        return;
      }
      if (d.stateVariable === true) {
        if (d.constant === true || str(d, "mutability") === "immutable" || str(d, "mutability") === "constant") return;
        const reads = foot(fIr.nodes.filter((x) => topOf(x) === k)).flatMap((x) => x.f.reads);
        if (frontStores.some(({ w }) => reads.some((r) => mayOverlap(w, r)))) why = `前の部分が書く状態変数 \`${str(d, "name")}\` を読む`;
        return;
      }
      why = `呼び先の局所変数 \`${str(d, "name")}\` を読む`;
    });
    if (why) return no("B3", `view の呼び出しを含む検査 ${cx.say(s)}を後ろへ移せない（${why}）。前に残すと、前の回の外部呼び出しより先に呼ぶことになる`);
    moved.push(s.id);
    movedText.push(cx.text(s));
  }

  const used = new Set<number>();
  for (const s of [...fs.slice(cut), ...fs.slice(0, cut).filter((s) => moved.includes(s.id))]) walk(s, (n) => void (typeof n.referencedDeclaration === "number" && used.add(n.referencedDeclaration)));
  const pass: LoopCalleePlan["pass"] = [];
  for (const s of fs.slice(0, cut)) {
    if (s.nodeType !== "VariableDeclarationStatement") continue;
    const ds = nodesOf(s, "declarations");
    const hit = ds.filter((d) => used.has(d.id));
    if (hit.length === 0) continue;
    if (ds.length !== 1) return no(null, `組の宣言 ${cx.say(s)}の局所変数を、外部呼び出しの後ろで使う`);
    const d = hit[0]!;
    const t = tid(d);
    if (VALUE.test(t)) {
      pass.push({ decl: d.id, name: str(d, "name"), type: String((d.typeDescriptions as { typeString?: string })?.typeString ?? ""), ref: false });
      continue;
    }
    const init = child(s, "initialValue");
    const fresh =
      /^t_struct\$.*_memory_ptr$/.test(t) &&
      str(d, "storageLocation") === "memory" &&
      (!init || /_storage(_ptr)?$/.test(tid(init)) || str(init, "kind") === "structConstructorCall");
    if (!fresh) return no("B4", `局所変数 \`${str(d, "name")}\`${cx.at(d)}が、値型でも、前の部分で新しく作る memory の struct でもないので、後ろのループへ渡せない`);
    let whole = false;
    let late = false;
    walk(fBody, (n) => {
      if (n.nodeType !== "Assignment" && !(n.nodeType === "UnaryOperation" && ["++", "--", "delete"].includes(str(n, "operator")))) return;
      const l = child(n, n.nodeType === "Assignment" ? "leftHandSide" : "subExpression");
      if (l?.nodeType === "Identifier" && l.referencedDeclaration === d.id) whole = true;
      let root = l;
      while (root && (root.nodeType === "IndexAccess" || root.nodeType === "MemberAccess")) root = child(root, root.nodeType === "IndexAccess" ? "baseExpression" : "expression");
      if (root?.nodeType === "Identifier" && root.referencedDeclaration === d.id) {
        const r = parseSrc(String(n.src));
        const k = ranges.findIndex((x) => r.start >= x.start && r.start < x.start + x.len);
        if (k >= cut) late = true;
      }
    });
    if (whole) return no("B4", `memory の struct \`${str(d, "name")}\`${cx.at(d)}に、宣言のほかで丸ごと代入する`);
    if (late) return no("B4", `memory の struct \`${str(d, "name")}\`${cx.at(d)}を、外部呼び出しの後ろで書き換える`);
    pass.push({ decl: d.id, name: str(d, "name"), type: String((d.typeDescriptions as { typeString?: string })?.typeString ?? ""), ref: true });
  }

  const writtenInLoop = new Set<number>();
  walk(loop, (n) => {
    const l = n.nodeType === "Assignment" ? child(n, "leftHandSide") : n.nodeType === "UnaryOperation" && ["++", "--", "delete"].includes(str(n, "operator")) ? child(n, "subExpression") : null;
    if (l?.nodeType === "Identifier" && typeof l.referencedDeclaration === "number") writtenInLoop.add(l.referencedDeclaration);
  });
  writtenInLoop.delete(cx.loopVar);
  const plain = (x: SolNode, what: string): string | null => {
    let why: string | null = null;
    walk(x, (n) => {
      if (why) return;
      switch (n.nodeType) {
        case "Literal":
        case "ElementaryTypeNameExpression":
        case "IndexAccess":
        case "BinaryOperation":
        case "Conditional":
        case "TupleExpression":
          return;
        case "MemberAccess":
          if (str(n, "memberName") === "balance") why = `${what} が残高 \`${cx.short(cx.text(n))}\` を読む（後ろのループで読み直すと、前の回の送金の後の値になる）`;
          return;
        case "UnaryOperation":
          if (["++", "--", "delete"].includes(str(n, "operator"))) why = `${what} が \`${str(n, "operator")}\` を含む`;
          return;
        case "FunctionCall":
          if (str(n, "kind") !== "typeConversion") why = `${what} が呼び出し \`${cx.short(cx.text(n))}\` を含む`;
          return;
        case "Identifier": {
          if (typeof n.referencedDeclaration !== "number" || n.referencedDeclaration < 0) return;
          const d = ctx.byId.get(n.referencedDeclaration);
          if (!d) return;
          if (d.nodeType !== "VariableDeclaration") {
            if (d.nodeType !== "ContractDefinition" && d.nodeType !== "StructDefinition" && d.nodeType !== "EnumDefinition") why = `${what} が \`${str(n, "name")}\` を使う`;
            return;
          }
          if (d.stateVariable === true && d.constant !== true && str(d, "mutability") !== "immutable" && str(d, "mutability") !== "constant") why = `${what} が状態変数 \`${str(d, "name")}\` を読む（後ろのループで読み直すと、すべての回の書き込みの後の値になる）`;
          else if (d.stateVariable !== true && str(d, "storageLocation") === "storage") why = `${what} が storage を指す局所変数 \`${str(d, "name")}\` を読む`;
          else if (writtenInLoop.has(d.id)) why = `${what} が、ループの中で書き換える \`${str(d, "name")}\` を読む`;
          return;
        }
        default:
          why = `${what} が後ろのループで計算し直せない式（${n.nodeType}）を含む`;
      }
    });
    return why;
  };
  for (const a of nodesOf(call, "arguments")) {
    const why = plain(a, `実引数 \`${cx.short(cx.text(a))}\``);
    if (why) return no("B4", why);
  }
  if (lhs) {
    let root: SolNode | null = lhs;
    if (lhs.nodeType === "IndexAccess") root = child(lhs, "baseExpression");
    const d = root?.nodeType === "Identifier" && typeof root.referencedDeclaration === "number" ? ctx.byId.get(root.referencedDeclaration) : undefined;
    const okLocal = d?.nodeType === "VariableDeclaration" && d.stateVariable !== true && (lhs.nodeType === "Identifier" ? str(d, "storageLocation") !== "storage" : str(d, "storageLocation") === "memory");
    if (!okLocal) return no("B1", `左辺 \`${cx.short(cx.text(lhs))}\` が、局所変数か memory の局所変数の配列の要素でない（storage に書く）`);
    if (lhs.nodeType === "IndexAccess") {
      const why = plain(child(lhs, "indexExpression")!, `左辺の添字 \`${cx.short(cx.text(lhs))}\``);
      if (why) return no("B4", why);
    }
  }
  return { stmtId: stmt.id, callId: call.id, fnId: f.id, contractId: B.id, fName, cut, ret, moved, pass, movedText };
}
