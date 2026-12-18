import type { SolNode } from "./frontend/solc_ast.ts";
import { child, nodesOf, num, str, typeString, walk } from "./frontend/solc_ast.ts";
import type { IrNode, NodeId } from "./ir/types.ts";
import { footprints } from "./ir/summary.ts";
import { depGraph } from "./dep/graph.ts";
import type { Classes } from "./dep/classify.ts";
import type { BalEdit } from "./emit/bal_ast.ts";
import { analyzeCompiled } from "./pipeline.ts";
import type { ContractAnalysis, FileAnalysis } from "./pipeline.ts";
import { planFrom, violationOf } from "./move.ts";
import type { MoveOptions, MoveOutcome, RoundIr, Verdict } from "./move.ts";
import type { Stage1 } from "./repair/conditions.ts";
import { TMP } from "./repair/sites.ts";
import { inlineSources, modifierOf } from "./t4.ts";
import { Refuse, refuse, textOf } from "./t1.ts";
import type { Ctx } from "./t1.ts";
import { VERDICT_TEXT } from "./render.ts";

export interface BalResult {
  ok: boolean;
  reason: string | null;
  then: Verdict | null;
  added: string[];
  checks: string[];
  edit: BalEdit | null;
  after: MoveOutcome | null;
}

type Progress = Omit<BalResult, "ok" | "reason" | "edit">;

const DONE: Verdict[] = ["T0", "T1", "T2", "T3"];
const DONE_TEXT: Partial<Record<Verdict, string>> = { T0: "T0", T1: "T1（読みの退避）", T2: "T2（退避・復元）", T3: "T3（前へ出す）" };
type Kind = "send" | "transfer" | "call";

export function planBal(a: FileAnalysis, c: ContractAnalysis, ir: RoundIr, s1: Stage1, classes: Classes, opts: MoveOptions): BalResult {
  const st: Progress = { then: null, added: [], checks: [], after: null };
  try {
    const edit = build(a, c, ir, s1, classes, opts, st);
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

const isThis = (e: SolNode | null): boolean =>
  !!e &&
  ((e.nodeType === "Identifier" && e.name === "this") ||
    (e.nodeType === "FunctionCall" && e.kind === "typeConversion" && nodesOf(e, "arguments").length === 1 && isThis(nodesOf(e, "arguments")[0]!)));
const isSelfBalance = (n: SolNode): boolean => n.nodeType === "MemberAccess" && n.memberName === "balance" && isThis(child(n, "expression"));
const isFnType = (n: SolNode | null) => String((n?.typeDescriptions as { typeIdentifier?: string } | undefined)?.typeIdentifier ?? "").startsWith("t_function");
const isOption = (n: SolNode): boolean => {
  const ex = child(n, "expression");
  return n.nodeType === "FunctionCall" && ex?.nodeType === "MemberAccess" && (ex.memberName === "value" || ex.memberName === "gas") && isFnType(child(ex, "expression"));
};

interface Call {
  node: SolNode;
  kind: Kind | null;
  recv: SolNode | null;
  value: SolNode | null;
  gas: SolNode | null;
  data: SolNode[];
}
function callOf(n: SolNode): Call | null {
  if (n.nodeType !== "FunctionCall" || str(n, "kind") !== "functionCall" || isOption(n)) return null;
  let x = child(n, "expression");
  let value: SolNode | null = null;
  let gas: SolNode | null = null;
  for (;;) {
    if (x && isOption(x)) {
      const m = child(x, "expression")!;
      if (m.memberName === "value") value = nodesOf(x, "arguments")[0] ?? null;
      else gas = nodesOf(x, "arguments")[0] ?? null;
      x = child(m, "expression");
    } else if (x?.nodeType === "FunctionCallOptions") {
      const names = Array.isArray(x.names) ? (x.names as string[]) : [];
      const opts = nodesOf(x, "options");
      const vi = names.indexOf("value");
      const gi = names.indexOf("gas");
      if (vi >= 0) value = opts[vi] ?? null;
      if (gi >= 0) gas = opts[gi] ?? null;
      x = child(x, "expression");
    } else break;
  }
  if (!x || x.nodeType !== "MemberAccess") {
    return null;
  }
  const member = str(x, "memberName");
  const recv = child(x, "expression");
  const addr = /^address/.test(typeString(recv));
  const args = nodesOf(n, "arguments");
  if (addr && (member === "send" || member === "transfer")) return { node: n, kind: member, recv, value: args[0] ?? null, gas, data: [] };
  if (addr && member === "call") return { node: n, kind: "call", recv, value, gas, data: args };
  if (addr && (member === "delegatecall" || member === "callcode" || member === "staticcall")) return { node: n, kind: null, recv, value, gas, data: args };
  const tid = String((x.typeDescriptions as { typeIdentifier?: string } | undefined)?.typeIdentifier ?? "");
  if (tid.startsWith("t_function_external")) return { node: n, kind: null, recv, value, gas, data: args };
  return null;
}

const noData = (args: SolNode[]) => args.length === 0 || (args.length === 1 && args[0]!.nodeType === "Literal" && (args[0]!.value === "" || args[0]!.hexValue === ""));

function build(a: FileAnalysis, c: ContractAnalysis, ir: RoundIr, s1: Stage1, classes: Classes, opts: MoveOptions, st: Progress): BalEdit {
  const pre = s1.report.prefetch!;
  const fn = ir.fn;
  const byIr = new Map<NodeId, IrNode>(fn.nodes.map((n) => [n.id, n]));
  const srcOf = (id: NodeId): IrNode["src"] => {
    const n = byIr.get(id);
    if (n?.src && n.src.astId >= 0) return n.src;
    return TMP.test(id) ? (byIr.get(id.replace(TMP, ""))?.src ?? null) : null;
  };
  const gSrc = srcOf(pre.g);
  const readSrcs = pre.reads.map(srcOf);
  if (!gSrc || readSrcs.some((x) => !x)) refuse("送金の文か残高を読む文の、元のソースの位置が無い");
  const cx = ctxOf(a, gSrc!.file);
  if (!cx || readSrcs.some((x) => x!.file !== gSrc!.file)) refuse("送金の文と残高を読む文が、同じソースのファイルに無い");
  const ctx = cx!;
  const text = (n: SolNode) => textOf(ctx, n).replace(/\s+/g, " ").trim();
  const at = (n: SolNode) => {
    const l = a.locate(n.id);
    return l ? `（${l.file}:${l.line}）` : "";
  };
  const say = (n: SolNode) => `\`${text(n)}\`${at(n)}`;
  const stmtOf = (n: SolNode): SolNode => {
    let x: SolNode = n;
    for (let p = ctx.parent.get(x.id); p && !/Statement$/.test(x.nodeType); p = ctx.parent.get(x.id)) x = p;
    return x;
  };
  const inBlock = (s: SolNode) => {
    const p = ctx.parent.get(s.id);
    return !!p && Array.isArray(p.statements) && (p.statements as unknown[]).includes(s);
  };
  const gStmt = stmtOf(ctx.byId.get(gSrc!.astId)!);
  const readStmts = [...new Map(readSrcs.map((s) => stmtOf(ctx.byId.get(s!.astId)!)).map((x) => [x.id, x])).values()];
  if (readStmts.length === 0) refuse("送金の後で、この契約の残高を読む文が見つからない");
  const readStmt = readStmts[0]!;
  const head = `送金の後で、この契約の残高を読んで書く文 ${say(readStmt)}がある。`;

  const callsIn = (root: SolNode): Call[] => {
    const out: Call[] = [];
    walk(root, (n) => {
      const x = callOf(n);
      if (x) out.push(x);
    });
    return out;
  };
  const inter = fn.nodes.filter((n) => n.roles.has("Interaction") && !n.invBreak).map((n) => n.id);
  const others = [...new Set([...inter, ...classes.viaCallee])].filter((id) => id !== pre.g);
  const gs = [...new Set(classes.pairs.filter((p) => p.bal).map((p) => p.g))];
  if (others.length > 0 || gs.length > 1) {
    const where = [pre.g, ...others].flatMap((id) => {
      const s = srcOf(id);
      const node = s ? ctx.byId.get(s.astId) : undefined;
      if (!node) return [];
      const cs = callsIn(stmtOf(node));
      return cs.length > 0 ? cs.map((x) => say(x.node)) : [say(stmtOf(node))];
    });
    refuse(`${head}この関数には外部呼び出しが 2 つ以上ある（${[...new Set(where)].join("、")}）。今は外部呼び出しが 1 つの関数だけを、送金の後の残高を前もって計算して直す`);
  }
  const condRoot = gStmt.nodeType === "IfStatement" ? child(gStmt, "condition") : gStmt;
  const gCalls = condRoot ? callsIn(condRoot) : [];
  if (gCalls.length !== 1) refuse(`${head}残高を変える外部呼び出しを、送金の文 ${say(gStmt)}の中で 1 つに決められない`);
  const call = gCalls[0]!;
  if (call.kind === null || (call.kind === "call" && (!noData(call.data) || !call.value)) || !call.value) {
    refuse(`${head}残高を変える呼び出し ${say(call.node)}が、ether を渡すだけの送金（\`send\`・\`transfer\`・データの無い \`call\`）でないので、送金の後の残高を前もって計算できない`);
  }
  const value = call.value!;

  const mod = modifierOf(fn, pre.g);
  if (mod) refuse(`${head}送金 ${say(call.node)}が modifier \`${mod}\` の中にある。今は関数の本体にある送金だけを直す`);
  for (const r of pre.reads) {
    const n = byIr.get(r);
    if (n?.gen === "modifier" || modifierOf(fn, r)) refuse(`${head}残高を読むのが modifier の中なので、読みを差し替えられない`);
    if (n?.callee && !n.roles.has("Interaction")) refuse(`${head}残高を読むのが内部関数 \`${n.callee.name}\` の中なので、読みを差し替えられない`);
  }

  const succ = (id: NodeId) => fn.succ[id] ?? [];
  const reachFrom = (starts: NodeId[]): Set<NodeId> => {
    const seen = new Set<NodeId>();
    const q = [...starts];
    while (q.length > 0) {
      const x = q.pop()!;
      if (seen.has(x)) continue;
      seen.add(x);
      q.push(...succ(x));
    }
    return seen;
  };
  if (reachFrom(succ(pre.g)).has(pre.g)) refuse(`${head}送金 ${say(call.node)}がループの中にある。今はループの外の送金だけを直す`);
  if (pre.reads.some((r) => reachFrom(succ(r)).has(r))) refuse(`${head}残高を読む文がループの中にある。今はループの外の読みだけを直す`);
  if (call.kind !== "transfer") {
    const fe = (fn.failEdges ?? []).filter((x) => x.call === pre.g);
    if (fe.length === 0) {
      refuse(`${head}送金 ${say(call.node)}の成否で分かれる if（\`if (!ok) revert();\` の形など）が見つからないので、残高を読む文が、送金が成功した後にだけ実行されるとは言えない。送金が失敗したときは残高が減らないので、前もって計算した値と合わない`);
    }
    const fromFail = reachFrom(fe.map((x) => succ(x.from)[x.idx]!).filter(Boolean));
    if (pre.reads.some((r) => fromFail.has(r))) {
      refuse(`${head}送金 ${say(call.node)}が失敗しても、残高を読む文が実行される。送金が失敗したときは残高が減らないので、前もって計算した値と合わない`);
    }
  }

  const impure = (e: SolNode): string | null => {
    let why: string | null = null;
    walk(e, (n) => {
      if (why) return;
      switch (n.nodeType) {
        case "Identifier":
        case "Literal":
        case "ElementaryTypeNameExpression":
        case "ElementaryTypeName":
        case "UserDefinedTypeName":
        case "IdentifierPath":
          return;
        case "MemberAccess":
          if (isFnType(n)) why = "関数を含む";
          return;
        case "IndexAccess": {
          const bt = typeString(child(n, "baseExpression"));
          if (!bt.startsWith("mapping(")) why = "配列の添字が範囲外で revert しうる";
          return;
        }
        case "FunctionCall":
          if (str(n, "kind") !== "typeConversion") why = "呼び出しを含む";
          return;
        case "TupleExpression":
          if (nodesOf(n, "components").length !== 1 || n.isInlineArray === true) why = "組（タプル）を含む";
          return;
        case "UnaryOperation":
          if (n.operator === "++" || n.operator === "--" || n.operator === "delete") why = `書き込み（\`${n.operator}\`）を含む`;
          return;
        case "BinaryOperation": {
          const op = str(n, "operator");
          const r = child(n, "rightExpression");
          const lit = r?.nodeType === "Literal" && /^\d+$/.test(String(r.value ?? "")) && Number(r.value) !== 0;
          if ((op === "/" || op === "%") && !lit) why = "0 で割りうる";
          return;
        }
        case "Conditional":
          return;
        default:
          why = `${n.nodeType} を含む`;
      }
    });
    return why;
  };
  for (const [what, e] of [
    ["送金の宛先", call.recv],
    ["送金額", value],
    ["送金に渡すガス", call.gas],
  ] as const) {
    if (!e) continue;
    const why = impure(e);
    if (why) refuse(`${head}${what}の式 ${say(e)}を、送金の文の前で同じ値に計算できると言えない（${why}）`);
  }
  const vd = value.nodeType === "Identifier" ? ctx.byId.get(num(value, "referencedDeclaration") ?? -1) : undefined;
  const localVar = vd?.nodeType === "VariableDeclaration" && vd.stateVariable !== true;
  if (localVar) {
    let written = false;
    walk(gStmt, (n) => {
      const lhs = n.nodeType === "Assignment" ? child(n, "leftHandSide") : n.nodeType === "UnaryOperation" && (n.operator === "++" || n.operator === "--" || n.operator === "delete") ? child(n, "subExpression") : null;
      if (lhs?.nodeType === "Identifier" && num(lhs, "referencedDeclaration") === vd!.id) written = true;
    });
    if (written) refuse(`${head}送金額の変数 ${say(value)}を、送金の文の中で書き換えている`);
  }

  const G = depGraph(ir.unit, fn, footprints(ir.unit), {});
  const fwd = reachFrom(succ(pre.g));
  const back = new Set<NodeId>();
  {
    const pred = new Map<NodeId, NodeId[]>();
    for (const [u, vs] of Object.entries(fn.succ)) for (const v of vs) pred.set(v, [...(pred.get(v) ?? []), u]);
    const q = [...pre.reads.flatMap((r) => pred.get(r) ?? [])];
    while (q.length > 0) {
      const x = q.pop()!;
      if (back.has(x)) continue;
      back.add(x);
      q.push(...(pred.get(x) ?? []));
    }
  }
  const readSet = new Set(pre.reads);
  for (const u of fwd) {
    if (u === pre.g || readSet.has(u) || !back.has(u)) continue;
    const n = byIr.get(u);
    const f = G.node.get(u);
    if (!n || !f) continue;
    const bad = n.roles.has("Interaction") || !!n.creates || f.top || f.writes.some((p) => p.space === "balance");
    if (!bad) continue;
    const s = srcOf(u);
    const node = s ? ctx.byId.get(s.astId) : undefined;
    refuse(`${head}送金 ${say(call.node)}から残高を読む文までのあいだに、残高を変えうる文${node ? ` ${say(stmtOf(node))}` : ""}がある`);
  }

  if (readStmts.length > 1) refuse(`${head}残高を読む文が 2 つ以上ある（${readStmts.map(say).join("、")}）。今は残高を読む文が 1 つの関数だけを直す`);
  const asg = readStmt.nodeType === "ExpressionStatement" ? child(readStmt, "expression") : null;
  if (asg?.nodeType !== "Assignment") refuse(`${head}残高の読みが、書き込みの文（\`x = … address(this).balance …;\` の形）の中でない。今は書き込みの文の中の読みだけを直す`);
  const reads: SolNode[] = [];
  walk(asg!, (n) => {
    if (isSelfBalance(n)) reads.push(n);
  });
  if (reads.length === 0) refuse(`${head}文の中に \`address(this).balance\` の読みが見つからない`);
  if (!inBlock(gStmt)) refuse(`${head}送金の文 ${say(gStmt)}が、波括弧 \`{ … }\` の中の文でない（波括弧の無い if の本体など）。前もって計算する文を足す場所が無い`);
  if (!inBlock(readStmt)) refuse(`${head}この文が、波括弧 \`{ … }\` の中の文でない（波括弧の無い if の本体など）。確かめの文を足す場所が無い`);

  const v = a.compiled.solc.version;
  if (v[0] > 0 || v[1] >= 8) refuse(`${head}solc 0.8 以上では、前もって計算する引き算が桁あふれの検査つきになる。今は solc 0.8 未満だけを直す`);

  const used = ctx.buf.toString("utf8");
  const fresh = (stem: string) => {
    let k = 0;
    while (used.includes(`${stem}${k}`)) k++;
    return `${stem}${k}`;
  };
  const plain = value.nodeType === "Literal" || localVar;
  const valName = plain ? null : fresh("__ceiVal");
  const balName = fresh("__ceiBal");
  let fnDef: SolNode | undefined = gStmt;
  while (fnDef && fnDef.nodeType !== "FunctionDefinition") fnDef = ctx.parent.get(fnDef.id);
  if (!fnDef) refuse(`${head}送金の文を含む関数の定義が見つからない`);
  const edit: BalEdit = {
    file: gSrc!.file,
    contract: c.front.def.name,
    fnName: fn.name,
    fnId: fnDef!.id,
    atId: gStmt.id,
    value: { exprId: value.id, name: valName },
    bal: balName,
    checkAt: readStmt.id,
    reads: reads.map((r) => r.id),
  };
  const readText = text(reads[0]!);
  const valText = valName ?? text(value);
  st.added = [
    ...(valName ? [`uint256 ${valName} = ${text(value)};`] : []),
    `uint256 ${balName} = ${readText} - ${valText};`,
    `require(${readText} == ${balName});`,
  ];
  st.checks.push(
    `送金 ${say(call.node)}の前に、送金の後の残高を \`${readText} - ${valText}\`（今の残高 − 送金額）として計算する文を足した${valName ? `（送金額 \`${text(value)}\` は、先に局所変数 \`${valName}\` に取った）` : ""}`,
    `${say(readStmt)}の直前に、残高がその値と同じことを確かめる文 \`require(${readText} == ${balName});\` を足し、残高の読みを \`${balName}\` に差し替えた。` +
      `呼び出し先が送金の間にこの契約へ ether を入れたとき（送り返す・selfdestruct で押し込む）と、宛先がこの契約自身のときは、この文で revert する（元のソースは続く）`,
  );

  const p = inlineSources(a.compiled, [], a.locate, [edit]);
  if (typeof p === "string") refuse(p);
  const comp = (p as Exclude<typeof p, string>).comp;
  const contract = c.front.def.name;
  const a2 = analyzeCompiled(comp, { norm: a.norm, assumptions: c.unit.assumptions, contract });
  const c2 = a2.contracts.find((x) => x.front.def.name === contract);
  const fn2 = c2?.unit.functions.find((f) => f.name === fn.name);
  const built = fn2 && c2!.built.get(fn2.name);
  if (!c2 || !fn2 || !built) return refuse(`残高の読みを差し替えたソースで、関数 \`${fn.name}\` を解析できない`);
  const r2: RoundIr = { unit: c2.unit, fn: fn2, built };
  const w = violationOf(r2);
  if (!w) {
    st.then = null;
    st.checks.push("差し替えただけで CEI の違反が無くなった（並べ替えは要らない）");
    return edit;
  }
  const o2 = planFrom(a2, c2, r2, w, { ...opts, noT4: true, noBal: true, noSplit: true, depth: (opts.depth ?? 0) + 1 });
  st.after = o2;
  st.then = o2.verdict;
  if (!DONE.includes(o2.verdict)) {
    const why = o2.repair?.reason ?? o2.rounds.at(-1)?.reason ?? null;
    refuse(`送金の後の残高を前もって計算した値に差し替えた後も、書き込みを送金の前へ動かせない（差し替えたソースでの判定: ${VERDICT_TEXT[o2.verdict]}${why ? `。${why}` : ""}）`);
  }
  st.checks.push(`差し替えたソースで直した: ${DONE_TEXT[o2.verdict] ?? VERDICT_TEXT[o2.verdict]}`);
  return edit;
}
