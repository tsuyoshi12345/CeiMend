import type { SolNode } from "./frontend/solc_ast.ts";
import { child, isNode, nodesOf, parseSrc, str, typeString, walk } from "./frontend/solc_ast.ts";
import { viewHelperOf } from "./frontend/view_helper.ts";
import type { WideSplit } from "./emit/split_wide_ast.ts";
import type { AccessPath, IrNode, NodeId } from "./ir/types.ts";
import { mayOverlap, showPath } from "./ir/types.ts";
import { footprints, summarize, summaryAt } from "./ir/summary.ts";
import { depGraph } from "./dep/graph.ts";
import type { SplitEdit } from "./emit/split_ast.ts";
import { isViewRequire, planLoopCallee } from "./loopcallee.ts";
import type { LoopCalleeCx } from "./loopcallee.ts";
import { analyzeCompiled } from "./pipeline.ts";
import type { ContractAnalysis, FileAnalysis } from "./pipeline.ts";
import { planFrom, violationOf } from "./move.ts";
import type { MoveOptions, MoveOutcome, RoundIr, Verdict } from "./move.ts";
import { TMP } from "./repair/sites.ts";
import { backFail, backNo, backOk, isBackNo } from "./repair/back.ts";
import type { BackCheck, BackCond, BackNo } from "./repair/back.ts";
import { inlineSources } from "./t4.ts";
import { Refuse, refuse, textOf } from "./t1.ts";
import type { Ctx } from "./t1.ts";
import { VERDICT_TEXT } from "./render.ts";

export interface SplitResult {
  ok: boolean;
  reason: string | null;
  loops: {
    line: number | null;
    front: string[];
    back: string[];
    copied: { from: string; to: string }[];
    dropped: string[];
    wide?: boolean;
    callee?: { name: string; line: number | null; call: number | null; effects: string; send: string; moved: string[]; pass: string[] };
  }[];
  then: Verdict | null;
  checks: string[];
  back: BackCheck[];
  edit: SplitEdit | null;
  after: MoveOutcome | null;
}

type Progress = Omit<SplitResult, "ok" | "reason" | "edit">;

const DONE: Verdict[] = ["T0", "T1", "T2", "T3"];
const DONE_TEXT: Partial<Record<Verdict, string>> = { T0: "T0", T1: "T1（読みの退避）", T2: "T2（退避・復元）", T3: "T3（前へ出す）" };
const LOOPS = new Set(["ForStatement", "WhileStatement", "DoWhileStatement"]);

export function planSplit(a: FileAnalysis, c: ContractAnalysis, ir: RoundIr, opts: MoveOptions): SplitResult | null {
  const st: Progress = { loops: [], then: null, checks: [], back: [], after: null };
  try {
    const edit = build(a, c, ir, opts, st);
    if (!edit) return st.checks.length > 0 ? { ok: false, reason: st.checks[0]!, ...st, edit: null } : null;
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

const stmtsOf = (block: unknown): SolNode[] => (isNode(block) && Array.isArray(block.statements) ? (block.statements as unknown[]).filter(isNode) : []);
const isEvent = (n: SolNode) => String((n.typeDescriptions as { typeIdentifier?: string } | undefined)?.typeIdentifier ?? "").startsWith("t_function_event");
const isEmit = (s: SolNode): boolean => {
  if (s.nodeType === "EmitStatement") return true;
  const e = s.nodeType === "ExpressionStatement" ? child(s, "expression") : null;
  const f = e?.nodeType === "FunctionCall" ? child(e, "expression") : null;
  return !!f && isEvent(f);
};

interface Unit {
  stmt: SolNode;
  nodes: IrNode[];
  reads: AccessPath[];
  writes: AccessPath[];
  call: boolean;
  emit: boolean;
  effect: boolean;
  top: boolean;
  decl: SolNode | null;
  bind: boolean;
}

function build(a: FileAnalysis, c: ContractAnalysis, ir: RoundIr, opts: MoveOptions, st: Progress): SplitEdit | null {
  const fn = ir.fn;
  const byIr = new Map<NodeId, IrNode>(fn.nodes.map((n) => [n.id, n]));
  const srcOf = (n: IrNode): IrNode["src"] => {
    if (n.src && n.src.astId >= 0) return n.src;
    const base = byIr.get(n.id.replace(TMP, ""));
    return base?.src && base.src.astId >= 0 ? base.src : null;
  };
  const sums = summarize(ir.unit);
  const hasCall = (n: IrNode) => {
    if (n.roles.has("Interaction")) return true;
    const d = summaryAt(sums, n)?.delta.q0;
    return d === "q1" || d === "q2";
  };
  const G = depGraph(ir.unit, fn, footprints(ir.unit), {});

  const heads = fn.nodes.filter((n) => n.kind === "LOOP_HEAD" && srcOf(n));
  const cands: { head: IrNode; loop: SolNode; cx: Ctx; file: string }[] = [];
  for (const h of heads) {
    const s = srcOf(h)!;
    const cx = ctxOf(a, s.file);
    const loop = cx?.byId.get(s.astId);
    if (!cx || !loop || !LOOPS.has(loop.nodeType)) continue;
    const { start, len } = parseSrc(loop.src);
    const inside = fn.nodes.filter((n) => {
      const x = srcOf(n);
      return !!x && x.file === s.file && x.start >= start && x.start < start + len;
    });
    if (!inside.some(hasCall)) continue;
    if (!cands.some((k) => k.loop.id === loop.id)) cands.push({ head: h, loop, cx, file: s.file });
  }
  if (cands.length === 0) return null;
  cands.sort((x, y) => parseSrc(x.loop.src).start - parseSrc(y.loop.src).start);
  const file = cands[0]!.file;
  const ctx = cands[0]!.cx;
  if (cands.some((k) => k.file !== file)) refuse("外部呼び出しを持つループが、2 つ以上のソースのファイルにまたがる");
  const text = (n: SolNode) => textOf(ctx, n).replace(/\s+/g, " ").trim();
  const lineOf = (n: SolNode) => a.locate(n.id)?.line ?? null;
  const at = (n: SolNode) => {
    const l = a.locate(n.id);
    return l ? `（${l.file}:${l.line}）` : "";
  };
  const short = (s: string) => (s.length > 70 ? `${s.slice(0, 67)}…` : s);
  const say = (n: SolNode) => `\`${short(text(n))}\`${at(n)}`;
  const v = a.compiled.solc.version;
  let fnDef: SolNode | undefined = cands[0]!.loop;
  while (fnDef && fnDef.nodeType !== "FunctionDefinition") fnDef = ctx.parent.get(fnDef.id);
  if (!fnDef) refuse("ループを含む関数の定義が見つからない");
  let pinnedHere = false;
  if ((opts.pinAst?.size ?? 0) > 0) walk(fnDef!, (n) => void (pinnedHere ||= opts.pinAst!.has(n.id)));
  if (pinnedHere) {
    st.checks.push("書き写した modifier の `_;` の後ろに、動かさない文があるので、ループは分けない");
    return null;
  }
  const source = ctx.buf.toString("utf8");
  const taken = (name: string) => new RegExp(`(?<![A-Za-z0-9_$])${name.replace(/[$]/g, "\\$")}(?![A-Za-z0-9_$])`).test(source);
  const used = new Set<string>();
  const freshName = (name: string) => {
    for (let k = 2; ; k++) {
      const x = `${name}__${k}`;
      if (!taken(x) && !used.has(x)) {
        used.add(x);
        return x;
      }
    }
  };

  const loopShape = (loop: SolNode, length: boolean): { body: SolNode; cond: SolNode; kDecl: SolNode; A: SolNode; B: SolNode } | BackNo => {
    if (loop.nodeType !== "ForStatement") return backFail(null, "while・do-while のループは分けない");
    const init = child(loop, "initializationExpression");
    const cond = child(loop, "condition");
    const update = child(loop, "loopExpression");
    const body = child(loop, "body");
    const decls = init?.nodeType === "VariableDeclarationStatement" ? nodesOf(init, "declarations") : [];
    const kDecl = decls.length === 1 ? decls[0]! : null;
    const A = init ? child(init, "initialValue") : null;
    if (!kDecl || !A) return backFail(null, "ループの初めが `uint k = 0` のような宣言でない");
    const simple = (x: SolNode | null) => !!x && (x.nodeType === "Identifier" || x.nodeType === "Literal");
    const refsK = (x: SolNode | null) => x?.nodeType === "Identifier" && x.referencedDeclaration === kDecl.id;
    if (!simple(A)) return backFail("B1", `ループの初め \`${short(text(A))}\` が、変数か定数でない`);
    if (cond?.nodeType !== "BinaryOperation" || !["<", "<="].includes(str(cond, "operator")) || !refsK(child(cond, "leftExpression"))) return backFail("B1", "ループの条件が `k < 上限`・`k <= 上限` の形でない");
    const B = child(cond, "rightExpression");
    const arr = length && B?.nodeType === "MemberAccess" && str(B, "memberName") === "length" ? child(B, "expression") : null;
    const arrDecl = arr?.nodeType === "Identifier" && typeof arr.referencedDeclaration === "number" ? ctx.byId.get(arr.referencedDeclaration) : undefined;
    const lenOk = arrDecl?.nodeType === "VariableDeclaration" && arrDecl.stateVariable !== true && ["memory", "calldata"].includes(str(arrDecl, "storageLocation"));
    if (!simple(B) && !lenOk) return backFail("B1", `ループの上限 \`${short(text(B!))}\` が、変数か定数${length ? "か、memory・calldata の局所変数の配列の長さ" : ""}でない`);
    const upd = update?.nodeType === "ExpressionStatement" ? child(update, "expression") : update;
    if (upd?.nodeType !== "UnaryOperation" || str(upd, "operator") !== "++" || !refsK(child(upd, "subExpression"))) return backFail("B1", "ループの更新が `k++` の形でない");
    const up = ctx.parent.get(loop.id);
    if (!up || (up.nodeType !== "Block" && up.nodeType !== "UncheckedBlock") || body?.nodeType !== "Block") return backFail(null, "ループか、その本体が、波括弧 `{ … }` の中の文でない");
    for (let o: SolNode | undefined = up; o && o.nodeType !== "FunctionDefinition" && o.nodeType !== "ModifierDefinition"; o = ctx.parent.get(o.id)) {
      if (LOOPS.has(o.nodeType)) return backFail("B1", "ループが、ほかのループの中にある");
    }
    let bad: BackNo | null = null;
    walk(body, (n) => {
      if (bad) return;
      if (n.nodeType === "Continue" || n.nodeType === "Break" || n.nodeType === "Return") bad = backFail("B1", `ループの中に ${say(n)}がある`);
      else if (LOOPS.has(n.nodeType)) bad = backFail(null, "ループの中に、別のループがある");
      else if (n.nodeType === "Assignment" && refsK(child(n, "leftHandSide"))) bad = backFail("B1", `ループの変数を本体で書き換える（${say(n)}）`);
      else if (n.nodeType === "UnaryOperation" && ["++", "--"].includes(str(n, "operator")) && refsK(child(n, "subExpression"))) bad = backFail("B1", `ループの変数を本体で書き換える（${say(n)}）`);
      else if (lenOk && n.nodeType === "Assignment" && child(n, "leftHandSide")?.nodeType === "Identifier" && child(n, "leftHandSide")!.referencedDeclaration === arrDecl!.id) bad = backFail("B1", `ループの上限の配列を本体で書き換える（${say(n)}）`);
    });
    if (bad) return bad;
    return { body: body!, cond: cond!, kDecl, A, B: B! };
  };

  const shapeText = (loop: SolNode, sh: { cond: SolNode; kDecl: SolNode; A: SolNode; B: SolNode }): string => {
    const upd = child(loop, "loopExpression");
    const bound = sh.B.nodeType === "MemberAccess" ? `上限 \`${short(text(sh.B))}\` は、本体で書き換えない memory・calldata の配列の長さ` : `上限 \`${short(text(sh.B))}\` は変数か定数`;
    return (
      `ループ${at(loop)}の初め \`${short(text(sh.A))}\` は変数か定数、${bound}で、条件は \`${short(text(sh.cond))}\`、更新は \`${upd ? short(text(upd)) : ""}\`。` +
      `ループの変数 \`${str(sh.kDecl, "name")}\` を本体で書き換えず、本体に continue・break・return が無く、ほかのループの中でもない`
    );
  };
  type Done = { info: Progress["loops"][number]; conds: BackCheck["conds"]; pre: BackCheck["pre"]; moved: string; after: string[] };

  const calleeSplit = (loop: SolNode, stmt: SolNode): (Done & { edit: SplitEdit["loops"][number] }) | BackNo | null => {
    const shape = loopShape(loop, true);
    const init = child(loop, "initializationExpression");
    const k0 = init?.nodeType === "VariableDeclarationStatement" ? nodesOf(init, "declarations")[0] : undefined;
    const lc: LoopCalleeCx = { ctx, file, unit: ir.unit, fnDef: fnDef!, loopVar: isBackNo(shape) ? (k0?.id ?? -1) : shape.kDecl.id, say, at, short, text };
    const plan = planLoopCallee(lc, loop, stmt);
    if (!plan || isBackNo(plan)) return plan;
    if (isBackNo(shape)) return backFail(shape.cond, `呼び先 \`${plan.fName}\` を分けてもループを分けられない: ${shape.why}`);
    const { cond, kDecl, A, B } = shape;
    const f = ctx.byId.get(plan.fnId)!;
    const pick = (base: string, clash: boolean) => {
      if (!clash && !taken(base) && !used.has(base)) {
        used.add(base);
        return base;
      }
      return freshName(base);
    };
    const effects = pick(`__ceiSplit_${plan.fName}_effects`, false);
    const send = pick(`__ceiSplit_${plan.fName}_send`, false);
    const near = new Set<string>();
    walk(fnDef!, (n) => void (n.nodeType === "VariableDeclaration" && near.add(str(n, "name"))));
    for (const n of ctx.byId.values()) {
      if (n.nodeType === "ContractDefinition") {
        near.add(str(n, "name"));
        for (const m of nodesOf(n, "nodes")) if (str(m, "name")) near.add(str(m, "name"));
      }
    }
    const names = plan.pass.map((p) => ({ name: near.has(p.name) || used.has(p.name) ? freshName(p.name) : (used.add(p.name), p.name), array: freshIdx("__ceiVal") }));
    const newK = freshName(str(kDecl, "name"));
    const edit: SplitEdit["loops"][number] = {
      forId: loop.id,
      back: [],
      copy: [],
      drop: [],
      wide: { loopVar: { decl: kDecl.id, newName: newK }, start: A.id, bound: B.id, inclusive: str(cond, "operator") === "<=", back: [], ifs: [], carry: [] },
      callee: {
        stmtId: plan.stmtId,
        callId: plan.callId,
        fnId: plan.fnId,
        contractId: plan.contractId,
        spec: { cut: plan.cut, pass: plan.pass.map((p) => ({ decl: p.decl })), effects, send, ret: plan.ret, moved: plan.moved },
        names,
      },
    };
    const callN = ctx.byId.get(plan.callId)!;
    const argText = nodesOf(callN, "arguments").map((x) => text(x)).join(", ");
    const e = child(stmt, "expression");
    const lhsText = e?.nodeType === "Assignment" ? `${text(child(e, "leftHandSide")!)} = ` : "";
    const info: Progress["loops"][number] = {
      line: lineOf(loop),
      front: [`${names.length > 0 ? `(${plan.pass.map((p, k) => `${p.type} ${names[k]!.name}`).join(", ")}) = ` : ""}${effects}(${argText})`],
      back: [`${lhsText}${send}(${argText}${names.length > 0 ? `, ${names.map((n) => n.name).join(", ")}` : ""})`],
      copied: names.map((n) => ({ from: n.name, to: `${n.array}[…]` })),
      dropped: [],
      wide: true,
      callee: { name: plan.fName, line: lineOf(f), call: lineOf(stmt), effects, send, moved: plan.movedText, pass: plan.pass.map((p) => p.name) },
    };
    const hasIdx = e?.nodeType === "Assignment" && child(e, "leftHandSide")?.nodeType === "IndexAccess";
    const recalc = [...(nodesOf(callN, "arguments").length > 0 ? ["呼び出しの実引数"] : []), ...(hasIdx ? ["左辺の添字"] : [])];
    const conds: BackCheck["conds"] = [
      {
        cond: "B1",
        text:
          `${say(stmt)}の呼び先 \`${plan.fName}\`${at(f)}を、外部呼び出しの前までの \`${effects}\` と、外部呼び出しからの \`${send}\` の 2 つの関数に分けて足した` +
          `（呼び先の分割。元の \`${plan.fName}\` は残す）。\`${send}\` は storage に書かない。${shapeText(loop, shape)}`,
      },
      { cond: "B2", text: `\`${effects}\` に入る文は、\`${send}\` に入る文が変える場所（この契約の残高を含む）を読まない` },
      {
        cond: "B3",
        text:
          plan.movedText.length > 0
            ? `view の呼び出しを含む検査 ${plan.movedText.map((s) => `\`${short(s.replace(/\s+/g, " "))}\``).join("・")}は、\`${send}\` の先頭（後ろのループの、その回の外部呼び出しの前）へ移した。view の呼び先が、この契約の書いた状態を読み返さない、という前提に頼る（読み取り専用の再入。D1 も数えない）`
            : `\`${effects}\` に入る文は、view の外部呼び出しを含まない`,
      },
      {
        cond: "B4",
        text:
          `\`${send}\` に入る文は、\`${effects}\` に入る文の書く場所を読まない` +
          `${names.length > 0 ? `。\`${send}\` が使う ${plan.pass.map((p) => `\`${p.name}\``).join("・")}は、前のループで配列（${names.map((n) => `\`${n.array}\``).join("・")}）に記録して渡す（値の記録）` : ""}` +
          `${recalc.length > 0 ? `。${recalc.join("と")}は、状態変数・残高・ループの中で書き換える変数を読まず、後ろのループで計算し直しても同じ値になる` : ""}`,
      },
    ];
    const pre: BackCheck["pre"] = ["呼び先の分割", ...(names.length > 0 ? (["値の記録"] as const) : [])];
    const moved = `外部呼び出しを後ろのループへ回した: ループ${at(loop)}の前のループで \`${effects}\`、後ろのループで \`${send}\` を呼ぶ（後ろのループの変数は \`${newK}\`）`;
    const after = ["分けた後は、すべての回の検査と書き込みが、最初の外部呼び出しより前に実行される。revert する入力は変わらないが、どの文で止まるかは変わりうる"];
    return { edit, info, conds, pre, moved, after };
  };

  const wideSplit = (loop: SolNode): (Done & { wide: WideSplit }) | BackNo | null => {
    const shape = loopShape(loop, false);
    if (isBackNo(shape)) return shape;
    const { body, cond, kDecl, A, B } = shape;
    const inBody = (x: SolNode) => {
      const b = parseSrc(body.src as string);
      const r = parseSrc(x.src as string);
      return r.start >= b.start && r.start < b.start + b.len;
    };

    const back: SolNode[] = [];
    const ifs: SolNode[] = [];
    const front: SolNode[] = [];
    const sortOut = (stmts: SolNode[]): BackNo | null => {
      for (const s0 of stmts) {
        const ns = nodesIn(s0);
        if (!ns.some(hasCall)) {
          front.push(s0);
          continue;
        }
        if (s0.nodeType === "ExpressionStatement" && child(s0, "expression")?.nodeType === "FunctionCall" && !ns.some((n) => G.node.get(n.id)?.effect || n.roles.has("Effect"))) {
          back.push(s0);
          continue;
        }
        if (s0.nodeType === "IfStatement") {
          const c0 = child(s0, "condition")!;
          if (nodesIn(c0).some(hasCall)) return backFail("B1", `${say(s0)}の条件が、外部呼び出しを含む`);
          const tb = child(s0, "trueBody");
          const fb = child(s0, "falseBody");
          if (tb?.nodeType !== "Block" || (fb && fb.nodeType !== "Block")) return backFail(null, `${say(s0)}の枝が、波括弧 \`{ … }\` でない`);
          ifs.push(s0);
          const r1 = sortOut(stmtsOf(tb));
          if (r1) return r1;
          if (fb) {
            const r2 = sortOut(stmtsOf(fb));
            if (r2) return r2;
          }
          continue;
        }
        return backFail("B1", `${say(s0)}が、外部呼び出しと、ほかの処理（書き込み・結果の読み）を 1 つの文で行う`);
      }
      return null;
    };
    const r0 = sortOut(stmtsOf(body));
    if (r0) return r0;
    if (back.length === 0) return null;
    const feet = (ss: SolNode[]) => ss.flatMap(nodesIn).map((n) => G.node.get(n.id)).filter((f): f is NonNullable<typeof f> => !!f);
    const frontFeet = feet(front);
    if (!frontFeet.some((f) => f.effect)) return null;
    const frontWrites = frontFeet.flatMap((f) => f.writes).filter((p) => ["storage", "transient", "local", "memory"].includes(p.space));

    const isBack = new Set(back.map((x) => x.id));
    const hasBack = (b: SolNode | null) => {
      let y = false;
      if (b) walk(b, (n) => void (y ||= isBack.has(n.id)));
      return y;
    };
    const ifPlan: WideSplit["ifs"] = [];
    for (const s0 of ifs) {
      const branch = fn.nodes.filter((n) => n.kind === "BRANCH" && srcOf(n)?.astId === s0.id);
      const condReads = [...branch, ...nodesIn(child(s0, "condition")!)].flatMap((n) => [...(G.node.get(n.id)?.reads ?? []), ...n.reads]);
      if (branch.length === 0) return backFail(null, `${say(s0)}の分岐が見つからない（CeiMend の内部の不整合）`);
      const dirty = condReads.some((r) => frontWrites.some((w) => mayOverlap(w, r)));
      if (dirty && hasBack(child(s0, "falseBody"))) return backFail("B4", `${say(s0)}は、条件が前のループの書く場所を読み、else の側にも外部呼び出しがある`);
      ifPlan.push({ id: s0.id, flag: dirty ? freshIdx("__ceiHit") : null });
    }

    const frontSt = frontWrites.filter((p) => p.space === "storage" || p.space === "transient");
    const carry = new Map<number, SolNode>();
    for (const b of back) {
      const hit = feet([b]).flatMap((f) => f.reads).find((r) => (r.space === "storage" || r.space === "transient") && frontSt.some((w) => mayOverlap(w, r)));
      if (hit) return backFail("B4", `${say(b)}が、前のループの書く \`${showPath(hit)}\` を読む。分けると、すべての回の書き込みの後の値を読むことになる`);
      let why: string | null = null;
      walk(b, (x) => {
        if (why || x.nodeType !== "Identifier" || typeof x.referencedDeclaration !== "number") return;
        const d = ctx.byId.get(x.referencedDeclaration);
        if (d?.nodeType !== "VariableDeclaration" || d.stateVariable === true || d.id === kDecl.id) return;
        if (inBody(d)) {
          const t = typeString(d);
          if (!/^(uint\d*|int\d*|address|bool|bytes\d+)$/.test(t)) why = `${say(b)}が使う \`${str(d, "name")}\` は値型でないので、後ろのループへ渡せない`;
          else carry.set(d.id, d);
          return;
        }
        let written = false;
        walk(body, (y) => {
          const lhs = y.nodeType === "Assignment" ? child(y, "leftHandSide") : y.nodeType === "UnaryOperation" ? child(y, "subExpression") : null;
          if (lhs?.nodeType === "Identifier" && lhs.referencedDeclaration === d.id) written = true;
        });
        if (written) why = `${say(b)}が使う \`${str(d, "name")}\` を、ループの中で書き換える`;
      });
      if (why) return backFail("B4", why);
    }
    const wide: WideSplit = {
      loopVar: { decl: kDecl.id, newName: freshName(str(kDecl, "name")) },
      start: A.id,
      bound: B!.id,
      inclusive: str(cond, "operator") === "<=",
      back: back.map((x) => x.id),
      ifs: ifPlan,
      carry: [...carry.values()].map((d) => ({
        decl: d.id,
        array: freshIdx("__ceiVal"),
        type: typeString(d),
        td: { typeIdentifier: String((d.typeDescriptions as { typeIdentifier?: string })?.typeIdentifier ?? ""), typeString: typeString(d) },
      })),
    };
    let frontText = stmtsOf(body).map((x) => text(x)).join(" ");
    for (const b of back) frontText = frontText.replace(text(b), "").replace(/\s+/g, " ").replace(/\{ \}/g, "{}");
    const info: Progress["loops"][number] = {
      line: lineOf(loop),
      front: [frontText.trim()],
      back: back.map((x) => text(x)),
      copied: wide.carry.map((k) => ({ from: str(carry.get(k.decl)!, "name"), to: `${k.array}[…]` })),
      dropped: [],
      wide: true,
    };
    const flags = ifPlan.filter((x) => x.flag);
    const conds: BackCheck["conds"] = [
      { cond: "B1", text: `${shapeText(loop, shape)}。外部呼び出しを含む if の条件は外部呼び出しを含まず、後ろへ回す文は、書き込み・結果の読みを同じ文で行わない` },
      { cond: "B2", text: `後ろへ回す文（${back.map((x) => say(x)).join("・")}）は、呼び出しだけの文で、結果を変数に受けない。前のループに残る文は、その結果を使わない` },
      { cond: "B3", text: "前のループに残る文は、違反に数える外部呼び出しを含まない" },
      {
        cond: "B4",
        text:
          "後ろへ回す文は、前のループの書く storage を読まず、ループの外で宣言して本体で書き換える局所変数も使わない" +
          `${wide.carry.length > 0 ? `。後ろへ回す文が使う ${wide.carry.map((k) => `\`${str(carry.get(k.decl)!, "name")}\``).join("・")}は、前のループで配列（${wide.carry.map((k) => `\`${k.array}\``).join("・")}）に記録して渡す（値の記録）` : ""}` +
          `${flags.length > 0 ? `。条件が前のループの書く場所を読む if ${flags.length} つは、前のループで「本体を通ったか」を配列（${flags.map((x) => `\`${x.flag}\``).join("・")}）に記録し、後ろのループはそれで分かれる（値の記録）` : ""}` +
          `${ifPlan.length > flags.length ? `。ほかの if ${ifPlan.length - flags.length} つは、後ろのループで条件を計算し直す` : ""}`,
      },
    ];
    const pre: BackCheck["pre"] = wide.carry.length > 0 || flags.length > 0 ? ["値の記録"] : [];
    const moved =
      `外部呼び出しを後ろのループへ回した: ループ${at(loop)}の前のループに、外部呼び出しの文 ${back.length} つを除いた本体、後ろのループに、その外部呼び出しの文。` +
      `後ろのループの変数は \`${wide.loopVar.newName}\`（STATICCALL で呼ぶ関数に書き換えた呼び出しのあるループの、広げた分け方）`;
    const after = ["分けた後は、すべての回の書き込みが、最初の外部呼び出しより前に実行される。前のループの STATICCALL の呼び出しは、前の回の外部呼び出しより先に実行される（答えが前の回の外部呼び出しに依らない、という仮定）"];
    return { wide, info, conds, pre, moved, after };
  };
  const edits: SplitEdit["loops"] = [];
  const nodesIn = (s: SolNode): IrNode[] => {
    const { start, len } = parseSrc(s.src as string);
    return fn.nodes.filter((n) => {
      const x = srcOf(n);
      return !!x && x.file === file && x.start >= start && x.start < start + len;
    });
  };
  const freshIdx = (base: string) => {
    for (let k = 0; ; k++) {
      const x = `${base}${k}`;
      if (!taken(x) && !used.has(x)) {
        used.add(x);
        return x;
      }
    }
  };
  for (const { head, loop } of cands) {
    const L = `ループ${at(loop)}を、書き込みのループと外部呼び出しのループに分けられない: `;
    let form: BackCheck["form"] = "基本";
    const no = (cond: BackCond | null, why: string) => {
      st.checks.push(L + backNo(cond, why));
      st.back.push({ line: lineOf(loop), form, ok: false, failed: cond, conds: [], pre: [], refused: "外部呼び出しを後ろのループへ回す" });
    };
    const done = (d: Done) => {
      st.loops.push(d.info);
      st.back.push({ line: lineOf(loop), form, ok: true, failed: null, conds: d.conds, pre: d.pre, refused: null });
      st.checks.push(...d.conds.map((x) => backOk(x.cond, x.text)), d.moved, ...d.after);
    };
    let helperIn = false;
    walk(loop, (n) => {
      if (n.nodeType !== "FunctionCall") return;
      const ex = child(n, "expression");
      const ref = ex?.nodeType === "Identifier" && typeof ex.referencedDeclaration === "number" ? ctx.byId.get(ex.referencedDeclaration) : undefined;
      if (ref && viewHelperOf(ref)) helperIn = true;
    });
    if (helperIn) {
      form = "広げた形";
      const r = wideSplit(loop);
      if (isBackNo(r)) {
        no(r.cond, r.why);
        continue;
      }
      if (!r) continue;
      edits.push({ forId: loop.id, back: [], copy: [], drop: [], wide: r.wide });
      done(r);
      continue;
    }
    if (loop.nodeType !== "ForStatement") {
      no(null, "while・do-while のループは分けない");
      continue;
    }
    if (v[0] === 0 && v[1] < 5) {
      no(null, "solc 0.5 より前では、同じ名前の変数を 2 つのループで宣言できない");
      continue;
    }
    const init = child(loop, "initializationExpression");
    const cond = child(loop, "condition");
    const update = child(loop, "loopExpression");
    const body = child(loop, "body");
    if (init?.nodeType !== "VariableDeclarationStatement") {
      no(null, "ループの初めが `uint i = 0` のような宣言でない");
      continue;
    }
    if (!update || !cond) {
      no("B1", "ループの条件か、更新の式が無い");
      continue;
    }
    const up = ctx.parent.get(loop.id);
    if (!up || (up.nodeType !== "Block" && up.nodeType !== "UncheckedBlock") || body?.nodeType !== "Block") {
      no(null, "ループか、その本体が、波括弧 `{ … }` の中の文でない");
      continue;
    }
    let outer: SolNode | undefined = up;
    let nested = false;
    for (; outer && outer.nodeType !== "FunctionDefinition" && outer.nodeType !== "ModifierDefinition"; outer = ctx.parent.get(outer.id)) nested ||= LOOPS.has(outer.nodeType);
    if (nested) {
      no("B1", "ループが、ほかのループの中にある");
      continue;
    }
    let jump: SolNode | null = null;
    let innerLoop = false;
    walk(body!, (n) => {
      if (n.nodeType === "Continue" || n.nodeType === "Break" || n.nodeType === "Return") jump ??= n;
      if (LOOPS.has(n.nodeType)) innerLoop = true;
    });
    if (jump) {
      no("B1", `ループの中に ${say(jump)}がある`);
      continue;
    }
    if (innerLoop) {
      no(null, "ループの中に、別のループがある");
      continue;
    }

    const stmts = stmtsOf(body);
    const range = (s: SolNode) => parseSrc(s.src);
    const units: Unit[] = stmts.map((stmt) => {
      const { start, len } = range(stmt);
      const nodes = fn.nodes.filter((n) => {
        const x = srcOf(n);
        return !!x && x.file === file && x.start >= start && x.start < start + len;
      });
      const ds = stmt.nodeType === "VariableDeclarationStatement" ? nodesOf(stmt, "declarations") : [];
      const all = stmt.nodeType === "VariableDeclarationStatement" && Array.isArray(stmt.declarations) ? (stmt.declarations as unknown[]) : [];
      const decl = ds.length === 1 && all.length === 1 && child(stmt, "initialValue") ? ds[0]! : null;
      const bind = !!decl && str(decl, "storageLocation") === "storage";
      const feet = nodes.map((n) => G.node.get(n.id)).filter((f): f is NonNullable<typeof f> => !!f);
      const reads = feet.flatMap((f) => f.reads).filter((p) => !(bind && p.space === "storage"));
      return {
        stmt,
        nodes,
        reads,
        writes: feet.flatMap((f) => f.writes),
        call: nodes.some(hasCall),
        emit: isEmit(stmt),
        effect: feet.some((f) => f.effect),
        top: feet.some((f) => f.top),
        decl,
        bind,
      };
    });
    const topU = units.find((u) => u.top);
    if (topU) {
      no(null, `${say(topU.stmt)}が、中身の分からない呼び出し（インラインアセンブリ・本体の無い関数）を含む`);
      continue;
    }
    const both = units.find((u) => u.call && u.effect);
    if (both) {
      const r = calleeSplit(loop, both.stmt);
      if (!r) no("B1", `${say(both.stmt)}が、外部呼び出しと書き込みの両方を行う`);
      else if (isBackNo(r)) {
        form = "呼び先を分ける形";
        no(r.cond ?? "B1", `${say(both.stmt)}が、外部呼び出しと書き込みの両方を行い、${r.why}`);
      } else {
        form = "呼び先を分ける形";
        edits.push(r.edit);
        done(r);
      }
      continue;
    }
    const kc = units.find((u) => [...u.reads, ...u.writes].some((p) => p.space === "callee"));
    if (kc) {
      const names = [...new Set(kc.nodes.flatMap((n) => n.uncounted ?? []).flatMap((u) => u.contracts))].map((x) => `\`${x}\``).join("・");
      no("B3", `ループの中の ${say(kc.stmt)}は、この契約が作った契約${names ? ` ${names}` : ""} への呼び出しで、違反の外部呼び出しに数えないが、呼び出しどうしの順を保つ必要があるので、ループを分けない`);
      continue;
    }

    const headFoot = G.node.get(head.id);
    const headReads = headFoot?.reads.filter((p) => p.space === "storage" || p.space === "local" || p.space === "memory" || p.space === "balance") ?? [];
    if (headReads.some((p) => p.space === "local" && /^t\d+$/.test(p.base))) {
      no("B1", `ループの条件 \`${short(text(cond))}\` が \`&&\`・\`||\`・関数の呼び出しを含み、条件が読む場所を調べられない`);
      continue;
    }
    const upd = fn.nodes.filter((n) => n.kind === "UPDATE" && n.parent === head.id);
    const updFoot = upd.map((n) => G.node.get(n.id)).filter((f): f is NonNullable<typeof f> => !!f);
    if (upd.some(hasCall) || updFoot.some((f) => f.effect || f.top)) {
      no("B1", `ループの更新の式 \`${short(text(update))}\` が、呼び出しか書き込みを含む`);
      continue;
    }
    const data = (p: AccessPath) => p.space === "storage" || p.space === "local" || p.space === "memory" || p.space === "balance";
    const headAll = [...headReads, ...updFoot.flatMap((f) => [...f.reads, ...f.writes]).filter(data)];
    const clash = units.flatMap((u) => u.writes.filter(data).map((w) => ({ u, w }))).find(({ w }) => headAll.some((p) => mayOverlap(p, w)));
    if (clash) {
      no("B1", `ループの条件・更新が読む \`${showPath(clash.w)}\` を、ループの中の ${say(clash.u.stmt)}が書く。分けると、後ろのループの回る回数が変わる`);
      continue;
    }

    const bodyWrites = units.flatMap((u) => u.writes.filter(data).map((w) => ({ u, w })));
    const movedReq = units.filter((u) => !u.call && isViewRequire(u.stmt) && !bodyWrites.some(({ u: w0, w }) => w0 !== u && u.reads.some((r) => mayOverlap(w, r))));
    const B = new Set<Unit>(units.filter((u) => u.call || u.emit || movedReq.includes(u)));
    const carried = (p: AccessPath) => p.space === "local" || p.space === "returndata" || p.space === "balance" || p.space === "memory";
    for (let changed = true; changed; ) {
      changed = false;
      const gw = [...B].filter((u) => !u.emit || u.call).flatMap((u) => u.writes.filter(carried));
      for (const u of units) {
        if (B.has(u)) continue;
        if (u.reads.some((r) => carried(r) && gw.some((w) => mayOverlap(w, r)))) {
          B.add(u);
          changed = true;
        }
      }
    }
    const A = units.filter((u) => !B.has(u));
    const back = units.filter((u) => B.has(u));
    const eInB = back.find((u) => u.effect && !u.call);
    if (eInB) {
      const g = back.find((u) => u.call)!;
      no("B2", `書き込み ${say(eInB.stmt)}が、外部呼び出し ${say(g.stmt)}の結果を使う`);
      continue;
    }
    const wSt = A.flatMap((u) => u.writes.filter((p) => p.space === "storage" || p.space === "transient").map((w) => ({ u, w })));
    const wLoc = A.filter((u) => u.stmt.nodeType !== "VariableDeclarationStatement").flatMap((u) => u.writes.filter((p) => p.space === "local" || p.space === "memory").map((w) => ({ u, w })));
    let bad: string | null = null;
    for (const b of back) {
      const hitSt = wSt.find(({ w }) => [...b.reads, ...b.writes].some((p) => mayOverlap(p, w)));
      if (hitSt) {
        bad = `${say(b.stmt)}が、ループの中の書き込み ${say(hitSt.u.stmt)}の書く \`${showPath(hitSt.w)}\` を読む。分けると、すべての回の書き込みの後の値を読むことになる`;
        break;
      }
      const hitLoc = wLoc.find(({ w }) => b.reads.some((p) => mayOverlap(p, w)));
      if (hitLoc) {
        bad = `${say(b.stmt)}が、回ごとに書き換わる局所変数 \`${hitLoc.w.base}\` を読む`;
        break;
      }
    }
    if (bad) {
      no("B4", bad);
      continue;
    }

    const declOf = new Map<number, Unit>();
    for (const u of A) {
      if (u.stmt.nodeType !== "VariableDeclarationStatement") continue;
      for (const d of nodesOf(u.stmt, "declarations")) declOf.set(d.id, u);
    }
    const refs = (s: SolNode): Unit[] => {
      const out: Unit[] = [];
      walk(s, (n) => {
        const u = typeof n.referencedDeclaration === "number" ? declOf.get(n.referencedDeclaration) : undefined;
        if (u && u.stmt.id !== s.id && !out.includes(u)) out.push(u);
      });
      return out;
    };
    const copy = new Set<Unit>();
    const work = back.flatMap((b) => refs(b.stmt));
    while (work.length > 0) {
      const u = work.pop()!;
      if (copy.has(u)) continue;
      copy.add(u);
      work.push(...refs(u.stmt));
    }
    for (const u of copy) {
      if (!u.decl) {
        bad = `外部呼び出しが使う ${say(u.stmt)}が、初期値つきの 1 つの変数の宣言でない`;
        break;
      }
      if (u.nodes.some((n) => n.kind === "CALL") || u.call) {
        bad = `外部呼び出しが使う宣言 ${say(u.stmt)}が、関数の呼び出しを含む`;
        break;
      }
      const hit = [...wSt, ...wLoc].find(({ w, u: w0 }) => w0 !== u && u.reads.some((p) => mayOverlap(p, w)));
      if (hit) {
        bad = `外部呼び出しが使う宣言 ${say(u.stmt)}を計算し直すと、ループの中の書き込み ${say(hit.u.stmt)}の後の値になる`;
        break;
      }
    }
    if (bad) {
      no("B4", bad);
      continue;
    }
    const keep = new Set<Unit>(A);
    for (let changed = true; changed; ) {
      changed = false;
      for (const u of copy) {
        if (!keep.has(u)) continue;
        const usedByFront = [...keep].some((x) => x !== u && refs(x.stmt).includes(u));
        if (!usedByFront) {
          keep.delete(u);
          changed = true;
        }
      }
    }
    const declared = new Set<string>();
    walk(body!, (n) => void (n.nodeType === "VariableDeclaration" && str(n, "name") && declared.add(str(n, "name"))));
    const useful = [...keep].some((u) => u.effect || u.writes.some((p) => (p.space === "local" || p.space === "memory") && !declared.has(p.base) && !/^t\d+$/.test(p.base)));
    if (!useful) continue;

    const copies = units.filter((u) => copy.has(u)).map((u) => ({ stmt: u.stmt.id, decl: u.decl!.id, newName: freshName(str(u.decl!, "name")), unit: u }));
    const dropped = units.filter((u) => copy.has(u) && !keep.has(u));
    edits.push({ forId: loop.id, back: back.map((u) => u.stmt.id), copy: copies.map(({ stmt, decl, newName }) => ({ stmt, decl, newName })), drop: dropped.map((u) => u.stmt.id) });
    done({
      info: {
        line: lineOf(loop),
        front: units.filter((u) => keep.has(u)).map((u) => text(u.stmt)),
        back: back.map((u) => text(u.stmt)),
        copied: copies.map((k) => ({ from: str(k.unit.decl!, "name"), to: k.newName })),
        dropped: dropped.map((u) => text(u.stmt)),
      },
      conds: [
        { cond: "B1", text: `ループ${at(loop)}は、ほかのループの中に無い for 文で、本体に continue・break・return が無い。外部呼び出しと書き込みを 1 つの文で行う文が無く、ループの条件・更新の式が読む場所を、本体が書かない` },
        { cond: "B2", text: "前のループに残る書き込みは、外部呼び出しの結果を使わない（結果を読む文は、外部呼び出しの文と一緒に後ろのループへ回す）" },
        {
          cond: "B3",
          text:
            "前のループに残る文は、違反に数える外部呼び出しも、この契約が作った契約への呼び出しも含まない" +
            `${movedReq.length > 0 ? `。view の呼び出しを含む検査 ${movedReq.map((u) => say(u.stmt)).join("・")}は、後ろのループの、その回の外部呼び出しの前へ移した。view の呼び先が、この契約の書いた状態を読み返さない、という前提に頼る（読み取り専用の再入。D1 も数えない）` : ""}`,
        },
        {
          cond: "B4",
          text:
            "後ろへ回す文は、前のループの書く storage も、回ごとに書き換わる局所変数も読まない" +
            `${copies.length > 0 ? `。後ろへ回す文が使う宣言 ${copies.map((k) => `\`${str(k.unit.decl!, "name")}\``).join("・")}は、呼び出しを含まず、前のループの書き込みの後に計算し直しても同じ値なので、新しい名前（${copies.map((k) => `\`${k.newName}\``).join("・")}）で後ろのループへ書き写した` : ""}`,
        },
      ],
      pre: [],
      moved:
        `外部呼び出しを後ろのループへ回した: ループ${at(loop)}の前のループに、外部呼び出しの文・その結果を読む文・emit を除いた ${keep.size} 文、後ろのループに、除いた ${back.length} 文` +
        `${dropped.length > 0 ? `。前のループが使わない宣言 ${dropped.length} 文は、前のループから消した` : ""}`,
      after: ["分けた後は、すべての回の検査と書き込みが、最初の外部呼び出しより前に実行される。revert する入力は変わらないが、どの文で止まるかは変わりうる"],
    });
  }
  if (edits.length === 0) return null;
  st.checks = [...st.checks.filter((x) => !x.includes("に分けられない: ")), ...st.checks.filter((x) => x.includes("に分けられない: "))];

  const contract = c.front.def.name;
  const edit: SplitEdit = { file, contract, fnName: fn.name, fnId: fnDef!.id, loops: edits };

  const p = inlineSources(a.compiled, [], a.locate, [], [edit]);
  if (typeof p === "string") refuse(p);
  const comp = (p as Exclude<typeof p, string>).comp;
  const a2 = analyzeCompiled(comp, { norm: a.norm, assumptions: c.unit.assumptions, contract });
  const c2 = a2.contracts.find((x) => x.front.def.name === contract);
  const fn2 = c2?.unit.functions.find((f) => f.name === fn.name);
  const built = fn2 && c2!.built.get(fn2.name);
  if (!c2 || !fn2 || !built) return refuse(`ループを分けたソースで、関数 \`${fn.name}\` を解析できない`);
  const r2: RoundIr = { unit: c2.unit, fn: fn2, built };
  const w = violationOf(r2);
  if (!w) {
    st.then = null;
    st.checks.push("分けただけで CEI の違反が無くなった（並べ替えは要らない）");
    return edit;
  }
  const o2 = planFrom(a2, c2, r2, w, { ...opts, noT4: true, noBal: true, noSplit: true, depth: (opts.depth ?? 0) + 1 });
  st.after = o2;
  st.then = o2.verdict;
  if (!DONE.includes(o2.verdict)) {
    const why = o2.repair?.reason ?? o2.rounds.at(-1)?.reason ?? null;
    refuse(`ループを分けた後も、書き込みを外部呼び出しの前へ動かせない（分けたソースでの判定: ${VERDICT_TEXT[o2.verdict]}${why ? `。${why}` : ""}）`);
  }
  st.checks.push(`分けたソースで直した: ${DONE_TEXT[o2.verdict] ?? VERDICT_TEXT[o2.verdict]}`);
  return edit;
}
