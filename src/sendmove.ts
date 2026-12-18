import type { SolNode } from "./frontend/solc_ast.ts";
import { child, isNode, nodesOf, parseSrc, str, typeString, walk } from "./frontend/solc_ast.ts";
import type { AccessPath, IrNode } from "./ir/types.ts";
import { mayOverlap } from "./ir/types.ts";
import { footprints, summarize, summaryAt } from "./ir/summary.ts";
import { depGraph } from "./dep/graph.ts";
import type { SendMoveEdit } from "./emit/sendmove_ast.ts";
import { analyzeCompiled } from "./pipeline.ts";
import type { ContractAnalysis, FileAnalysis } from "./pipeline.ts";
import { planFrom, violationOf } from "./move.ts";
import type { MoveOptions, MoveOutcome, RoundIr, Verdict } from "./move.ts";
import { showLoc, TMP } from "./repair/sites.ts";
import { backNo, backOk } from "./repair/back.ts";
import type { BackCheck, BackCond } from "./repair/back.ts";
import type { Step } from "./repair/types.ts";
import { inlineSources } from "./t4.ts";
import { Refuse, refuse, textOf } from "./t1.ts";
import type { Ctx } from "./t1.ts";
import { VERDICT_TEXT } from "./render.ts";

export interface SendMoveResult {
  ok: boolean;
  reason: string | null;
  moved: { from: number | null; before: number | null } | null;
  write: number | null;
  then: Verdict | null;
  checks: string[];
  back: BackCheck | null;
  edit: SendMoveEdit | null;
  after: MoveOutcome | null;
}

type Progress = Omit<SendMoveResult, "ok" | "reason" | "edit">;

const DONE: Verdict[] = ["T0", "T1", "T2", "T3"];
const DONE_TEXT: Partial<Record<Verdict, string>> = { T0: "T0", T1: "T1（読みの退避）", T2: "T2（退避・復元）", T3: "T3（前へ出す）" };
const UINT = /^uint\d*$/;

export function planSendMove(a: FileAnalysis, c: ContractAnalysis, ir: RoundIr, reason: string | null, opts: MoveOptions): SendMoveResult | null {
  if (!reason || !reason.startsWith("条件 2")) return null;
  const v = a.compiled.solc.version;
  if (v[0] === 0 && v[1] < 8) return null;
  const st: Progress = { moved: null, write: null, then: null, checks: [], back: null, after: null };
  try {
    const edit = build(a, c, ir, opts, st);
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

const stmtsOf = (block: unknown): SolNode[] => (isNode(block) && Array.isArray(block.statements) ? (block.statements as unknown[]).filter(isNode) : []);
const tid = (n: SolNode | null | undefined): string => String((n?.typeDescriptions as { typeIdentifier?: string } | undefined)?.typeIdentifier ?? "");

function sendOf(call: SolNode): { kind: "call" | "send" | "transfer"; value: SolNode } | null {
  if (call.nodeType !== "FunctionCall") return null;
  const callee = child(call, "expression");
  const args = nodesOf(call, "arguments");
  if (callee?.nodeType === "FunctionCallOptions") {
    const inner = child(callee, "expression");
    const names = Array.isArray(callee.names) ? (callee.names as string[]) : [];
    const opts = nodesOf(callee, "options");
    if (inner?.nodeType !== "MemberAccess" || str(inner, "memberName") !== "call") return null;
    if (names.length !== 1 || names[0] !== "value" || opts.length !== 1) return null;
    const empty = args.length === 1 && args[0]!.nodeType === "Literal" && (args[0]!.value === "" || args[0]!.hexValue === "");
    return empty ? { kind: "call", value: opts[0]! } : null;
  }
  if (callee?.nodeType === "MemberAccess" && (str(callee, "memberName") === "send" || str(callee, "memberName") === "transfer") && args.length === 1) {
    if (!/^t_function_(send|transfer)/.test(tid(callee))) return null;
    return { kind: str(callee, "memberName") as "send" | "transfer", value: args[0]! };
  }
  return null;
}

const isExternal = (call: SolNode): boolean => {
  if (call.nodeType !== "FunctionCall") return false;
  if (str(call, "kind") !== "functionCall") return false;
  let f = child(call, "expression");
  if (f?.nodeType === "FunctionCallOptions") f = child(f, "expression");
  const t = tid(f);
  return /^t_function_(external|barecall|baredelegatecall|barestaticcall|send|transfer|creation)/.test(t);
};
const isInternalCall = (call: SolNode): boolean => call.nodeType === "FunctionCall" && str(call, "kind") === "functionCall" && /^t_function_internal/.test(tid(child(call, "expression")));

function build(a: FileAnalysis, c: ContractAnalysis, ir: RoundIr, opts: MoveOptions, st: Progress): SendMoveEdit | null {
  const fn = ir.fn;
  const byIr = new Map(fn.nodes.map((n) => [n.id, n]));
  const srcOf = (n: IrNode): IrNode["src"] => {
    if (n.src && n.src.astId >= 0) return n.src;
    const base = byIr.get(n.id.replace(TMP, ""));
    return base?.src && base.src.astId >= 0 ? base.src : null;
  };
  if (fn.nodes.some((n) => n.gen === "modifier")) return null;
  const anchor = fn.nodes.map(srcOf).find((s) => !!s);
  if (!anchor) return null;
  const file = anchor.file;
  const ctx = ctxOf(a, file);
  if (!ctx) return null;
  let fnDef: SolNode | undefined = ctx.byId.get(anchor.astId);
  while (fnDef && fnDef.nodeType !== "FunctionDefinition") fnDef = ctx.parent.get(fnDef.id);
  if (!fnDef || (fnDef.modifiers as unknown[] | undefined)?.length) return null;
  const body = child(fnDef, "body");
  if (!body) return null;
  const top = stmtsOf(body);
  const decl = (n: SolNode | null): SolNode | undefined => (n?.nodeType === "Identifier" && typeof n.referencedDeclaration === "number" ? ctx.byId.get(n.referencedDeclaration) : undefined);
  const isState = (d: SolNode | undefined) => d?.nodeType === "VariableDeclaration" && d.stateVariable === true;
  const isLocal = (d: SolNode | undefined) => d?.nodeType === "VariableDeclaration" && d.stateVariable !== true;
  const uintOf = (d: SolNode | undefined) => !!d && UINT.test(typeString(d));

  const calls: SolNode[] = [];
  let other = false;
  walk(body, (n) => {
    if (n.nodeType !== "FunctionCall") return;
    if (isExternal(n)) {
      if (sendOf(n)) calls.push(n);
      else other = true;
    }
    else if (isInternalCall(n)) other = true;
  });
  if (other || calls.length < 2) return null;
  const sums = summarize(ir.unit);
  if (fn.nodes.some((n) => n.kind === "CALL" && !n.roles.has("Interaction") && (summaryAt(sums, n)?.delta.q0 ?? "q0") !== "q0")) return null;

  type Shape = { E: SolNode; X: SolNode; L: SolNode; B: SolNode; V: SolNode | null; M: SolNode[]; okIf: SolNode; g2: SolNode; cExpr: SolNode; inner: SolNode[] };
  const shapes: Shape[] = [];
  const blocks: { B: SolNode; V: SolNode | null }[] = [{ B: body, V: null }];
  for (const s of top) if (s.nodeType === "IfStatement" && !isNode(s.falseBody) && child(s, "trueBody")?.nodeType === "Block") blocks.push({ B: child(s, "trueBody")!, V: s });
  for (const { B, V } of blocks) {
    const seq = stmtsOf(B);
    seq.forEach((E, ei) => {
      const asg = E.nodeType === "ExpressionStatement" ? child(E, "expression") : null;
      if (asg?.nodeType !== "Assignment" || str(asg, "operator") !== "+=") return;
      const X = child(asg, "leftHandSide");
      const L = child(asg, "rightHandSide");
      const xd = decl(X);
      const ld = decl(L);
      if (!isState(xd) || !uintOf(xd) || !isLocal(ld) || !uintOf(ld)) return;
      for (let mi = 0; mi < ei; mi++) {
        const S = seq[mi]!;
        const wrapper = S.nodeType === "IfStatement" && !isNode(S.falseBody) && child(S, "trueBody")?.nodeType === "Block";
        const inner = wrapper ? stmtsOf(child(S, "trueBody")) : seq.slice(mi, mi + 2);
        const okAt = inner.findIndex((x, k) => {
          if (x.nodeType !== "IfStatement" || isNode(x.falseBody) || k === 0) return false;
          const okd = decl(child(x, "condition"));
          const prev = inner[k - 1]!;
          if (prev.nodeType !== "VariableDeclarationStatement" || !nodesOf(prev, "declarations").includes(okd!)) return false;
          const init = child(prev, "initialValue");
          return !!init && !!sendOf(init) && sendOf(init)!.kind !== "transfer";
        });
        if (okAt < 0) continue;
        if (wrapper && okAt !== inner.length - 1) continue;
        if (!wrapper && mi + 1 >= ei) continue;
        const okIf = inner[okAt]!;
        let then = child(okIf, "trueBody");
        if (then?.nodeType === "Block") then = stmtsOf(then).length === 1 ? stmtsOf(then)[0]! : null;
        const sub = then?.nodeType === "ExpressionStatement" ? child(then, "expression") : null;
        if (sub?.nodeType !== "Assignment" || str(sub, "operator") !== "-=" || decl(child(sub, "leftHandSide")) !== ld) continue;
        const cRef = child(sub, "rightHandSide")!;
        let cExpr: SolNode | null = null;
        const cd = decl(cRef);
        if (cd && isLocal(cd)) {
          const ds = wrapper ? inner.slice(0, okAt - 1).find((x) => x.nodeType === "VariableDeclarationStatement" && nodesOf(x, "declarations").includes(cd)) : undefined;
          if (ds) cExpr = child(ds, "initialValue");
          else if (cd.nodeType === "VariableDeclaration" && ctx.parent.get(cd.id)?.nodeType === "ParameterList") cExpr = cRef;
        } else if (cRef.nodeType === "Literal") cExpr = cRef;
        if (!cExpr || !UINT.test(typeString(cExpr).replace(/^int_const .*$/, "uint256"))) continue;
        if (wrapper && inner.slice(0, okAt - 1).some((x) => x.nodeType !== "VariableDeclarationStatement" || (() => { let f = false; walk(x, (n) => void (f ||= n.nodeType === "FunctionCall" && str(n, "kind") === "functionCall")); return f; })())) continue;
        const g2Decl = inner[okAt - 1]!;
        shapes.push({ E, X: X!, L: L!, B, V, M: wrapper ? [S] : [seq[mi]!, seq[mi + 1]!], okIf, g2: child(g2Decl, "initialValue")!, cExpr, inner: wrapper ? [child(S, "condition")!] : [] });
        break;
      }
    });
  }
  if (shapes.length !== 1) return null;
  const sh = shapes[0]!;
  const xd = decl(sh.X)!;
  const ld = decl(sh.L)!;

  const inside = (outer: SolNode, n: SolNode) => {
    const o = parseSrc(outer.src as string);
    const x = parseSrc(n.src as string);
    return x.start >= o.start && x.start + x.len <= o.start + o.len;
  };
  const mTop = sh.V ?? sh.M[0]!;
  const ui = top.findIndex((s) => calls.some((k) => inside(s, k)));
  const vi = top.indexOf(mTop);
  if (ui < 0 || vi < 0 || ui >= vi) return null;
  const U = top[ui]!;
  const R: SolNode[] = [...top.slice(ui, vi)];
  if (sh.V) {
    R.push(child(sh.V, "condition")!);
    const seq = stmtsOf(sh.B);
    R.push(...seq.slice(0, seq.indexOf(sh.M[0]!)));
  }
  const g1 = calls.filter((k) => R.some((r) => inside(r, k)));
  if (g1.length === 0) return null;
  const seqB = stmtsOf(sh.B);
  const between = seqB.slice(seqB.indexOf(sh.M[sh.M.length - 1]!) + 1, seqB.indexOf(sh.E));

  const text = (n: SolNode) => textOf(ctx, n).replace(/\s+/g, " ").trim();
  const short = (s: string) => (s.length > 70 ? `${s.slice(0, 67)}…` : s);
  const at = (n: SolNode) => {
    const l = a.locate(n.id);
    return l ? `（${l.file}:${l.line}）` : "";
  };
  const say = (n: SolNode) => `\`${short(text(n))}\`${at(n)}`;
  const lineOf = (n: SolNode) => a.locate(n.id)?.line ?? null;
  const reads = (s: SolNode, d: SolNode): SolNode[] => {
    const out: SolNode[] = [];
    walk(s, (n) => void (n.nodeType === "Identifier" && decl(n) === d && out.push(n)));
    return out;
  };
  const L0 = `送金 ${say(sh.g2)}を、先頭の送金 ${say(g1[0]!)}の前へ出せない: `;
  const vCond = sh.V ? child(sh.V, "condition")! : null;
  const fail = (cond: BackCond | null, rule: Step["rule"], head: string, why: string): never => {
    st.back = { line: lineOf(g1[0]!), form: "送金", ok: false, failed: cond, conds: [], pre: [], refused: rule };
    return refuse(head + backNo(cond, why));
  };

  const saves: { expr: SolNode; type: string }[] = [];
  for (const r of R) {
    for (const id of reads(r, ld)) {
      if (vCond && inside(vCond, id)) {
        if (!saves.some((s) => s.expr === vCond)) saves.push({ expr: vCond, type: "bool" });
        continue;
      }
      const k = g1.find((g) => inside(g, id));
      const val = k ? sendOf(k)!.value : null;
      if (!val || !inside(val, id)) fail("B4", "送金を後ろへ回す", L0, `その間の ${say(r)}が、前へ出す送金の後で変わる \`${str(ld, "name")}\` を、送金の額でも if の条件でもない所で読む`);
      if (!saves.some((s) => s.expr === val)) {
        const t = typeString(val).replace(/^int_const .*$/, "uint256");
        if (!UINT.test(t)) fail("B4", "送金を後ろへ回す", L0, `送金の額 ${say(val!)}の型が uint でない`);
        saves.push({ expr: val, type: t });
      }
    }
  }

  const obs = new Set(opts.obs ?? c.unit.assumptions.obs);
  const G = depGraph(ir.unit, fn, footprints(ir.unit), {});
  const rdOn = fn.nodes.some((n) => [...n.reads, ...(n.plus?.reads ?? [])].some((p) => p.space === "returndata"));
  const gasOn = obs.has("gas") || fn.nodes.some((n) => [...n.reads, ...(n.plus?.reads ?? [])].some((p) => p.space === "gas" && p.base === "gasleft"));
  const nodesOf_ = (ss: SolNode[]): IrNode[] =>
    fn.nodes.filter((n) => {
      const x = srcOf(n);
      return !!x && x.file === file && ss.some((t) => {
        const r = parseSrc(t.src as string);
        return x.start >= r.start && x.start < r.start + r.len;
      });
    });
  const rNodes = [
    ...nodesOf_(top.slice(ui, vi)),
    ...(sh.V ? fn.nodes.filter((n) => n.kind === "BRANCH" && srcOf(n)?.astId === sh.V!.id) : []),
    ...(sh.V ? nodesOf_(stmtsOf(sh.B).slice(0, stmtsOf(sh.B).indexOf(sh.M[0]!))) : []),
  ];
  const mvNodes = nodesOf_([...sh.M, sh.E]);
  const eNodes = nodesOf_([sh.E]);
  const btNodes = nodesOf_(between);
  const stmtOfNode = (n: IrNode): SolNode | undefined => {
    const x = srcOf(n);
    let t = x ? ctx.byId.get(x.astId) : undefined;
    while (t && !Array.isArray(ctx.parent.get(t.id)?.statements)) t = ctx.parent.get(t.id);
    return t;
  };
  const sayN = (n: IrNode) => {
    const t = stmtOfNode(n);
    return t ? say(t) : `\`${n.code}\``;
  };
  const allowed = (u: IrNode, v: IrNode, p: AccessPath, dep: string): boolean => {
    switch (p.space) {
      case "balance":
        return !!u.sendOnly && !!v.sendOnly;
      case "out":
        return p.base === "emit" ? !obs.has("emit") : !!u.sendOnly && !!v.sendOnly;
      case "exit":
        return !obs.has("revert-data");
      case "returndata":
        return !rdOn;
      case "gas":
        return !gasOn;
      case "local":
        return dep === "WAR" && p.base === str(ld, "name") && saves.length > 0;
      default:
        return false;
    }
  };
  const check = (us: IrNode[], vs: IrNode[], head: string, back: boolean) => {
    for (const u of us) {
      const fu = G.node.get(u.id);
      if (!fu) continue;
      for (const v of vs) {
        if (u.id === v.id) continue;
        const fv = G.node.get(v.id);
        if (!fv) continue;
        const pairs: [AccessPath[], AccessPath[], string][] = [[fu.writes, fv.reads, "RAW"], [fu.reads, fv.writes, "WAR"], [fu.writes, fv.writes, "WAW"]];
        for (const [xs, ys, dep] of pairs)
          for (const x of xs)
            for (const y of ys) {
              if (!mayOverlap(x, y)) continue;
              const p = dep === "WAR" ? y : x;
              if (!allowed(u, v, p, dep))
                fail(
                  back ? (p.space === "out" ? "B3" : dep === "RAW" ? "B2" : "B4") : null,
                  back ? "送金を後ろへ回す" : "成功を仮定した値で先に書く",
                  head,
                  `${sayN(u)}と ${sayN(v)}のあいだに \`${showLoc(p)}\` の依存（${dep}）があり、送金の引数の読み・送金どうしの残高・送金の順のどれでもないので切れない`,
                );
            }
      }
    }
  };
  check(rNodes, mvNodes, L0, true);
  check(btNodes, eNodes, `書き込み ${say(sh.E)}を送金の前へ出せない: `, false);
  for (const v of nodesOf_(sh.M)) {
    const fv = G.node.get(v.id);
    if (fv && [...fv.reads, ...fv.writes].some((p) => p.space === "storage" && p.base === str(xd, "name")))
      fail(null, "成功を仮定した値で先に書く", `書き込み ${say(sh.E)}を送金の前へ出せない: `, `前へ出す ${sayN(v)}が \`${str(xd, "name")}\` を読むか書く`);
  }

  const source = ctx.buf.toString("utf8");
  const taken = (name: string) => new RegExp(`(?<![A-Za-z0-9_$])${name}(?![A-Za-z0-9_$])`).test(source);
  const used = new Set<string>();
  const fresh = (base: string) => {
    for (let k = 0; ; k++) {
      const x = `${base}${k}`;
      if (!taken(x) && !used.has(x)) {
        used.add(x);
        return x;
      }
    }
  };
  const edit: SendMoveEdit = {
    file,
    contract: c.front.def.name,
    fnName: fn.name,
    fnId: fnDef.id,
    atId: U.id,
    saves: saves.map((s) => ({ exprId: s.expr.id, name: fresh(s.type === "bool" ? "__ceiG" : "__ceiOld"), type: s.type })),
    lRef: sh.L.id,
    lType: typeString(ld),
    succ: fresh("__ceiS"),
    cName: fresh("__ceiC"),
    snap: fresh("__ceiSnap"),
    xType: typeString(xd),
    cExpr: sh.cExpr.id,
    cType: typeString(sh.cExpr).replace(/^int_const .*$/, "uint256"),
    outer: vCond ? [vCond.id] : [],
    inner: sh.inner.map((n) => n.id),
    eStmt: sh.E.id,
    eLhs: sh.X.id,
    move: sh.M.map((n) => n.id),
    okIf: sh.okIf.id,
  };
  st.moved = { from: lineOf(sh.g2), before: lineOf(g1[0]!) };
  st.write = lineOf(sh.E);
  const mid = `先頭の送金${at(g1[0]!)}から、後ろの送金${at(sh.g2)}の手前までの文`;
  const over = `後ろの送金${at(sh.g2)}を含む文と、書き込み${at(sh.E)}`;
  const conds: BackCheck["conds"] = [
    { cond: "B1", text: `先頭の送金 ${say(g1[0]!)}を含む文は、関数の本体の文で、後ろの送金 ${say(sh.g2)}を含む文（${sh.V ? "関数の本体の、else の無い if の中の文" : "関数の本体の文"}）より前にある。回す先は、後ろの送金と、それが失敗したときの書き直しの後ろ` },
    { cond: "B2", text: `${over}は、${mid}が書く場所を読まない（送金どうしが動かす、この契約の残高は除く）` },
    { cond: "B3", text: "先頭の送金が越す外部呼び出しは、calldata の無い送金だけ（この関数の外部呼び出しは、どれも calldata の無い送金）。相手が受け取るときに状態を変えないことは前提にする" },
    {
      cond: "B4",
      text:
        `${saves.length > 0 ? `${mid}が読む \`${str(ld, "name")}\` は、後ろの送金が成功すると変わるので、それを読む ${saves.map((s) => `\`${short(text(s.expr))}\``).join("・")}は、前で値を取っておく（退避）。ほかに、` : ""}` +
        `${mid}が読む・書く場所を、${over}は書かない`,
    },
  ];
  st.back = { line: lineOf(g1[0]!), form: "送金", ok: true, failed: null, conds, pre: ["成功を仮定した値で先に書く", ...(saves.length > 0 ? (["退避"] as const) : [])], refused: null };
  st.checks.push(
    `成功を仮定した値で先に書いた: 書き込み ${say(sh.E)}を、全送金の前に、送金 ${say(sh.g2)}が成功したときの値で書く。失敗したときは、書く前の値に戻してから書き込みをもう 1 度行う`,
    ...conds.map((x) => backOk(x.cond, x.text)),
    `送金を後ろへ回した: 先頭の送金${at(g1[0]!)}を、後ろの送金${at(sh.g2)}と、それが失敗したときの書き直しの後ろへ回した`,
  );

  const p = inlineSources(a.compiled, [], a.locate, [], [], [edit]);
  if (typeof p === "string") refuse(p);
  const comp = (p as Exclude<typeof p, string>).comp;
  const contract = c.front.def.name;
  const a2 = analyzeCompiled(comp, { norm: a.norm, assumptions: c.unit.assumptions, contract });
  const c2 = a2.contracts.find((x) => x.front.def.name === contract);
  const fn2 = c2?.unit.functions.find((f) => f.name === fn.name);
  const built = fn2 && c2!.built.get(fn2.name);
  if (!c2 || !fn2 || !built) return refuse(`送金を並べ替えたソースで、関数 \`${fn.name}\` を解析できない`);
  const r2: RoundIr = { unit: c2.unit, fn: fn2, built };
  const w = violationOf(r2);
  if (!w) {
    st.then = null;
    st.checks.push("並べ替えただけで CEI の違反が無くなった");
    return edit;
  }
  const o2 = planFrom(a2, c2, r2, w, { ...opts, noT4: true, noBal: true, noSplit: true, noSendMove: true, depth: (opts.depth ?? 0) + 1 });
  st.after = o2;
  st.then = o2.verdict;
  if (!DONE.includes(o2.verdict)) {
    const why = o2.repair?.reason ?? o2.rounds.at(-1)?.reason ?? null;
    refuse(`送金を並べ替えた後も直らない（並べ替えたソースでの判定: ${VERDICT_TEXT[o2.verdict]}${why ? `。${why}` : ""}）`);
  }
  st.checks.push(`並べ替えたソースで直した: ${DONE_TEXT[o2.verdict] ?? VERDICT_TEXT[o2.verdict]}`);
  return edit;
}
