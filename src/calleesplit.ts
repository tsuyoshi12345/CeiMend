import type { SolNode } from "./frontend/solc_ast.ts";
import { child, isNode, nodesOf, parseSrc, str, walk } from "./frontend/solc_ast.ts";
import type { IrNode, NodeId } from "./ir/types.ts";
import { summarize, summaryAt } from "./ir/summary.ts";
import type { CalleeSplitEdit } from "./emit/calleesplit_ast.ts";
import { analyzeCompiled } from "./pipeline.ts";
import type { ContractAnalysis, FileAnalysis } from "./pipeline.ts";
import { planFrom, violationOf } from "./move.ts";
import type { MoveOptions, MoveOutcome, RoundIr, Verdict } from "./move.ts";
import { TMP } from "./repair/sites.ts";
import type { Classes } from "./dep/classify.ts";
import { inlineSources } from "./t4.ts";
import { Refuse, refuse } from "./t1.ts";
import { VERDICT_TEXT } from "./render.ts";

export interface CalleeSplitResult {
  ok: boolean;
  reason: string | null;
  callee: string | null;
  call: number | null;
  helpers: string[];
  then: Verdict | null;
  checks: string[];
  edit: CalleeSplitEdit | null;
  after: MoveOutcome | null;
}

type Progress = Omit<CalleeSplitResult, "ok" | "reason" | "edit">;

const DONE: Verdict[] = ["T0", "T1", "T2", "T3"];
const DONE_TEXT: Partial<Record<Verdict, string>> = { T0: "T0", T1: "T1（読みの退避）", T2: "T2（退避・復元）", T3: "T3（前へ出す）" };

export function planCalleeSplit(a: FileAnalysis, c: ContractAnalysis, ir: RoundIr, classes: Classes, _reason: string | null, opts: MoveOptions): CalleeSplitResult | null {
  if (!classes.pairs.some((p) => p.use === "value")) return null;
  const st: Progress = { callee: null, call: null, helpers: [], then: null, checks: [], after: null };
  try {
    const edit = build(a, c, ir, classes, opts, st);
    if (!edit) return null;
    return { ok: true, reason: null, ...st, edit };
  } catch (e) {
    if (!(e instanceof Refuse)) throw e;
    return { ok: false, reason: e.message, ...st, edit: null };
  }
}

const stmtsOf = (block: unknown): SolNode[] => (isNode(block) && Array.isArray(block.statements) ? (block.statements as unknown[]).filter(isNode) : []);
const tid = (n: SolNode | null | undefined): string => String((n?.typeDescriptions as { typeIdentifier?: string } | undefined)?.typeIdentifier ?? "");
const isMsgSender = (n: SolNode | null | undefined): boolean => {
  if (n?.nodeType === "FunctionCall" && str(n, "kind") === "typeConversion" && nodesOf(n, "arguments").length === 1) return isMsgSender(nodesOf(n, "arguments")[0]);
  return n?.nodeType === "MemberAccess" && str(n, "memberName") === "sender" && child(n, "expression")?.nodeType === "Identifier" && str(child(n, "expression")!, "name") === "msg";
};

function sendOf(call: SolNode | null): { recv: SolNode; value: SolNode; kind: "call" | "send" | "transfer" } | null {
  if (call?.nodeType !== "FunctionCall") return null;
  const f = child(call, "expression");
  const args = nodesOf(call, "arguments");
  const emptyArgs = args.length === 0 || (args.length === 1 && args[0]!.nodeType === "Literal" && (args[0]!.value === "" || args[0]!.hexValue === ""));
  if (f?.nodeType === "FunctionCallOptions") {
    const inner = child(f, "expression");
    const names = Array.isArray(f.names) ? (f.names as string[]) : [];
    const os = nodesOf(f, "options");
    if (inner?.nodeType !== "MemberAccess" || str(inner, "memberName") !== "call" || names.length !== 1 || names[0] !== "value" || os.length !== 1 || !emptyArgs) return null;
    return { recv: child(inner, "expression")!, value: os[0]!, kind: "call" };
  }
  if (f?.nodeType === "FunctionCall") {
    const m = child(f, "expression");
    const inner = m && child(m, "expression");
    const vs = nodesOf(f, "arguments");
    if (m?.nodeType !== "MemberAccess" || str(m, "memberName") !== "value" || inner?.nodeType !== "MemberAccess" || str(inner, "memberName") !== "call" || vs.length !== 1 || !emptyArgs) return null;
    return { recv: child(inner, "expression")!, value: vs[0]!, kind: "call" };
  }
  if (f?.nodeType === "MemberAccess" && (str(f, "memberName") === "send" || str(f, "memberName") === "transfer") && args.length === 1 && /^t_function_(send|transfer)/.test(tid(f))) {
    return { recv: child(f, "expression")!, value: args[0]!, kind: str(f, "memberName") as "send" | "transfer" };
  }
  return null;
}

const isRequireOf = (s: SolNode | undefined, arg: (x: SolNode) => boolean): boolean => {
  const e = s?.nodeType === "ExpressionStatement" ? child(s, "expression") : null;
  const f = e?.nodeType === "FunctionCall" ? child(e, "expression") : null;
  const args = e ? nodesOf(e, "arguments") : [];
  return f?.nodeType === "Identifier" && str(f, "name") === "require" && args.length >= 1 && arg(args[0]!);
};

function build(a: FileAnalysis, c: ContractAnalysis, ir: RoundIr, classes: Classes, opts: MoveOptions, st: Progress): CalleeSplitEdit | null {
  const fn = ir.fn;
  if (fn.nodes.some((n) => n.gen === "modifier")) return null;

  const vs = classes.pairs.filter((p) => p.use === "value");
  if (vs.length === 0) return null;
  const g = vs[0]!.g;
  if (vs.some((p) => p.g !== g) || !classes.viaCallee.includes(g) || TMP.test(g)) return null;
  if (vs.some((p) => !/^g の書く .+ を読む$/.test(p.why ?? "") || /balance\(this\)/.test(p.why ?? ""))) return null;
  const byIr = new Map(fn.nodes.map((n) => [n.id, n]));
  const gNode = byIr.get(g);
  if (!gNode?.callee || gNode.callee.unresolved || !gNode.src || gNode.src.astId < 0) return null;
  const file = gNode.src.file;
  const sf = a.compiled.sources.find((s) => s.name === file);
  if (!sf) return null;
  const byId = new Map<number, SolNode>();
  const parent = new Map<number, SolNode>();
  walk(sf.ast, (n, p) => {
    byId.set(n.id, n);
    if (p) parent.set(n.id, p);
  });
  const callStmt = byId.get(gNode.src.astId);
  const call = callStmt?.nodeType === "ExpressionStatement" ? child(callStmt, "expression") : null;
  const fRef = call?.nodeType === "FunctionCall" ? child(call, "expression") : null;
  if (fRef?.nodeType !== "Identifier" || typeof fRef.referencedDeclaration !== "number") return null;
  let fnDef: SolNode | undefined = callStmt;
  while (fnDef && fnDef.nodeType !== "FunctionDefinition") fnDef = parent.get(fnDef.id);
  const body = fnDef ? child(fnDef, "body") : null;
  if (!fnDef || !body) return null;
  const top = stmtsOf(body);
  const T = top.find((s) => s === callStmt || (s.nodeType === "IfStatement" && !isNode(s.falseBody) && (child(s, "trueBody") === callStmt || (child(s, "trueBody")?.nodeType === "Block" && stmtsOf(child(s, "trueBody")).length === 1 && stmtsOf(child(s, "trueBody"))[0] === callStmt))));
  if (!T) return null;

  const f = byId.get(fRef.referencedDeclaration);
  if (f?.nodeType !== "FunctionDefinition" || f === fnDef) return null;
  const fBody = child(f, "body");
  const vis = str(f, "visibility");
  if (!fBody || (vis !== "private" && vis !== "internal") || nodesOf(f, "modifiers").length > 0) return null;
  if (nodesOf(child(f, "returnParameters") ?? {}, "parameters").length > 0) return null;
  const fContract = parent.get(f.id);
  if (fContract?.nodeType !== "ContractDefinition") return null;
  const fName = str(f, "name");
  const fIr = ir.unit.functions.find((x) => x.name === fName);
  if (!fIr) return null;

  const sums = summarize(ir.unit);
  if (fIr.nodes.filter((n) => n.roles.has("Interaction")).length !== 1) return null;
  if (fIr.nodes.some((n) => n.kind === "CALL" && !n.roles.has("Interaction") && (summaryAt(sums, n)?.delta.q0 ?? "q0") !== "q0")) return null;
  const blocks: SolNode[] = [fBody];
  for (const s of stmtsOf(fBody)) if (s.nodeType === "IfStatement" && !isNode(s.falseBody) && child(s, "trueBody")?.nodeType === "Block") blocks.push(child(s, "trueBody")!);
  type Unit = { block: SolNode; ids: SolNode[]; send: NonNullable<ReturnType<typeof sendOf>> };
  const unitIn = (B: SolNode): Unit | null => {
    const seq = stmtsOf(B);
    for (let i = 0; i < seq.length; i++) {
      const s = seq[i]!;
      const e = s.nodeType === "ExpressionStatement" ? child(s, "expression") : null;
      const arg0 = e?.nodeType === "FunctionCall" ? nodesOf(e, "arguments")[0] : undefined;
      if (arg0 && isRequireOf(s, (x) => !!sendOf(x))) return { block: B, ids: [s], send: sendOf(arg0)! };
      const t = sendOf(e);
      if (t?.kind === "transfer") return { block: B, ids: [s], send: t };
      if (s.nodeType === "VariableDeclarationStatement") {
        const sd = sendOf(child(s, "initialValue"));
        const decls = Array.isArray(s.declarations) ? (s.declarations as unknown[]) : [];
        const ok = isNode(decls[0]) ? (decls[0] as SolNode) : null;
        const nx = seq[i + 1];
        if (sd && sd.kind !== "transfer" && ok && nx && isRequireOf(nx, (x) => x.nodeType === "Identifier" && x.referencedDeclaration === ok.id)) return { block: B, ids: [s, nx], send: sd };
      }
    }
    return null;
  };
  let found: Unit | null = null;
  for (const B of blocks) {
    found = unitIn(B);
    if (found) break;
  }
  if (!found) return null;
  const u: Unit = found;
  if (!isMsgSender(u.send.recv)) return null;

  const fById = new Map<number, IrNode>(fIr.nodes.map((n) => [n.id, n]));
  const sendIr = fIr.nodes.find((n) => n.roles.has("Interaction"))!;
  const resultVars = new Set(sendIr.writes.filter((w) => w.space === "local").map((w) => w.base));
  const after = new Set<NodeId>();
  const work = [...(fIr.succ[sendIr.id] ?? [])];
  while (work.length > 0) {
    const x = work.pop()!;
    if (after.has(x)) continue;
    after.add(x);
    for (const y of fIr.succ[x] ?? []) work.push(y);
  }
  const unitAst = new Set<number>();
  for (const s of u.ids) walk(s, (n) => void unitAst.add(n.id));
  for (const id of after) {
    const n = fById.get(id);
    if (!n || n.kind === "EXIT" || n.kind === "REVERT") continue;
    const inUnit = n.src !== null && n.src.astId >= 0 && unitAst.has(n.src.astId);
    if (n.reads.some((r) => r.space === "balance")) return null;
    if (!inUnit && n.reads.some((r) => r.space === "local" && resultVars.has(r.base))) return null;
  }

  const ti = top.indexOf(T);
  const topOf = (astId: number): SolNode | null => {
    let x: SolNode | undefined = byId.get(astId);
    while (x && !top.includes(x)) x = parent.get(x.id);
    return x ?? null;
  };
  const srcOf = (n: IrNode): number | null => {
    if (n.src && n.src.astId >= 0) return n.src.astId;
    const base = byIr.get(n.id.replace(TMP, ""));
    return base?.src && base.src.astId >= 0 ? base.src.astId : null;
  };
  const stmtOfIr = (n: IrNode): SolNode | null => {
    const id = srcOf(n);
    return id === null ? null : topOf(id);
  };
  for (const p of vs) {
    const en = byIr.get(p.e);
    const s = en ? stmtOfIr(en) : null;
    if (!s || top.indexOf(s) <= ti) return null;
  }
  const writesAfter = fn.nodes.some((n) => {
    if (!n.roles.has("Effect")) return false;
    const s = stmtOfIr(n);
    return !!s && top.indexOf(s) > ti;
  });
  if (!writesAfter) return null;
  const lineOf = (n: SolNode): number => sf.content.subarray(0, parseSrc(String(n.src)).start).toString("utf8").split("\n").length;
  const say = (n: SolNode): string => `\`${short(textOf(sf.content, n))}\`（${file}:${lineOf(n)}）`;
  st.callee = fName;
  st.call = lineOf(callStmt!);

  const source = sf.content.toString("utf8");
  const taken = (name: string) => new RegExp(`(?<![A-Za-z0-9_$])${name}(?![A-Za-z0-9_$])`).test(source);
  const base = fName.replace(/^_+/, "");
  const fname = (suffix: string) => {
    for (let k = 1; ; k++) {
      const x = `__ceiSplit_${base}_${suffix}${k === 1 ? "" : `_${k}`}`;
      if (!taken(x)) return x;
    }
  };
  const local = (b: string) => {
    for (let k = 0; ; k++) {
      const x = `${b}${k}`;
      if (!taken(x)) return x;
    }
  };
  const edit: CalleeSplitEdit = {
    file,
    contract: c.front.def.name,
    fnName: fn.name,
    fnId: fnDef.id,
    contractId: fContract.id,
    calleeId: f.id,
    callStmtId: callStmt!.id,
    topId: T.id,
    sendIds: u.ids.map((s) => s.id),
    valueId: u.send.value.id,
    effects: fname("effects"),
    pay: fname("pay"),
    flag: local("__ceiPay"),
    amount: local("__ceiPayout"),
  };
  st.helpers = [edit.effects, edit.pay];
  st.checks.push(
    `呼び先 \`${fName}\`（${file}:${lineOf(f)}）を、送金の前後の部分 \`${edit.effects}\`（送金するかと額を返す）と、送金の部分 \`${edit.pay}\` の 2 つの関数に分けて足した（元の \`${fName}\` は残す）`,
    `${say(callStmt!)}を、書き込みの部分 \`${edit.effects}\` の呼び出しと、その直後の送金の部分 \`${edit.pay}\` の呼び出しに書き換えた（外部呼び出しと書き込みの順は元のまま）`,
  );

  const p = inlineSources(a.compiled, [], a.locate, [], [], [], [], [edit]);
  if (typeof p === "string") refuse(p);
  const comp = (p as Exclude<typeof p, string>).comp;
  const contract = c.front.def.name;
  const a2 = analyzeCompiled(comp, { norm: a.norm, assumptions: c.unit.assumptions, contract });
  const c2 = a2.contracts.find((x) => x.front.def.name === contract);
  const fn2 = c2?.unit.functions.find((x) => x.name === fn.name);
  const built = fn2 && c2!.built.get(fn2.name);
  if (!c2 || !fn2 || !built) return refuse(`呼び先を分けたソースで、関数 \`${fn.name}\` を解析できない`);
  const r2: RoundIr = { unit: c2.unit, fn: fn2, built };
  const w = violationOf(r2);
  if (!w) {
    st.then = null;
    st.checks.push("呼び先を分けただけで CEI の違反が無くなった");
    return edit;
  }
  const o2 = planFrom(a2, c2, r2, w, { ...opts, noT4: true, noBal: true, noSplit: true, noSendMove: true, noCalleeSplit: true, depth: (opts.depth ?? 0) + 1 });
  st.after = o2;
  st.then = o2.verdict;
  if (!DONE.includes(o2.verdict)) {
    const why = o2.repair?.reason ?? o2.rounds.at(-1)?.reason ?? null;
    refuse(`呼び先を分けた後も直らない（分けたソースでの判定: ${VERDICT_TEXT[o2.verdict]}${why ? `。${why}` : ""}）`);
  }
  st.checks.push(`分けたソースで直した: ${DONE_TEXT[o2.verdict] ?? VERDICT_TEXT[o2.verdict]}`);
  return edit;
}

const textOf = (buf: Buffer, n: SolNode): string => {
  const s = parseSrc(String(n.src));
  return buf.subarray(s.start, s.start + s.len).toString("utf8");
};
const short = (s: string): string => {
  const one = s.replace(/\s+/g, " ").trim();
  return one.length > 60 ? `${one.slice(0, 57)}…` : one;
};
