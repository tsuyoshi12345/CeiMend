import type { Compiled } from "./frontend/solc.ts";
import type { SolNode } from "./frontend/solc_ast.ts";
import { bool, child, indexById, nodesOf, num, parseSrc, sliceSrc, str, typeString, walk } from "./frontend/solc_ast.ts";
import type { FileAnalysis } from "./pipeline.ts";
import type { AccessPath, IrFunction, NodeId } from "./ir/types.ts";
import { CHANNELS, mayOverlap } from "./ir/types.ts";
import type { Z3Binary } from "./backend/z3.ts";
import { runZ3 } from "./backend/z3.ts";
import type { Label, MoveUnit } from "./move.ts";

export interface A2Env {
  a: FileAnalysis;
  fn: IrFunction;
  units: MoveUnit[];
  g: number;
  block: { owner: NodeId; slot: string };
  z3: Z3Binary | null;
  name: string;
}

export interface A2Query {
  from: NodeId;
  to: NodeId;
  kind: "exit" | "alias";
  loc: string;
  answer: "sat" | "unsat" | "unknown" | "error" | "unsupported" | "skipped";
  promising: boolean;
  why: string | null;
  pc: { unit: NodeId; text: string }[];
  desc: string[];
  smt: string | null;
  raw: string | null;
  ms: number;
}

interface Ast {
  byId: Map<number, SolNode>;
  unchecked: Set<number>;
  checked: boolean;
  text: (n: SolNode) => string;
}

const astMemo = new WeakMap<Compiled, Ast>();

function astOf(c: Compiled): Ast {
  const hit = astMemo.get(c);
  if (hit) return hit;
  const roots = c.sources.map((s) => s.ast);
  const unchecked = new Set<number>();
  for (const r of roots) {
    walk(r, (n) => {
      if (n.nodeType === "UncheckedBlock") walk(n, (m) => unchecked.add(m.id));
    });
  }
  const files = new Map(c.sources.map((s) => [s.fileIndex, s.content]));
  const ast: Ast = {
    byId: indexById(roots),
    unchecked,
    checked: c.solc.version[0]! > 0 || c.solc.version[1]! >= 8,
    text: (n) => {
      const buf = files.get(parseSrc(n.src).fileIndex);
      return buf ? sliceSrc(buf, n).replace(/\s+/g, " ") : `#${n.id}`;
    },
  };
  astMemo.set(c, ast);
  return ast;
}

type Sort = "Int" | "Bool";
interface T {
  t: string;
  s: Sort;
}

interface Ctx {
  ast: Ast;
  decls: Map<string, string>;
  facts: Set<string>;
  fresh: number;
}

const lit = (v: bigint) => (v < 0n ? `(- ${-v})` : `${v}`);

function rangeOf(ts: string): [bigint, bigint] | null {
  let m = /^uint(\d*)$/.exec(ts);
  if (m) return [0n, 1n << BigInt(m[1] ? Number(m[1]) : 256)];
  m = /^int(\d*)$/.exec(ts);
  if (m) {
    const n = BigInt(m[1] ? Number(m[1]) : 256);
    return [-(1n << (n - 1n)), 1n << (n - 1n)];
  }
  if (/^address( payable)?$/.test(ts) || /^contract /.test(ts)) return [0n, 1n << 160n];
  m = /^bytes(\d+)$/.exec(ts);
  if (m) return [0n, 1n << BigInt(8 * Number(m[1]))];
  if (/^enum /.test(ts)) return [0n, 256n];
  return null;
}

const isInt = (ts: string) => /^u?int\d*$/.test(ts);
const isUnsigned = (ts: string) => /^uint\d*$/.test(ts);
const valueType = (ts: string) => ts === "bool" || rangeOf(ts) !== null;
const sortOf = (ts: string): Sort => (ts === "bool" ? "Bool" : "Int");

function addRange(ctx: Ctx, t: string, ts: string): void {
  const r = rangeOf(ts);
  if (r) ctx.facts.add(`(and (<= ${lit(r[0])} ${t}) (< ${t} ${lit(r[1])}))`);
}

function sym(ctx: Ctx, name: string, ts: string): T {
  const q = `|${name.replace(/[|\\]/g, "_")}|`;
  const s = sortOf(ts);
  if (!ctx.decls.has(q)) {
    ctx.decls.set(q, `(declare-const ${q} ${s})`);
    addRange(ctx, q, ts);
  }
  return { t: q, s };
}

function app(ctx: Ctx, name: string, args: string[], ts: string): T {
  const q = `|${name.replace(/[|\\]/g, "_")}|`;
  const s = sortOf(ts);
  if (!ctx.decls.has(q)) ctx.decls.set(q, `(declare-fun ${q} (${args.map(() => "Int").join(" ")}) ${s})`);
  const t = `(${q} ${args.join(" ")})`;
  addRange(ctx, t, ts);
  return { t, s };
}

function fresh(ctx: Ctx, ts: string): T {
  return sym(ctx, `?${++ctx.fresh}`, ts);
}

const declOf = (ctx: Ctx, n: SolNode): SolNode | undefined => {
  const r = num(n, "referencedDeclaration");
  return r !== null && r >= 0 ? ctx.ast.byId.get(r) : undefined;
};

const isThis = (n: SolNode): boolean =>
  (n.nodeType === "Identifier" && str(n, "name") === "this") ||
  (n.nodeType === "FunctionCall" && str(n, "kind") === "typeConversion" && nodesOf(n, "arguments").some(isThis));

function widening(from: string, to: string): boolean {
  if (from === to) return true;
  if (/^int_const -?\d+$/.test(from)) {
    const r = rangeOf(to);
    const v = BigInt(from.replace("int_const ", ""));
    return r !== null && r[0] <= v && v < r[1];
  }
  const addr = /^(address( payable)?|contract .*)$/;
  if (addr.test(from) && /^address( payable)?$/.test(to)) return true;
  const f = /^(u?)int(\d*)$/.exec(from);
  const t = /^(u?)int(\d*)$/.exec(to);
  return !!f && !!t && f[1] === t[1] && Number(t[2] || 256) >= Number(f[2] || 256);
}

interface SPath {
  key: string;
  base: string;
  segs: ({ k: "idx"; t: string } | { k: "f"; f: string })[];
}

function storagePath(ctx: Ctx, n: SolNode): SPath | null {
  switch (n.nodeType) {
    case "Identifier": {
      const d = declOf(ctx, n);
      if (!d || d.nodeType !== "VariableDeclaration" || !bool(d, "stateVariable") || bool(d, "constant")) return null;
      if (["constant", "immutable"].includes(str(d, "mutability"))) return null;
      return { key: `${str(n, "name")}#${d.id}`, base: str(n, "name"), segs: [] };
    }
    case "IndexAccess": {
      const b = child(n, "baseExpression");
      const i = child(n, "indexExpression");
      const p = b && storagePath(ctx, b);
      if (!p || !i) return null;
      const t = enc(ctx, i);
      if (t.s !== "Int") return null;
      return { key: `${p.key}[]`, base: p.base, segs: [...p.segs, { k: "idx", t: t.t }] };
    }
    case "MemberAccess": {
      const b = child(n, "expression");
      if (!b || !/^struct /.test(typeString(b))) return null;
      const p = storagePath(ctx, b);
      const f = str(n, "memberName");
      return p && { key: `${p.key}.${f}`, base: p.base, segs: [...p.segs, { k: "f", f }] };
    }
    default:
      return null;
  }
}

function pathTerm(ctx: Ctx, p: SPath, ts: string): T {
  const args = p.segs.flatMap((s) => (s.k === "idx" ? [s.t] : []));
  return args.length === 0 ? sym(ctx, p.key, ts) : app(ctx, p.key, args, ts);
}

const isChecked = (ctx: Ctx, n: SolNode) => ctx.ast.checked && !ctx.ast.unchecked.has(n.id);

function enc(ctx: Ctx, n: SolNode): T {
  const ts = typeString(n);
  const k = /^int_const (-?\d+)$/.exec(ts);
  if (k) return { t: lit(BigInt(k[1]!)), s: "Int" };
  switch (n.nodeType) {
    case "Literal": {
      if (str(n, "kind") === "bool") return { t: n.value === "true" ? "true" : "false", s: "Bool" };
      return fresh(ctx, ts);
    }
    case "Identifier": {
      const name = str(n, "name");
      if (name === "now") return sym(ctx, "block.timestamp", "uint256");
      if (name === "this") return sym(ctx, "this", "address");
      const d = declOf(ctx, n);
      if (d?.nodeType === "VariableDeclaration" && valueType(ts)) {
        const sp = storagePath(ctx, n);
        return sp ? pathTerm(ctx, sp, ts) : sym(ctx, `${name}#${d.id}`, ts);
      }
      return fresh(ctx, ts);
    }
    case "MemberAccess": {
      const b = child(n, "expression")!;
      const f = str(n, "memberName");
      if (b.nodeType === "Identifier" && ["msg", "block", "tx"].includes(str(b, "name")) && !declOf(ctx, b)) {
        return valueType(ts) ? sym(ctx, `${str(b, "name")}.${f}`, ts) : fresh(ctx, ts);
      }
      if (f === "balance" && /^(address( payable)?|contract .*)$/.test(typeString(b))) {
        if (isThis(b)) return sym(ctx, "balance(this)", "uint256");
        const x = enc(ctx, b);
        return x.s === "Int" ? app(ctx, "balance", [x.t], "uint256") : fresh(ctx, ts);
      }
      const p = storagePath(ctx, n);
      return p && valueType(ts) ? pathTerm(ctx, p, ts) : fresh(ctx, ts);
    }
    case "IndexAccess": {
      const p = storagePath(ctx, n);
      return p && valueType(ts) ? pathTerm(ctx, p, ts) : fresh(ctx, ts);
    }
    case "FunctionCall": {
      const arg = nodesOf(n, "arguments")[0];
      if (str(n, "kind") === "typeConversion" && arg && widening(typeString(arg), ts)) return enc(ctx, arg);
      return fresh(ctx, ts);
    }
    case "TupleExpression": {
      const cs = nodesOf(n, "components");
      return cs.length === 1 ? enc(ctx, cs[0]!) : fresh(ctx, ts);
    }
    case "UnaryOperation": {
      const op = str(n, "operator");
      const x = enc(ctx, child(n, "subExpression")!);
      if (op === "!" && x.s === "Bool") return { t: `(not ${x.t})`, s: "Bool" };
      if (op === "-" && x.s === "Int" && isInt(ts) && isChecked(ctx, n)) return { t: `(- ${x.t})`, s: "Int" };
      return fresh(ctx, ts);
    }
    case "BinaryOperation": {
      const op = str(n, "operator");
      const l = enc(ctx, child(n, "leftExpression")!);
      const r = enc(ctx, child(n, "rightExpression")!);
      if (["<", "<=", ">", ">="].includes(op)) {
        return l.s === "Int" && r.s === "Int" ? { t: `(${op} ${l.t} ${r.t})`, s: "Bool" } : fresh(ctx, "bool");
      }
      if (op === "==" || op === "!=") {
        if (l.s !== r.s) return fresh(ctx, "bool");
        return { t: op === "==" ? `(= ${l.t} ${r.t})` : `(not (= ${l.t} ${r.t}))`, s: "Bool" };
      }
      if (op === "&&" || op === "||") {
        return l.s === "Bool" && r.s === "Bool" ? { t: `(${op === "&&" ? "and" : "or"} ${l.t} ${r.t})`, s: "Bool" } : fresh(ctx, "bool");
      }
      if (!isInt(ts) || l.s !== "Int" || r.s !== "Int") return fresh(ctx, ts);
      if (op === "+" || op === "-" || op === "*") {
        const exact = `(${op} ${l.t} ${r.t})`;
        if (isChecked(ctx, n)) return { t: exact, s: "Int" };
        return isUnsigned(ts) ? { t: `(mod ${exact} ${lit(rangeOf(ts)![1])})`, s: "Int" } : fresh(ctx, ts);
      }
      if ((op === "/" || op === "%") && isUnsigned(ts)) return { t: `(${op === "/" ? "div" : "mod"} ${l.t} ${r.t})`, s: "Int" };
      return fresh(ctx, ts);
    }
    case "Conditional": {
      const c = enc(ctx, child(n, "condition")!);
      const t = enc(ctx, child(n, "trueExpression")!);
      const f = enc(ctx, child(n, "falseExpression")!);
      return c.s === "Bool" && t.s === f.s ? { t: `(ite ${c.t} ${t.t} ${f.t})`, s: t.s } : fresh(ctx, ts);
    }
    default:
      return fresh(ctx, ts);
  }
}

const outOfRange = (t: string, ts: string) => {
  const [lo, hi] = rangeOf(ts)!;
  return `(or (< ${t} ${lit(lo)}) (>= ${t} ${lit(hi)}))`;
};

const PURE_CALLS = new Set(["keccak256", "sha256", "sha3", "ripemd160", "ecrecover", "blockhash", "gasleft"]);
const NO_REVERT_LOW = new Set(["call", "delegatecall", "callcode", "staticcall", "send"]);
const ABI_PURE = new Set(["encode", "encodePacked", "encodeWithSelector", "encodeWithSignature", "encodeCall"]);

function calleeOf(n: SolNode): SolNode | null {
  let e = child(n, "expression");
  for (;;) {
    if (!e) return null;
    if (e.nodeType === "FunctionCallOptions") {
      e = child(e, "expression");
      continue;
    }
    const inner = e.nodeType === "FunctionCall" ? child(e, "expression") : null;
    if (inner?.nodeType === "MemberAccess" && ["value", "gas"].includes(str(inner, "memberName"))) {
      e = child(inner, "expression");
      continue;
    }
    return e;
  }
}

function callMayRevert(ctx: Ctx, n: SolNode): boolean {
  const kind = str(n, "kind");
  if (kind === "typeConversion") return /^enum /.test(typeString(n));
  if (kind === "structConstructorCall") return false;
  const e = calleeOf(n);
  if (!e) return true;
  if (e.nodeType === "Identifier" && !declOf(ctx, e)) return !PURE_CALLS.has(str(e, "name"));
  if (e.nodeType === "MemberAccess") {
    const m = str(e, "memberName");
    const b = child(e, "expression");
    const bt = typeString(b);
    if (/^address( payable)?$/.test(bt)) return !NO_REVERT_LOW.has(m);
    if (b?.nodeType === "Identifier" && str(b, "name") === "abi" && !declOf(ctx, b)) return !ABI_PURE.has(m);
    if (b?.nodeType === "Identifier" && ["string", "bytes"].includes(str(b, "name")) && m === "concat") return false;
    if (m === "push") return false;
  }
  return true;
}

interface Rev {
  conds: string[];
  desc: string[];
}

function rev(ctx: Ctx, n: SolNode, out: Rev): void {
  const text = ctx.ast.text;
  const arith = (op: string, l: SolNode, r: SolNode, ts: string, whole: SolNode) => {
    if (!isInt(ts)) return;
    const L = enc(ctx, l);
    const R = enc(ctx, r);
    if ((op === "+" || op === "-" || op === "*") && isChecked(ctx, whole)) {
      out.conds.push(L.s === "Int" && R.s === "Int" ? outOfRange(`(${op} ${L.t} ${R.t})`, ts) : "true");
      out.desc.push(op === "-" && isUnsigned(ts) ? `${text(l)} < ${text(r)}` : `${text(whole)} が桁あふれ`);
    } else if (op === "**" && isChecked(ctx, whole)) {
      out.conds.push("true");
      out.desc.push(`${text(whole)} が桁あふれしうる`);
    } else if (op === "/" || op === "%") {
      out.conds.push(R.s === "Int" ? `(= ${R.t} 0)` : "true");
      out.desc.push(`${text(r)} = 0`);
      if (op === "/" && !isUnsigned(ts) && isChecked(ctx, whole) && L.s === "Int" && R.s === "Int") {
        out.conds.push(`(and (= ${L.t} ${lit(rangeOf(ts)![0])}) (= ${R.t} (- 1)))`);
        out.desc.push(`${text(whole)} が桁あふれ`);
      }
    }
  };
  switch (n.nodeType) {
    case "BinaryOperation": {
      const l = child(n, "leftExpression")!;
      const r = child(n, "rightExpression")!;
      rev(ctx, l, out);
      rev(ctx, r, out);
      arith(str(n, "operator"), l, r, typeString(n), n);
      return;
    }
    case "Assignment": {
      const l = child(n, "leftHandSide")!;
      const r = child(n, "rightHandSide")!;
      rev(ctx, l, out);
      rev(ctx, r, out);
      const op = str(n, "operator");
      if (op !== "=") arith(op.slice(0, -1), l, r, typeString(n), n);
      return;
    }
    case "UnaryOperation": {
      const sub = child(n, "subExpression")!;
      rev(ctx, sub, out);
      const op = str(n, "operator");
      const ts = typeString(n);
      if (!isInt(ts) || !isChecked(ctx, n)) return;
      const x = enc(ctx, sub);
      if (op === "++" || op === "--") {
        out.conds.push(x.s === "Int" ? outOfRange(`(${op === "++" ? "+" : "-"} ${x.t} 1)`, ts) : "true");
        out.desc.push(`${text(n)} が桁あふれ`);
      } else if (op === "-" && !isUnsigned(ts)) {
        out.conds.push(x.s === "Int" ? `(= ${x.t} ${lit(rangeOf(ts)![0])})` : "true");
        out.desc.push(`${text(n)} が桁あふれ`);
      }
      return;
    }
    case "IndexAccess": {
      const b = child(n, "baseExpression");
      const i = child(n, "indexExpression");
      if (b) rev(ctx, b, out);
      if (i) rev(ctx, i, out);
      const bt = typeString(b);
      const arr = /\[(\d*)\]( (storage|memory|calldata)( ref| pointer| slice)?)?$/.exec(bt);
      const bytes = /^bytes(\d*)( |$)/.exec(bt);
      const len = arr ? arr[1] : bytes?.[1];
      const k = i?.nodeType === "Literal" && typeof i.value === "string" && /^\d+$/.test(i.value) ? Number(i.value) : null;
      if ((arr || bytes) && !(len && k !== null && k < Number(len))) {
        out.conds.push("true");
        out.desc.push(`${text(n)} の添字が範囲外`);
      }
      return;
    }
    case "IndexRangeAccess":
      out.conds.push("true");
      out.desc.push(`${text(n)} が範囲外`);
      return;
    case "FunctionCall": {
      for (const a of nodesOf(n, "arguments")) rev(ctx, a, out);
      const e = calleeOf(n);
      if (e?.nodeType === "MemberAccess") rev(ctx, child(e, "expression")!, out);
      if (callMayRevert(ctx, n)) {
        out.conds.push("true");
        out.desc.push(`${text(n)} が revert しうる`);
      }
      return;
    }
    case "FunctionCallOptions":
      for (const o of nodesOf(n, "options")) rev(ctx, o, out);
      return;
    case "Conditional":
      for (const k of ["condition", "trueExpression", "falseExpression"]) rev(ctx, child(n, k)!, out);
      return;
    case "TupleExpression":
      for (const c of nodesOf(n, "components")) rev(ctx, c, out);
      return;
    case "MemberAccess":
      rev(ctx, child(n, "expression")!, out);
      return;
    default:
      return;
  }
}

function requireCond(ctx: Ctx, st: SolNode): SolNode | null {
  if (st.nodeType !== "ExpressionStatement") return null;
  const e = child(st, "expression");
  if (e?.nodeType !== "FunctionCall") return null;
  const c = child(e, "expression");
  if (c?.nodeType !== "Identifier" || declOf(ctx, c) || !["require", "assert"].includes(str(c, "name"))) return null;
  return nodesOf(e, "arguments")[0] ?? null;
}

function revStmt(ctx: Ctx, st: SolNode): Rev | null {
  const out: Rev = { conds: [], desc: [] };
  const text = ctx.ast.text;
  switch (st.nodeType) {
    case "ExpressionStatement": {
      const cond = requireCond(ctx, st);
      const e = child(st, "expression")!;
      if (cond) {
        rev(ctx, cond, out);
        const c = enc(ctx, cond);
        out.conds.push(c.s === "Bool" ? `(not ${c.t})` : "true");
        out.desc.push(cond.nodeType === "Identifier" ? `${str(cond, "name")} = false` : `!(${text(cond)})`);
        return out;
      }
      const c = e.nodeType === "FunctionCall" ? child(e, "expression") : null;
      if (c?.nodeType === "Identifier" && !declOf(ctx, c) && str(c, "name") === "revert") {
        return { conds: ["true"], desc: ["revert()"] };
      }
      rev(ctx, e, out);
      return out;
    }
    case "VariableDeclarationStatement": {
      const init = child(st, "initialValue");
      if (init) rev(ctx, init, out);
      return out;
    }
    case "EmitStatement":
      rev(ctx, child(st, "eventCall")!, out);
      return out;
    case "RevertStatement":
    case "Throw":
      return { conds: ["true"], desc: [text(st)] };
    default:
      return null;
  }
}

const DATA = (p: AccessPath) => !CHANNELS.has(p.space);
const overlaps = (a: AccessPath, b: AccessPath) => mayOverlap(a, b);

function stmtAst(ast: Ast, u: MoveUnit): SolNode | null {
  if (!u.src || u.src.astId < 0) return null;
  const n = ast.byId.get(u.src.astId);
  return n && ["ExpressionStatement", "VariableDeclarationStatement", "EmitStatement", "RevertStatement", "Throw"].includes(n.nodeType)
    ? n
    : null;
}

function dirtyAfter(env: A2Env, k: number, skip: Set<number>): AccessPath[] | null {
  const out: AccessPath[] = [];
  for (let j = k + 1; j < env.units.length; j++) {
    if (skip.has(j)) continue;
    const u = env.units[j]!;
    if (u.top) return null;
    out.push(...u.writes.filter(DATA));
  }
  return out;
}

const clean = (reads: AccessPath[], dirty: AccessPath[] | null) =>
  dirty !== null && !reads.filter(DATA).some((r) => dirty.some((w) => overlaps(r, w)));

function pathCondition(ctx: Ctx, env: A2Env, skip: Set<number>): { terms: string[]; used: { unit: NodeId; text: string }[] } {
  const terms: string[] = [];
  const used: { unit: NodeId; text: string }[] = [];
  const text = ctx.ast.text;
  const owner = env.fn.nodes.find((n) => n.id === env.block.owner);
  if (owner?.kind === "BRANCH" && owner.src && (env.block.slot === "then" || env.block.slot === "else")) {
    const st = ctx.ast.byId.get(owner.src.astId);
    const cond = st?.nodeType === "IfStatement" ? child(st, "condition") : null;
    if (cond && clean(owner.reads, dirtyAfter(env, -1, skip))) {
      const c = enc(ctx, cond);
      if (c.s === "Bool") {
        terms.push(env.block.slot === "then" ? c.t : `(not ${c.t})`);
        used.push({ unit: owner.id, text: env.block.slot === "then" ? text(cond) : `!(${text(cond)})` });
      }
    }
  }
  for (let k = 0; k < env.g; k++) {
    const u = env.units[k]!;
    const st = stmtAst(ctx.ast, u);
    if (!st || !clean(u.reads, dirtyAfter(env, k, skip))) continue;
    const cond = requireCond(ctx, st);
    if (cond) {
      const c = enc(ctx, cond);
      if (c.s === "Bool") {
        terms.push(c.t);
        used.push({ unit: u.id, text: text(cond) });
      }
      continue;
    }
    if (st.nodeType === "VariableDeclarationStatement") {
      const ds = (Array.isArray(st.declarations) ? (st.declarations as (SolNode | null)[]) : []).filter((d): d is SolNode => d !== null);
      const init = child(st, "initialValue");
      if (ds.length !== 1 || !init || !valueType(typeString(ds[0]!))) continue;
      if (!clean(u.writes, dirtyAfter(env, k, skip))) continue;
      const v = sym(ctx, `${str(ds[0]!, "name")}#${ds[0]!.id}`, typeString(ds[0]!));
      const i = enc(ctx, init);
      if (v.s === i.s) {
        terms.push(`(= ${v.t} ${i.t})`);
        used.push({ unit: u.id, text: `${str(ds[0]!, "name")} = ${text(init)}` });
      }
    }
  }
  return { terms, used };
}

function unstable(env: A2Env, x: MoveUnit, y: MoveUnit): string | null {
  for (let j = env.g; j < env.units.length; j++) {
    const z = env.units[j]!;
    if (z === x || z === y || j === env.g) continue;
    if (z.top) return `${z.id} の足跡が ⊤`;
    for (const r of [...x.reads, ...y.reads].filter(DATA)) {
      if (z.writes.some((w) => DATA(w) && overlaps(r, w))) return `${z.id} が読みの場所を書き換える`;
    }
  }
  return null;
}

function accesses(ctx: Ctx, st: SolNode): { list: SPath[]; opaque: string | null } {
  const list: SPath[] = [];
  let opaque: string | null = null;
  walk(st, (n) => {
    if (n.nodeType === "IndexAccess") {
      const p = storagePath(ctx, n);
      if (p) list.push(p);
    }
    if (n.nodeType === "Identifier") {
      const d = declOf(ctx, n);
      if (d?.nodeType === "VariableDeclaration" && !bool(d, "stateVariable") && /storage (pointer|ref)/.test(typeString(n))) {
        opaque = `storage ポインタ ${str(n, "name")} を通した読み書き`;
      }
    }
    if (n.nodeType === "FunctionCall" && str(n, "kind") === "functionCall" && callMayRevert(ctx, n)) {
      opaque ??= "呼び出しを含む（callee の中の読み書きが見えない）";
    }
  });
  return { list, opaque };
}

const header = (env: A2Env, q: A2Query, what: string) =>
  [`; CeiMend A2 — ${env.name}: ${q.from} → ${q.to}（${q.kind === "exit" ? "exit" : `alias ${q.loc}`}）`, `; 問い: ${what}（sat = 辺を残す / unsat = 辺を消す）`];

function finish(ctx: Ctx, env: A2Env, q: A2Query, lines: string[], asserts: string[]): A2Query {
  const smt = [
    ...lines,
    ...q.pc.map((p) => `; 経路条件 ${p.unit}: ${p.text}`),
    ...q.desc.map((d) => `; ${d}`),
    "(set-logic ALL)",
    ...ctx.decls.values(),
    ...[...ctx.facts].map((f) => `(assert ${f})`),
    ...asserts.map((a) => `(assert ${a})`),
    "(check-sat)",
    "",
  ].join("\n");
  if (!env.z3) return { ...q, answer: "skipped", smt };
  const r = runZ3(env.z3, smt);
  return { ...q, answer: r.answer, smt, raw: r.raw, ms: r.ms };
}

export function a2Label(env: A2Env, x: MoveUnit, y: MoveUnit, label: Label): A2Query {
  const ast = astOf(env.a.compiled);
  const ctx: Ctx = { ast, decls: new Map(), facts: new Set(), fresh: 0 };
  const base: A2Query = {
    from: x.id,
    to: y.id,
    kind: label.a2 === "alias" ? "alias" : "exit",
    loc: label.loc,
    answer: "unsupported",
    promising: false,
    why: null,
    pc: [],
    desc: [],
    smt: null,
    raw: null,
    ms: 0,
  };
  const sx = stmtAst(ast, x);
  const sy = stmtAst(ast, y);
  if (!sx || !sy) return { ...base, why: `${!sx ? x.id : y.id} は単文でない（複合文・内部呼び出しの展開・元のソースの無い文）` };
  const bad = unstable(env, x, y);
  if (bad) return { ...base, why: bad };
  const skip = new Set([env.units.indexOf(x), env.units.indexOf(y)]);

  if (label.a2 === "exit") {
    const rx = revStmt(ctx, sx);
    const ry = revStmt(ctx, sy);
    if (!rx || !ry) return { ...base, why: "revert の条件を組めない文" };
    const pc = pathCondition(ctx, env, skip);
    const q: A2Query = {
      ...base,
      pc: pc.used,
      desc: [`${x.id}: ${rx.desc.join(" / ") || "revert しない"}`, `${y.id}: ${ry.desc.join(" / ") || "revert しない"}`],
      promising: pc.terms.length > 0,
    };
    const any = (cs: string[]) => (cs.length === 0 ? "false" : cs.length === 1 ? cs[0]! : `(or ${cs.join(" ")})`);
    return finish(ctx, env, q, header(env, q, `${x.id} と ${y.id} がともに revert する状態があるか`), [...pc.terms, any(rx.conds), any(ry.conds)]);
  }

  const base0 = label.path?.base;
  if (!base0 || base0 === "*") return { ...base, why: "基底の分からない場所（インラインアセンブリなど）" };
  const ax = accesses(ctx, sx);
  const ay = accesses(ctx, sy);
  if (ax.opaque || ay.opaque) return { ...base, why: ax.opaque ?? ay.opaque };
  const px = ax.list.filter((p) => p.base === base0);
  const py = ay.list.filter((p) => p.base === base0);
  if (px.length === 0 || py.length === 0) return { ...base, why: `${base0} の添字を文の中に見つけられない` };
  const pairs: string[] = [];
  const desc: string[] = [];
  let differs = false;
  for (const a of px) {
    for (const b of py) {
      const eqs: string[] = [];
      let disjoint = false;
      for (let k = 0; k < Math.min(a.segs.length, b.segs.length); k++) {
        const s = a.segs[k]!;
        const t = b.segs[k]!;
        if (s.k === "idx" && t.k === "idx") {
          eqs.push(`(= ${s.t} ${t.t})`);
          if (s.t !== t.t) differs = true;
        } else if (s.k === "f" && t.k === "f" && s.f !== t.f) {
          disjoint = true;
        }
      }
      if (disjoint) continue;
      pairs.push(eqs.length === 0 ? "true" : eqs.length === 1 ? eqs[0]! : `(and ${eqs.join(" ")})`);
    }
  }
  desc.push(`${x.id} と ${y.id} の ${base0} の添字`);
  const pc = pathCondition(ctx, env, skip);
  const q: A2Query = { ...base, pc: pc.used, desc, promising: differs };
  const any = pairs.length === 0 ? "false" : pairs.length === 1 ? pairs[0]! : `(or ${pairs.join(" ")})`;
  return finish(ctx, env, q, header(env, q, `${x.id} と ${y.id} の ${base0} の添字が一致する状態があるか`), [...pc.terms, any]);
}
