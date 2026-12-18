import type { SolNode } from "./frontend/solc_ast.ts";
import { child, nodesOf, num, parseSrc, str, typeString, walk } from "./frontend/solc_ast.ts";
import { dataLocOf, indexMayRevert, paramLocOf } from "./frontend/to_surface.ts";
import type { AccessPath, NodeId } from "./ir/types.ts";
import { anySeg, constant, field, mayOverlap } from "./ir/types.ts";

export class Refuse extends Error {}
export const refuse = (why: string): never => {
  throw new Refuse(why);
};

export interface Ctx {
  byId: Map<number, SolNode>;
  parent: Map<number, SolNode>;
  buf: Buffer;
}

const isFnType = (n: SolNode) => {
  const td = n.typeDescriptions as { typeIdentifier?: string } | undefined;
  return (td?.typeIdentifier ?? "").startsWith("t_function");
};
const declOf = (cx: Ctx, n: SolNode): SolNode | undefined => {
  const r = num(n, "referencedDeclaration");
  return r !== null && r >= 0 ? cx.byId.get(r) : undefined;
};
const MAGIC = new Set(["msg", "tx", "block"]);

const isAccess = (n: SolNode) =>
  n.nodeType === "Identifier" || n.nodeType === "IndexAccess" || (n.nodeType === "MemberAccess" && !isFnType(n));

export function astPath(cx: Ctx, n: SolNode): AccessPath | "alias" | "balance" | null {
  switch (n.nodeType) {
    case "Identifier": {
      const d = declOf(cx, n);
      if (!d || d.nodeType !== "VariableDeclaration") return null;
      if (d.stateVariable === true) return { space: "storage", base: str(d, "name"), path: [] };
      if (str(d, "storageLocation") === "storage") return "alias";
      return { space: "local", base: str(d, "name"), path: [] };
    }
    case "MemberAccess": {
      if (isFnType(n)) return null;
      const base = child(n, "expression");
      if (!base) return null;
      const f = str(n, "memberName");
      if (base.nodeType === "Identifier" && MAGIC.has(str(base, "name")) && !declOf(cx, base)) {
        return { space: "local", base: str(base, "name"), path: [field(f)] };
      }
      if (f === "balance" && /^address|^contract /.test(typeString(base))) return "balance";
      const b = astPath(cx, base);
      return b && typeof b === "object" ? { ...b, path: [...b.path, field(f)] } : b;
    }
    case "IndexAccess": {
      const base = child(n, "baseExpression");
      const idx = child(n, "indexExpression");
      if (!base) return null;
      const b = astPath(cx, base);
      if (!b || typeof b !== "object") return b;
      const v = idx?.nodeType === "Literal" && typeof idx.value === "string" ? idx.value : "";
      const seg = /^\d+$/.test(v) && Number.isSafeInteger(Number(v)) ? constant(String(Number(v))) : anySeg;
      return { ...b, path: [...b.path, seg] };
    }
    default:
      return null;
  }
}

export function declType(ts: string): string | null {
  if (/^(u?int\d*|bool|bytes([1-9]|[12]\d|3[0-2])|address( payable)?)$/.test(ts)) return ts;
  const m = /^(?:contract|enum) ([A-Za-z_$][\w$.]*)$/.exec(ts);
  return m ? m[1]! : null;
}

const srcOf = (n: SolNode) => parseSrc(n.src);
export const textOf = (cx: Ctx, n: SolNode) => {
  const { start, len } = srcOf(n);
  return cx.buf.subarray(start, start + len).toString("utf8");
};

export interface Read {
  node: SolNode;
  unit: NodeId;
  type: string;
  text: string;
  reads: AccessPath[];
  locals: SolNode[];
  memParam?: number;
}

export function pointerRebound(cx: Ctx, n: SolNode, decl: SolNode): string | null {
  const isIt = (x: SolNode | null): boolean =>
    !!x &&
    ((x.nodeType === "Identifier" && num(x, "referencedDeclaration") === decl.id) ||
      (x.nodeType === "TupleExpression" && ((x.components as (SolNode | null)[] | undefined) ?? []).some((c) => isIt(c))));
  let at: string | null = null;
  walk(n, (m) => {
    if (at) return;
    if (m.nodeType === "InlineAssembly") at = "インラインアセンブリ";
    else if (m.nodeType === "Assignment" && isIt(child(m, "leftHandSide"))) at = textOf(cx, m).replace(/\s+/g, " ");
    else if (m.nodeType === "UnaryOperation" && str(m, "operator") === "delete" && isIt(child(m, "subExpression"))) at = textOf(cx, m);
  });
  return at;
}

export function aliasPath(cx: Ctx, n: SolNode): AccessPath | null {
  let root: SolNode = n;
  const segs: AccessPath["path"] = [];
  for (;;) {
    if (root.nodeType === "MemberAccess" && !isFnType(root)) {
      segs.unshift(field(str(root, "memberName")));
      root = child(root, "expression")!;
    } else if (root.nodeType === "IndexAccess") {
      const idx = child(root, "indexExpression");
      const v = idx?.nodeType === "Literal" && typeof idx.value === "string" ? idx.value : "";
      segs.unshift(/^\d+$/.test(v) && Number.isSafeInteger(Number(v)) ? constant(String(Number(v))) : anySeg);
      root = child(root, "baseExpression")!;
    } else break;
  }
  if (root?.nodeType !== "Identifier") return null;
  const d = declOf(cx, root);
  if (!d || d.nodeType !== "VariableDeclaration" || d.stateVariable === true || str(d, "storageLocation") !== "storage") return null;
  const stmt = cx.parent.get(d.id);
  if (stmt?.nodeType !== "VariableDeclarationStatement" || nodesOf(stmt, "declarations").length !== 1) return null;
  const init = child(stmt, "initialValue");
  if (!init) return null;
  let fn = cx.parent.get(stmt.id);
  while (fn && fn.nodeType !== "FunctionDefinition" && fn.nodeType !== "ModifierDefinition") fn = cx.parent.get(fn.id);
  if (!fn || pointerRebound(cx, fn, d) !== null) return null;
  const base = astPath(cx, init);
  if (!base || typeof base !== "object" || base.space !== "storage") return null;
  return { ...base, path: [...base.path, ...segs] };
}

export function copiedMemParam(cx: Ctx, n: SolNode): SolNode | null {
  const call = cx.parent.get(n.id);
  if (call?.nodeType !== "FunctionCall" || str(call, "kind") !== "functionCall") return null;
  const args = nodesOf(call, "arguments");
  const i = args.findIndex((a) => a.id === n.id);
  const callee = child(call, "expression");
  const fd = callee ? declOf(cx, callee) : undefined;
  if (i < 0 || fd?.nodeType !== "FunctionDefinition") return null;
  const params = nodesOf(child(fd, "parameters")!, "parameters");
  if (params.length !== args.length || paramLocOf(fd)[i] !== "memory") return null;
  const owner = cx.parent.get(fd.id);
  const copyCall = owner?.nodeType === "ContractDefinition" && str(owner, "contractKind") === "library" && ["public", "external"].includes(str(fd, "visibility"));
  return copyCall || dataLocOf(n) !== "memory" ? params[i]! : null;
}

const memSaveType = (pd: SolNode): string => `${typeString(pd).replace(/\s+(memory|calldata|storage)(\s+(ref|pointer))?$/, "")} memory`;

export function findReads(cx: Ctx, stmt: SolNode, W: AccessPath[], unit: NodeId): Read[] {
  const out: Read[] = [];
  const hit = (p: AccessPath | "alias" | "balance" | null) => {
    if (p === "alias") refuse("storage ポインタの局所変数を経由した読みがある（指す先を追わないので退避できない）");
    return !!p && typeof p === "object" && W.some((w) => mayOverlap(p, w));
  };
  const pathOf = (n: SolNode) => {
    const p = astPath(cx, n);
    return p === "alias" ? (aliasPath(cx, n) ?? "alias") : p;
  };
  const chainInner = (n: SolNode) => {
    for (let m: SolNode | null = n; m; ) {
      if (m.nodeType === "IndexAccess") {
        const idx = child(m, "indexExpression");
        if (idx) visit(idx, false);
        m = child(m, "baseExpression");
      } else if (m.nodeType === "MemberAccess" && !isFnType(m)) {
        m = child(m, "expression");
      } else {
        if (m.nodeType !== "Identifier") visit(m, false);
        m = null;
      }
    }
  };
  const visit = (n: SolNode, lvalue: boolean): void => {
    if (isAccess(n)) {
      if (!hit(pathOf(n))) return chainInner(n);
      if (lvalue) return chainInner(n);
      const ts = typeString(n);
      const type = declType(ts);
      const mp = type ? null : copiedMemParam(cx, n);
      if (!type && !mp) refuse(`退避対象が値型でない: ${textOf(cx, n).replace(/\s+/g, " ")}（${ts}）`);
      out.push({ node: n, unit, type: type ?? memSaveType(mp!), text: textOf(cx, n), ...pureReads(cx, n), ...(mp ? { memParam: mp.id } : {}) });
      return;
    }
    switch (n.nodeType) {
      case "Assignment":
        visit(child(n, "leftHandSide")!, true);
        visit(child(n, "rightHandSide")!, false);
        return;
      case "UnaryOperation": {
        const op = str(n, "operator");
        visit(child(n, "subExpression")!, op === "++" || op === "--" || op === "delete");
        return;
      }
      case "TupleExpression":
        for (const c of nodesOf(n, "components")) visit(c, lvalue);
        return;
      case "InlineAssembly":
        refuse("インラインアセンブリがある（読みを差し替えられない）");
        return;
      default:
        for (const [k, v] of Object.entries(n)) {
          if (k === "typeDescriptions") continue;
          for (const c of Array.isArray(v) ? v : [v]) if (c && typeof c === "object" && typeof (c as SolNode).nodeType === "string") visit(c as SolNode, false);
        }
    }
  };
  visit(stmt, false);
  return out;
}

export function pureReads(cx: Ctx, e: SolNode): { reads: AccessPath[]; locals: SolNode[] } {
  const reads: AccessPath[] = [];
  const locals: SolNode[] = [];
  const isStorage = (b: SolNode) => {
    let p = astPath(cx, b);
    if (p === "alias") p = aliasPath(cx, b) ?? "alias";
    return !!p && typeof p === "object" && p.space === "storage";
  };
  const bases = new Set<number>();
  walk(e, (n) => {
    if (n.nodeType === "IndexAccess") {
      const b = child(n, "baseExpression");
      if (b && !/\[\](\s|$)|^bytes(\s|$)|^string/.test(typeString(b)) && isStorage(b)) bases.add(b.id);
    } else if (n.nodeType === "MemberAccess" && !isFnType(n)) {
      const b = child(n, "expression");
      if (b && isStorage(b)) bases.add(b.id);
    }
  });
  walk(e, (n) => {
    switch (n.nodeType) {
      case "Identifier": {
        const d = declOf(cx, n);
        if (d && d.nodeType === "VariableDeclaration" && d.stateVariable !== true) locals.push(d);
        else if (d && d.nodeType !== "VariableDeclaration") refuse(`退避する式 ${textOf(cx, e)} が変数でない名前 ${str(n, "name")} を含む`);
        break;
      }
      case "Literal":
      case "ElementaryTypeNameExpression":
        break;
      case "MemberAccess":
        if (isFnType(n)) refuse(`退避する式 ${textOf(cx, e)} が関数を含む`);
        break;
      case "IndexAccess":
        if (indexMayRevert(typeString(child(n, "baseExpression")), child(n, "indexExpression"))) {
          refuse(`退避する式 ${textOf(cx, e)} の添字が範囲外で revert しうる（g の前で評価すると終わり方が変わる）`);
        }
        break;
      case "FunctionCall":
        if (str(n, "kind") !== "typeConversion") refuse(`退避する式 ${textOf(cx, e)} が呼び出しを含む`);
        break;
      default:
        refuse(`退避する式 ${textOf(cx, e)} に ${n.nodeType} がある（revert しないと言えない）`);
    }
    if (isAccess(n)) {
      let p = astPath(cx, n);
      if (p === "alias") p = aliasPath(cx, n) ?? "alias";
      if (p === "alias") refuse(`退避する式 ${textOf(cx, e)} が storage ポインタを経由する`);
      if (p === "balance") refuse(`退避する式 ${textOf(cx, e)} が残高を読む（g が書く）`);
      if (p && !bases.has(n.id)) reads.push(p);
    }
  });
  return { reads, locals };
}
