import type { SolNode } from "../frontend/solc_ast.ts";
import { isNode, nextId, walk } from "../frontend/solc_ast.ts";
import { DANGLING_KEY, DANGLING_PLAIN_KEY, DOC_KEY, DOC_PLAIN_KEY } from "./comments.ts";
import { elementary } from "./plan_ast.ts";
import { findSeq } from "./reorder_ast.ts";

export interface SendMoveEdit {
  file: string;
  contract: string;
  fnName: string;
  fnId: number;
  atId: number;
  saves: { exprId: number; name: string; type: string }[];
  lRef: number;
  lType: string;
  succ: string;
  cName: string;
  snap: string;
  xType: string;
  cExpr: number;
  cType: string;
  outer: number[];
  inner: number[];
  eStmt: number;
  eLhs: number;
  move: number[];
  okIf: number;
}

const BOOL = { typeIdentifier: "t_bool", typeString: "bool" };

const noComments = (n: SolNode): void => {
  delete n[DOC_KEY];
  delete n[DANGLING_KEY];
  delete n[DOC_PLAIN_KEY];
  delete n[DANGLING_PLAIN_KEY];
  delete n.documentation;
};

export function applySendMove(ast: Map<string, SolNode>, e: SendMoveEdit): string | null {
  const root = ast.get(e.file);
  if (!root) return `ソースユニット ${e.file} が無い（CeiMend の内部の不整合）`;
  let next = nextId(ast.values());
  const byId = new Map<number, SolNode>();
  const parent = new Map<number, SolNode>();
  walk(root, (n, p) => {
    byId.set(n.id, n);
    if (p) parent.set(n.id, p);
  });
  const get = (id: number, what: string): SolNode | string => byId.get(id) ?? `${what}（CeiMend の内部の番号 ${id}）が無い（内部の不整合）`;
  const at = get(e.atId, "差し込み先の文");
  if (typeof at === "string") return at;
  const atSeq = findSeq(root, at.id);
  if (!atSeq) return `差し込み先の文（CeiMend の内部の番号 ${e.atId}）がブロックの直接の文でない（内部の不整合）`;
  const scope = parent.get(at.id)!.id;
  const lRef = get(e.lRef, "L の参照");
  const cExpr = get(e.cExpr, "c の式");
  const eStmt = get(e.eStmt, "E の文");
  const eLhs = get(e.eLhs, "E の左辺");
  const okIf = get(e.okIf, "成否の if");
  for (const x of [lRef, cExpr, eStmt, eLhs, okIf]) if (typeof x === "string") return x;
  const L = lRef as SolNode, C = cExpr as SolNode, E = eStmt as SolNode, X = eLhs as SolNode, OK = okIf as SolNode;
  if (OK.nodeType !== "IfStatement" || isNode(OK.falseBody)) return `成否の if（CeiMend の内部の番号 ${e.okIf}）が else の無い if でない（内部の不整合）`;
  const moved = e.move.map((id) => byId.get(id));
  if (moved.some((m) => !m)) return `前へ出す文（CeiMend の内部の番号 ${e.move.join("・")}）が無い（内部の不整合）`;
  const mvSeq = findSeq(root, e.move[0]!);
  const eSeq = findSeq(root, E.id);
  if (!mvSeq || mvSeq !== eSeq) return "前へ出す文と E が同じブロックの直接の文でない（内部の不整合）";

  const fresh = (n: SolNode): SolNode => {
    const c = structuredClone(n);
    walk(c, (m) => {
      if (typeof m.id === "number") m.id = next++;
    });
    noComments(c);
    return c;
  };
  const ident = (name: string, decl: number, src: unknown, td: unknown): SolNode => ({
    argumentTypes: null,
    id: next++,
    name,
    nodeType: "Identifier",
    overloadedDeclarations: [],
    referencedDeclaration: decl,
    src,
    typeDescriptions: structuredClone(td),
  });
  const bin = (op: string, l: SolNode, r: SolNode, common: unknown, td: unknown): SolNode => ({
    argumentTypes: null,
    commonType: structuredClone(common),
    id: next++,
    isConstant: false,
    isLValue: false,
    isPure: false,
    lValueRequested: false,
    leftExpression: l,
    nodeType: "BinaryOperation",
    operator: op,
    rightExpression: r,
    src: l.src,
    typeDescriptions: structuredClone(td),
  });
  const paren = (x: SolNode): SolNode => ({
    argumentTypes: null,
    components: [x],
    id: next++,
    isConstant: false,
    isInlineArray: false,
    isLValue: false,
    isPure: false,
    lValueRequested: false,
    nodeType: "TupleExpression",
    src: x.src,
    typeDescriptions: structuredClone(x.typeDescriptions),
  });
  const block = (src: unknown, statements: SolNode[]): SolNode => ({ id: next++, nodeType: "Block", src, statements });
  const exprStmt = (x: SolNode): SolNode => ({ expression: x, id: next++, nodeType: "ExpressionStatement", src: x.src });
  const ifStmt = (cond: SolNode, body: SolNode[], src: unknown): SolNode => ({ condition: cond, falseBody: null, id: next++, nodeType: "IfStatement", src, trueBody: block(src, body) });
  const assign = (op: string, lhs: SolNode, rhs: SolNode): SolNode => ({
    argumentTypes: null,
    id: next++,
    isConstant: false,
    isLValue: false,
    isPure: false,
    lValueRequested: false,
    leftHandSide: { ...lhs, lValueRequested: true },
    nodeType: "Assignment",
    operator: op,
    rightHandSide: rhs,
    src: lhs.src,
    typeDescriptions: structuredClone(lhs.typeDescriptions),
  });
  const declare = (name: string, type: string, td: unknown, init: SolNode, src: unknown): { stmt: SolNode; id: number } => {
    const id = next++;
    const decl: SolNode = {
      constant: false,
      id,
      mutability: "mutable",
      name,
      nodeType: "VariableDeclaration",
      scope,
      src,
      stateVariable: false,
      storageLocation: "default",
      typeDescriptions: structuredClone(td),
      typeName: elementary(type, next++, src as string, td),
      value: null,
      visibility: "internal",
    };
    return { stmt: { assignments: [id], declarations: [decl], id: next++, initialValue: { ...init, lValueRequested: false }, nodeType: "VariableDeclarationStatement", src }, id };
  };
  const replace = (node: SolNode, w: SolNode): boolean => {
    const p = parent.get(node.id);
    if (!p) return false;
    for (const [k, v] of Object.entries(p)) {
      if (v === node) {
        (p as Record<string, unknown>)[k] = w;
        return true;
      }
      if (Array.isArray(v)) {
        const i = v.indexOf(node);
        if (i >= 0) {
          v[i] = w;
          return true;
        }
      }
    }
    return false;
  };

  const add: SolNode[] = [];
  const saved = new Map<number, { id: number; name: string; td: unknown; src: unknown }>();
  for (const s of e.saves) {
    const x = byId.get(s.exprId);
    if (!x) return `退避する式（CeiMend の内部の番号 ${s.exprId}）が無い（内部の不整合）`;
    const td = s.type === "bool" ? BOOL : x.typeDescriptions;
    const d = declare(s.name, s.type, td, fresh(x), x.src);
    add.push(d.stmt);
    saved.set(s.exprId, { id: d.id, name: s.name, td, src: x.src });
  }
  const term = (id: number): SolNode | string => {
    const sv = saved.get(id);
    if (sv) return ident(sv.name, sv.id, sv.src, sv.td);
    const x = byId.get(id);
    return x ? paren(fresh(x)) : `条件の式（CeiMend の内部の番号 ${id}）が無い（内部の不整合）`;
  };
  const conj = (ids: number[]): SolNode | null | string => {
    let g: SolNode | null = null;
    for (const id of ids) {
      const t = term(id);
      if (typeof t === "string") return t;
      g = g ? bin("&&", g, t, BOOL, BOOL) : t;
    }
    return g;
  };
  const lTd = L.typeDescriptions;
  const cTd = C.typeDescriptions;
  const sDecl = declare(e.succ, e.lType, lTd, fresh(L), L.src);
  add.push(sDecl.stmt);
  const sRef = () => ident(e.succ, sDecl.id, L.src, lTd);
  const cDecl = declare(e.cName, e.cType, cTd, fresh(C), C.src);
  const cRef = () => ident(e.cName, cDecl.id, C.src, cTd);
  const fit: SolNode = ifStmt(bin("<=", cRef(), fresh(L), lTd, BOOL), [exprStmt(assign("=", sRef(), bin("-", fresh(L), cRef(), lTd, lTd)))], C.src);
  const g2Cond = conj([...e.outer, ...e.inner]);
  if (typeof g2Cond === "string") return g2Cond;
  add.push(...(g2Cond ? [ifStmt(g2Cond, [cDecl.stmt, fit], C.src)] : [cDecl.stmt, fit]));
  const xTd = X.typeDescriptions;
  const snap = declare(e.snap, e.xType, xTd, { ...fresh(X), lValueRequested: false }, X.src);
  add.push(snap.stmt);
  const optimistic = exprStmt(assign("+=", fresh(X), sRef()));
  const eCond = conj(e.outer);
  if (typeof eCond === "string") return eCond;
  add.push(eCond ? ifStmt(eCond, [optimistic], E.src) : optimistic);
  OK.falseBody = block(OK.src, [exprStmt(assign("=", fresh(X), ident(e.snap, snap.id, X.src, xTd))), fresh(E)]);
  const mv = moved as SolNode[];
  for (const m of [...mv, E]) {
    const i = mvSeq.indexOf(m);
    if (i < 0) return `消す文（CeiMend の内部の番号 ${m.id}）がブロックに無い（内部の不整合）`;
    mvSeq.splice(i, 1);
  }
  const wrap = conj(e.outer);
  if (typeof wrap === "string") return wrap;
  add.push(...(wrap ? [ifStmt(wrap, mv, mv[0]!.src)] : mv));
  for (const s of e.saves) {
    const x = byId.get(s.exprId)!;
    const sv = saved.get(s.exprId)!;
    if (!replace(x, ident(sv.name, sv.id, x.src, sv.td))) return `退避した式（CeiMend の内部の番号 ${s.exprId}）を差し替えられない（内部の不整合）`;
  }
  const i = atSeq.indexOf(at);
  if (i < 0) return `差し込み先の文（CeiMend の内部の番号 ${e.atId}）がブロックに無い（内部の不整合）`;
  atSeq.splice(i, 0, ...add);
  return null;
}
