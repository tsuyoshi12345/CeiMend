import type { SolNode } from "../frontend/solc_ast.ts";
import { isNode, nextId, walk } from "../frontend/solc_ast.ts";

export interface BalEdit {
  file: string;
  contract: string;
  fnName: string;
  fnId: number;
  atId: number;
  value: { exprId: number; name: string | null };
  bal: string;
  checkAt: number;
  reads: number[];
}

const U256 = { typeIdentifier: "t_uint256", typeString: "uint256" };
const BOOL = { typeIdentifier: "t_bool", typeString: "bool" };

export function applyBal(ast: Map<string, SolNode>, e: BalEdit): string | null {
  const root = ast.get(e.file);
  if (!root) return `ソースユニット ${e.file} が無い（CeiMend の内部の不整合）`;
  let next = nextId(ast.values());
  const byId = new Map<number, SolNode>();
  const parent = new Map<number, SolNode>();
  walk(root, (n, p) => {
    byId.set(n.id, n);
    if (p) parent.set(n.id, p);
  });
  const seqOf = (s: SolNode | undefined): unknown[] | null => {
    const p = s ? parent.get(s.id) : undefined;
    return p && Array.isArray(p.statements) && (p.statements as unknown[]).includes(s) ? (p.statements as unknown[]) : null;
  };
  const at = byId.get(e.atId);
  const chk = byId.get(e.checkAt);
  const val = byId.get(e.value.exprId);
  const reads = e.reads.map((id) => byId.get(id));
  const atSeq = seqOf(at);
  const chkSeq = seqOf(chk);
  if (!at || !atSeq) return `送金の文（CeiMend の内部の番号 ${e.atId}）がブロックの直接の文でない（内部の不整合）`;
  if (!chk || !chkSeq) return `残高を読む文（CeiMend の内部の番号 ${e.checkAt}）がブロックの直接の文でない（内部の不整合）`;
  if (!val) return `送金額の式（CeiMend の内部の番号 ${e.value.exprId}）が無い（内部の不整合）`;
  if (reads.length === 0 || reads.some((r) => r?.nodeType !== "MemberAccess")) return `残高の読み（CeiMend の内部の番号 ${e.reads.join("・")}）が無い（内部の不整合）`;
  const scope = parent.get(at.id)!.id;

  const fresh = (n: SolNode): SolNode => {
    const c = structuredClone(n);
    walk(c, (m) => {
      if (typeof m.id === "number") m.id = next++;
    });
    return c;
  };
  const ident = (name: string, decl: number, src: unknown): SolNode => ({
    argumentTypes: null,
    id: next++,
    name,
    nodeType: "Identifier",
    overloadedDeclarations: [],
    referencedDeclaration: decl,
    src,
    typeDescriptions: { ...U256 },
  });
  const varDecl = (name: string, src: unknown): SolNode => ({
    constant: false,
    id: next++,
    mutability: "mutable",
    name,
    nodeType: "VariableDeclaration",
    scope,
    src,
    stateVariable: false,
    storageLocation: "default",
    typeDescriptions: { ...U256 },
    typeName: { id: next++, name: "uint256", nodeType: "ElementaryTypeName", src, typeDescriptions: { ...U256 } },
    value: null,
    visibility: "internal",
  });
  const declStmt = (d: SolNode, init: SolNode, src: unknown): SolNode => ({
    assignments: [d.id],
    declarations: [d],
    id: next++,
    initialValue: { ...init, lValueRequested: false },
    nodeType: "VariableDeclarationStatement",
    src,
  });
  const bin = (op: string, l: SolNode, r: SolNode, td: unknown): SolNode => ({
    argumentTypes: null,
    commonType: { ...U256 },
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

  const read0 = reads[0]!;
  const added: SolNode[] = [];
  let valRef: () => SolNode;
  if (e.value.name !== null) {
    const d = varDecl(e.value.name, val.src);
    added.push(declStmt(d, fresh(val), val.src));
    const name = e.value.name;
    valRef = () => ident(name, d.id, val.src);
  } else {
    const copy = structuredClone(val);
    valRef = () => fresh(copy);
  }
  const bd = varDecl(e.bal, read0.src);
  added.push(declStmt(bd, bin("-", fresh(read0), valRef(), U256), read0.src));
  const cond = bin("==", fresh(read0), ident(e.bal, bd.id, read0.src), BOOL);
  const require: SolNode = {
    expression: {
      argumentTypes: null,
      arguments: [cond],
      expression: {
        argumentTypes: [{ ...BOOL }],
        id: next++,
        name: "require",
        nodeType: "Identifier",
        overloadedDeclarations: [-18, -18],
        referencedDeclaration: -18,
        src: chk.src,
        typeDescriptions: { typeIdentifier: "t_function_require_pure$_t_bool_$returns$__$", typeString: "function (bool) pure" },
      },
      id: next++,
      isConstant: false,
      isLValue: false,
      isPure: false,
      kind: "functionCall",
      lValueRequested: false,
      names: [],
      nodeType: "FunctionCall",
      src: chk.src,
      typeDescriptions: { typeIdentifier: "t_tuple$__$", typeString: "tuple()" },
    },
    id: next++,
    nodeType: "ExpressionStatement",
    src: chk.src,
  };

  if (e.value.name !== null && !replace(val, valRef())) return `送金額の式（CeiMend の内部の番号 ${e.value.exprId}）を差し替えられない（内部の不整合）`;
  for (const r of reads) if (!replace(r!, ident(e.bal, bd.id, r!.src))) return `残高の読み（CeiMend の内部の番号 ${r!.id}）を差し替えられない（内部の不整合）`;
  chkSeq.splice(chkSeq.findIndex((x) => isNode(x) && x.id === chk.id), 0, require);
  atSeq.splice(atSeq.findIndex((x) => isNode(x) && x.id === at.id), 0, ...added);
  return null;
}
