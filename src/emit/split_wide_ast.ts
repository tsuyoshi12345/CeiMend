import type { SolNode } from "../frontend/solc_ast.ts";
import { isNode, nextId, walk } from "../frontend/solc_ast.ts";
import { DANGLING_KEY, DANGLING_PLAIN_KEY, DOC_KEY, DOC_PLAIN_KEY } from "./comments.ts";
import { elementary } from "./plan_ast.ts";

export interface WideSplit {
  loopVar: { decl: number; newName: string };
  start: number;
  bound: number;
  inclusive: boolean;
  back: number[];
  ifs: { id: number; flag: string | null }[];
  carry: { decl: number; array: string; type: string; td: { typeIdentifier: string; typeString: string }; typeName?: SolNode }[];
}

const noComments = (n: SolNode): void => {
  delete n[DOC_KEY];
  delete n[DANGLING_KEY];
  delete n[DOC_PLAIN_KEY];
  delete n[DANGLING_PLAIN_KEY];
  delete n.documentation;
};

const stmtsOf = (block: unknown): SolNode[] => (isNode(block) && Array.isArray(block.statements) ? (block.statements as unknown[]).filter(isNode) : []);
const U256 = { typeIdentifier: "t_uint256", typeString: "uint256" };
const BOOL = { typeIdentifier: "t_bool", typeString: "bool" };
const arrayTd = (td: { typeIdentifier: string; typeString: string }) => ({
  typeIdentifier: `t_array$_${td.typeIdentifier}_$dyn_memory_ptr`,
  typeString: `${td.typeString}[] memory`,
});

export function applyWideSplit(ast: Map<string, SolNode>, file: string, forId: number, w: WideSplit): string | null {
  const root = ast.get(file);
  if (!root) return `ループを分ける先のファイル ${file} が無い（CeiMend の内部の不整合）`;
  let next = nextId(ast.values());
  const byId = new Map<number, SolNode>();
  const parent = new Map<number, SolNode>();
  walk(root, (n, p) => {
    byId.set(n.id, n);
    if (p) parent.set(n.id, p);
  });
  const loop = byId.get(forId);
  if (loop?.nodeType !== "ForStatement") return `分ける for 文（CeiMend の内部の番号 ${forId}）が無い（内部の不整合）`;
  const body = isNode(loop.body) ? (loop.body as SolNode) : null;
  if (body?.nodeType !== "Block") return `分ける for 文（CeiMend の内部の番号 ${forId}）の本体が \`{ … }\` でない（内部の不整合）`;
  const up = parent.get(loop.id);
  const seq = up && Array.isArray(up.statements) ? (up.statements as unknown[]) : null;
  const at = seq ? seq.findIndex((x) => isNode(x) && x.id === loop.id) : -1;
  if (!seq || at < 0) return `分ける for 文（CeiMend の内部の番号 ${forId}）が、\`{ … }\` の中の文でない（内部の不整合）`;
  const startN = byId.get(w.start);
  const boundN = byId.get(w.bound);
  const loopDecl = byId.get(w.loopVar.decl);
  if (!startN || !boundN || loopDecl?.nodeType !== "VariableDeclaration") return "ループの初め・上限・変数の節が無い（内部の不整合）";
  const back = new Set(w.back);
  if (w.back.some((id) => !byId.has(id))) return "後ろのループへ動かす文が無い（内部の不整合）";
  const ifMode = new Map(w.ifs.map((x) => [x.id, x.flag]));
  const carryOf = new Map(w.carry.map((x) => [x.decl, x]));
  const scope = body.id;

  const fresh = (n: SolNode, map = new Map<number, number>()): SolNode => {
    const c = structuredClone(n);
    walk(c, (m) => {
      if (typeof m.id !== "number") return;
      map.set(m.id, next);
      m.id = next++;
    });
    walk(c, (m) => {
      if (typeof m.referencedDeclaration === "number" && map.has(m.referencedDeclaration)) m.referencedDeclaration = map.get(m.referencedDeclaration);
      if (typeof m.scope === "number" && map.has(m.scope)) m.scope = map.get(m.scope);
    });
    walk(c, noComments);
    return c;
  };
  const src = String(loop.src);
  const ident = (name: string, decl: number, td: unknown): SolNode => ({
    argumentTypes: null,
    id: next++,
    name,
    nodeType: "Identifier",
    overloadedDeclarations: [],
    referencedDeclaration: decl,
    src,
    typeDescriptions: structuredClone(td),
  });
  const bin = (op: string, l: SolNode, r: SolNode, td: unknown): SolNode => ({
    argumentTypes: null,
    commonType: structuredClone(U256),
    id: next++,
    isConstant: false,
    isLValue: false,
    isPure: false,
    lValueRequested: false,
    leftExpression: l,
    nodeType: "BinaryOperation",
    operator: op,
    rightExpression: r,
    src,
    typeDescriptions: structuredClone(td),
  });
  const lit = (kind: "number" | "bool", value: string, td: unknown): SolNode => ({
    argumentTypes: null,
    hexValue: Buffer.from(value, "utf8").toString("hex"),
    id: next++,
    isConstant: false,
    isLValue: false,
    isPure: true,
    kind,
    lValueRequested: false,
    nodeType: "Literal",
    src,
    subdenomination: null,
    typeDescriptions: structuredClone(td),
    value,
  });
  const index = (arr: SolNode, i: SolNode, td: unknown): SolNode => ({
    argumentTypes: null,
    baseExpression: arr,
    id: next++,
    indexExpression: i,
    isConstant: false,
    isLValue: true,
    isPure: false,
    lValueRequested: false,
    nodeType: "IndexAccess",
    src,
    typeDescriptions: structuredClone(td),
  });
  const assign = (lhs: SolNode, rhs: SolNode): SolNode => ({
    expression: {
      argumentTypes: null,
      id: next++,
      isConstant: false,
      isLValue: false,
      isPure: false,
      lValueRequested: false,
      leftHandSide: { ...lhs, lValueRequested: true },
      nodeType: "Assignment",
      operator: "=",
      rightHandSide: rhs,
      src,
      typeDescriptions: structuredClone(lhs.typeDescriptions),
    },
    id: next++,
    nodeType: "ExpressionStatement",
    src,
  });
  const block = (statements: SolNode[]): SolNode => ({ id: next++, nodeType: "Block", src, statements });

  const len = (): SolNode => {
    const diff = bin("-", fresh(boundN), fresh(startN), U256);
    return {
      argumentTypes: null,
      condition: bin(w.inclusive ? ">=" : ">", fresh(boundN), fresh(startN), BOOL),
      falseExpression: lit("number", "0", { typeIdentifier: "t_rational_0_by_1", typeString: "int_const 0" }),
      id: next++,
      isConstant: false,
      isLValue: false,
      isPure: false,
      lValueRequested: false,
      nodeType: "Conditional",
      src,
      trueExpression: w.inclusive ? bin("+", diff, lit("number", "1", { typeIdentifier: "t_rational_1_by_1", typeString: "int_const 1" }), U256) : diff,
      typeDescriptions: structuredClone(U256),
    };
  };
  const arrays = new Map<string, { id: number; td: { typeIdentifier: string; typeString: string } }>();
  const decls: SolNode[] = [];
  const declareArray = (name: string, type: string, td: { typeIdentifier: string; typeString: string }, elemType?: SolNode) => {
    const atd = arrayTd(td);
    const id = next++;
    const base = (): SolNode => (elemType ? fresh(elemType) : elementary(type, next++, src, td));
    const typeName: SolNode = { baseType: base(), id: next++, length: null, nodeType: "ArrayTypeName", src, typeDescriptions: structuredClone(atd) };
    const decl: SolNode = {
      constant: false,
      id,
      name,
      nodeType: "VariableDeclaration",
      scope,
      src,
      stateVariable: false,
      storageLocation: "memory",
      typeDescriptions: structuredClone(atd),
      typeName,
      value: null,
      visibility: "internal",
    };
    const newExpr: SolNode = {
      argumentTypes: [structuredClone(U256)],
      id: next++,
      isConstant: false,
      isLValue: false,
      isPure: true,
      lValueRequested: false,
      nodeType: "NewExpression",
      src,
      typeDescriptions: { typeIdentifier: `t_function_objectcreation_pure$_t_uint256_$returns$_${atd.typeIdentifier}_$`, typeString: `function (uint256) pure returns (${atd.typeString})` },
      typeName: { baseType: base(), id: next++, length: null, nodeType: "ArrayTypeName", src, typeDescriptions: structuredClone(atd) },
    };
    const init: SolNode = {
      argumentTypes: null,
      arguments: [len()],
      expression: newExpr,
      id: next++,
      isConstant: false,
      isLValue: false,
      isPure: false,
      kind: "functionCall",
      lValueRequested: false,
      names: [],
      nodeType: "FunctionCall",
      src,
      typeDescriptions: structuredClone(atd),
    };
    decls.push({ assignments: [id], declarations: [decl], id: next++, initialValue: init, nodeType: "VariableDeclarationStatement", src });
    arrays.set(name, { id, td });
  };
  for (const c of w.carry) declareArray(c.array, c.type, c.td, c.typeName);
  for (const f of w.ifs) if (f.flag) declareArray(f.flag, "bool", BOOL);
  const elem = (name: string, k: SolNode): SolNode => {
    const a = arrays.get(name)!;
    return index(ident(name, a.id, arrayTd(a.td)), bin("-", k, fresh(startN), U256), a.td);
  };

  const headMap = new Map<number, number>();
  const saved = body.statements;
  body.statements = [];
  const second = fresh(loop, headMap);
  body.statements = saved;
  const newVar = headMap.get(w.loopVar.decl);
  if (newVar === undefined) return "ループの変数の宣言が、for 文の初期化に無い（内部の不整合）";
  walk(second, (x) => {
    if (x.id === newVar) x.name = w.loopVar.newName;
    if (x.nodeType === "Identifier" && x.referencedDeclaration === newVar) x.name = w.loopVar.newName;
  });
  const body2 = second.body as SolNode;
  const loopTd = loopDecl.typeDescriptions ?? U256;
  const kFront = () => ident(String(loopDecl.name), w.loopVar.decl, loopTd);
  const kBack = () => ident(w.loopVar.newName, newVar, loopTd);
  const rebind = (s: SolNode): SolNode => {
    let out = s;
    const swap: { node: SolNode; with: SolNode }[] = [];
    walk(s, (x) => {
      if (x.nodeType !== "Identifier" || typeof x.referencedDeclaration !== "number") return;
      if (x.referencedDeclaration === w.loopVar.decl) {
        x.referencedDeclaration = newVar;
        x.name = w.loopVar.newName;
      } else if (carryOf.has(x.referencedDeclaration)) {
        swap.push({ node: x, with: elem(carryOf.get(x.referencedDeclaration)!.array, kBack()) });
      }
    });
    for (const { node, with: r } of swap) {
      if (node === out) {
        out = r;
        continue;
      }
      walk(s, (p) => {
        for (const [k, v] of Object.entries(p)) {
          if (v === node) (p as Record<string, unknown>)[k] = r;
          else if (Array.isArray(v)) v.forEach((e, i) => void (e === node && (v[i] = r)));
        }
      });
    }
    return out;
  };

  const split = (stmts: SolNode[]): { front: SolNode[]; back: SolNode[] } => {
    const front: SolNode[] = [];
    const backOut: SolNode[] = [];
    for (const s of stmts) {
      if (back.has(s.id)) {
        backOut.push(rebind(s));
        continue;
      }
      if (s.nodeType === "IfStatement" && ifMode.has(s.id)) {
        const flag = ifMode.get(s.id)!;
        const t = split(stmtsOf(s.trueBody));
        const f = isNode(s.falseBody) ? split(stmtsOf(s.falseBody)) : null;
        if (isNode(s.trueBody)) (s.trueBody as SolNode).statements = [...(flag ? [assign(elem(flag, kFront()), lit("bool", "true", BOOL))] : []), ...t.front];
        if (f && isNode(s.falseBody)) (s.falseBody as SolNode).statements = f.front;
        front.push(s);
        if (t.back.length === 0 && (!f || f.back.length === 0)) continue;
        const cond = flag ? elem(flag, kBack()) : rebind(fresh(s.condition as SolNode));
        backOut.push({
          condition: cond,
          falseBody: f && f.back.length > 0 ? block(f.back) : null,
          id: next++,
          nodeType: "IfStatement",
          src,
          trueBody: block(t.back),
        });
        continue;
      }
      front.push(s);
      if (s.nodeType === "VariableDeclarationStatement") {
        for (const d of (s.declarations as unknown[]).filter(isNode)) {
          const c = carryOf.get(d.id);
          if (c) front.push(assign(elem(c.array, kFront()), ident(String(d.name), d.id, d.typeDescriptions)));
        }
      }
    }
    return { front, back: backOut };
  };
  const parts = split(stmtsOf(body));
  body.statements = parts.front;
  body2.statements = parts.back;
  walk(second, (x) => {
    if (typeof x.scope === "number" && x.scope === body.id) x.scope = body2.id;
  });
  seq.splice(at, 1, ...decls, loop, second);
  return null;
}
