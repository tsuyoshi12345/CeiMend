import type { SolNode } from "../frontend/solc_ast.ts";
import { child, isNode, nextId, parseSrc, walk } from "../frontend/solc_ast.ts";
import { DANGLING_KEY, DANGLING_PLAIN_KEY, DOC_KEY, DOC_PLAIN_KEY } from "./comments.ts";
import { elementary } from "./plan_ast.ts";
import { findSeq } from "./reorder_ast.ts";

export interface CalleeSplitEdit {
  file: string;
  contract: string;
  fnName: string;
  fnId: number;
  contractId: number;
  calleeId: number;
  callStmtId: number;
  topId: number;
  sendIds: number[];
  valueId: number;
  effects: string;
  pay: string;
  flag: string;
  amount: string;
}

const BOOL = { typeIdentifier: "t_bool", typeString: "bool" };
const UINT = { typeIdentifier: "t_uint256", typeString: "uint256" };

export const noComments = (n: SolNode): void => {
  delete n[DOC_KEY];
  delete n[DANGLING_KEY];
  delete n[DOC_PLAIN_KEY];
  delete n[DANGLING_PLAIN_KEY];
  delete n.documentation;
};

const added = new WeakMap<SolNode, Map<number, { effects: number; pay: number }>>();

export function applyCalleeSplit(ast: Map<string, SolNode>, e: CalleeSplitEdit): string | null {
  const root = ast.get(e.file);
  if (!root) return `書き換える先のファイル ${e.file} が無い（CeiMend の内部の不整合）`;
  const byId = new Map<number, SolNode>();
  walk(root, (n) => void byId.set(n.id, n));
  const contract = byId.get(e.contractId);
  const callee = byId.get(e.calleeId);
  const callStmt = byId.get(e.callStmtId);
  const top = byId.get(e.topId);
  if (contract?.nodeType !== "ContractDefinition" || !Array.isArray(contract.nodes)) return `関数を足す契約（CeiMend の内部の番号 ${e.contractId}）が無い（内部の不整合）`;
  if (callee?.nodeType !== "FunctionDefinition") return `呼び先の関数（CeiMend の内部の番号 ${e.calleeId}）が無い（内部の不整合）`;
  const call = callStmt ? child(callStmt, "expression") : null;
  if (callStmt?.nodeType !== "ExpressionStatement" || call?.nodeType !== "FunctionCall") return `呼び出しの文（CeiMend の内部の番号 ${e.callStmtId}）が無い（内部の不整合）`;
  if (!top) return `差し込み先の文が無い（内部の不整合）`;
  let next = nextId(ast.values());
  const fresh = () => next++;
  const cs = parseSrc(String(contract.src));
  const atEnd = `${cs.start + Math.max(0, cs.len - 1)}:0:${cs.fileIndex}`;
  const ts = parseSrc(String(top.src));
  const atTop = `${ts.start}:0:${ts.fileIndex}`;
  const atPay = `${ts.start + ts.len}:0:${ts.fileIndex}`;

  let memo = added.get(root);
  if (!memo) added.set(root, (memo = new Map()));
  let ids = memo.get(e.calleeId);
  if (!ids) {
    const r = buildHelpers(callee, e, atEnd, fresh);
    if (typeof r === "string") return r;
    (contract.nodes as unknown[]).push(r.effects, r.pay);
    ids = { effects: r.effects.id, pay: r.pay.id };
    memo.set(e.calleeId, ids);
  }

  const seq = findSeq(root, top.id);
  if (!seq) return `呼び出しを含む文（CeiMend の内部の番号 ${top.id}）が文の配列の直接の子でない（内部の不整合）`;
  const flagDecl = varDecl(e.flag, "bool", BOOL, atTop, fresh, top.id);
  const amountDecl = varDecl(e.amount, "uint256", UINT, atTop, fresh, top.id);
  const declStmt = (d: SolNode): SolNode => ({ assignments: [d.id], declarations: [d], id: fresh(), initialValue: null, nodeType: "VariableDeclarationStatement", src: atTop });
  seq.splice(seq.indexOf(top), 0, declStmt(flagDecl), declStmt(amountDecl));

  const fnExpr = child(call, "expression");
  if (fnExpr?.nodeType !== "Identifier") return `呼び出し（CeiMend の内部の番号 ${call.id}）の呼び先が名前でない（内部の不整合）`;
  const td = (fnExpr.typeDescriptions ?? {}) as { typeIdentifier?: string; typeString?: string };
  call.expression = {
    ...fnExpr,
    id: fresh(),
    name: e.effects,
    referencedDeclaration: ids.effects,
    overloadedDeclarations: [],
    typeDescriptions: { typeIdentifier: `${String(td.typeIdentifier ?? "t_function_internal_nonpayable")}$returns$_t_bool_$_t_uint256_$`, typeString: `${String(td.typeString ?? "function ()")} returns (bool,uint256)` },
  };
  call.typeDescriptions = { typeIdentifier: "t_tuple$_t_bool_$_t_uint256_$", typeString: "tuple(bool,uint256)" };
  const cl = parseSrc(String(callStmt.src));
  const atCall = `${cl.start}:0:${cl.fileIndex}`;
  callStmt.expression = {
    id: fresh(),
    isConstant: false,
    isLValue: false,
    isPure: false,
    lValueRequested: false,
    leftHandSide: {
      components: [ident(e.flag, flagDecl.id, BOOL, atCall, fresh, true), ident(e.amount, amountDecl.id, UINT, atCall, fresh, true)],
      id: fresh(),
      isConstant: false,
      isInlineArray: false,
      isLValue: true,
      isPure: false,
      lValueRequested: true,
      nodeType: "TupleExpression",
      src: atCall,
      typeDescriptions: { typeIdentifier: "t_tuple$_t_bool_$_t_uint256_$", typeString: "tuple(bool,uint256)" },
    },
    nodeType: "Assignment",
    operator: "=",
    rightHandSide: call,
    src: String(callStmt.src),
    typeDescriptions: { typeIdentifier: "t_tuple$__$", typeString: "tuple()" },
  };

  const payCall: SolNode = {
    arguments: [ident(e.amount, amountDecl.id, UINT, atPay, fresh)],
    expression: {
      id: fresh(),
      name: e.pay,
      nodeType: "Identifier",
      overloadedDeclarations: [],
      referencedDeclaration: ids.pay,
      src: atPay,
      typeDescriptions: { typeIdentifier: "t_function_internal_nonpayable$_t_uint256_$returns$__$", typeString: "function (uint256)" },
    },
    id: fresh(),
    isConstant: false,
    isLValue: false,
    isPure: false,
    kind: "functionCall",
    lValueRequested: false,
    names: [],
    nodeType: "FunctionCall",
    src: atPay,
    tryCall: false,
    typeDescriptions: { typeIdentifier: "t_tuple$__$", typeString: "tuple()" },
  };
  const payIf: SolNode = {
    condition: ident(e.flag, flagDecl.id, BOOL, atPay, fresh),
    falseBody: null,
    id: fresh(),
    nodeType: "IfStatement",
    src: atPay,
    trueBody: { expression: payCall, id: fresh(), nodeType: "ExpressionStatement", src: atPay },
  };
  seq.splice(seq.indexOf(top) + 1, 0, payIf);
  return null;
}

export function ident(name: string, decl: number, td: object, src: string, fresh: () => number, lvalue = false): SolNode {
  return {
    id: fresh(),
    name,
    nodeType: "Identifier",
    overloadedDeclarations: [],
    referencedDeclaration: decl,
    src,
    typeDescriptions: { ...td },
    ...(lvalue ? { lValueRequested: true } : {}),
  };
}

export function varDecl(name: string, type: string, td: object, src: string, fresh: () => number, scope: number): SolNode {
  const id = fresh();
  return {
    constant: false,
    id,
    mutability: "mutable",
    name,
    nodeType: "VariableDeclaration",
    scope,
    src,
    stateVariable: false,
    storageLocation: "default",
    typeDescriptions: { ...td },
    typeName: elementary(type, fresh(), src, td),
    value: null,
    visibility: "internal",
  };
}

export function cloneFresh(n: SolNode, fresh: () => number, src: string | null): SolNode {
  const c = structuredClone(n);
  const remap = new Map<number, number>();
  walk(c, (m) => {
    noComments(m);
    const nid = fresh();
    remap.set(m.id, nid);
    m.id = nid;
    if (src !== null) m.src = src;
  });
  walk(c, (m) => {
    if (typeof m.referencedDeclaration === "number" && remap.has(m.referencedDeclaration)) m.referencedDeclaration = remap.get(m.referencedDeclaration);
    if (typeof m.scope === "number" && remap.has(m.scope)) m.scope = remap.get(m.scope);
    if (Array.isArray(m.assignments)) m.assignments = (m.assignments as unknown[]).map((x) => (typeof x === "number" && remap.has(x) ? remap.get(x) : x));
    if (m.nodeType === "InlineAssembly" && Array.isArray(m.externalReferences)) {
      for (const r of m.externalReferences as Record<string, { declaration: number }>[]) {
        for (const k of Object.keys(r)) {
          const d = r[k]!;
          if (remap.has(d.declaration)) d.declaration = remap.get(d.declaration)!;
        }
      }
    }
  });
  (c as { __remap?: Map<number, number> }).__remap = remap;
  return c;
}

function buildHelpers(callee: SolNode, e: CalleeSplitEdit, at: string, fresh: () => number): { effects: SolNode; pay: SolNode } | string {
  const eff = cloneFresh(callee, fresh, at);
  const remap = (eff as { __remap?: Map<number, number> }).__remap!;
  delete (eff as { __remap?: unknown }).__remap;
  eff.name = e.effects;
  eff.visibility = "private";
  delete eff.functionSelector;
  delete eff.baseFunctions;
  eff.overrides = null;
  if ("virtual" in eff) eff.virtual = false;
  if ("isConstructor" in eff) eff.isConstructor = false;
  if ("kind" in eff && eff.kind !== "function") eff.kind = "function";
  const rp = child(eff, "returnParameters");
  if (!rp || !Array.isArray(rp.parameters)) return `呼び先の戻り値の並び（CeiMend の内部の番号 ${callee.id}）が無い（内部の不整合）`;
  const flagRet = varDecl("__ceiPay", "bool", BOOL, at, fresh, eff.id);
  const amountRet = varDecl("__ceiPayout", "uint256", UINT, at, fresh, eff.id);
  rp.parameters = [flagRet, amountRet];
  const byId = new Map<number, SolNode>();
  walk(eff, (n) => void byId.set(n.id, n));
  const sends = e.sendIds.map((id) => byId.get(remap.get(id) ?? -1));
  const value = byId.get(remap.get(e.valueId) ?? -1);
  if (sends.some((s) => !s) || !value) return `呼び先の送金の文（CeiMend の内部の番号 ${e.sendIds.join(", ")}）が写しに無い（内部の不整合）`;
  const seq = findSeq(eff, sends[0]!.id);
  if (!seq) return `呼び先の送金の文が文の配列の直接の子でない（内部の不整合）`;
  const assign = (lhs: SolNode, rhs: SolNode, td: object): SolNode => ({
    expression: {
      id: fresh(),
      isConstant: false,
      isLValue: false,
      isPure: false,
      lValueRequested: false,
      leftHandSide: lhs,
      nodeType: "Assignment",
      operator: "=",
      rightHandSide: rhs,
      src: at,
      typeDescriptions: { ...td },
    },
    id: fresh(),
    nodeType: "ExpressionStatement",
    src: at,
  });
  const lit: SolNode = { hexValue: "74727565", id: fresh(), isConstant: false, isLValue: false, isPure: true, kind: "bool", lValueRequested: false, nodeType: "Literal", src: at, typeDescriptions: { ...BOOL }, value: "true" };
  const repl = [assign(ident("__ceiPay", flagRet.id, BOOL, at, fresh, true), lit, BOOL), assign(ident("__ceiPayout", amountRet.id, UINT, at, fresh, true), structuredClone(value), UINT)];
  const i0 = seq.indexOf(sends[0]!);
  for (const s of sends.slice(1)) {
    const k = seq.indexOf(s!);
    if (k !== i0 + sends.indexOf(s)) return `呼び先の送金の文が並んでいない（内部の不整合）`;
  }
  seq.splice(i0, sends.length, ...repl);

  const pay = cloneFresh(callee, fresh, at);
  const premap = (pay as { __remap?: Map<number, number> }).__remap!;
  delete (pay as { __remap?: unknown }).__remap;
  pay.name = e.pay;
  pay.visibility = "private";
  delete pay.functionSelector;
  delete pay.baseFunctions;
  pay.overrides = null;
  if ("virtual" in pay) pay.virtual = false;
  if ("isConstructor" in pay) pay.isConstructor = false;
  if ("kind" in pay && pay.kind !== "function") pay.kind = "function";
  const pp = child(pay, "parameters");
  const prp = child(pay, "returnParameters");
  const body = child(pay, "body");
  if (!pp || !prp || !body) return `呼び先の引数・戻り値・本体（CeiMend の内部の番号 ${callee.id}）が無い（内部の不整合）`;
  const param = varDecl("__ceiPayout", "uint256", UINT, at, fresh, pay.id);
  pp.parameters = [param];
  prp.parameters = [];
  const pById = new Map<number, SolNode>();
  walk(pay, (n) => void pById.set(n.id, n));
  const psends = e.sendIds.map((id) => pById.get(premap.get(id) ?? -1));
  const pvalue = pById.get(premap.get(e.valueId) ?? -1);
  if (psends.some((s) => !s) || !pvalue) return `呼び先の送金の文が写しに無い（内部の不整合）`;
  const replaced = replaceNode(psends as SolNode[], pvalue, ident("__ceiPayout", param.id, UINT, at, fresh));
  if (!replaced) return `呼び先の送金の額の式が送金の文の中に無い（内部の不整合）`;
  body.statements = psends as SolNode[];
  if (!isNode(body)) return `内部の不整合`;
  return { effects: eff, pay };
}

function replaceNode(roots: SolNode[], node: SolNode, w: SolNode): boolean {
  let done = false;
  for (const r of roots) {
    walk(r, (p) => {
      if (done) return;
      for (const [k, v] of Object.entries(p)) {
        if (v === node) {
          (p as Record<string, unknown>)[k] = w;
          done = true;
          return;
        }
        if (Array.isArray(v)) {
          const i = v.indexOf(node);
          if (i >= 0) {
            v[i] = w;
            done = true;
            return;
          }
        }
      }
    });
  }
  return done;
}
