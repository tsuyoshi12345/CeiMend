import type { SolNode } from "../frontend/solc_ast.ts";
import { child, isNode, nextId, nodesOf, parseSrc, walk } from "../frontend/solc_ast.ts";
import { buildSplitHelpers } from "./inline_ast.ts";
import type { SplitSpec } from "./inline_ast.ts";
import { cloneFresh, ident } from "./calleesplit_ast.ts";
import { applyWideSplit } from "./split_wide_ast.ts";
import type { WideSplit } from "./split_wide_ast.ts";

export interface LoopCalleeEdit {
  stmtId: number;
  callId: number;
  fnId: number;
  contractId: number;
  spec: SplitSpec;
  names: { name: string; array: string }[];
}

const added = new WeakMap<SolNode, Map<number, { effects: number; send: number }>>();

export function applyLoopCallee(ast: Map<string, SolNode>, file: string, forId: number, e: LoopCalleeEdit, wide: WideSplit): string | null {
  const root = ast.get(file);
  if (!root) return `ループを分ける先のファイル ${file} が無い（CeiMend の内部の不整合）`;
  let next = nextId(ast.values());
  const fresh = () => next++;
  const byId = new Map<number, SolNode>();
  walk(root, (n) => void byId.set(n.id, n));
  const loop = byId.get(forId);
  const body = loop ? child(loop, "body") : null;
  const stmt = byId.get(e.stmtId);
  const f = byId.get(e.fnId);
  const B = byId.get(e.contractId);
  if (loop?.nodeType !== "ForStatement" || body?.nodeType !== "Block") return `分ける for 文（CeiMend の内部の番号 ${forId}）が無い（内部の不整合）`;
  if (stmt?.nodeType !== "ExpressionStatement" || !(body.statements as unknown[]).includes(stmt)) return `ループの本体の呼び出しの文（CeiMend の内部の番号 ${e.stmtId}）が無い（内部の不整合）`;
  if (f?.nodeType !== "FunctionDefinition" || B?.nodeType !== "ContractDefinition" || !Array.isArray(B.nodes)) return `分ける関数（CeiMend の内部の番号 ${e.fnId}）か、その契約が無い（内部の不整合）`;
  const expr = child(stmt, "expression");
  const call = expr?.nodeType === "Assignment" ? child(expr, "rightHandSide") : expr;
  if (call?.nodeType !== "FunctionCall" || call.id !== e.callId) return `ループの本体の呼び出し（CeiMend の内部の番号 ${e.callId}）が無い（内部の不整合）`;

  let memo = added.get(root);
  if (!memo) added.set(root, (memo = new Map()));
  let ids = memo.get(f.id);
  if (!ids) {
    const cs = parseSrc(String(B.src));
    const atEnd = `${cs.start + Math.max(0, cs.len - 1)}:0:${cs.fileIndex}`;
    const r = buildSplitHelpers(f, e.spec, atEnd, fresh);
    if (typeof r === "string") return r;
    (B.nodes as unknown[]).push(r.effects, r.send);
    ids = { effects: r.effects.id, send: r.send.id };
    memo.set(f.id, ids);
  }

  const at = String(stmt.src);
  const given = nodesOf(call, "arguments");
  const copyOf = (n: SolNode): SolNode => {
    const c = cloneFresh(n, fresh, null);
    delete (c as { __remap?: unknown }).__remap;
    return c;
  };
  const passDecls: SolNode[] = e.spec.pass.map((p, k) => {
    let orig: SolNode | undefined;
    walk(f, (x) => void (x.id === p.decl && (orig = x)));
    const d = copyOf(orig ?? {});
    d.name = e.names[k]!.name;
    d.scope = body.id;
    return d;
  });
  if (passDecls.some((d) => d.nodeType !== "VariableDeclaration")) return `渡す局所変数の宣言が、分ける関数に無い（内部の不整合）`;
  const callTo = (name: string, decl: number, args: SolNode[], td: object): SolNode => ({
    arguments: args,
    expression: { id: fresh(), name, nodeType: "Identifier", overloadedDeclarations: [], referencedDeclaration: decl, src: at, typeDescriptions: { typeIdentifier: "t_function_internal_nonpayable", typeString: "function ()" } },
    id: fresh(),
    isConstant: false,
    isLValue: false,
    isPure: false,
    kind: "functionCall",
    lValueRequested: false,
    names: [],
    nodeType: "FunctionCall",
    src: at,
    tryCall: false,
    typeDescriptions: { ...td },
  });
  const effCall = callTo(e.spec.effects, ids.effects, given, { typeIdentifier: "t_tuple$__$", typeString: "tuple()" });
  const effStmt: SolNode =
    passDecls.length === 0
      ? { expression: effCall, id: fresh(), nodeType: "ExpressionStatement", src: at }
      : { assignments: passDecls.map((d) => d.id), declarations: passDecls, id: fresh(), initialValue: effCall, nodeType: "VariableDeclarationStatement", src: at };
  const sendArgs = [...given.map(copyOf), ...passDecls.map((d) => ident(String(d.name), d.id, (d.typeDescriptions ?? {}) as object, at, fresh))];
  const sendCall = callTo(e.spec.send, ids.send, sendArgs, (call.typeDescriptions ?? {}) as object);
  if (expr?.nodeType === "Assignment") expr.rightHandSide = sendCall;
  else stmt.expression = sendCall;
  const seq = body.statements as unknown[];
  seq.splice(seq.indexOf(stmt), 0, effStmt);

  const carry: WideSplit["carry"] = passDecls.map((d, k) => {
    const td = (d.typeDescriptions ?? {}) as { typeIdentifier?: string; typeString?: string };
    const tn = isNode(d.typeName) ? (d.typeName as SolNode) : undefined;
    return {
      decl: d.id,
      array: e.names[k]!.array,
      type: String(td.typeString ?? ""),
      td: { typeIdentifier: String(td.typeIdentifier ?? ""), typeString: String(td.typeString ?? "") },
      ...(tn ? { typeName: tn } : {}),
    };
  });
  return applyWideSplit(ast, file, forId, { ...wide, back: [stmt.id], ifs: [], carry });
}
