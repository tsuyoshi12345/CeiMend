import type { SolNode } from "../frontend/solc_ast.ts";
import { isNode, nextId, parseSrc, walk } from "../frontend/solc_ast.ts";
import { viewHelperOf } from "../frontend/view_helper.ts";

export interface StaticEdit {
  file: string;
  contract: string;
  fnName: string;
  fnId: number;
  contractId: number;
  calls: { callId: number; helper: string }[];
  helpers: { name: string; node: SolNode }[];
}

export function applyStatic(ast: Map<string, SolNode>, e: StaticEdit): string | null {
  const root = ast.get(e.file);
  if (!root) return `書き換える先のファイル ${e.file} が無い（CeiMend の内部の不整合）`;
  const byId = new Map<number, SolNode>();
  walk(root, (n) => void byId.set(n.id, n));
  const contract = byId.get(e.contractId);
  if (contract?.nodeType !== "ContractDefinition" || !Array.isArray(contract.nodes)) return `関数を足す契約（CeiMend の内部の番号 ${e.contractId}）が無い（内部の不整合）`;
  const fi = parseSrc(String(contract.src)).fileIndex;
  const end = parseSrc(String(contract.src));
  const at = `${end.start + Math.max(0, end.len - 1)}:0:${fi}`;
  let fresh = nextId(ast.values());

  const helperIds = new Map<string, number>();
  for (const h of e.helpers) {
    const have = (contract.nodes as unknown[]).filter(isNode).find((n) => n.nodeType === "FunctionDefinition" && n.name === h.name);
    if (have) {
      const a = viewHelperOf(have);
      const b = viewHelperOf(h.node);
      if (!a || !b || JSON.stringify(a) !== JSON.stringify(b)) return `足す関数 ${h.name} と同じ名前の、形の違う関数が契約にある`;
      helperIds.set(h.name, have.id);
      continue;
    }
    const clone = structuredClone(h.node);
    const remap = new Map<number, number>();
    walk(clone, (n) => {
      remap.set(n.id, fresh);
      n.id = fresh++;
      n.src = at;
    });
    walk(clone, (n) => {
      if (typeof n.scope === "number" && remap.has(n.scope)) n.scope = remap.get(n.scope);
      else if (typeof n.scope === "number") n.scope = contract.id;
      if (n.nodeType === "InlineAssembly" && Array.isArray(n.externalReferences)) {
        for (const r of n.externalReferences as Record<string, { declaration: number; src: string }>[]) {
          for (const k of Object.keys(r)) {
            const d = r[k]!;
            if (remap.has(d.declaration)) d.declaration = remap.get(d.declaration)!;
            d.src = at;
          }
        }
      }
    });
    (contract.nodes as unknown[]).push(clone);
    helperIds.set(h.name, clone.id);
  }

  for (const c of e.calls) {
    const call = byId.get(c.callId);
    const callee = call && isNode(call.expression) ? call.expression : null;
    if (call?.nodeType !== "FunctionCall" || callee?.nodeType !== "MemberAccess" || !isNode(callee.expression)) {
      return `書き換える呼び出し（CeiMend の内部の番号 ${c.callId}）が無い（内部の不整合）`;
    }
    const hid = helperIds.get(c.helper);
    if (hid === undefined) return `呼ぶ関数 ${c.helper} を足していない（内部の不整合）`;
    const td = (callee.typeDescriptions ?? {}) as { typeIdentifier?: string; typeString?: string };
    call.expression = {
      id: fresh++,
      nodeType: "Identifier",
      name: c.helper,
      overloadedDeclarations: [],
      referencedDeclaration: hid,
      src: callee.src,
      typeDescriptions: { typeIdentifier: String(td.typeIdentifier ?? "").replace("external", "internal"), typeString: String(td.typeString ?? "").replace(" external", "") },
    };
    call.arguments = [callee.expression, ...(Array.isArray(call.arguments) ? (call.arguments as unknown[]) : [])];
    if (Array.isArray(call.names)) call.names = [];
  }
  return null;
}
