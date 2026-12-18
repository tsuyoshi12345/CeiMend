import type { SolNode } from "../frontend/solc_ast.ts";
import { isNode, nextId, walk } from "../frontend/solc_ast.ts";

export interface T4Edit {
  file: string;
  contract: string;
  fnName: string;
  fnId: number;
  mods: { invocation: number; def: number; args?: { param: number; newName: string }[]; free?: boolean }[];
  supers?: { ident: number; contract: string; contractId: number }[];
}

export type Locate = (astId: number) => { file: string; line: number } | null;

export function named(locate: Locate, name: string, astId?: number | null): string {
  const at = typeof astId === "number" ? locate(astId) : null;
  return at ? `\`${name}\`（${at.file}:${at.line}）` : `\`${name}\``;
}

export interface T4Applied {
  pre: number;
  post: number;
  free: boolean[];
}

export function applyT4(ast: Map<string, SolNode>, e: T4Edit, locate: Locate): T4Applied | string {
  const root = ast.get(e.file);
  if (!root) return `書き写す先のファイル ${e.file} が無い（CeiMend の内部の不整合）`;
  let next = nextId(ast.values());
  const byId = new Map<number, SolNode>();
  walk(root, (n) => void byId.set(n.id, n));

  const fn = byId.get(e.fnId);
  if (fn?.nodeType !== "FunctionDefinition") return `書き写す先の関数の定義（CeiMend の内部の番号 ${e.fnId}）が無い（内部の不整合）`;
  const body = isNode(fn.body) ? (fn.body as SolNode) : null;
  if (!body || !Array.isArray(body.statements)) return `書き写す先の関数（CeiMend の内部の番号 ${e.fnId}）に本体が無い（内部の不整合）`;
  const supers = new Map((e.supers ?? []).map((s) => [s.ident, s]));

  const fresh = (n: SolNode, outer: Map<number, number>): SolNode => {
    const c = structuredClone(n);
    const map = new Map<number, number>();
    walk(c, (m) => {
      if (typeof m.id !== "number") return;
      const s = m.nodeType === "Identifier" ? supers.get(m.id) : undefined;
      if (s) {
        m.name = s.contract;
        m.referencedDeclaration = s.contractId;
        m.typeDescriptions = { typeIdentifier: `t_type$_t_contract$_${s.contract}_$${s.contractId}_$`, typeString: `type(contract ${s.contract})` };
      }
      map.set(m.id, next);
      m.id = next++;
    });
    walk(c, (m) => {
      if (typeof m.referencedDeclaration === "number" && map.has(m.referencedDeclaration)) m.referencedDeclaration = map.get(m.referencedDeclaration);
      if (typeof m.scope === "number") m.scope = map.get(m.scope) ?? outer.get(m.scope) ?? m.scope;
    });
    return c;
  };

  const pre: SolNode[] = [];
  const post: { stmts: SolNode[]; free: boolean }[] = [];
  for (const { invocation, def, args, free } of e.mods) {
    const d = byId.get(def);
    if (d?.nodeType !== "ModifierDefinition") return `書き写す modifier の定義（CeiMend の内部の番号 ${def}）が無い（内部の不整合）`;
    const dBody = isNode(d.body) ? (d.body as SolNode) : null;
    const ss = ((dBody?.statements as unknown[]) ?? []).filter(isNode);
    const at = ss.findIndex((s) => s.nodeType === "PlaceholderStatement");
    if (at < 0) return `modifier ${named(locate, String(d.name), def)}の \`_;\` が、if やループの外に無い（内部の不整合。書き写す前の確かめで断る形）`;
    const outer = new Map([[def, e.fnId], ...(dBody ? [[dBody.id, body.id] as [number, number]] : [])]);
    const mods = Array.isArray(fn.modifiers) ? (fn.modifiers as unknown[]) : [];
    const i = mods.findIndex((x) => isNode(x) && x.id === invocation);
    if (i < 0) return `書き写す modifier（CeiMend の内部の番号 ${invocation}）が、関数に付いた modifier の並びに無い（内部の不整合）`;
    const renamed = new Map<number, { id: number; name: string }>();
    const inv = mods[i] as SolNode;
    const given = Array.isArray(inv.arguments) ? (inv.arguments as unknown[]).filter(isNode) : [];
    const params = isNode(d.parameters) && Array.isArray((d.parameters as SolNode).parameters) ? ((d.parameters as SolNode).parameters as unknown[]).filter(isNode) : [];
    if ((args?.length ?? 0) !== params.length || given.length !== params.length) {
      if (params.length > 0 || given.length > 0) return `modifier ${named(locate, String(d.name), def)}の引数の数が合わない（内部の不整合）`;
    }
    params.forEach((q, k) => {
      const a = args!.find((x) => x.param === q.id);
      if (!a) return;
      const decl = fresh(q, outer);
      decl.name = a.newName;
      decl.scope = body.id;
      const init = fresh(given[k]!, outer);
      pre.push({ assignments: [decl.id], declarations: [decl], id: next++, initialValue: init, nodeType: "VariableDeclarationStatement", src: given[k]!.src });
      renamed.set(q.id, { id: decl.id, name: a.newName });
    });
    if (renamed.size !== params.length) return `modifier ${named(locate, String(d.name), def)}の引数に、置く局所変数が決まっていないものがある（内部の不整合）`;
    const copy = (st: SolNode) => {
      const c = fresh(st, outer);
      walk(c, (m) => {
        const r = typeof m.referencedDeclaration === "number" ? renamed.get(m.referencedDeclaration) : undefined;
        if (!r) return;
        m.referencedDeclaration = r.id;
        if (m.nodeType === "Identifier") m.name = r.name;
      });
      return c;
    };
    pre.push(...ss.slice(0, at).map(copy));
    post.push({ stmts: ss.slice(at + 1).map(copy), free: free === true });
    mods.splice(i, 1);
  }
  const tail = post.reverse().flatMap((x) => x.stmts.map((st) => ({ st, free: x.free })));
  body.statements = [...pre, ...(body.statements as unknown[]), ...tail.map((x) => x.st)];
  return { pre: pre.length, post: tail.length, free: tail.map((x) => x.free) };
}
