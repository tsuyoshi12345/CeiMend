import type { SolNode } from "../frontend/solc_ast.ts";
import { isNode, nextId, walk } from "../frontend/solc_ast.ts";
import { DANGLING_KEY, DANGLING_PLAIN_KEY, DOC_KEY, DOC_PLAIN_KEY } from "./comments.ts";
import { applyWideSplit } from "./split_wide_ast.ts";
import type { WideSplit } from "./split_wide_ast.ts";
import { applyLoopCallee } from "./loopcallee_ast.ts";
import type { LoopCalleeEdit } from "./loopcallee_ast.ts";

export interface SplitEdit {
  file: string;
  contract: string;
  fnName: string;
  fnId: number;
  loops: {
    forId: number;
    back: number[];
    copy: { stmt: number; decl: number; newName: string }[];
    drop: number[];
    wide?: WideSplit;
    callee?: LoopCalleeEdit;
  }[];
}

const noComments = (n: SolNode): void => {
  delete n[DOC_KEY];
  delete n[DANGLING_KEY];
  delete n[DOC_PLAIN_KEY];
  delete n[DANGLING_PLAIN_KEY];
  delete n.documentation;
};

const stmtsOf = (block: unknown): SolNode[] => (isNode(block) && Array.isArray(block.statements) ? (block.statements as unknown[]).filter(isNode) : []);

export function applySplit(ast: Map<string, SolNode>, e: SplitEdit): string | null {
  const root = ast.get(e.file);
  if (!root) return `ループを分ける先のファイル ${e.file} が無い（CeiMend の内部の不整合）`;
  let next = nextId(ast.values());
  const byId = new Map<number, SolNode>();
  const parent = new Map<number, SolNode>();
  walk(root, (n, p) => {
    byId.set(n.id, n);
    if (p) parent.set(n.id, p);
  });

  const fresh = (n: SolNode, map: Map<number, number>): SolNode => {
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
    return c;
  };

  for (const L of e.loops) {
    if (L.wide) {
      const r = L.callee ? applyLoopCallee(ast, e.file, L.forId, L.callee, L.wide) : applyWideSplit(ast, e.file, L.forId, L.wide);
      if (r) return r;
      byId.clear();
      parent.clear();
      walk(root, (n, p) => {
        byId.set(n.id, n);
        if (p) parent.set(n.id, p);
      });
      next = nextId(ast.values());
      continue;
    }
    const loop = byId.get(L.forId);
    if (loop?.nodeType !== "ForStatement") return `分ける for 文（CeiMend の内部の番号 ${L.forId}）が無い（内部の不整合）`;
    const body = isNode(loop.body) ? (loop.body as SolNode) : null;
    if (body?.nodeType !== "Block") return `分ける for 文（CeiMend の内部の番号 ${L.forId}）の本体が \`{ … }\` でない（内部の不整合）`;
    const up = parent.get(loop.id);
    const seq = up && Array.isArray(up.statements) ? (up.statements as unknown[]) : null;
    const at = seq ? seq.findIndex((x) => isNode(x) && x.id === loop.id) : -1;
    if (!seq || at < 0) return `分ける for 文（CeiMend の内部の番号 ${L.forId}）が、\`{ … }\` の中の文でない（内部の不整合）`;
    const all = stmtsOf(body);
    const back = new Set(L.back);
    const drop = new Set(L.drop);
    if (L.back.some((id) => !all.some((s) => s.id === id)) || L.copy.some((c) => !all.some((s) => s.id === c.stmt))) {
      return `分ける for 文（CeiMend の内部の番号 ${L.forId}）の本体に、動かす文が無い（内部の不整合）`;
    }

    const headMap = new Map<number, number>();
    const saved = body.statements;
    body.statements = [];
    const second = fresh(loop, headMap);
    body.statements = saved;
    walk(second, noComments);
    const body2 = second.body as SolNode;

    const declMap = new Map<number, { id: number; name: string }>();
    const copies: SolNode[] = [];
    for (const c of L.copy) {
      const src = all.find((s) => s.id === c.stmt)!;
      const m = new Map<number, number>();
      const dup = fresh(src, m);
      const newDecl = m.get(c.decl);
      if (newDecl === undefined) return `書き写す宣言（CeiMend の内部の番号 ${c.decl}）が、その文（${c.stmt}）の中に無い（内部の不整合）`;
      walk(dup, (x) => {
        if (x.id === newDecl && x.nodeType === "VariableDeclaration") {
          x.name = c.newName;
          x.scope = body2.id;
        }
      });
      declMap.set(c.decl, { id: newDecl, name: c.newName });
      if (!drop.has(c.stmt)) walk(dup, noComments);
      copies.push(dup);
    }
    const rebind = (s: SolNode) =>
      walk(s, (x) => {
        if (typeof x.referencedDeclaration !== "number") return;
        const d = declMap.get(x.referencedDeclaration);
        if (d) {
          x.referencedDeclaration = d.id;
          if (x.nodeType === "Identifier") x.name = d.name;
        } else if (headMap.has(x.referencedDeclaration)) {
          x.referencedDeclaration = headMap.get(x.referencedDeclaration);
        }
      });
    for (const c of copies) rebind(c);
    const moved = all.filter((s) => back.has(s.id));
    for (const s of moved) {
      rebind(s);
      walk(s, (x) => {
        if (typeof x.scope === "number" && x.scope === body.id) x.scope = body2.id;
      });
    }
    body2.statements = [...copies, ...moved];
    body.statements = all.filter((s) => !back.has(s.id) && !drop.has(s.id));
    seq.splice(at + 1, 0, second);
    walk(second, (n, p) => {
      byId.set(n.id, n);
      if (p) parent.set(n.id, p);
    });
    parent.set(second.id, up!);
  }
  return null;
}
