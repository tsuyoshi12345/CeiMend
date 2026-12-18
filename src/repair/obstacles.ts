import type { Stmt } from "../ir/surface.ts";
import type { AccessPath, IrFunction, IrNode, NodeId } from "../ir/types.ts";
import { CHANNELS, mayOverlap } from "../ir/types.ts";
import type { MoveResult, MoveUnit } from "../move.ts";

const flat = (ss: Stmt[]): Stmt[] => ss.flatMap((s) => (s.k === "block" ? flat(s.body) : [s]));

export function stmtIds(s: Stmt): string[] {
  const own = s.k === "for" ? [`${s.id}$cond`, ...(s.init ? stmtIds(s.init) : []), ...(s.update ? stmtIds(s.update) : [])] : [s.id];
  const kids: Stmt[] =
    s.k === "if"
      ? [...s.thn, ...s.els]
      : s.k === "while" || s.k === "doWhile" || s.k === "for"
        ? s.body
        : s.k === "try"
          ? [...s.ok, ...s.catches.flatMap((c) => c.body)]
          : s.k === "block"
            ? s.body
            : [];
  return [...own, ...flat(kids).flatMap(stmtIds)];
}

function findStmt(s: Stmt, id: string): Stmt | null {
  if (s.id === id) return s;
  const kids: Stmt[] =
    s.k === "if" ? [...s.thn, ...s.els] : s.k === "while" || s.k === "doWhile" || s.k === "for" ? s.body : s.k === "try" ? [...s.ok, ...s.catches.flatMap((c) => c.body)] : s.k === "block" ? s.body : [];
  for (const k of kids) {
    const hit = findStmt(k, id);
    if (hit) return hit;
  }
  return null;
}

export function onFailBranch(fn: IrFunction, g: Pick<MoveUnit, "nodes">, u: Pick<MoveUnit, "nodes" | "stmt" | "calls">): boolean {
  const byId = new Map(fn.nodes.map((n) => [n.id, n]));
  const inLoop = (id: string) => {
    for (let p = byId.get(id)?.parent; p !== undefined; p = byId.get(p)?.parent) if (byId.get(p)?.kind === "LOOP_HEAD") return true;
    return false;
  };
  if (g.nodes.some(inLoop)) return false;
  const effects = u.nodes.filter((id) => {
    const n = byId.get(id);
    return !!n && (n.roles.has("Effect") || !!n.invBreak || u.calls.some((c) => c.node === id && c.writes.some((p) => p.space === "storage")));
  });
  if (effects.length === 0) return false;
  const inFail = new Set<string>();
  for (const e of fn.failEdges ?? []) {
    if (!g.nodes.includes(e.call)) continue;
    const s = findStmt(u.stmt, e.from);
    if (!s) continue;
    const body = s.k === "if" ? (e.idx === 0 ? s.thn : s.els) : s.k === "try" ? (s.catches[e.idx - 1]?.body ?? []) : [];
    for (const x of flat(body)) for (const id of stmtIds(x)) inFail.add(id);
  }
  return effects.every((id) => inFail.has(id));
}
