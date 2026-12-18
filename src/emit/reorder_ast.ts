import type { Compiled } from "../frontend/solc.ts";
import type { SolNode } from "../frontend/solc_ast.ts";
import { isNode, walk } from "../frontend/solc_ast.ts";
import type { MoveOutcome, MoveResult, MoveUnit } from "../move.ts";
import { attachComments } from "./comments.ts";
import { applyPlanRest, applyPlanSaves } from "./plan_ast.ts";

export interface ReorderResult {
  ast: Map<string, SolNode>;
  applied: number;
  skipped: { fn: string; round: number; reason: string }[];
}

export function findSeq(root: SolNode, astId: number): unknown[] | null {
  let hit: unknown[] | null = null;
  walk(root, (n) => {
    if (hit) return;
    for (const [k, v] of Object.entries(n)) {
      if (k === "typeDescriptions" || !Array.isArray(v)) continue;
      if (v.some((x) => isNode(x) && x.id === astId)) {
        hit = v;
        return;
      }
    }
  });
  return hit;
}

const idOf = (x: unknown): number | null => (isNode(x) ? x.id : null);

function applyRound(ast: Map<string, SolNode>, r: MoveResult, undo: (() => void)[]): string | null {
  if (r.mStar.length === 0) return null;
  const unitOf = new Map<string, MoveUnit>(r.units.map((u) => [u.id, u]));

  const gU = r.g ? unitOf.get(r.g) : undefined;
  if (!gU?.src || gU.src.astId < 0) return `g（${r.g}）に元の AST ノードが無い`;

  const root = ast.get(gU.src.file);
  if (!root) return `g の居るソースユニット ${gU.src.file} が無い`;

  const moved = new Set<number>();
  for (const id of r.mStar) {
    const u = unitOf.get(id);
    if (!u?.src || u.src.astId < 0) return `M* の単位 ${id} に元の AST ノードが無い`;
    if (u.src.file !== gU.src.file) return `M* の単位 ${id} が g と別のソースユニットに居る`;
    moved.add(u.src.astId);
  }
  moved.delete(gU.src.astId);
  if (moved.size === 0) return null;

  const seq = findSeq(root, gU.src.astId);
  if (!seq) return `g の文（astId ${gU.src.astId}）が文の配列の直接の子になっていない`;

  const present = seq.filter((x) => moved.has(idOf(x) ?? -1));
  if (present.length !== moved.size) {
    const missing = [...moved].filter((a) => !seq.some((x) => idOf(x) === a));
    return `M* の文（astId ${missing.join(", ")}）が g と同じ配列の直接の子でない`;
  }

  const rest = seq.filter((x) => !moved.has(idOf(x) ?? -1));
  const at = rest.findIndex((x) => idOf(x) === gU.src!.astId);
  if (at < 0) return `g の文が配列から消えた（astId ${gU.src.astId}）`;
  const before = [...seq];
  undo.push(() => {
    seq.length = 0;
    seq.push(...before);
  });
  seq.length = 0;
  seq.push(...rest.slice(0, at), ...present, ...rest.slice(at));
  return null;
}

export function reorderAst(c: Compiled, outcomes: { fn: string; outcome: MoveOutcome }[]): ReorderResult {
  const ast = new Map(c.sources.map((s) => [s.name, structuredClone(s.ast)]));
  attachComments(c, ast);
  const skipped: { fn: string; round: number; reason: string }[] = [];
  let applied = 0;

  for (const { fn, outcome } of outcomes) {
    const undo: (() => void)[] = [];
    let done = 0;
    const edit = outcome.repairEdit;
    const snap = edit ? structuredClone(ast.get(edit.file)) : undefined;
    const back = () => {
      if (edit && snap) ast.set(edit.file, snap);
    };
    if (edit) {
      const why = applyPlanSaves(ast, edit, { pathNode: c.solc.version[0] > 0 || c.solc.version[1] >= 8 });
      if (why) {
        skipped.push({ fn, round: 0, reason: why });
        back();
        continue;
      }
    }
    let failed = false;
    for (const [i, r] of outcome.rounds.entries()) {
      if (r.verdict !== "T0" && r.verdict !== "partial") continue;
      const why = applyRound(ast, r, undo);
      if (why) {
        skipped.push({ fn, round: i + 1, reason: why });
        for (const u of undo.reverse()) u();
        back();
        done = 0;
        failed = true;
        break;
      }
      if (r.mStar.length > 0) done++;
    }
    if (edit && !failed) {
      const why = applyPlanSaves(ast, edit, { pathNode: c.solc.version[0] > 0 || c.solc.version[1] >= 8 }, true) ?? applyPlanRest(ast, edit);
      if (why) {
        skipped.push({ fn, round: 0, reason: why });
        back();
        continue;
      }
    }
    applied += done;
  }

  return { ast, applied, skipped };
}
