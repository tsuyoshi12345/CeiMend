import type { Compiled } from "../frontend/solc.ts";
import type { MoveOutcome } from "../move.ts";
import { refuse } from "../t1.ts";
import { printSolidity } from "./print.ts";
import { reorderAst } from "./reorder_ast.ts";

export function applyFixes(comp: Compiled, label: string, o: MoveOutcome, file: string): { text: string; comp: Compiled } {
  const r = reorderAst(comp, [{ fn: label, outcome: o }]);
  if (r.skipped.length > 0) refuse(`修正を AST に当てられない（${r.skipped.map((s) => s.reason).join(" / ")}）`);
  let text: string | undefined;
  try {
    text = printSolidity(comp, r.ast).get(file);
  } catch (x) {
    refuse(`修正を当てた AST を Solidity に戻せない（${(x as Error).message.slice(0, 300)}）`);
  }
  if (text === undefined) refuse(`${file} を書き戻せない`);
  return { text: text!, comp };
}
