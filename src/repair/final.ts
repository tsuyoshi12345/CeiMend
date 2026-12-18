import { checkD1 } from "../d1.ts";
import type { NusmvBinary } from "../backend/nusmv.ts";
import type { Compiled } from "../frontend/solc.ts";
import type { NodeId } from "../ir/types.ts";
import { analyzeCompiled } from "../pipeline.ts";
import type { ContractAnalysis, FileAnalysis } from "../pipeline.ts";

export interface FinalCheck {
  by: "search" | "nusmv";
  violation: boolean;
  witness: { si: NodeId; sj: NodeId } | null;
}

export const compiledAfter = new WeakMap<object, Compiled>();

export function finalCheckEdit(a: FileAnalysis, c: ContractAnalysis, fnName: string, edit: object, nusmv: NusmvBinary): FinalCheck | string {
  const comp = compiledAfter.get(edit);
  if (!comp) return "編集を当てたソースが無い";
  return d1Of(a, c, fnName, comp, nusmv);
}

function d1Of(a: FileAnalysis, c: ContractAnalysis, fnName: string, comp: Compiled, nusmv: NusmvBinary): FinalCheck | string {
  const a2 = analyzeCompiled(comp, { norm: a.norm, assumptions: c.unit.assumptions, contract: c.front.def.name });
  const c2 = a2.contracts.find((x) => x.front.def.name === c.front.def.name);
  const fn2 = c2?.unit.functions.find((f) => f.name === fnName);
  if (!c2 || !fn2) return `当てたソースで関数 ${fnName} の IR を組めない`;
  const d1 = checkD1(c2.unit, fn2, nusmv);
  return { by: "nusmv", violation: d1.violation, witness: d1.violation && d1.nusmv?.si && d1.nusmv.sj ? { si: d1.nusmv.si, sj: d1.nusmv.sj } : null };
}
