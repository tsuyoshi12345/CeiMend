import { backMap, encodeL1, mangler } from "./backend/smv.ts";
import type { Mangler } from "./backend/smv.ts";
import { NusmvError, runNusmv } from "./backend/nusmv.ts";
import type { NusmvBinary, SpecResult } from "./backend/nusmv.ts";
import { validateModel } from "./backend/validate.ts";
import type { Validation } from "./backend/validate.ts";
import type { IrFunction, IrUnit, NodeId } from "./ir/types.ts";
import { summarize } from "./ir/summary.ts";
import { toKripke } from "./pipeline.ts";
import type { KripkeLike } from "./pipeline.ts";

export interface D1Model {
  K: KripkeLike;
  m: Mangler;
  smv: string;
}

export function modelOf(unit: IrUnit, fn: IrFunction, name = fn.name): D1Model {
  const K = kripkeOf(unit, fn, name);
  const m = mangler();
  return { K, m, smv: encodeL1(K, m) };
}

export function kripkeOf(unit: IrUnit, fn: IrFunction, name = fn.name): KripkeLike {
  const summaries = unit.assumptions.interproc === "summary" ? summarize(unit) : undefined;
  const failEdges = fn.failEdges;
  const retExempt = fn.retExempt;
  return {
    ...toKripke(fn, { conservative: true, ...(summaries ? { summaries } : {}), ...(failEdges ? { failEdges } : {}), ...(retExempt ? { retExempt } : {}) }),
    name,
  };
}

export function searchViolation(K: KripkeLike): { si: string; sj: string } | null {
  const has = (s: string, p: string) => (K.label[s] ?? []).includes(p);
  const failOf = new Map((K.calls ?? []).map((c) => [c.site, c.fail]));
  const seen = new Set<string>();
  const work: [string, string][] = [];
  const push = (s: string, mode: string) => {
    const key = `${mode}|${s}`;
    if (!seen.has(key)) (seen.add(key), work.push([s, mode]));
  };
  push(K.init, "scan");
  while (work.length > 0) {
    const [s, mode] = work.shift()!;
    if (mode === "scan") {
      for (const t of K.succ[s] ?? []) push(t, "scan");
      if (!has(s, "Interaction")) continue;
      const next = failOf.has(s) ? `track:${s}` : `any:${s}`;
      for (const t of K.succ[s] ?? []) push(t, next);
      continue;
    }
    const i = mode.slice(mode.indexOf(":") + 1);
    if (has(s, "Effect")) return { si: i, sj: s };
    let m = mode;
    if (m.startsWith("track:")) {
      if (s === i) m = `any:${i}`;
      else if (has(s, failOf.get(i)!)) continue;
    }
    for (const t of K.succ[s] ?? []) push(t, m);
  }
  return null;
}

export function searchAll(K: KripkeLike): { si: string; sj: string }[] {
  const has = (s: string, p: string) => (K.label[s] ?? []).includes(p);
  const failOf = new Map((K.calls ?? []).map((c) => [c.site, c.fail]));
  const seen = new Set<string>();
  const work: [string, string][] = [];
  const out: { si: string; sj: string }[] = [];
  const got = new Set<string>();
  const push = (s: string, mode: string) => {
    const key = `${mode}|${s}`;
    if (!seen.has(key)) (seen.add(key), work.push([s, mode]));
  };
  push(K.init, "scan");
  while (work.length > 0) {
    const [s, mode] = work.shift()!;
    if (mode === "scan") {
      for (const t of K.succ[s] ?? []) push(t, "scan");
      if (!has(s, "Interaction")) continue;
      const next = failOf.has(s) ? `track:${s}` : `any:${s}`;
      for (const t of K.succ[s] ?? []) push(t, next);
      continue;
    }
    const i = mode.slice(mode.indexOf(":") + 1);
    if (has(s, "Effect") && !got.has(`${i}|${s}`)) {
      got.add(`${i}|${s}`);
      out.push({ si: i, sj: s });
    }
    let m = mode;
    if (m.startsWith("track:")) {
      if (s === i) m = `any:${i}`;
      else if (has(s, failOf.get(i)!)) continue;
    }
    for (const t of K.succ[s] ?? []) push(t, m);
  }
  return out;
}

export interface D1Result {
  violation: boolean;
  byInv: boolean;
  skipped: "no-interaction" | null;
  nusmv: {
    viol: boolean;
    specs: SpecResult[];
    path: NodeId[];
    si: NodeId | null;
    sj: NodeId | null;
    ms: number;
  } | null;
  validation: Validation | null;
  raw: string | null;
  model: D1Model;
}

export interface D1Report {
  bin: NusmvBinary;
  results: Map<IrFunction, D1Result>;
}

export function checkD1(unit: IrUnit, fn: IrFunction, bin: NusmvBinary, name = fn.name): D1Result {
  const model = modelOf(unit, fn, name);
  const { K, m } = model;
  const byInv = unit.assumptions.onInvBreak === "conservative" && fn.nodes.some((n) => n.invBreak);
  if (!K.states.some((s) => (K.label[s] ?? []).includes("Interaction"))) {
    return { violation: byInv, byInv, skipped: "no-interaction", nusmv: null, validation: null, raw: null, model };
  }

  const validation = validateModel(bin, K, m, model.smv);

  const run = runNusmv(bin, model.smv);
  if (run.specs.length !== 2) throw new NusmvError(`${name}: spec の結果行が ${run.specs.length} 本（期待 2）`, run.raw);
  const [neg, compl] = run.specs as [SpecResult, SpecResult];
  const viol = !neg.value;
  if (compl.value === viol) {
    throw new NusmvError(`${name}: 違反式の否定（${neg.value}）と遵守式（${compl.value}）の真偽が食い違う`, run.raw);
  }

  let path: NodeId[] = [];
  let si: NodeId | null = null;
  let sj: NodeId | null = null;
  if (viol) {
    ({ path, si, sj } = backMap(run.trace, m, K));
    if (si === null || sj === null) throw new NusmvError(`${name}: 反例から証拠組 (P, s_i, s_j) を取り出せない`, run.raw);
  }
  return {
    violation: viol || byInv,
    byInv,
    skipped: null,
    nusmv: { viol, specs: run.specs, path, si, sj, ms: run.ms },
    validation,
    raw: run.raw,
    model,
  };
}
