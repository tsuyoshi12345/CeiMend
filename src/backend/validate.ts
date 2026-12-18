import type { KripkeLike } from "../pipeline.ts";
import { NusmvError, runNusmv } from "./nusmv.ts";
import type { NusmvBinary, NusmvRun } from "./nusmv.ts";
import type { Mangler } from "./smv.ts";

const D1_ATOMS = ["Interaction", "Effect"] as const;

export type ObligationKind = "init" | "out" | "edge" | "label";

export interface Obligation {
  kind: ObligationKind;
  state: string;
  spec: string;
}

export interface Validation {
  specs: number;
  reachable: number;
  ms: number;
  text: string;
  raw: string;
}

export class ValidationError extends NusmvError {
  failed: string[];
  constructor(message: string, failed: string[], raw = "") {
    super(message, raw);
    this.failed = failed;
  }
}

export function reachableStates(K: KripkeLike): string[] {
  const seen = new Set([K.init]);
  const stack = [K.init];
  while (stack.length > 0) {
    const s = stack.pop()!;
    for (const t of K.succ[s] ?? []) {
      if (!seen.has(t)) {
        seen.add(t);
        stack.push(t);
      }
    }
  }
  return K.states.filter((s) => seen.has(s));
}

export function preconditions(K: KripkeLike, m: Mangler, smv: string): string[] {
  const bad: string[] = [];
  if (!K.states.includes(K.init)) bad.push(`初期状態 ${K.init} が状態集合に無い`);
  const owner = new Map<string, string>();
  for (const s of K.states) {
    const n = m.to(s);
    const other = owner.get(n);
    if (other !== undefined && other !== s) bad.push(`頂点名の対応 m が単射でない: ${other} と ${s} がどちらも ${n}`);
    owner.set(n, s);
    if (m.from(n) !== s) bad.push(`m の逆写像が ${s} に戻らない（${n} → ${m.from(n)}）`);
  }
  if (/^[ \t]*(FAIRNESS|JUSTICE|COMPASSION)\b/m.test(smv)) bad.push("公平性の制約（FAIRNESS / JUSTICE / COMPASSION）がある");
  for (const v of reachableStates(K)) if ((K.succ[v] ?? []).length === 0) bad.push(`到達可能な状態 ${v} に後続が無い`);
  return bad;
}

export function obligations(K: KripkeLike, m: Mangler): Obligation[] {
  const out: Obligation[] = [{ kind: "init", state: K.init, spec: `pc = ${m.to(K.init)}` }];
  const atoms = [...D1_ATOMS, ...(K.calls ?? []).map((c) => c.fail)];
  for (const v of reachableStates(K)) {
    const pv = m.to(v);
    const succ = [...new Set(K.succ[v] ?? [])];
    out.push({ kind: "out", state: v, spec: `AG (pc = ${pv} -> AX (pc in { ${succ.map((w) => m.to(w)).join(", ")} }))` });
    for (const w of succ) out.push({ kind: "edge", state: v, spec: `AG (pc = ${pv} -> EX (pc = ${m.to(w)}))` });
    for (const p of atoms) {
      const has = (K.label[v] ?? []).includes(p);
      out.push({ kind: "label", state: v, spec: `AG (pc = ${pv} -> ${has ? "" : "!"}${p})` });
    }
  }
  return out;
}

const SPEC_DECL = /^[ \t]*(CTLSPEC|SPEC|LTLSPEC|INVARSPEC|PSLSPEC)\b/gm;

export function validateModel(bin: NusmvBinary, K: KripkeLike, m: Mangler, smv: string): Validation {
  const pre = preconditions(K, m, smv);
  if (pre.length > 0) {
    throw new ValidationError(`${K.name}: SMV と K の一致を確かめる前提が崩れている — ${pre.join(" / ")}`, pre);
  }

  const obs = obligations(K, m);
  const own = (smv.match(SPEC_DECL) ?? []).length;
  const text = [
    smv.trimEnd(),
    "",
    "-- ==== SMV ≅ K の検証（src/backend/validate.ts）。以下の spec は K から直接組んだもの ====",
    ...obs.map((o) => `CTLSPEC ${o.spec}`),
    "",
  ].join("\n");

  let run: NusmvRun;
  try {
    run = runNusmv(bin, text, ["-ctt", "-dcx"]);
  } catch (e) {
    if (!(e instanceof NusmvError)) throw e;
    throw new ValidationError(`${K.name}: 検証用のモデルを NuSMV が受け付けない — ${e.message}`, [e.message], e.raw);
  }

  const failed: string[] = [];
  if (!/The transition relation is total/.test(run.raw)) failed.push("total: 遷移関係が全域でない（-ctt）");
  if (run.specs.length !== own + obs.length) {
    failed.push(`結果行が ${run.specs.length} 本（期待 ${own + obs.length} 本）`);
  } else {
    obs.forEach((o, i) => {
      if (!run.specs[own + i]!.value) failed.push(`${o.kind} ${o.state}: ${o.spec}`);
    });
  }
  if (failed.length > 0) {
    const shown = failed.slice(0, 6).join(" / ") + (failed.length > 6 ? ` / ほか ${failed.length - 6} 件` : "");
    throw new ValidationError(`${K.name}: SMV を NuSMV が読んだ遷移系が K と一致しない（${failed.length} 件）— ${shown}`, failed, run.raw);
  }
  return { specs: obs.length, reachable: reachableStates(K).length, ms: run.ms, text, raw: run.raw };
}
