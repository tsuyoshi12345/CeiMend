import type { Compiled } from "./frontend/solc.ts";
import { recompile } from "./frontend/solc.ts";
import { callGraph, sccs } from "./ir/summary.ts";
import { planFrom } from "./move.ts";
import type { MoveOutcome, MoveReport } from "./move.ts";
import type { FixedPlan } from "./output.ts";
import type { FileAnalysis } from "./pipeline.ts";
import { selected, VERDICT_TEXT } from "./render.ts";
import type { Filter } from "./render.ts";
import { violationOf } from "./repair/sites.ts";
import { toFnError, ToolError } from "./errors.ts";
import { tick, timed } from "./timing.ts";

export interface Recheck {
  fn: string;
  callees: string[];
  result: "comply" | "repaired" | "refused" | "skipped";
  round: number | null;
  blockedBy: string[];
  move: MoveOutcome | null;
  reason: string | null;
}

export interface CalleeSets {
  callees: Map<string, string[]>;
  recursive: Set<string>;
}

export function calleeSets(a: FileAnalysis, f: Filter, move: MoveReport): CalleeSets {
  const callees = new Map<string, string[]>();
  const recursive = new Set<string>();
  const sel = selected(a, f);
  for (const c of a.contracts) {
    const cn = c.front.def.name;
    const V = new Set(sel.filter((x) => x.c === c && move.results.has(x.fn)).map((x) => x.fn.name));
    if (V.size === 0) continue;
    const g = callGraph(c.unit);
    for (const comp of sccs(c.unit.functions.map((x) => x.name), g)) {
      if (comp.length > 1 || g.get(comp[0]!)?.has(comp[0]!)) for (const x of comp) recursive.add(`${cn}.${x}`);
    }
    for (const name of V) {
      const seen = new Set<string>();
      const q = [...(g.get(name) ?? [])];
      while (q.length > 0) {
        const x = q.shift()!;
        if (seen.has(x)) continue;
        seen.add(x);
        q.push(...(g.get(x) ?? []));
      }
      callees.set(`${cn}.${name}`, [...seen].filter((x) => x !== name && V.has(x)).sort().map((x) => `${cn}.${x}`));
    }
  }
  return { callees, recursive };
}

export interface RecheckOptions {
  exclude: ReadonlySet<string>;
  build: (a2: FileAnalysis, move2: MoveReport) => FixedPlan;
  reanalyze: (comp: Compiled) => FileAnalysis;
}

function split(name: string): [string, string] {
  const k = name.indexOf(".");
  return [name.slice(0, k), name.slice(k + 1)];
}

function calleeText(a: FileAnalysis, names: string[]): string {
  return names
    .map((n) => {
      const [cn, fname] = split(n);
      const meta = a.contracts.find((c) => c.front.def.name === cn)?.front.fns.find((m) => m.name === fname);
      return `\`${fname}\`${meta ? `（${meta.file}:${meta.line}）` : ""}`;
    })
    .join("・");
}

function moveReason(o: MoveOutcome): string {
  const failed = (o.steps ?? []).filter((x) => !x.ok && x.reason).map((x) => x.reason!);
  return o.repair?.reason ?? failed[failed.length - 1] ?? o.t4?.reason ?? o.bal?.reason ?? o.rounds[o.rounds.length - 1]?.reason ?? `判定 ${VERDICT_TEXT[o.verdict]}`;
}

export function skipReason(a: FileAnalysis, blocked: string[]): string {
  return `呼び出し先 ${calleeText(a, blocked)}を直せないので、この関数も直さない`;
}
export function afterReason(a: FileAnalysis, callees: string[], why: string): string {
  const note = /（[^（）]+\.sol:\d+）/.test(why) ? "（理由の文の行は、呼び出し先の修正を当てたソースの行）" : "";
  return `呼び出し先 ${calleeText(a, callees)}を直した後も直せない — ${why}${note}`;
}

export function recheck(a: FileAnalysis, f: Filter, move: MoveReport | undefined, first: FixedPlan, opts: RecheckOptions): FixedPlan {
  if (!move || first.emit === "none") return first;
  const { callees, recursive } = calleeSets(a, f, move);
  if ([...callees.values()].every((cs) => cs.length === 0)) return first;
  const plan: FixedPlan = { ...first, sources: new Map(first.sources), fns: [...first.fns], errors: [...first.errors], refused: [...first.refused] };
  const out: Recheck[] = [];
  const decided = new Set<string>();
  const errored = (n: string) => plan.errors.some((e) => e.fns.includes(n));
  const waiting = (n: string) =>
    !plan.fns.includes(n) && (callees.get(n)?.length ?? 0) > 0 && !recursive.has(n) && !opts.exclude.has(n) && !decided.has(n) && !errored(n);

  for (let round = 1; ; round++) {
    const ready = [...callees.keys()].filter((n) => waiting(n) && callees.get(n)!.every((g) => !waiting(g)));
    if (ready.length === 0) break;
    const todo: string[] = [];
    for (const n of ready) {
      const cs = callees.get(n)!;
      const blocked = cs.filter((g) => !plan.fns.includes(g));
      if (blocked.length > 0) {
        decided.add(n);
        out.push({ fn: n, callees: cs, result: "skipped", round: null, blockedBy: blocked, move: null, reason: skipReason(a, blocked) });
      } else todo.push(n);
    }
    if (todo.length === 0) continue;

    for (const n of todo) decided.add(n);
    let a2: FileAnalysis;
    try {
      const comp = timed("見直しのコンパイル", null, round, () => recompile(a.compiled, new Map([...plan.sources].map(([k, v]) => [k, Buffer.from(v, "utf8")] as [string, Buffer]))));
      a2 = timed("見直しの解析し直し", null, round, () => opts.reanalyze(comp));
    } catch (e) {
      plan.errors.push(toFnError("呼び出し元の見直し", null, null, e, todo));
      continue;
    }
    const move2: MoveReport = { z3: move.z3, noZ3: move.noZ3, results: new Map(), ...(move.nusmv ? { nusmv: move.nusmv } : {}) };
    const replanned: { n: string; o: MoveOutcome }[] = [];
    for (const n of todo) {
      const [cn, fname] = split(n);
      const cs = callees.get(n)!;
      const end = tick("呼び出し元の見直し", n, round);
      try {
        const c2 = a2.contracts.find((x) => x.front.def.name === cn);
        const fn2 = c2?.unit.functions.find((x) => x.name === fname);
        const built = fn2 && c2!.built.get(fn2.name);
        if (!c2 || !fn2 || !built) throw new ToolError("呼び出し元の見直し", `呼び出し先を直したソースで、関数 \`${fname}\` を解析できない`);
        const ir = { unit: c2.unit, fn: fn2, built };
        const w = violationOf(ir);
        if (!w) {
          plan.fns.push(n);
          out.push({ fn: n, callees: cs, result: "comply", round, blockedBy: [], move: null, reason: null });
          continue;
        }
        const o = planFrom(a2, c2, ir, w, { z3: move.z3, ...(move.nusmv ? { nusmv: move.nusmv } : {}), name: n, noT4: true, noBal: true });
        if (o.verdict === "T0" || (["T1", "T2", "T3"].includes(o.verdict) && !!o.repairEdit) || (o.verdict === "T10" && !!o.inline?.ok) || (o.verdict === "T6" && !!o.split?.ok)) {
          move2.results.set(fn2, o);
          replanned.push({ n, o });
        } else out.push({ fn: n, callees: cs, result: "refused", round, blockedBy: [], move: o, reason: afterReason(a, cs, moveReason(o)) });
      } catch (e) {
        plan.errors.push(toFnError("呼び出し元の見直し", cn, fname, e));
      } finally {
        end();
      }
    }
    if (replanned.length === 0) continue;

    let r: FixedPlan;
    try {
      r = timed("見直しの組み立て", null, round, () => opts.build(a2, move2));
    } catch (e) {
      plan.errors.push(toFnError("呼び出し元の見直し", null, null, e, replanned.map((x) => x.n)));
      continue;
    }
    for (const [k, v] of r.sources) plan.sources.set(k, v);
    plan.errors.push(...r.errors);
    if (r.note) plan.note = [plan.note, r.note].filter(Boolean).join(" / ");
    for (const { n, o } of replanned) {
      const cs = callees.get(n)!;
      if (r.fns.includes(n)) {
        plan.fns.push(n);
        out.push({ fn: n, callees: cs, result: "repaired", round, blockedBy: [], move: o, reason: null });
        continue;
      }
      if (r.errors.some((x) => x.fns.includes(n))) continue;
      const rf = r.refused.find((x) => x.fn === n);
      out.push({ fn: n, callees: cs, result: "refused", round, blockedBy: [], move: o, reason: afterReason(a, cs, rf?.reason ?? "修正を当てたソースを組み立てられない") });
    }
  }
  return { ...plan, rechecks: out };
}
