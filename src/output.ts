import { existsSync, mkdirSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { basename, dirname, join, relative, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { checkD1, modelOf } from "./d1.ts";
import type { D1Report } from "./d1.ts";
import { printSolidity } from "./emit/print.ts";
import { reorderAst } from "./emit/reorder_ast.ts";
import type { T4Edit } from "./emit/t4_ast.ts";
import type { BalEdit } from "./emit/bal_ast.ts";
import type { SplitEdit } from "./emit/split_ast.ts";
import type { SendMoveEdit } from "./emit/sendmove_ast.ts";
import type { StaticEdit } from "./emit/static_ast.ts";
import type { CalleeSplitEdit } from "./emit/calleesplit_ast.ts";
import type { InlineEdit } from "./emit/inline_ast.ts";
import { carryPins, inlineSources } from "./t4.ts";
import type { Compiled } from "./frontend/solc.ts";
import { analyzeCompiled } from "./pipeline.ts";
import type { FileAnalysis } from "./pipeline.ts";
import { planMove } from "./move.ts";
import type { MoveOutcome, MoveReport } from "./move.ts";
import { renderJson, renderMermaid, renderMoveMermaid, renderText, selected, VERDICT_TEXT } from "./render.ts";
import type { Filter } from "./render.ts";
import type { EquivReport } from "./equiv/check.ts";
import { toFnError, ToolError } from "./errors.ts";
import type { FnError, Outcome, RunExtra } from "./errors.ts";
import type { IrFunction } from "./ir/types.ts";
import { recheck } from "./recheck.ts";
import type { Recheck } from "./recheck.ts";

export type Emit = "ast" | "none";

export const DEFAULT_OUT = resolve(dirname(fileURLToPath(import.meta.url)), "..", "output");

export interface RunSettings {
  norm: string;
  interactions: string;
  check: string;
  interproc: string;
  obs?: string;
  emit?: string;
  equiv?: string;
}

export const DEFAULT_OBS = "assign,call,revert,return";

export interface FixedPlan {
  sources: Map<string, string>;
  fns: string[];
  emit: Emit;
  note: string | null;
  errors: FnError[];
  refused: { fn: string; reason: string }[];
  rechecks?: Recheck[];
}

export interface Saved {
  dir: string;
  shown: string;
  files: string[];
  smv: number;
  nusmv: number;
  validate: number;
  move: number;
  smt: number;
  fixed: { files: number; fns: string[]; via: string[]; emit: Emit; note: string | null; withheld: string | null };
}

const safe = (s: string) => s.replace(/[^A-Za-z0-9_.-]/g, "_");

export function runName(entry: string, f: Filter, s: RunSettings): string {
  const parts = [basename(entry).replace(/\.sol$/, "")];
  if (f.contract) parts.push(f.contract);
  if (f.fn) parts.push(f.fn);
  if (s.norm !== "full") parts.push(s.norm);
  if (s.interactions !== "wide") parts.push(s.interactions);
  if (s.check !== "O1") parts.push(s.check);
  if (s.interproc !== "summary") parts.push(`interproc-${s.interproc}`);
  if (s.obs !== undefined && s.obs !== DEFAULT_OBS) parts.push(`obs-${s.obs.split(",").join("_")}`);
  if (s.emit !== undefined && s.emit !== "ast") parts.push(`emit-${s.emit}`);
  if (s.equiv === "off") parts.push("equiv-off");
  return safe(parts.join("."));
}

function clearGenerated(dir: string, ext: string): void {
  if (!existsSync(dir)) return;
  for (const f of readdirSync(dir)) if (f.endsWith(ext)) rmSync(join(dir, f));
}

function withheldReason(e: EquivReport): string {
  if (e.skipped) return e.skipped.text;
  const bad = e.contracts
    .filter((x) => x.inScope && !["equivalent", "equivalent-bounded", "unchanged"].includes(x.verdict))
    .flatMap((x) => {
      const name = x.contract.split(":").pop()!;
      const es = x.entries.filter((y) => y.changed && !["equivalent", "equivalent-bounded"].includes(y.verdict));
      return es.length > 0 ? es.map((y) => `${name}.${y.key} ${y.verdict}`) : [`${name} ${x.verdict}`];
    });
  return `hevm の段で同値と確かめられなかった（${bad.join("、")}）`;
}

export function writeOutputs(
  a: FileAnalysis,
  f: Filter,
  d1: D1Report | undefined,
  dir: string,
  move: MoveReport | undefined,
  plan: FixedPlan,
  equiv: EquivReport,
  extra?: RunExtra,
): Saved {
  const smvDir = join(dir, "smv");
  const nusmvDir = join(dir, "nusmv");
  const validateDir = join(dir, "validate");
  const moveDir = join(dir, "move");
  const smtDir = join(dir, "smt");
  const fixedDir = join(dir, "fixed");
  mkdirSync(smvDir, { recursive: true });
  clearGenerated(smvDir, ".smv");
  clearGenerated(nusmvDir, ".out");
  clearGenerated(validateDir, ".smv");
  clearGenerated(validateDir, ".out");
  clearGenerated(moveDir, ".mmd");
  clearGenerated(smtDir, ".smt2");
  clearGenerated(smtDir, ".out");
  clearGenerated(fixedDir, ".sol");
  const errorsDir = join(dir, "errors");
  clearGenerated(errorsDir, ".txt");

  const files: string[] = [];
  const put = (rel: string, text: string) => {
    writeFileSync(join(dir, rel), text.endsWith("\n") ? text : `${text}\n`);
    files.push(rel);
  };

  if (extra && extra.errors.length > 0) {
    mkdirSync(errorsDir, { recursive: true });
    const usedE = new Set<string>();
    for (const x of extra.errors) {
      let stem = safe(x.fn ? `${x.contract}.${x.fn}` : x.stage === "hevm の段" ? "hevm" : x.stage === "修復済みソースの組み立て" ? "fixed" : x.stage);
      for (let k = 2; usedE.has(stem); k++) stem = `${stem}__${k}`;
      usedE.add(stem);
      x.stack = join("errors", `${stem}.txt`);
      put(x.stack, `${x.stage}${x.fn ? `（${x.contract}.${x.fn}）` : x.fns.length > 0 ? `（${x.fns.join(", ")}）` : ""}: ${x.message}\n${x.where ? `場所: ${x.where}\n` : ""}\n${x.trace}`);
    }
    for (const o of extra.outcomes.values()) {
      if (o?.kind !== "error") continue;
      const hit = extra.errors.find((x) => x.message === o.message && x.stage === o.stage);
      if (hit) o.stack = hit.stack;
    }
  }
  put("report.txt", renderText(a, f, d1, move, equiv, extra));
  put("report.json", renderJson(a, f, d1, move, equiv, plan, extra));
  put("cfg.mmd", renderMermaid(a, f));

  const used = new Set<string>();
  let smv = 0;
  let nusmv = 0;
  let validate = 0;
  let moved = 0;
  let smt = 0;
  for (const { c, fn } of selected(a, f)) {
    const name = `${c.front.def.name}.${fn.name}`;
    let stem = safe(name);
    for (let k = 2; used.has(stem); k++) stem = `${safe(name)}__${k}`;
    used.add(stem);

    const r = d1?.results.get(fn);
    put(join("smv", `${stem}.smv`), r ? r.model.smv : modelOf(c.unit, fn, name).smv);
    smv++;
    if (r?.raw) {
      mkdirSync(nusmvDir, { recursive: true });
      put(join("nusmv", `${stem}.out`), r.raw);
      nusmv++;
    }
    if (r?.validation) {
      mkdirSync(validateDir, { recursive: true });
      put(join("validate", `${stem}.smv`), r.validation.text);
      put(join("validate", `${stem}.out`), r.validation.raw);
      validate++;
    }
    const m = move?.results.get(fn);
    if (m) {
      mkdirSync(moveDir, { recursive: true });
      put(join("move", `${stem}.mmd`), renderMoveMermaid(name, fn, m));
      moved++;
      m.rounds
        .flatMap((r) => r.a2)
        .filter((q) => q.smt !== null && q.raw !== null)
        .forEach((q, k) => {
          mkdirSync(smtDir, { recursive: true });
          put(join("smt", `${stem}.${k + 1}.smt2`), q.smt!);
          put(join("smt", `${stem}.${k + 1}.out`), q.raw!);
          smt++;
        });
    }
  }

  const via = (plan.rechecks ?? []).filter((x) => x.result === "comply" && plan.fns.includes(x.fn)).map((x) => x.fn);
  const fixed: Saved["fixed"] = { files: 0, fns: plan.fns, via, emit: plan.emit, note: plan.note, withheld: null };
  if (plan.sources.size > 0) {
    if (equiv.ok || equiv.skipped?.kind === "off") {
      for (const [name, text] of plan.sources) {
        mkdirSync(dirname(join(fixedDir, name)), { recursive: true });
        put(join("fixed", name), text);
        fixed.files++;
      }
    } else fixed.withheld = withheldReason(equiv);
  }
  files.push(...equiv.files);

  const rel = relative(process.cwd(), dir);
  const shown = rel === "" ? "./" : rel.startsWith("..") ? `${dir}/` : `${rel}/`;
  return { dir, shown, files, smv, nusmv, validate, move: moved, smt, fixed };
}

export function buildFixed(a: FileAnalysis, f: Filter, move: MoveReport | undefined, emit: Emit, pin?: Set<number>, exclude: ReadonlySet<string> = new Set()): FixedPlan {
  const first = buildOnce(a, f, move, emit, pin, exclude);
  return recheck(a, f, move, first, {
    exclude,
    build: (a2, move2) => buildOnce(a2, f, move2, emit, undefined, exclude),
    reanalyze: (comp) => reanalyze(a, f, comp),
  });
}

function reanalyze(a: FileAnalysis, f: Filter, comp: Compiled): FileAnalysis {
  const first = a.contracts[0]?.unit.assumptions;
  return analyzeCompiled(comp, { norm: a.norm, ...(first ? { assumptions: first } : {}), ...(f.contract ? { contract: f.contract } : {}), ...(f.fn ? { fn: f.fn } : {}) });
}

function buildOnce(a: FileAnalysis, f: Filter, move: MoveReport | undefined, emit: Emit, pin?: Set<number>, exclude: ReadonlySet<string> = new Set()): FixedPlan {
  const empty: FixedPlan = { sources: new Map(), fns: [], emit, note: null, errors: [], refused: [] };
  if (emit === "none" || !move) return empty;
  const replanErrors: FnError[] = [];
  const replan = (a2: FileAnalysis, opts: { pinAst?: Set<number>; noSplit?: ReadonlySet<string> }): MoveReport => {
    const move2: MoveReport = { z3: move.z3, noZ3: move.noZ3, results: new Map(), ...(move.nusmv ? { nusmv: move.nusmv } : {}) };
    if (move.nusmv) {
      for (const { c, fn } of selected(a2, f)) {
        const name = `${c.front.def.name}.${fn.name}`;
        if (exclude.has(name)) continue;
        try {
          const d1 = checkD1(c.unit, fn, move.nusmv);
          const o = planMove(a2, c, fn, d1, { z3: move.z3, nusmv: move.nusmv, name, noT4: true, noBal: true, noSendMove: true, noStatic: true, noCalleeSplit: true, noInline: true, noSplit: opts.noSplit?.has(name) ?? false, ...(opts.pinAst ? { pinAst: opts.pinAst } : {}) });
          if (o) move2.results.set(fn, o);
        } catch (e) {
          replanErrors.push(toFnError("修復済みソースの組み立て", c.front.def.name, fn.name, e));
        }
      }
    }
    return move2;
  };

  const t4: { fn: string; edit: T4Edit; then: string | null }[] = [];
  const balAll: { fn: string; edit: BalEdit; then: string | null }[] = [];
  const splitAll: { fn: string; edit: SplitEdit; then: string | null }[] = [];
  const moveAll: { fn: string; edit: SendMoveEdit; then: string | null }[] = [];
  const staticAll: { fn: string; edit: StaticEdit; then: string | null }[] = [];
  const cutAll: { fn: string; edit: CalleeSplitEdit; then: string | null }[] = [];
  const inlineAll: { fn: string; edit: InlineEdit; then: string | null }[] = [];
  for (const { c, fn } of selected(a, f)) {
    const m = move.results.get(fn);
    const name = `${c.front.def.name}.${fn.name}`;
    if (m?.verdict === "T4" && m.t4?.ok && m.t4.edit && !exclude.has(name)) t4.push({ fn: name, edit: m.t4.edit, then: m.t4.then });
    if (m?.verdict === "T5" && m.bal?.ok && m.bal.edit) balAll.push({ fn: name, edit: m.bal.edit, then: m.bal.then });
    if (m?.verdict === "T6" && m.split?.ok && m.split.edit) splitAll.push({ fn: name, edit: m.split.edit, then: m.split.then });
    if (m?.verdict === "T7" && m.sendmove?.ok && m.sendmove.edit) moveAll.push({ fn: name, edit: m.sendmove.edit, then: m.sendmove.then });
    if (m?.verdict === "T8" && m.staticize?.ok && m.staticize.edit) staticAll.push({ fn: name, edit: m.staticize.edit, then: m.staticize.then });
    if (m?.verdict === "T9" && m.calleesplit?.ok && m.calleesplit.edit) cutAll.push({ fn: name, edit: m.calleesplit.edit, then: m.calleesplit.then });
    if (m?.verdict === "T10" && m.inline?.ok && m.inline.edit) inlineAll.push({ fn: name, edit: m.inline.edit, then: m.inline.then });
  }
  const splitKey = (e: SplitEdit) => `${e.file}#${e.loops.map((l) => l.forId).join(",")}`;
  const splitOut = new Set(splitAll.filter((x) => exclude.has(x.fn)).map((x) => splitKey(x.edit)));
  const split = splitAll.filter((x) => !splitOut.has(splitKey(x.edit)));
  const splitEdits = [...new Map(split.map((x) => [splitKey(x.edit), x.edit])).values()];
  const moveKey = (e: SendMoveEdit) => `${e.file}#${e.atId}#${e.eStmt}`;
  const moveOut = new Set(moveAll.filter((x) => exclude.has(x.fn)).map((x) => moveKey(x.edit)));
  const moves = moveAll.filter((x) => !moveOut.has(moveKey(x.edit)));
  const moveEdits = [...new Map(moves.map((x) => [moveKey(x.edit), x.edit])).values()];
  const staticKey = (e: StaticEdit) => `${e.file}#${e.calls.map((k) => k.callId).join(",")}`;
  const staticOut = new Set(staticAll.filter((x) => exclude.has(x.fn)).map((x) => staticKey(x.edit)));
  const statics = staticAll.filter((x) => !staticOut.has(staticKey(x.edit)));
  const staticEdits = [...new Map(statics.map((x) => [staticKey(x.edit), x.edit])).values()];
  const cutKey = (e: CalleeSplitEdit) => `${e.file}#${e.callStmtId}`;
  const cutOut = new Set(cutAll.filter((x) => exclude.has(x.fn)).map((x) => cutKey(x.edit)));
  const cuts = cutAll.filter((x) => !cutOut.has(cutKey(x.edit)));
  const cutEdits = [...new Map(cuts.map((x) => [cutKey(x.edit), x.edit])).values()];
  const inlineKey = (e: InlineEdit) => `${e.file}#${e.callStmtId}`;
  const inlineOut = new Set(inlineAll.filter((x) => exclude.has(x.fn)).map((x) => inlineKey(x.edit)));
  const inlines = inlineAll.filter((x) => !inlineOut.has(inlineKey(x.edit)));
  const inlineEdits = [...new Map(inlines.map((x) => [inlineKey(x.edit), x.edit])).values()];
  const balKey = (e: BalEdit) => `${e.file}#${e.atId}#${e.checkAt}`;
  const balOut = new Set(balAll.filter((x) => exclude.has(x.fn)).map((x) => balKey(x.edit)));
  const bal = balAll.filter((x) => !balOut.has(balKey(x.edit)));
  const balEdits = [...new Map(bal.map((x) => [balKey(x.edit), x.edit])).values()];
  if (t4.length > 0 || bal.length > 0 || split.length > 0 || moves.length > 0 || statics.length > 0 || cuts.length > 0 || inlines.length > 0) {
    const rewritten = [...t4, ...bal, ...split, ...moves, ...statics, ...cuts, ...inlines];
    let p: ReturnType<typeof inlineSources>;
    try {
      p = inlineSources(a.compiled, t4.map((x) => x.edit), a.locate, balEdits, splitEdits, moveEdits, staticEdits, cutEdits, inlineEdits);
    } catch (e) {
      if (!(e instanceof ToolError)) throw e;
      const rest = buildOnce(a, f, without(move, ["T4", "T5", "T6", "T7", "T8", "T9", "T10"]), emit, pin, exclude);
      return { ...rest, errors: [...rest.errors, toFnError("修復済みソースの組み立て", null, null, e, rewritten.map((x) => x.fn))] };
    }
    if (typeof p === "string") {
      const rest = buildOnce(a, f, without(move, ["T4", "T5", "T6", "T7", "T8", "T9", "T10"]), emit, pin, exclude);
      return {
        ...rest,
        note: [rest.note, `${[t4.length > 0 ? "T4" : "", bal.length > 0 ? "T5" : "", split.length > 0 ? "T6" : "", moves.length > 0 ? "T7" : "", statics.length > 0 ? "T8" : "", cuts.length > 0 ? "T9" : "", inlines.length > 0 ? "T10" : ""].filter(Boolean).join("・")} を当てられない（${p}）: ${rewritten.map((x) => x.fn).join(", ")}`].filter(Boolean).join(" / "),
        refused: [
          ...rest.refused,
          ...t4.map((x) => ({ fn: x.fn, reason: `modifier を書き写せない（${p}）` })),
          ...bal.map((x) => ({ fn: x.fn, reason: `残高の読みを差し替えられない（${p}）` })),
          ...split.map((x) => ({ fn: x.fn, reason: `ループを分けられない（${p}）` })),
          ...moves.map((x) => ({ fn: x.fn, reason: `送金を並べ替えられない（${p}）` })),
          ...statics.map((x) => ({ fn: x.fn, reason: `view の呼び出しを STATICCALL で呼ぶ関数に書き換えられない（${p}）` })),
          ...cuts.map((x) => ({ fn: x.fn, reason: `呼び先を 2 つの関数に分けられない（${p}）` })),
          ...inlines.map((x) => ({ fn: x.fn, reason: `呼び出しを書き写せない（${p}）` })),
        ],
      };
    }
    const a2 = reanalyze(a, f, p.comp);
    const pin2 = new Set([...p.pin, ...(pin ? carryPins(a.compiled, pin, p.comp) : [])]);
    const noSplit = new Set([...split.map((x) => x.fn), ...bal.map((x) => x.fn)]);
    const r = buildOnce(a2, f, replan(a2, { pinAst: pin2, noSplit }), emit, pin2, exclude);
    const sources = new Map(r.sources);
    const plain = rewritten.filter((x) => x.then === null);
    for (const name of new Set(plain.map((x) => x.edit.file))) {
      if (sources.has(name)) continue;
      const sf = p.comp.sources.find((s) => s.name === name);
      if (!sf) continue;
      sources.set(name, sf.content.toString("utf8"));
    }
    return { ...r, sources, fns: [...new Set([...r.fns, ...plain.map((x) => x.fn)])], errors: [...replanErrors, ...r.errors] };
  }

  const fixes: { fn: string; outcome: MoveOutcome }[] = [];
  const copies = new Map<string, string[]>();
  const keyOf = (o: MoveOutcome) => {
    const e = o.repairEdit;
    const rounds = o.rounds.filter((r) => r.reordered && r.mStar.length > 0).map((r) => r.mStar);
    return JSON.stringify([e?.file ?? null, e?.sites.map((x) => x.atId) ?? [], e?.restores.map((x) => x.ifId) ?? [], rounds]);
  };
  const candidates = selected(a, f).flatMap(({ c, fn }) => {
    const m = move.results.get(fn);
    return m && (m.verdict === "T0" || (m.repairEdit && ["T1", "T2", "T3"].includes(m.verdict))) ? [{ name: `${c.front.def.name}.${fn.name}`, m }] : [];
  });
  const excludedKeys = new Set(candidates.filter((x) => exclude.has(x.name)).map((x) => keyOf(x.m)));
  for (const { name, m } of candidates) {
    if (excludedKeys.has(keyOf(m))) continue;
    const first = m.repairEdit ? fixes.find((x) => x.outcome.repairEdit && keyOf(x.outcome) === keyOf(m)) : undefined;
    if (first) copies.set(first.fn, [...(copies.get(first.fn) ?? []), name]);
    else fixes.push({ fn: name, outcome: m });
  }
  if (fixes.length === 0) return empty;

  const fns = fixes.flatMap((x) => [x.fn, ...(copies.get(x.fn) ?? [])]);
  const r = reorderAst(a.compiled, fixes);
  const notes = r.skipped.map((s) => `${s.fn}: AST の並び替えを出せない（ラウンド${s.round}: ${s.reason}）`);
  const bad = new Set(r.skipped.map((s) => s.fn));
  const refused = r.skipped.flatMap((s) => [s.fn, ...(copies.get(s.fn) ?? [])].map((fn) => ({ fn, reason: `修正を AST に当てられない（${s.reason}）` })));
  const out = new Set(fixes.map((x) => x.fn).filter((x) => !bad.has(x)));
  for (const [x, cs] of copies) if (out.has(x)) for (const y of cs) out.add(y);
  let printed: Map<string, string>;
  try {
    printed = printSolidity(a.compiled, r.ast);
  } catch (e) {
    const err = new ToolError("修復済みソースの組み立て", `修正を当てた AST を Solidity の文に戻せない（印字に使う solc-typed-ast の誤り: ${(e as Error).message.slice(0, 300)}）`, e);
    return { ...empty, note: notes.length > 0 ? notes.join(" / ") : null, errors: [toFnError("修復済みソースの組み立て", null, null, err, fns.filter((x) => out.has(x)))], refused };
  }
  const sources = new Map([...printed].map(([name, text]) => [name, text.endsWith("\n") ? text : `${text}\n`] as [string, string]));
  return { sources, fns: fns.filter((x) => out.has(x)), emit, note: notes.length > 0 ? notes.join(" / ") : null, errors: [], refused };
}

export function outcomesOf(
  a: FileAnalysis,
  f: Filter,
  d1: D1Report | undefined,
  move: MoveReport | undefined,
  plan: FixedPlan,
  equiv: EquivReport,
  errors: FnError[],
  removed: ReadonlyMap<string, Outcome>,
): Map<IrFunction, Outcome | null> {
  const out = new Map<IrFunction, Outcome | null>();
  for (const { c, fn } of selected(a, f)) {
    const name = `${c.front.def.name}.${fn.name}`;
    const e = errors.find((x) => x.fns.includes(name));
    if (e) {
      out.set(fn, { kind: "error", stage: e.stage, message: e.message, where: e.where, stack: e.stack });
      continue;
    }
    const r = d1?.results.get(fn);
    if (!r || !r.violation || !move) {
      out.set(fn, null);
      continue;
    }
    const rm = removed.get(name);
    if (rm) {
      out.set(fn, rm);
      continue;
    }
    if (plan.fns.includes(name)) {
      if (equiv.skipped?.kind === "off" || equiv.ok) out.set(fn, { kind: "repaired" });
      else out.set(fn, { kind: "refused", stage: "hevm の段", reason: withheldReason(equiv) });
      continue;
    }
    const rc = plan.rechecks?.find((x) => x.fn === name && (x.result === "refused" || x.result === "skipped"));
    if (rc) {
      out.set(fn, { kind: "refused", stage: "呼び出し元の見直し", reason: rc.reason ?? "見直しても直せない" });
      continue;
    }
    const rf = plan.refused.find((x) => x.fn === name);
    if (rf) {
      out.set(fn, { kind: "refused", stage: "修復済みソースの組み立て", reason: rf.reason });
      continue;
    }
    const m = move.results.get(fn);
    const failed = (m?.steps ?? []).filter((x) => !x.ok && x.reason).map((x) => x.reason!);
    const why = m ? (m.repair?.reason ?? failed[failed.length - 1] ?? m.t4?.reason ?? m.bal?.reason ?? m.rounds[m.rounds.length - 1]?.reason ?? `段 M の判定 ${VERDICT_TEXT[m.verdict]}`) : "段 M の結果が無い";
    out.set(fn, { kind: "refused", stage: "段 M", reason: why });
  }
  return out;
}

function without(move: MoveReport, verdicts: ("T4" | "T5" | "T6" | "T7" | "T8" | "T9" | "T10")[]): MoveReport {
  return { ...move, results: new Map([...move.results].filter(([, o]) => !(verdicts as string[]).includes(o.verdict))) };
}
