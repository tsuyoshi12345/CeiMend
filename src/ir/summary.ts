import type { DataLoc } from "./surface.ts";
import type { AccessPath, IrFunction, IrNode, IrUnit, NodeId, RetExempt } from "./types.ts";
import { addPath, loc, primaryRole, showPath } from "./types.ts";

export type Mon = "q0" | "q1" | "q2";
export type Out = Mon | null;
export type Entry = "q0" | "q1";

const RANK: Record<Mon, number> = { q0: 0, q1: 1, q2: 2 };

export interface Cause {
  fn: string;
  node: NodeId;
  in?: string;
  via?: Cause;
}

export interface Witness {
  i?: Cause;
  e?: Cause;
}

export interface Summary {
  fn: string;
  delta: Record<Entry, Out>;
  witness: Record<Entry, Witness>;
  onSend?: boolean;
}

export interface Summaries {
  byFn: Map<string, Summary>;
  creations: Map<number, Summary>;
  unresolved: { fn: string; node: NodeId; callee: string }[];
  libs: Map<string, Summary>;
}

export const showDelta = (s: Summary): string => `q0→${s.delta.q0 ?? "⊥"}, q1→${s.delta.q1 ?? "⊥"}`;

function internalCallee(n: IrNode): string | undefined {
  if (!n.callee) return undefined;
  if (n.callee.unresolved && n.roles.has("Interaction")) return undefined;
  return n.callee.name;
}

export function summaryAt(s: Summaries, n: IrNode): Summary | undefined {
  if (n.creates) return s.creations.get(n.creates.id);
  const c = internalCallee(n);
  return c === undefined ? undefined : (s.byFn.get(c) ?? s.libs.get(c));
}

export function qualify(contract: string, c: Cause | undefined): Cause | undefined {
  return c && { fn: c.fn, node: c.node, in: c.in ?? contract, ...opt("via", qualify(contract, c.via)) };
}

export function projectCreation(contract: string, s: Summary): Summary {
  const fn = `${contract}.<create>`;
  switch (s.delta.q0) {
    case null:
      return { fn, delta: { q0: null, q1: null }, witness: { q0: {}, q1: {} } };
    case "q0":
      return { fn, delta: { q0: "q0", q1: "q1" }, witness: { q0: {}, q1: {} } };
    default:
      return { fn, delta: { q0: "q1", q1: "q1" }, witness: { q0: opt("i", qualify(contract, s.witness.q0.i)), q1: {} } };
  }
}

const opt = <K extends string, V>(k: K, v: V | undefined) => (v === undefined ? {} : ({ [k]: v } as Record<K, V>));

function summarizeFn(fn: IrFunction, calleeOf: (n: IrNode) => Summary | undefined, conservative: boolean): Summary {
  const byId = new Map(fn.nodes.map((n) => [n.id, n]));
  const exempts = [...(fn.failEdges ?? []), ...(fn.retExempt ?? [])];
  const fails = new Map<string, NodeId[]>();
  for (const f of exempts) fails.set(`${f.from}#${f.idx}`, [...(fails.get(`${f.from}#${f.idx}`) ?? []), f.call]);
  const failCalls = new Set(exempts.map((f) => f.call));
  type Act = Map<string, Cause | undefined>;
  interface St {
    q2: boolean;
    act: Act;
    i?: Cause;
    e?: Cause;
  }

  const apply = (n: IrNode, st: St): St | null => {
    const act: Act = new Map(st.act);
    const s = calleeOf(n);
    if (s) {
      const entry: Entry = act.size > 0 ? "q1" : "q0";
      const out = s.delta[entry];
      if (out === null) return null;
      if (out === "q2") return { q2: true, act, i: [...act.values()].find((x) => x) ?? { fn: fn.name, node: n.id, ...opt("via", s.witness[entry].i) }, e: { fn: fn.name, node: n.id, ...opt("via", s.witness[entry].e) } };
      if (entry === "q0" && out === "q1") act.set(failCalls.has(n.id) ? n.id : "*", { fn: fn.name, node: n.id, ...opt("via", s.witness.q0.i) });
    }
    if (conservative && n.invBreak) return { q2: true, act, i: { fn: fn.name, node: n.id }, e: { fn: fn.name, node: n.id } };
    const r = primaryRole(n);
    if (r === "Interaction") {
      const k = failCalls.has(n.id) ? n.id : "*";
      if (!act.has(k)) act.set(k, { fn: fn.name, node: n.id });
    } else if (r === "Effect" && act.size > 0) {
      return { q2: true, act, i: [...act.values()].find((x) => x), e: { fn: fn.name, node: n.id } };
    }
    return { q2: false, act };
  };

  const run = (start: Entry): { out: Out; w: Witness } => {
    const init = fn.nodes[0]!.id;
    const startAct: Act = start === "q1" ? new Map([["*", undefined]]) : new Map();
    const key = (id: NodeId, a: Act) => `${id}|${[...a.keys()].sort().join(",")}`;
    const seen = new Set<string>([key(init, startAct)]);
    const queue: [NodeId, St][] = [[init, { q2: false, act: startAct }]];
    const exits = new Map<Mon, Witness>();
    for (let h = 0; h < queue.length; h++) {
      const [id, st] = queue[h]!;
      if (id === fn.revert) continue;
      if (id === fn.exit) {
        const q: Mon = st.act.size > 0 ? "q1" : "q0";
        if (!exits.has(q)) exits.set(q, q === "q1" ? opt("i", [...st.act.values()].find((x) => x)) : {});
        continue;
      }
      const n = byId.get(id);
      if (!n) continue;
      const nx = apply(n, st);
      if (nx === null) continue;
      if (nx.q2) return { out: "q2", w: { ...opt("i", nx.i), ...opt("e", nx.e) } };
      (fn.succ[id] ?? []).forEach((m, idx) => {
        const drop = fails.get(`${id}#${idx}`);
        const act: Act = drop ? new Map([...nx.act].filter(([k]) => !drop.includes(k))) : nx.act;
        const k = key(m, act);
        if (seen.has(k)) return;
        seen.add(k);
        queue.push([m, { q2: false, act }]);
      });
    }
    const best = [...exits.keys()].sort((a, b) => RANK[b] - RANK[a])[0];
    return best === undefined ? { out: null, w: {} } : { out: best, w: exits.get(best)! };
  };

  const q0 = run("q0");
  const q1 = run("q1");

  const sendRet = (): boolean | undefined => {
    const init = fn.nodes[0]!.id;
    const key = (id: NodeId, a: Act, r: string) => `${id}|${[...a.keys()].sort().join(",")}|${r}`;
    const seen = new Set<string>([key(init, new Map(), "")]);
    const queue: [NodeId, St, string][] = [[init, { q2: false, act: new Map() }, ""]];
    const rets = new Set<string>();
    for (let h = 0; h < queue.length; h++) {
      const [id, st, ret] = queue[h]!;
      if (id === fn.revert) continue;
      if (id === fn.exit) {
        if (st.act.size > 0) rets.add(ret);
        continue;
      }
      const n = byId.get(id);
      if (!n) continue;
      const nx = apply(n, st);
      if (nx === null) continue;
      if (nx.q2) return undefined;
      const r = n.kind === "JUMP" && /^return\b/.test(n.code) ? (/^return\s+(true|false)$/.exec(n.code)?.[1] ?? "?") : ret;
      (fn.succ[id] ?? []).forEach((m, idx) => {
        const drop = fails.get(`${id}#${idx}`);
        const act: Act = drop ? new Map([...nx.act].filter(([k]) => !drop.includes(k))) : nx.act;
        const k = key(m, act, r);
        if (seen.has(k)) return;
        seen.add(k);
        queue.push([m, { q2: false, act }, r]);
      });
    }
    if (rets.size !== 1) return undefined;
    const v = [...rets][0];
    return v === "true" ? true : v === "false" ? false : undefined;
  };
  const onSend = q0.out === "q1" ? sendRet() : undefined;
  return { fn: fn.name, delta: { q0: q0.out, q1: q1.out }, witness: { q0: q0.w, q1: q1.w }, ...(onSend !== undefined ? { onSend } : {}) };
}

export function retExemptOf(fn: IrFunction, lookup: (n: IrNode) => Summary | undefined): RetExempt[] {
  const byId = new Map(fn.nodes.map((n) => [n.id, n]));
  const out: RetExempt[] = [];
  for (const e of fn.retEdges ?? []) {
    const n = byId.get(e.call);
    const s = n ? lookup(n) : undefined;
    if (s?.onSend === undefined || s.delta.q0 !== "q1" || e.unless !== s.onSend) continue;
    out.push({ call: e.call, from: e.from, idx: e.idx, x: e.x, v: s.onSend });
  }
  return out;
}

export function callGraph(unit: IrUnit): Map<string, Set<string>> {
  const fns = new Set(unit.functions.map((f) => f.name));
  const calls = new Map<string, Set<string>>();
  for (const f of unit.functions) {
    const cs = new Set<string>();
    for (const n of f.nodes) {
      const c = internalCallee(n);
      if (c !== undefined && fns.has(c)) cs.add(c);
    }
    calls.set(f.name, cs);
  }
  return calls;
}

export function sccs(names: string[], calls: Map<string, Set<string>>): string[][] {
  let index = 0;
  const idx = new Map<string, number>();
  const low = new Map<string, number>();
  const stack: string[] = [];
  const onStack = new Set<string>();
  const out: string[][] = [];
  const visit = (v: string) => {
    idx.set(v, index);
    low.set(v, index);
    index++;
    stack.push(v);
    onStack.add(v);
    for (const w of calls.get(v) ?? []) {
      if (!idx.has(w)) {
        visit(w);
        low.set(v, Math.min(low.get(v)!, low.get(w)!));
      } else if (onStack.has(w)) {
        low.set(v, Math.min(low.get(v)!, idx.get(w)!));
      }
    }
    if (low.get(v) !== idx.get(v)) return;
    const comp: string[] = [];
    for (;;) {
      const w = stack.pop()!;
      onStack.delete(w);
      comp.push(w);
      if (w === v) break;
    }
    out.push(comp);
  };
  for (const v of names) if (!idx.has(v)) visit(v);
  return out;
}

const bottom = (fn: string): Summary => ({ fn, delta: { q0: null, q1: null }, witness: { q0: {}, q1: {} } });
const sameDelta = (a: Summary, b: Summary) => a.delta.q0 === b.delta.q0 && a.delta.q1 === b.delta.q1;

const memo = new WeakMap<IrUnit, Summaries>();

export function summarize(unit: IrUnit): Summaries {
  const cached = memo.get(unit);
  if (cached) return cached;

  const fns = new Map(unit.functions.map((f) => [f.name, f]));
  const conservative = unit.assumptions.onInvBreak === "conservative";
  const unresolved: Summaries["unresolved"] = [];
  const creations = new Map([...(unit.creations ?? [])].map(([id, c]) => [id, c.summary]));
  const libs = new Map<string, Summary>();
  for (const [name, l] of unit.libs ?? []) {
    const s = summarize(l.unit).byFn.get(l.fn.name);
    if (s) libs.set(name, { fn: name, delta: s.delta, witness: { q0: libWitness(l.contract, s.witness.q0), q1: libWitness(l.contract, s.witness.q1) } });
  }
  const calls = callGraph(unit);
  for (const f of unit.functions) {
    for (const n of f.nodes) {
      const c = internalCallee(n);
      if (c !== undefined && !fns.has(c) && !libs.has(c)) unresolved.push({ fn: f.name, node: n.id, callee: c });
    }
  }

  const byFn = new Map<string, Summary>();
  for (const comp of sccs(unit.functions.map((f) => f.name), calls)) {
    const recursive = comp.length > 1 || calls.get(comp[0]!)!.has(comp[0]!);
    const limit = 6 * comp.length + 1;
    let cur = new Map(comp.map((g) => [g, bottom(g)]));
    for (let round = 1; ; round++) {
      const prev = cur;
      const calleeOf = (n: IrNode) => {
        if (n.creates) return creations.get(n.creates.id);
        const c = internalCallee(n);
        return c === undefined ? undefined : (prev.get(c) ?? byFn.get(c) ?? libs.get(c));
      };
      if (round === 1) {
        for (const g of comp) {
          const f = fns.get(g)!;
          const ex = retExemptOf(f, (n) => {
            const c = internalCallee(n);
            return c === undefined || comp.includes(c) ? undefined : (byFn.get(c) ?? libs.get(c));
          });
          if (ex.length > 0) f.retExempt = ex;
          else delete f.retExempt;
        }
      }
      cur = new Map(comp.map((g) => [g, summarizeFn(fns.get(g)!, calleeOf, conservative)]));
      if (!recursive || comp.every((g) => sameDelta(prev.get(g)!, cur.get(g)!))) break;
      if (round >= limit) throw new Error(`段 O: SCC {${comp.join(", ")}} の δ が ${limit} 周で収束しない（単調性が壊れている）`);
    }
    for (const [g, s] of cur) byFn.set(g, s);
  }

  const result: Summaries = { byFn, creations, unresolved, libs };
  memo.set(unit, result);
  return result;
}

const libWitness = (contract: string, w: Witness): Witness => ({ ...opt("i", qualify(contract, w.i)), ...opt("e", qualify(contract, w.e)) });

export interface Gadget {
  labels: { label: "Interaction" | "Effect"; cause: Cause | undefined }[];
  returns: boolean;
}

export function gadgetOf(s: Summary): Gadget {
  const I = { label: "Interaction" as const, cause: s.witness.q0.i };
  const E = (from: Entry) => ({ label: "Effect" as const, cause: s.witness[from].e });
  switch (`${s.delta.q0 ?? "⊥"} ${s.delta.q1 ?? "⊥"}`) {
    case "q0 q1":
      return { labels: [], returns: true };
    case "q0 q2":
      return { labels: [E("q1")], returns: true };
    case "q1 q1":
      return { labels: [I], returns: true };
    case "q1 q2":
      return { labels: [E("q1"), I], returns: true };
    case "q2 q2":
      return { labels: [I, E("q0")], returns: true };
    case "⊥ ⊥":
      return { labels: [], returns: false };
    case "⊥ q2":
      return { labels: [E("q1")], returns: false };
    default:
      throw new Error(`段 O: ${s.fn} の δ（${showDelta(s)}）が単調性に反する`);
  }
}

export interface Footprint {
  reads: AccessPath[];
  writes: AccessPath[];
  top: boolean;
}

export const TOP_FOOTPRINT: Footprint = { reads: [], writes: [], top: true };

const MAX_PATH = 6;

const clip = (p: AccessPath): AccessPath => (p.path.length > MAX_PATH ? { ...p, path: p.path.slice(0, MAX_PATH) } : p);
const fpKey = (f: Footprint) =>
  f.top ? "⊤" : [...f.reads.map((p) => `r ${p.space} ${showPath(p)}`), ...f.writes.map((p) => `w ${p.space} ${showPath(p)}`)].sort().join("\n");

export function bindFootprint(
  fp: Footprint,
  callee: IrFunction,
  bind: (AccessPath | null)[] | undefined,
  argLoc?: DataLoc[],
  copyCall = false,
): Footprint {
  if (fp.top) return TOP_FOOTPRINT;
  const copied = (i: number): boolean => {
    const pl = callee.paramLoc?.[i];
    return pl === "value" || (pl === "memory" && (copyCall || (argLoc?.[i] !== undefined && argLoc[i] !== "memory")));
  };
  const map = (p: AccessPath): AccessPath | null => {
    if (p.space !== "local") return p;
    const i = callee.params.indexOf(p.base);
    if (i < 0 || copied(i)) return null;
    const a = bind?.[i];
    return a ? clip({ space: a.space, base: a.base, path: [...a.path, ...p.path] }) : null;
  };
  let reads: AccessPath[] = [];
  let writes: AccessPath[] = [];
  for (const p of fp.reads) {
    const q = map(p);
    if (q) reads = addPath(reads, q);
  }
  for (const p of fp.writes) {
    const q = map(p);
    if (q) writes = addPath(writes, q);
  }
  return { reads, writes, top: false };
}

export interface Footprints {
  byFn: Map<string, Footprint>;
}

const fpMemo = new WeakMap<IrUnit, Footprints>();

const EXTERNAL_CALL: Footprint = { reads: [loc("gas", "call")], writes: [loc("returndata"), loc("out", "call"), loc("exit")], top: false };

export function callFootprint(fps: Footprints, unit: IrUnit, n: IrNode): Footprint | null {
  const c = internalCallee(n);
  if (c === undefined) return null;
  const fp = fps.byFn.get(c);
  const callee = unit.functions.find((f) => f.name === c);
  if (fp && callee) return bindFootprint(fp, callee, n.callee?.bind, n.callee?.argLoc);
  const l = unit.libs?.get(c);
  const lfp = l ? footprints(l.unit).byFn.get(l.fn.name) : undefined;
  if (!l || !lfp || lfp.top) return TOP_FOOTPRINT;
  const b = bindFootprint(lfp, l.fn, n.callee?.bind, n.callee?.argLoc, l.external);
  if (!l.external) return b;
  let reads = b.reads;
  let writes = b.writes;
  for (const p of EXTERNAL_CALL.reads) reads = addPath(reads, p);
  for (const p of EXTERNAL_CALL.writes) writes = addPath(writes, p);
  return { reads, writes, top: false };
}

export interface LibraryCall {
  node: NodeId;
  callee: string;
  library: string;
  external: boolean;
  delta: Record<Entry, Out> | null;
  footprint: Footprint;
}

export function libraryCalls(unit: IrUnit, fn: IrFunction): LibraryCall[] {
  const out: LibraryCall[] = [];
  if (!unit.libs || unit.libs.size === 0) return out;
  const sums = unit.assumptions.interproc === "summary" ? summarize(unit) : undefined;
  const fps = footprints(unit);
  for (const n of fn.nodes) {
    const c = internalCallee(n);
    const l = c === undefined ? undefined : unit.libs.get(c);
    if (!l || c === undefined) continue;
    out.push({
      node: n.id,
      callee: c,
      library: l.contract,
      external: l.external,
      delta: sums?.libs.get(c)?.delta ?? null,
      footprint: callFootprint(fps, unit, n) ?? TOP_FOOTPRINT,
    });
  }
  return out;
}

function footprintOf(fn: IrFunction, unit: IrUnit, prev: Footprints): Footprint {
  let reads: AccessPath[] = [];
  let writes: AccessPath[] = [];
  const visible = (p: AccessPath) => p.space !== "halt" && (p.space !== "local" || fn.params.includes(p.base));
  const add = (rs: AccessPath[], ws: AccessPath[]) => {
    for (const p of rs) if (visible(p)) reads = addPath(reads, clip(p));
    for (const p of ws) if (visible(p)) writes = addPath(writes, clip(p));
  };
  for (const n of fn.nodes) {
    add(n.reads, n.writes);
    if (n.plus) add(n.plus.reads, n.plus.writes);
    const c = callFootprint(prev, unit, n);
    if (c?.top) return TOP_FOOTPRINT;
    if (c) add(c.reads, c.writes);
  }
  return { reads, writes, top: false };
}

export function footprints(unit: IrUnit): Footprints {
  const cached = fpMemo.get(unit);
  if (cached) return cached;
  const fns = new Map(unit.functions.map((f) => [f.name, f]));
  const calls = new Map<string, Set<string>>();
  for (const f of unit.functions) {
    calls.set(f.name, new Set(f.nodes.map(internalCallee).filter((c): c is string => c !== undefined && fns.has(c))));
  }
  const byFn = new Map<string, Footprint>();
  for (const comp of sccs(unit.functions.map((f) => f.name), calls)) {
    let cur = new Map(comp.map((g) => [g, { reads: [], writes: [], top: false } as Footprint]));
    const limit = 8 * comp.length + 2;
    for (let round = 1; ; round++) {
      const prev = cur;
      const view: Footprints = { byFn: new Map([...byFn, ...prev]) };
      cur = new Map(comp.map((g) => [g, footprintOf(fns.get(g)!, unit, view)]));
      if (comp.every((g) => fpKey(prev.get(g)!) === fpKey(cur.get(g)!))) break;
      if (round >= limit) {
        cur = new Map(comp.map((g) => [g, TOP_FOOTPRINT]));
        break;
      }
    }
    for (const [g, f] of cur) byFn.set(g, f);
  }
  const result = { byFn };
  fpMemo.set(unit, result);
  return result;
}
