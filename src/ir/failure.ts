import type { Built } from "./cfg.ts";
import type { Expr, Stmt } from "./surface.ts";
import { flattenStmts, subExprs } from "./surface.ts";
import type { FailEdge, IrNode, NodeId, RetEdge } from "./types.ts";

export const FLAG_CALLS: ReadonlySet<string> = new Set(["call", "delegatecall", "callcode", "send"]);

const isFlagCall = (e: Expr | undefined): boolean =>
  e !== undefined && e.k === "call" && e.callee.k === "low" && FLAG_CALLS.has(e.callee.name);

const flagRef = (y: Expr, stateVars: Set<string>): boolean => y.k === "id" && (!stateVars.has(y.x) || !!y.loc);

function flagOf(s: Stmt, stateVars: Set<string>): string | null {
  if (s.k === "let" && !s.ptr && s.x !== "_" && isFlagCall(s.e) && (s.slot ?? 0) === 0) return s.x;
  if (
    s.k === "expr" &&
    s.e.k === "assign" &&
    s.e.op === "=" &&
    s.e.lhs.k === "id" &&
    flagRef(s.e.lhs, stateVars) &&
    isFlagCall(s.e.rhs) &&
    (s.e.slot ?? 0) === 0
  ) {
    return s.e.lhs.x;
  }
  return null;
}

function exprsOf(s: Stmt, part: string): Expr[] {
  if (part === "cond") return s.k === "if" || s.k === "while" || s.k === "doWhile" || (s.k === "for" && s.e) ? [(s as { e: Expr }).e] : [];
  switch (s.k) {
    case "let":
      return s.e ? [s.e] : [];
    case "expr":
    case "require":
    case "try":
      return [s.e];
    case "return":
      return s.e ? [s.e] : [];
    case "emit":
      return s.args;
    default:
      return [];
  }
}

const idsIn = (e: Expr): Set<string> =>
  new Set(subExprs(e).flatMap((x) => (x.k === "id" ? [x.x] : [])));

function defines(s: Stmt, part: string, x: string): boolean {
  if (s.k === "asm") return true;
  if (part === "stmt" && s.k === "let" && s.x === x) return true;
  return exprsOf(s, part).some((e) =>
    subExprs(e).some(
      (y) =>
        (y.k === "assign" && idsIn(y.lhs).has(x)) ||
        (y.k === "un" && (y.op === "++" || y.op === "--" || y.op === "delete") && idsIn(y.sub).has(x)),
    ),
  );
}

type V3 = boolean | undefined;

function evalWith(e: Expr, x: string, stateVars: Set<string>, val = true): V3 {
  switch (e.k) {
    case "id":
      return e.x === x && flagRef(e, stateVars) ? val : undefined;
    case "lit":
      return typeof e.v === "boolean" ? e.v : undefined;
    case "un": {
      if (e.op !== "!") return undefined;
      const v = evalWith(e.sub, x, stateVars, val);
      return v === undefined ? undefined : !v;
    }
    case "bin": {
      const l = evalWith(e.l, x, stateVars, val);
      const r = evalWith(e.r, x, stateVars, val);
      switch (e.op) {
        case "&&":
          return l === false || r === false ? false : l === true && r === true ? true : undefined;
        case "||":
          return l === true || r === true ? true : l === false && r === false ? false : undefined;
        case "==":
          return l === undefined || r === undefined ? undefined : l === r;
        case "!=":
          return l === undefined || r === undefined ? undefined : l !== r;
        default:
          return undefined;
      }
    }
    default:
      return undefined;
  }
}

const ENTRY_DEF = "<entry>";

export function failureEdges(built: Built, stateVars: Set<string>, params: string[] = []): FailEdge[] {
  return flagEdges(built, stateVars, params).fail;
}

export function flagEdges(built: Built, stateVars: Set<string>, params: string[] = []): { fail: FailEdge[]; ok: FailEdge[] } {
  const byId = new Map<NodeId, IrNode>(built.nodes.map((n) => [n.id, n]));
  const isCallSite = (id: NodeId) => {
    const n = byId.get(id);
    return n !== undefined && n.roles.has("Interaction") && !n.invBreak;
  };

  const flagDef = new Map<NodeId, string>();
  for (const n of built.nodes) {
    const o = built.origin.get(n.id);
    if (!o || o.part !== "stmt" || !isCallSite(n.id)) continue;
    const x = flagOf(o.stmt, stateVars);
    if (x !== null) flagDef.set(n.id, x);
  }
  const decls = declCounts(built, params);
  const vars = new Set([...flagDef.values()].filter((x) => (decls.get(x) ?? 0) <= 1));

  const out: FailEdge[] = [];
  const ok: FailEdge[] = [];

  for (const n of built.nodes) {
    const o = built.origin.get(n.id);
    if (!o || o.part !== "call" || o.stmt.k !== "try" || !isCallSite(n.id)) continue;
    const succ = built.succ[n.id] ?? [];
    for (let idx = 1; idx < succ.length; idx++) out.push({ call: n.id, from: n.id, idx, via: { k: "catch" } });
    if (succ.length > 1) ok.push({ call: n.id, from: n.id, idx: 0, via: { k: "catch" } });
  }
  if (vars.size === 0) return { fail: out, ok };
  for (const g of guardEdges(built, stateVars, flagDef, vars)) {
    if (g.notWhenTrue !== undefined) out.push({ call: g.def, from: g.from, idx: g.notWhenTrue, via: { k: "flag", x: g.x } });
    if (g.notWhenFalse !== undefined) ok.push({ call: g.def, from: g.from, idx: g.notWhenFalse, via: { k: "flag", x: g.x } });
  }
  return { fail: out, ok };
}

function declCounts(built: Built, params: string[]): Map<string, number> {
  const decls = new Map<string, number>();
  for (const p of params) decls.set(p, (decls.get(p) ?? 0) + 1);
  for (const s of flattenStmts(built.body)) if (s.k === "let") decls.set(s.x, (decls.get(s.x) ?? 0) + 1);
  return decls;
}

function guardEdges(
  built: Built,
  stateVars: Set<string>,
  defOf: Map<NodeId, string>,
  vars: Set<string>,
): { def: NodeId; x: string; from: NodeId; notWhenTrue?: number; notWhenFalse?: number }[] {
  const defsAt = new Map<NodeId, string[]>();
  for (const n of built.nodes) {
    const o = built.origin.get(n.id);
    if (!o) continue;
    const xs = [...vars].filter((x) => defines(o.stmt, o.part, x));
    if (xs.length > 0) defsAt.set(n.id, xs);
  }
  type Env = Map<string, Set<NodeId>>;
  const IN = new Map<NodeId, Env>();
  const transfer = (id: NodeId, env: Env): Env => {
    const next: Env = new Map(env);
    if (id === built.method) for (const x of vars) next.set(x, new Set([ENTRY_DEF]));
    for (const x of defsAt.get(id) ?? []) next.set(x, new Set([id]));
    return next;
  };
  const join = (a: Env | undefined, b: Env): [Env, boolean] => {
    if (!a) return [new Map([...b].map(([k, v]) => [k, new Set(v)])), true];
    let changed = false;
    for (const [x, ds] of b) {
      const cur = a.get(x) ?? new Set<NodeId>();
      for (const d of ds) if (!cur.has(d)) (cur.add(d), (changed = true));
      a.set(x, cur);
    }
    return [a, changed];
  };
  const work: NodeId[] = [built.method];
  IN.set(built.method, new Map());
  while (work.length > 0) {
    const v = work.pop()!;
    const o = transfer(v, IN.get(v)!);
    for (const w of built.succ[v] ?? []) {
      const [env, changed] = join(IN.get(w), o);
      IN.set(w, env);
      if (changed) work.push(w);
    }
  }

  const res: { def: NodeId; x: string; from: NodeId; notWhenTrue?: number; notWhenFalse?: number }[] = [];
  for (const n of built.nodes) {
    const o = built.origin.get(n.id);
    if (!o || o.part !== "cond" || o.stmt.k !== "if") continue;
    const e = o.stmt.e;
    const env = IN.get(n.id);
    if (!env) continue;
    const names = new Set(subExprs(e).flatMap((y) => (y.k === "id" && flagRef(y, stateVars) ? [y.x] : [])));
    for (const x of names) {
      if (!vars.has(x)) continue;
      const reach = env.get(x);
      if (!reach || reach.size !== 1) continue;
      const [d] = [...reach] as [NodeId];
      if (defOf.get(d) !== x) continue;
      const v = evalWith(e, x, stateVars);
      const w = evalWith(e, x, stateVars, false);
      res.push({ def: d, x, from: n.id, ...(v !== undefined ? { notWhenTrue: v ? 1 : 0 } : {}), ...(w !== undefined ? { notWhenFalse: w ? 1 : 0 } : {}) });
    }
  }
  return res;
}

function resultOf(s: Stmt, stateVars: Set<string>): string | null {
  const isInternal = (e: Expr | undefined): boolean => e !== undefined && e.k === "call" && e.callee.k === "internal";
  if (s.k === "let" && !s.ptr && s.x !== "_" && isInternal(s.e) && (s.slot ?? 0) === 0) return s.x;
  if (s.k === "expr" && s.e.k === "assign" && s.e.op === "=" && s.e.lhs.k === "id" && flagRef(s.e.lhs, stateVars) && isInternal(s.e.rhs) && (s.e.slot ?? 0) === 0) {
    return s.e.lhs.x;
  }
  return null;
}

export function resultEdges(built: Built, stateVars: Set<string>, params: string[] = []): RetEdge[] {
  const resDef = new Map<NodeId, string>();
  for (const n of built.nodes) {
    const o = built.origin.get(n.id);
    if (!o || o.part !== "stmt" || !n.callee || n.callee.unresolved || n.roles.has("Interaction")) continue;
    const x = resultOf(o.stmt, stateVars);
    if (x !== null) resDef.set(n.id, x);
  }
  if (resDef.size === 0) return [];
  const decls = declCounts(built, params);
  const vars = new Set([...resDef.values()].filter((x) => (decls.get(x) ?? 0) <= 1));
  if (vars.size === 0) return [];
  const out: RetEdge[] = [];
  for (const g of guardEdges(built, stateVars, resDef, vars)) {
    if (g.notWhenTrue !== undefined) out.push({ call: g.def, from: g.from, idx: g.notWhenTrue, unless: true, x: g.x });
    if (g.notWhenFalse !== undefined) out.push({ call: g.def, from: g.from, idx: g.notWhenFalse, unless: false, x: g.x });
  }
  return out;
}
