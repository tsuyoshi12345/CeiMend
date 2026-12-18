import type { At, ContractDef, Expr, FnDef, ModifierDef, Stmt } from "./surface.ts";
import { assign, id, lit, not, showExpr } from "./surface.ts";
import type { Gen } from "./types.ts";

export interface NormOptions {
  modifiers: boolean;
  threeAddress: boolean;
  shortCircuit: boolean;
  loops: boolean;
}

export const FULL_N: NormOptions = {
  modifiers: true,
  threeAddress: true,
  shortCircuit: true,
  loops: true,
};
export const MODIFIERS_ONLY_N: NormOptions = {
  modifiers: true,
  threeAddress: false,
  shortCircuit: false,
  loops: false,
};
export const NO_N: NormOptions = {
  modifiers: false,
  threeAddress: false,
  shortCircuit: false,
  loops: false,
};

export interface NormResult {
  body: Stmt[];
  gen: Map<string, Gen>;
  expandedModifiers: string[];
  errata: { node?: string; what: string }[];
}

interface Ctx {
  opts: NormOptions;
  stateVars: Set<string>;
  gen: Map<string, Gen>;
  errata: { node?: string; what: string }[];
  n: number;
}

const fresh = (c: Ctx, sid: string, tag: string): string => `${sid}$${tag}${++c.n}`;

export function baseId(e: Expr): string | null {
  switch (e.k) {
    case "id":
      return e.x;
    case "index":
    case "member":
      return baseId(e.base);
    default:
      return null;
  }
}

function storageBase(e: Expr, stateVars: Set<string>): boolean {
  switch (e.k) {
    case "id":
      return stateVars.has(e.x) && !e.loc;
    case "index":
    case "member":
      return storageBase(e.base, stateVars);
    default:
      return false;
  }
}

const writesStorage = (c: Ctx, lhs: Expr): boolean => storageBase(lhs, c.stateVars);

export const PURE_BUILTINS = new Set([
  "keccak256",
  "sha3",
  "sha256",
  "ripemd160",
  "ecrecover",
  "addmod",
  "mulmod",
  "blockhash",
  "gasleft",
  "abi.encode",
  "abi.encodePacked",
  "abi.encodeWithSelector",
  "abi.encodeWithSignature",
  "abi.encodeCall",
  "abi.decode",
  "string.concat",
  "bytes.concat",
  "type",
  "new[]",
]);

export function isPureBuiltin(e: Expr): boolean {
  if (e.k !== "call" || e.callee.k !== "builtin") return false;
  return PURE_BUILTINS.has(e.callee.name) || e.callee.name.startsWith("struct ");
}

export function hasEffect(e: Expr): boolean {
  switch (e.k) {
    case "lit":
    case "id":
      return false;
    case "index":
      return hasEffect(e.base) || hasEffect(e.idx);
    case "member":
      return hasEffect(e.base);
    case "bin":
      return hasEffect(e.l) || hasEffect(e.r);
    case "un":
      return e.op === "++" || e.op === "--" || e.op === "delete" || hasEffect(e.sub);
    case "cond":
      return hasEffect(e.c) || hasEffect(e.t) || hasEffect(e.f);
    case "assign":
      return true;
    case "call":
      if (!isPureBuiltin(e)) return true;
      return (
        e.args.some(hasEffect) ||
        (e.value !== undefined && hasEffect(e.value)) ||
        (e.callee.k === "builtin" && e.callee.recv !== undefined && hasEffect(e.callee.recv))
      );
  }
}

function substitute(e: Expr, map: Map<string, Expr>): Expr {
  switch (e.k) {
    case "lit":
      return e;
    case "id":
      return map.get(e.x) ?? e;
    case "index":
      return { ...e, base: substitute(e.base, map), idx: substitute(e.idx, map) };
    case "member":
      return { ...e, base: substitute(e.base, map) };
    case "bin":
      return { ...e, l: substitute(e.l, map), r: substitute(e.r, map) };
    case "un":
      return { ...e, sub: substitute(e.sub, map) };
    case "cond":
      return { ...e, c: substitute(e.c, map), t: substitute(e.t, map), f: substitute(e.f, map) };
    case "assign":
      return { ...e, lhs: substitute(e.lhs, map), rhs: substitute(e.rhs, map) };
    case "call": {
      const callee =
        e.callee.k === "low" || e.callee.k === "external"
          ? { ...e.callee, recv: substitute(e.callee.recv, map) }
          : e.callee.k === "builtin" && e.callee.recv
            ? { ...e.callee, recv: substitute(e.callee.recv, map) }
            : e.callee;
      return {
        ...e,
        callee,
        args: e.args.map((a) => substitute(a, map)),
        ...(e.value ? { value: substitute(e.value, map) } : {}),
      };
    }
  }
}

function instantiate(
  c: Ctx,
  stmts: Stmt[],
  prefix: string,
  map: Map<string, Expr>,
  inner: Stmt[],
): Stmt[] {
  const out: Stmt[] = [];
  for (const s of stmts) {
    if (s.k === "placeholder") {
      out.push(...inner);
      continue;
    }
    const nid = `${prefix}${s.id}`;
    c.gen.set(nid, "modifier");
    const sub = (e: Expr) => substitute(e, map);
    const rec = (b: Stmt[]) => instantiate(c, b, prefix, map, inner);
    switch (s.k) {
      case "let":
        out.push({ ...s, id: nid, ...(s.e ? { e: sub(s.e) } : {}) });
        break;
      case "expr":
      case "require":
      case "emit":
        out.push({
          ...s,
          id: nid,
          ...(s.k === "emit" ? { args: s.args.map(sub) } : { e: sub((s as { e: Expr }).e) }),
        } as Stmt);
        break;
      case "if":
        out.push({ ...s, id: nid, e: sub(s.e), thn: rec(s.thn), els: rec(s.els) });
        break;
      case "while":
      case "doWhile":
        out.push({ ...s, id: nid, e: sub(s.e), body: rec(s.body) });
        break;
      case "for":
        out.push({
          ...s,
          id: nid,
          ...(s.init ? { init: rec([s.init])[0]! } : {}),
          ...(s.e ? { e: sub(s.e) } : {}),
          ...(s.update ? { update: rec([s.update])[0]! } : {}),
          body: rec(s.body),
        });
        break;
      case "try":
        out.push({
          ...s,
          id: nid,
          e: sub(s.e),
          ok: rec(s.ok),
          catches: s.catches.map((k) => ({ ...k, body: rec(k.body) })),
        });
        break;
      case "return":
        out.push({ ...s, id: nid, ...(s.e ? { e: sub(s.e) } : {}) });
        break;
      case "block":
        out.push({ ...s, id: nid, body: rec(s.body) });
        break;
      default:
        out.push({ ...s, id: nid });
    }
  }
  return out;
}

const hasPlaceholder = (ss: Stmt[]): boolean =>
  ss.some((s) => {
    switch (s.k) {
      case "placeholder":
        return true;
      case "if":
        return hasPlaceholder(s.thn) || hasPlaceholder(s.els);
      case "while":
      case "doWhile":
      case "for":
      case "block":
        return hasPlaceholder(s.body);
      case "try":
        return hasPlaceholder(s.ok) || s.catches.some((k) => hasPlaceholder(k.body));
      default:
        return false;
    }
  });

function expandModifiers(c: Ctx, fn: FnDef, mods: ModifierDef[], expanded: string[]): Stmt[] {
  let inner = fn.body;
  for (const use of [...(fn.modifiers ?? [])].reverse()) {
    const def = mods.find((m) => m.name === use.name);
    if (!def) {
      c.errata.push({ what: `modifier ${use.name} の定義が見つからない（展開せず素通し）` });
      continue;
    }
    if (!hasPlaceholder(def.body)) {
      c.errata.push({ what: `modifier ${use.name} に placeholder (_) が無い（本体が到達不能になる）` });
    }
    const map = new Map(def.params.map((p, i) => [p, use.args[i] ?? id(p)]));
    inner = instantiate(c, def.body, `${fn.name}$${use.name}$`, map, inner);
    expanded.unshift(use.name);
  }
  return inner;
}

interface Hoisted {
  pre: Stmt[];
  e: Expr;
}

function hoist(c: Ctx, sid: string, at: At | undefined, e: Expr, allowTop: boolean): Hoisted {
  const pre: Stmt[] = [];
  const tmp = (value: Expr, tag: string): Expr => {
    const nid = fresh(c, sid, tag);
    const x = `t${c.n}`;
    c.gen.set(nid, tag === "sc" ? "shortcircuit" : "tmp");
    pre.push({ id: nid, k: "let", x, e: value });
    return id(x);
  };

  const go = (e: Expr, top: boolean): Expr => {
    switch (e.k) {
      case "lit":
      case "id":
        return e;
      case "index":
        return { ...e, base: go(e.base, false), idx: go(e.idx, false) };
      case "member":
        return { ...e, base: go(e.base, false) };
      case "un": {
        if (e.op === "++" || e.op === "--" || e.op === "delete") {
          const sub = go(e.sub, false);
          if (top) return { ...e, sub };
          if (!c.opts.threeAddress) return { ...e, sub };
          const nid = fresh(c, sid, "t");
          c.gen.set(nid, "tmp");
          pre.push({ id: nid, k: "expr", e: { ...e, sub } });
          c.errata.push({ node: sid, what: `値として使われた ${e.op} を括り出した（前置/後置の差は保存しない）` });
          return sub;
        }
        return { ...e, sub: go(e.sub, false) };
      }
      case "bin": {
        if ((e.op === "&&" || e.op === "||") && c.opts.shortCircuit) {
          const l = go(e.l, false);
          const nid = fresh(c, sid, "sc");
          const x = `t${c.n}`;
          c.gen.set(nid, "shortcircuit");
          pre.push({ id: nid, k: "let", x, e: lit(e.op === "&&" ? false : true), at });
          const inner = hoist(c, sid, at, e.r, false);
          const bid = fresh(c, sid, "sc");
          c.gen.set(bid, "shortcircuit");
          const aid = fresh(c, sid, "sc");
          c.gen.set(aid, "shortcircuit");
          pre.push({
            id: bid,
            k: "if",
            e: e.op === "&&" ? l : not(l),
            thn: [...inner.pre, { id: aid, k: "expr", e: assign(id(x), inner.e) }],
            els: [],
          });
          return id(x);
        }
        return { ...e, l: go(e.l, false), r: go(e.r, false) };
      }
      case "cond": {
        if (!c.opts.shortCircuit) {
          return { ...e, c: go(e.c, false), t: go(e.t, false), f: go(e.f, false) };
        }
        const cnd = go(e.c, false);
        const nid = fresh(c, sid, "sc");
        const x = `t${c.n}`;
        c.gen.set(nid, "shortcircuit");
        pre.push({ id: nid, k: "let", x, at });
        const th = hoist(c, sid, at, e.t, false);
        const el = hoist(c, sid, at, e.f, false);
        const bid = fresh(c, sid, "sc");
        const tid = fresh(c, sid, "sc");
        const eid = fresh(c, sid, "sc");
        for (const i of [bid, tid, eid]) c.gen.set(i, "shortcircuit");
        pre.push({
          id: bid,
          k: "if",
          e: cnd,
          thn: [...th.pre, { id: tid, k: "expr", e: assign(id(x), th.e) }],
          els: [...el.pre, { id: eid, k: "expr", e: assign(id(x), el.e) }],
        });
        return id(x);
      }
      case "assign": {
        const lhs = go(e.lhs, false);
        const rhs = go(e.rhs, allowTopRhs(c, lhs, top));
        if (top) return { ...e, lhs, rhs };
        if (!c.opts.threeAddress) return { ...e, lhs, rhs };
        const nid = fresh(c, sid, "t");
        c.gen.set(nid, "tmp");
        pre.push({ id: nid, k: "expr", e: { ...e, lhs, rhs } });
        return lhs;
      }
      case "call": {
        const callee =
          e.callee.k === "low" || e.callee.k === "external"
            ? { ...e.callee, recv: go(e.callee.recv, false) }
            : e.callee.k === "builtin" && e.callee.recv
              ? { ...e.callee, recv: go(e.callee.recv, false) }
              : e.callee;
        const call: Expr = {
          ...e,
          callee,
          args: e.args.map((a) => go(a, false)),
          ...(e.value ? { value: go(e.value, false) } : {}),
        };
        if (top || !c.opts.threeAddress || isPureBuiltin(call)) return call;
        return tmp(call, "t");
      }
    }
  };

  return { pre, e: go(e, allowTop) };
}

const allowTopRhs = (c: Ctx, lhs: Expr, top: boolean): boolean =>
  top && !(c.opts.threeAddress && writesStorage(c, lhs));

function normStmts(c: Ctx, stmts: Stmt[]): Stmt[] {
  return stmts.flatMap((s) => normStmt(c, s));
}

function normStmt(c: Ctx, s: Stmt): Stmt[] {
  const H = (e: Expr, allowTop: boolean) => hoist(c, s.id, s.at, e, allowTop);
  switch (s.k) {
    case "let": {
      if (!s.e) return [s];
      const h = H(s.e, true);
      return [...h.pre, { ...s, e: h.e }];
    }
    case "expr": {
      const h = H(s.e, true);
      return [...h.pre, { ...s, e: h.e }];
    }
    case "require": {
      const h = H(s.e, false);
      return [...h.pre, { ...s, e: h.e }];
    }
    case "return": {
      if (!s.e) return [s];
      const h = H(s.e, false);
      return [...h.pre, { ...s, e: h.e }];
    }
    case "emit": {
      const pre: Stmt[] = [];
      const args = s.args.map((a) => {
        const h = H(a, false);
        pre.push(...h.pre);
        return h.e;
      });
      return [...pre, { ...s, args }];
    }
    case "if": {
      const h = H(s.e, false);
      return [...h.pre, { ...s, e: h.e, thn: normStmts(c, s.thn), els: normStmts(c, s.els) }];
    }
    case "while": {
      const h = H(s.e, false);
      const body = normStmts(c, s.body);
      if (h.pre.length === 0) return [{ ...s, e: h.e, body }];
      if (!c.opts.loops) {
        c.errata.push({ node: s.id, what: "ループ条件に副作用があるが loops=false（未正規化のまま）" });
        return [{ ...s, e: h.e, body }];
      }
      const bid = fresh(c, s.id, "loop");
      const brk = fresh(c, s.id, "loop");
      c.gen.set(bid, "loop");
      c.gen.set(brk, "loop");
      return [
        {
          ...s,
          e: lit(true),
          body: [...h.pre, { id: bid, k: "if", e: not(h.e), thn: [{ id: brk, k: "break" }], els: [] }, ...body],
        },
      ];
    }
    case "doWhile": {
      const h = H(s.e, false);
      const body = normStmts(c, s.body);
      if (h.pre.length === 0) return [{ ...s, e: h.e, body }];
      if (body.some((b) => b.k === "continue")) {
        c.errata.push({ node: s.id, what: "do-while の条件に副作用があり本体に continue がある（正規化せず素通し）" });
        return [{ ...s, e: h.e, body }];
      }
      return [{ ...s, e: h.e, body: [...body, ...h.pre] }];
    }
    case "for": {
      const init = s.init ? normStmt(c, s.init) : [];
      const h = s.e ? H(s.e, false) : { pre: [], e: lit(true) };
      const update = s.update ? normStmt(c, s.update) : [];
      const body = normStmts(c, s.body);
      if (h.pre.length > 0) {
        c.errata.push({ node: s.id, what: "for の条件に副作用がある（正規化未対応）" });
      }
      if (update.length > 1) {
        c.errata.push({ node: s.id, what: "for の更新式が複数文に割れた（先頭のみ更新頂点に置く）" });
      }
      return [
        ...init.slice(0, -1),
        {
          ...s,
          ...(init.length ? { init: init[init.length - 1]! } : {}),
          e: h.e,
          ...(update.length ? { update: update[0]! } : {}),
          body,
        },
      ];
    }
    case "try": {
      const h = H(s.e, true);
      return [
        ...h.pre,
        {
          ...s,
          e: h.e,
          ok: normStmts(c, s.ok),
          catches: s.catches.map((k) => ({ ...k, body: normStmts(c, k.body) })),
        },
      ];
    }
    case "block":
      return [{ ...s, body: normStmts(c, s.body) }];
    default:
      return [s];
  }
}

export function normalizeFunction(
  fn: FnDef,
  contract: ContractDef,
  opts: NormOptions,
): NormResult {
  const c: Ctx = {
    opts,
    stateVars: new Set(contract.stateVars),
    gen: new Map(),
    errata: [],
    n: 0,
  };
  const expanded: string[] = [];
  const body = opts.modifiers
    ? expandModifiers(c, fn, contract.modifiers ?? [], expanded)
    : fn.body;
  if (!opts.modifiers && (fn.modifiers ?? []).length > 0) {
    c.errata.push({
      what: `modifier ${(fn.modifiers ?? []).map((m) => m.name).join(", ")} を展開していない（検出不能になりうる）`,
    });
  }
  return { body: normStmts(c, body), gen: c.gen, expandedModifiers: expanded, errata: c.errata };
}

export function nonAtomic(stmts: Stmt[], stateVars: Set<string>): { id: string; why: string }[] {
  const out: { id: string; why: string }[] = [];
  const check = (s: Stmt) => {
    const bad = (e: Expr, why: string) => out.push({ id: s.id, why: `${why}: ${showExpr(e)}` });
    switch (s.k) {
      case "expr":
        if (s.e.k === "assign") {
          if (hasEffect(s.e.lhs)) bad(s.e, "代入の左辺に副作用");
          const rhsBase = s.e.rhs;
          const nested =
            rhsBase.k === "call"
              ? [...rhsBase.args, ...(rhsBase.value ? [rhsBase.value] : [])].some(hasEffect)
              : hasEffect(rhsBase);
          if (nested) bad(s.e, "代入の右辺の内側に副作用");
          if (rhsBase.k === "call" && storageBase(s.e.lhs, stateVars)) {
            bad(s.e, "storage への代入の右辺が呼び出し（I と Effect が同居）");
          }
        } else if (s.e.k === "call") {
          if ([...s.e.args, ...(s.e.value ? [s.e.value] : [])].some(hasEffect)) bad(s.e, "引数に副作用");
        } else if (hasEffect(s.e) && !(s.e.k === "un")) {
          bad(s.e, "式文の内側に副作用");
        }
        break;
      case "let":
        if (s.e && s.e.k === "call") {
          if ([...s.e.args, ...(s.e.value ? [s.e.value] : [])].some(hasEffect)) bad(s.e, "引数に副作用");
        } else if (s.e && hasEffect(s.e)) bad(s.e, "宣言の初期化式に副作用");
        break;
      case "require":
      case "if":
      case "while":
      case "doWhile":
        if (hasEffect(s.e)) bad(s.e, "条件式に副作用");
        break;
      case "for":
        if (s.e && hasEffect(s.e)) bad(s.e, "条件式に副作用");
        break;
      case "return":
        if (s.e && hasEffect(s.e)) bad(s.e, "return の式に副作用");
        break;
    }
  };
  const walk = (ss: Stmt[]) => {
    for (const s of ss) {
      check(s);
      switch (s.k) {
        case "if":
          walk(s.thn), walk(s.els);
          break;
        case "while":
        case "doWhile":
          walk(s.body);
          break;
        case "for":
          walk([...(s.init ? [s.init] : []), ...s.body, ...(s.update ? [s.update] : [])]);
          break;
        case "try":
          walk(s.ok), s.catches.forEach((k) => walk(k.body));
          break;
        case "block":
          walk(s.body);
          break;
      }
    }
  };
  walk(stmts);
  return out;
}
