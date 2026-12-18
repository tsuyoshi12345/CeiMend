import type { Expr, KeptMark, Stmt } from "./surface.ts";
import { flattenStmts, showExpr, subExprs } from "./surface.ts";
import type { Built } from "./cfg.ts";
import type { AccessPath, Assumptions, LibResolver, NodeId, Role, Seg } from "./types.ts";
import { ANY_STORAGE, addPath, anySeg, constant, field, loc, samePath } from "./types.ts";

export interface AnnCtx {
  stateVars: Set<string>;
  internals: Set<string>;
  assumptions: Assumptions;
  created?: Set<number>;
  summarizedNew?: Expr;
  lib?: LibResolver;
  quiet?: Set<number>;
}

export function quietKept(e: Expr, ctx: AnnCtx): boolean {
  if (e.k !== "call" || e.callee.k !== "external" || !e.callee.kept || !ctx.quiet) return false;
  const q = ctx.quiet;
  return e.callee.kept.ids.length > 0 && e.callee.kept.ids.every((id) => q.has(id));
}

const ASM_STORE_WRITE = ["sstore", "tstore", "delegatecall", "callcode", "call", "create", "create2", "selfdestruct", "suicide"];
const ASM_STORE_READ = ["sload", "tload"];
const wordRe = (ws: string[]) => new RegExp(`(?<![A-Za-z0-9_$])(?:${ws.join("|")})(?![A-Za-z0-9_$])`);
const ASM_WRITE_RE = wordRe(ASM_STORE_WRITE);
const ASM_READ_RE = wordRe(ASM_STORE_READ);

export function asmStorage(code: string): { writes: boolean; reads: boolean } {
  return { writes: ASM_WRITE_RE.test(code), reads: ASM_READ_RE.test(code) };
}

export const INTERACTIONS_WIDE = [
  "call",
  "delegatecall",
  "callcode",
  "send",
  "transfer",
  "external",
  "new",
  "selfdestruct",
];
export const INTERACTIONS_NARROW = ["call", "delegatecall", "callcode", "external", "new"];

const segOf = (e: Expr): Seg => (e.k === "lit" ? constant(String(e.v)) : anySeg);

export type Aliases = Map<string, AccessPath[]>;

const extend = (b: AccessPath, s: Seg): AccessPath =>
  b.space === "storage" && b.base === "*" ? b : { ...b, path: [...b.path, s] };

export function pathsOf(e: Expr, ctx: AnnCtx, aliases: Aliases): AccessPath[] {
  switch (e.k) {
    case "id": {
      const a = aliases.get(e.x);
      if (a) return a;
      return [{ space: ctx.stateVars.has(e.x) && !e.loc ? "storage" : "local", base: e.x, path: [] }];
    }
    case "member":
      if (e.bal) return [loc("balance", e.base.k === "id" && e.base.x === "this" ? "this" : "*")];
      return pathsOf(e.base, ctx, aliases).map((b) => extend(b, field(e.f)));
    case "index":
      return pathsOf(e.base, ctx, aliases).map((b) => extend(b, segOf(e.idx)));
    default:
      return [];
  }
}

export function pathOf(e: Expr, ctx: AnnCtx, aliases: Aliases): AccessPath | null {
  const ps = pathsOf(e, ctx, aliases);
  return ps.length === 0 ? null : ps.reduce(joinPath);
}

function joinPath(a: AccessPath, b: AccessPath): AccessPath {
  if (a.space !== b.space || a.base !== b.base) return a.space === "storage" && b.space === "storage" ? ANY_STORAGE : { ...a, base: "*", path: [] };
  const path: Seg[] = [];
  for (let i = 0; i < Math.min(a.path.length, b.path.length); i++) {
    const x = a.path[i]!;
    const y = b.path[i]!;
    if (x.k === y.k && (x.k === "any" || (x.k === "field" ? x.f === (y as typeof x).f : x.v === (y as typeof x).v))) path.push(x);
    else if (x.k !== "field" && y.k !== "field") path.push(anySeg);
    else break;
  }
  return { ...a, path };
}

export function readsOf(e: Expr, ctx: AnnCtx, aliases: Aliases): AccessPath[] {
  let out: AccessPath[] = [];
  const walk = (e: Expr) => {
    switch (e.k) {
      case "lit":
        return;
      case "id":
      case "member":
      case "index": {
        for (const p of pathsOf(e, ctx, aliases)) out = addPath(out, p);
        if (e.k === "index") walk(e.idx);
        if (e.k === "member" && e.bal && !(e.base.k === "id" && e.base.x === "this")) walk(e.base);
        if (e.k === "member" || e.k === "index") {
          if (e.base.k !== "id" && e.base.k !== "member" && e.base.k !== "index") walk(e.base);
        }
        return;
      }
      case "bin":
        walk(e.l), walk(e.r);
        return;
      case "un":
        walk(e.sub);
        return;
      case "cond":
        walk(e.c), walk(e.t), walk(e.f);
        return;
      case "assign":
        if (e.op !== "=") walk(e.lhs);
        else if (e.lhs.k === "index") walk(e.lhs.idx);
        walk(e.rhs);
        return;
      case "call": {
        if (e.callee.k === "low" || e.callee.k === "external") walk(e.callee.recv);
        if (e.callee.k === "builtin" && e.callee.recv) {
          if (e.callee.name === "push" || e.callee.name === "pop") {
            const r = e.callee.recv;
            for (const p of pathsOf(r, ctx, aliases)) out = addPath(out, extend(p, field("length")));
            if (r.k === "index") walk(r.idx);
            if ((r.k === "member" || r.k === "index") && r.base.k !== "id" && r.base.k !== "member" && r.base.k !== "index") walk(r.base);
          } else walk(e.callee.recv);
        }
        e.args.forEach(walk);
        if (e.value) walk(e.value);
        if (isInteraction(e, ctx) && ctx.assumptions.externalEffect === "all-storage") {
          out = addPath(out, ANY_STORAGE);
        }
        return;
      }
    }
  };
  walk(e);
  return out;
}

export function writesOf(e: Expr, ctx: AnnCtx, aliases: Aliases): AccessPath[] {
  let out: AccessPath[] = [];
  const put = (ps: AccessPath[]) => {
    for (const p of ps) out = addPath(out, p);
  };
  const withElems = (ps: AccessPath[]): AccessPath[] =>
    ps.flatMap((p) => {
      const last = p.path.at(-1);
      return last?.k === "field" && last.f === "length" ? [p, { ...p, path: [...p.path.slice(0, -1), anySeg] }] : [p];
    });
  const walk = (e: Expr) => {
    switch (e.k) {
      case "assign":
        put(withElems(pathsOf(e.lhs, ctx, aliases)));
        walk(e.rhs);
        return;
      case "un":
        if (e.op === "++" || e.op === "--" || e.op === "delete") put(withElems(pathsOf(e.sub, ctx, aliases)));
        walk(e.sub);
        return;
      case "call": {
        if (e.callee.k === "builtin" && (e.callee.name === "push" || e.callee.name === "pop") && e.callee.recv) {
          const ps = pathsOf(e.callee.recv, ctx, aliases);
          put(ps.map((p) => extend(p, anySeg)));
          put(ps.map((p) => extend(p, field("length"))));
        }
        if (isInteraction(e, ctx) && ctx.assumptions.externalEffect === "all-storage") {
          put([ANY_STORAGE]);
        }
        if (e.callee.k === "low" || e.callee.k === "external") walk(e.callee.recv);
        e.args.forEach(walk);
        if (e.value) walk(e.value);
        return;
      }
      case "bin":
        walk(e.l), walk(e.r);
        return;
      case "cond":
        walk(e.c), walk(e.t), walk(e.f);
        return;
      case "index":
        walk(e.idx);
        return;
      default:
        return;
    }
  };
  walk(e);
  return out;
}

const storageOnly = (ps: AccessPath[]): AccessPath[] => ps.filter((p) => p.space === "storage");

export function isInteraction(e: Expr, ctx: AnnCtx): boolean {
  if (e.k !== "call") return false;
  const I = ctx.assumptions.interactions;
  switch (e.callee.k) {
    case "low":
      return I.includes(e.callee.name);
    case "external":
      return I.includes("external") && !e.callee.staticCall && !quietKept(e, ctx);
    case "new":
      return I.includes("new") && ctx.summarizedNew !== e;
    case "builtin":
      return e.callee.name === "selfdestruct" && I.includes("selfdestruct");
    case "internal":
      return false;
  }
}

const anyExpr = (s: Stmt): Expr[] => {
  switch (s.k) {
    case "let":
      return s.e ? [s.e] : [];
    case "expr":
    case "require":
    case "if":
    case "while":
    case "doWhile":
    case "try":
      return [s.e];
    case "for":
      return s.e ? [s.e] : [];
    case "return":
      return s.e ? [s.e] : [];
    case "emit":
      return s.args;
    default:
      return [];
  }
};

const hasInteraction = (e: Expr, ctx: AnnCtx): boolean => {
  if (isInteraction(e, ctx)) return true;
  switch (e.k) {
    case "bin":
      return hasInteraction(e.l, ctx) || hasInteraction(e.r, ctx);
    case "un":
      return hasInteraction(e.sub, ctx);
    case "cond":
      return hasInteraction(e.c, ctx) || hasInteraction(e.t, ctx) || hasInteraction(e.f, ctx);
    case "assign":
      return hasInteraction(e.lhs, ctx) || hasInteraction(e.rhs, ctx);
    case "index":
      return hasInteraction(e.base, ctx) || hasInteraction(e.idx, ctx);
    case "member":
      return hasInteraction(e.base, ctx);
    case "call":
      return (
        ((e.callee.k === "low" || e.callee.k === "external") && hasInteraction(e.callee.recv, ctx)) ||
        e.args.some((a) => hasInteraction(a, ctx)) ||
        (e.value !== undefined && hasInteraction(e.value, ctx))
      );
    default:
      return false;
  }
};

const rebindOf = (s: Stmt, ptrs: Set<string>): { x: string; rhs: Expr } | null =>
  s.k === "expr" && s.e.k === "assign" && s.e.op === "=" && s.e.lhs.k === "id" && ptrs.has(s.e.lhs.x)
    ? { x: s.e.lhs.x, rhs: s.e.rhs }
    : null;

const bindingOf = (s: Stmt, ptrs: Set<string>): { x: string; e: Expr | undefined } | null => {
  if (s.k === "let" && s.ptr) return { x: s.x, e: s.e };
  const r = rebindOf(s, ptrs);
  return r && { x: r.x, e: r.rhs };
};

const sameAliases = (a: Aliases, b: Aliases): boolean =>
  a.size === b.size && [...a].every(([x, ps]) => {
    const qs = b.get(x);
    return !!qs && qs.length === ps.length && ps.every((p) => qs.some((q) => samePath(p, q)));
  });

export function annotate(
  built: Built,
  ctx: AnnCtx,
  body: Stmt[],
): { errata: { node: string; what: string }[] } {
  const errata: { node: string; what: string }[] = [];
  const note = (node: string, what: string) => {
    if (!errata.some((x) => x.node === node && x.what === what)) errata.push({ node, what });
  };

  const stmts = flattenStmts(body);
  const ptrs = new Set(stmts.flatMap((s) => (s.k === "let" && s.ptr ? [s.x] : [])));
  const loose = new Set<string>();
  for (const s of stmts) {
    const b = bindingOf(s, ptrs);
    if (b && (s.k !== "let" || !b.e)) loose.add(b.x);
  }
  const bindOf = (e: Expr | undefined, al: Aliases, node: string): AccessPath[] => {
    if (!e) return [ANY_STORAGE];
    const ps = pathsOf(e, ctx, al);
    if (ps.length > 0 && ps.every((p) => p.space === "storage")) return ps;
    note(node, "storage ポインタの束縛の右辺が storage に解決できない（⊤ に倒した）");
    return [ANY_STORAGE];
  };
  const withTop = (al: Aliases): Aliases => {
    const out = new Map(al);
    for (const x of ptrs) if (!out.has(x)) out.set(x, [ANY_STORAGE]);
    return out;
  };

  const preds: Record<NodeId, NodeId[]> = {};
  for (const [a, bs] of Object.entries(built.succ)) for (const b of bs) (preds[b] ??= []).push(a);
  const IN = new Map<NodeId, Aliases>();
  const OUT = new Map<NodeId, Aliases>();
  const genOf = (id: NodeId) => {
    const o = built.origin.get(id);
    return o && o.part !== "cond" ? bindingOf(o.stmt, ptrs) : null;
  };
  let changed = true;
  for (let round = 0; changed; round++) {
    changed = false;
    for (const n of built.nodes) {
      const inn: Aliases = new Map();
      for (const p of preds[n.id] ?? []) {
        for (const [x, ps] of OUT.get(p) ?? []) {
          let cur = inn.get(x) ?? [];
          for (const q of ps) cur = addPath(cur, q);
          inn.set(x, cur);
        }
      }
      const b = genOf(n.id);
      const out: Aliases = new Map(inn);
      if (b) out.set(b.x, bindOf(b.e, withTop(inn), n.id));
      if (round > 64) for (const x of loose) out.set(x, [ANY_STORAGE]);
      if (!sameAliases(inn, IN.get(n.id) ?? new Map()) || !sameAliases(out, OUT.get(n.id) ?? new Map())) changed = true;
      IN.set(n.id, inn);
      OUT.set(n.id, out);
    }
  }
  const aliasAt = (id: NodeId): Aliases => withTop(IN.get(id) ?? new Map());

  for (const n of built.nodes) {
    const o = built.origin.get(n.id);
    if (!o) continue;
    const s = o.stmt;
    const aliases = aliasAt(n.id);

    const rb = o.part !== "cond" ? rebindOf(s, ptrs) : null;
    const exprs = rb ? [rb.rhs] : anyExpr(s);

    const calls = exprs.flatMap(collectCalls);
    const news = calls.filter((e) => e.callee.k === "new" && e.callee.id !== undefined && ctx.created?.has(e.callee.id));
    const nctx = news.length === 1 && !calls.some((e) => e.callee.k === "internal") ? { ...ctx, summarizedNew: news[0]! } : ctx;
    let reads: AccessPath[] = [];
    let writes: AccessPath[] = [];
    for (const e of exprs) {
      for (const p of readsOf(e, nctx, aliases)) reads = addPath(reads, p);
      for (const p of writesOf(e, nctx, aliases)) writes = addPath(writes, p);
    }
    if (s.k === "let" && !s.ptr && (s.e || s.scoped)) {
      writes = addPath(writes, { space: "local", base: s.x, path: [] });
    }
    const bnd = o.part !== "cond" ? bindingOf(s, ptrs) : null;
    if (bnd && loose.has(bnd.x)) writes = addPath(writes, { space: "local", base: bnd.x, path: [] });
    for (const e of exprs) {
      for (const x of subExprs(e)) {
        if (x.k === "id" && loose.has(x.x)) reads = addPath(reads, { space: "local", base: x.x, path: [] });
      }
    }
    if (s.k === "asm") {
      if (nctx.assumptions.inlineAsm === "opaque-write") {
        const st = asmStorage(s.code);
        if (st.writes) writes = addPath(writes, ANY_STORAGE);
        if (st.writes || st.reads) reads = addPath(reads, ANY_STORAGE);
      }
      errata.push({ node: n.id, what: "インラインアセンブリ（構造を持たない頂点）" });
    }

    const roles = new Set<Role>();
    const interaction = exprs.some((e) => hasInteraction(e, nctx));
    if (interaction) roles.add("Interaction");
    if (storageOnly(writes).length > 0) roles.add("Effect");
    const check = nctx.assumptions.check;
    if (check !== "O5") {
      if (s.k === "require" || s.k === "revert") roles.add("Check");
      if (
        check === "O2" &&
        s.k === "expr" &&
        s.e.k === "assign" &&
        readsOf(s.e.rhs, nctx, aliases).some((p) => p.space === "storage")
      ) {
        roles.add("Check");
      }
    }
    if (roles.size === 0) roles.add("Normal");

    const created = nctx.summarizedNew;
    if (created?.k === "call" && created.callee.k === "new") n.creates = { id: created.callee.id!, name: created.callee.name };
    const unc = calls.filter((e) => quietKept(e, nctx));
    if (unc.length > 0)
      n.uncounted = unc.map((e) => {
        const k = (e.callee as { kept: KeptMark; name: string }).kept;
        return { v: k.v, name: (e.callee as { name: string }).name, contracts: k.names, ...(k.at ? { at: k.at } : {}), news: k.news };
      });
    const call = calls.find((e) => e.callee.k === "internal");
    if (call && call.callee.k === "internal") {
      const bind = call.args.map((a) => pathOf(a, nctx, aliases));
      const lib = nctx.internals.has(call.callee.name) ? undefined : nctx.lib?.(call.callee.name);
      if (typeof lib === "string") note(n.id, `ライブラリの呼び出し ${call.callee.name} を解決しない（${lib}）。未解決の内部呼び出しとして扱う`);
      n.callee = {
        name: call.callee.name,
        args: bind.filter((p): p is AccessPath => !!p),
        bind,
        ...(call.argLoc ? { argLoc: call.argLoc } : {}),
        ...(nctx.internals.has(call.callee.name) || (lib !== undefined && typeof lib !== "string") ? {} : { unresolved: true }),
      };
    } else {
      const ext = calls.find((e) => isInteraction(e, nctx));
      if (ext) {
        n.callee = {
          name: showExpr(ext).split("(")[0] ?? "?",
          args: ext.args.map((a) => pathOf(a, nctx, aliases)).filter((p): p is AccessPath => !!p),
          unresolved: true,
        };
      }
    }

    n.reads = reads;
    n.writes = writes;
    n.roles = roles;
    const plus = plusOf(s, exprs, nctx);
    if (plus.reads.length + plus.writes.length > 0) n.plus = plus;
    if (sendOnlyOf(exprs)) n.sendOnly = true;
    if (roles.has("Interaction") && roles.has("Effect")) {
      n.invBreak = true;
      errata.push({
        node: n.id,
        what: `INV 破れ: 1 頂点に Interaction と Effect が同居（${n.code}）`,
      });
    }
  }
  return { errata };
}

const EXIT = loc("exit");
const HALT = loc("halt");
const RETURNDATA = loc("returndata");
const GAS_LEFT = loc("gas", "gasleft");
const GAS_CALL = loc("gas", "call");
const OUT_CALL = loc("out", "call");
const OUT_EMIT = loc("out", "emit");
const BAL_THIS = loc("balance", "this");

const zeroLit = (e: Expr | undefined) => e !== undefined && e.k === "lit" && (e.v === 0 || e.v === "0");

function sendOnlyOf(exprs: Expr[]): boolean {
  let sends = 0;
  let other = false;
  const visit = (e: Expr): void => {
    switch (e.k) {
      case "index":
        visit(e.base), visit(e.idx);
        return;
      case "member":
        visit(e.base);
        return;
      case "bin":
        visit(e.l), visit(e.r);
        return;
      case "un":
        visit(e.sub);
        return;
      case "cond":
        visit(e.c), visit(e.t), visit(e.f);
        return;
      case "assign":
        visit(e.lhs), visit(e.rhs);
        return;
      case "call": {
        const c = e.callee;
        if (c.k === "low") {
          const plain = c.name === "send" || c.name === "transfer" || (c.name === "call" && e.value !== undefined && (e.args.length === 0 || (e.args.length === 1 && e.args[0]!.k === "lit" && e.args[0]!.v === "")));
          if (plain) sends++;
          else other = true;
          visit(c.recv);
        } else if (c.k === "external" || c.k === "new") other = true;
        else if (c.k === "builtin" && (c.name === "selfdestruct" || c.name === "staticcall")) other = true;
        else if (c.k === "builtin" && c.recv) visit(c.recv);
        e.args.forEach(visit);
        if (e.value) visit(e.value);
        return;
      }
      default:
        return;
    }
  };
  exprs.forEach(visit);
  return sends > 0 && !other;
}

export function plusOf(s: Stmt, exprs: Expr[], ctx: AnnCtx): { reads: AccessPath[]; writes: AccessPath[] } {
  let reads: AccessPath[] = [];
  let writes: AccessPath[] = [];
  const r = (p: AccessPath) => (reads = addPath(reads, p));
  const w = (p: AccessPath) => (writes = addPath(writes, p));
  const walk = (e: Expr): void => {
    switch (e.k) {
      case "lit":
      case "id":
        return;
      case "index":
        if (e.chk) w(EXIT);
        walk(e.base), walk(e.idx);
        return;
      case "member":
        walk(e.base);
        return;
      case "bin":
        if (e.chk) w(EXIT);
        walk(e.l), walk(e.r);
        return;
      case "un":
        if (e.chk) w(EXIT);
        walk(e.sub);
        return;
      case "cond":
        walk(e.c), walk(e.t), walk(e.f);
        return;
      case "assign":
        if (e.chk) w(EXIT);
        walk(e.lhs), walk(e.rhs);
        return;
      case "call": {
        const c = e.callee;
        if (c.k === "low" || c.k === "external" || c.k === "new") {
          w(RETURNDATA);
          w(OUT_CALL);
          r(GAS_CALL);
          if (c.k !== "low" || c.name === "transfer") w(EXIT);
          const amount = c.k === "low" && (c.name === "send" || c.name === "transfer") ? e.args[0] : e.value;
          if (amount !== undefined && !zeroLit(amount)) {
            r(BAL_THIS);
            w(BAL_THIS);
          }
          if (c.k !== "new") walk(c.recv);
          if (c.k === "external" && c.kept && quietKept(e, ctx)) {
            const at: AccessPath = { space: "callee", base: c.kept.v, path: [] };
            r(at);
            if (!c.kept.view) w(at);
          }
        } else if (c.k === "builtin") {
          if (c.name === "selfdestruct") {
            r(BAL_THIS);
            w(BAL_THIS);
            w(OUT_CALL);
            w(HALT);
          } else if (c.name === "staticcall") {
            w(RETURNDATA);
            w(OUT_CALL);
            r(GAS_CALL);
          } else if (c.name === "gasleft") {
            r(GAS_LEFT);
          } else if (c.name === "abi.decode" || c.name === "pop") {
            w(EXIT);
          }
          if (c.recv) walk(c.recv);
        }
        e.args.forEach(walk);
        if (e.value) walk(e.value);
        return;
      }
    }
  };
  exprs.forEach(walk);
  switch (s.k) {
    case "require":
    case "revert":
      w(EXIT);
      break;
    case "return":
    case "break":
    case "continue":
      w(HALT);
      break;
    case "emit":
      w(OUT_EMIT);
      break;
    case "asm":
      for (const p of [loc("balance", "*"), loc("transient", "*"), RETURNDATA]) r(p), w(p);
      for (const p of [OUT_CALL, EXIT, HALT]) w(p);
      if (/\bgas\s*\(\s*\)/.test(s.code)) r(GAS_LEFT);
      break;
  }
  return { reads, writes };
}

function collectCalls(e: Expr): (Expr & { k: "call" })[] {
  const out: (Expr & { k: "call" })[] = [];
  const walk = (e: Expr) => {
    switch (e.k) {
      case "call":
        out.push(e);
        if (e.callee.k === "low" || e.callee.k === "external") walk(e.callee.recv);
        e.args.forEach(walk);
        if (e.value) walk(e.value);
        return;
      case "bin":
        walk(e.l), walk(e.r);
        return;
      case "un":
        walk(e.sub);
        return;
      case "cond":
        walk(e.c), walk(e.t), walk(e.f);
        return;
      case "assign":
        walk(e.lhs), walk(e.rhs);
        return;
      case "index":
        walk(e.base), walk(e.idx);
        return;
      case "member":
        walk(e.base);
        return;
      default:
        return;
    }
  };
  walk(e);
  return out;
}
