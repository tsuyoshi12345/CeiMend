import type { Compiled } from "../frontend/solc.ts";
import { runStandardJson } from "../frontend/solc.ts";
import type { SolNode } from "../frontend/solc_ast.ts";

export type N = SolNode & Record<string, any>;
const isN = (x: unknown): x is N => typeof x === "object" && x !== null && typeof (x as { nodeType?: unknown }).nodeType === "string";
export function walk(n: unknown, f: (n: N, p: N | null) => void, p: N | null = null): void {
  if (Array.isArray(n)) {
    for (const x of n) walk(x, f, p);
    return;
  }
  if (!isN(n)) return;
  f(n, p);
  for (const k of Object.keys(n)) {
    if (k === "typeDescriptions") continue;
    const v = (n as Record<string, unknown>)[k];
    if (v && typeof v === "object") walk(v, f, n);
  }
}
export const rng = (src: string) => {
  const [s, l, f] = src.split(":").map(Number) as [number, number, number];
  return { s, e: s + l, f };
};
export const kindOf = (fd: N): string => fd.kind ?? (fd.isConstructor ? "constructor" : fd.name === "" ? "fallback" : "function");
const vis = (fd: N): string => fd.visibility ?? "public";
const ptypes = (fd: N) => ((fd.parameters?.parameters ?? []) as N[]).map((p) => String(p.typeDescriptions?.typeString ?? "?").replace(/ (memory|storage|calldata)( pointer| ref)?/g, ""));
export const sigOf = (fd: N) => `${fd.name}(${ptypes(fd).join(",")})`;
const isEntryFn = (m: N) => {
  const k = kindOf(m);
  return (k === "function" && (vis(m) === "public" || vis(m) === "external")) || k === "fallback" || k === "receive";
};

export type EntryKey = string;
export const entryKey = (fd: N): EntryKey => (kindOf(fd) === "function" ? sigOf(fd) : kindOf(fd));

export interface Info {
  units: { name: string; text: Buffer; idx: number; ast: N }[];
  byId: Map<number, N>;
  owner: Map<number, N>;
}
export function index(c: Compiled): Info {
  const units = c.sources.map((s) => ({ name: s.name, text: s.content, idx: s.fileIndex, ast: s.ast as N }));
  const byId = new Map<number, N>();
  const owner = new Map<number, N>();
  for (const u of units) walk(u.ast, (n) => byId.set(n.id, n));
  for (const u of units) for (const cd of (u.ast.nodes as N[]).filter((n) => n.nodeType === "ContractDefinition")) for (const m of cd.nodes as N[]) owner.set(m.id, cd);
  return { units, byId, owner };
}
function target(I: Info, key: string): N {
  const i = key.lastIndexOf(":");
  const unit = key.slice(0, i), name = key.slice(i + 1);
  const u = I.units.find((x) => x.name === unit);
  const cd = (u?.ast.nodes as N[] | undefined)?.find((n) => n.nodeType === "ContractDefinition" && n.name === name);
  if (!cd) throw new Error(`契約が無い: ${key}`);
  return cd;
}
const linOf = (I: Info, cd: N): N[] => (cd.linearizedBaseContracts as number[]).map((id) => I.byId.get(id)!).filter(Boolean);

export function linNames(c: Compiled, contract: string): string[] {
  const I = index(c);
  return linOf(I, target(I, contract)).map((b) => String(b.name));
}

export type ClosedMode = "calldata" | "drop" | "none";

function hasDynArray(I: Info, tn: N | undefined, seen = new Set<number>()): boolean {
  if (!tn) return false;
  if (tn.nodeType === "ArrayTypeName") return !tn.length || hasDynArray(I, tn.baseType as N, seen);
  if (tn.nodeType === "UserDefinedTypeName") {
    const rd = tn.referencedDeclaration as number;
    const d = I.byId.get(rd);
    if (d?.nodeType === "StructDefinition" && !seen.has(rd)) {
      seen.add(rd);
      return ((d.members ?? []) as N[]).some((m) => hasDynArray(I, m.typeName as N, seen));
    }
  }
  return false;
}

export function unitAbiV2(c: Compiled, I: Info, cd: N): boolean {
  const unit = I.units.find((u) => (u.ast.nodes as N[]).some((x) => x.id === cd.id));
  const prag = ((unit?.ast.nodes ?? []) as N[]).filter((x) => x.nodeType === "PragmaDirective").map((x) => ((x.literals ?? []) as string[]).join(" "));
  const [maj, min] = c.solc.version;
  if (maj > 0 || min >= 8) return !prag.includes("abicoder v1");
  return prag.includes("abicoder v2") || prag.includes("experimental ABIEncoderV2");
}

function closedOf(I: Info, cd: N, keep: EntryKey): N[] {
  const out: N[] = [];
  for (const b of linOf(I, cd)) for (const m of b.nodes as N[]) if (m.nodeType === "FunctionDefinition" && m.body && isEntryFn(m) && entryKey(m) !== keep) out.push(m);
  return out;
}

function closedArgTargets(c: Compiled, I: Info, cd: N, keep: EntryKey): N[] {
  if (!unitAbiV2(c, I, cd)) return [];
  return closedOf(I, cd, keep).filter((m) => ((m.parameters?.parameters ?? []) as N[]).some((p) => hasDynArray(I, p.typeName as N)));
}

export function closedArgFns(c: Compiled, contract: string, keep: EntryKey): string[] {
  const I = index(c);
  return closedArgTargets(c, I, target(I, contract), keep).map((m) => `${I.owner.get(m.id)?.name}.${entryKey(m)}`);
}

export function entriesOf(c: Compiled, contract: string): Map<EntryKey, N> {
  const I = index(c);
  const out = new Map<EntryKey, N>();
  for (const b of linOf(I, target(I, contract))) {
    for (const m of b.nodes as N[]) {
      if (m.nodeType !== "FunctionDefinition" || !m.body || !isEntryFn(m)) continue;
      const k = entryKey(m);
      if (!out.has(k)) out.set(k, m);
    }
  }
  return out;
}

export function internalRef(I: Info, n: N): N | null {
  const rd = n.referencedDeclaration;
  if (typeof rd !== "number") return null;
  const fd = I.byId.get(rd);
  if (!fd || fd.nodeType !== "FunctionDefinition") return null;
  const own = I.owner.get(fd.id);
  if (own?.contractKind === "library") return vis(fd) === "internal" || vis(fd) === "private" ? fd : null;
  if (n.nodeType === "Identifier") return fd;
  if (n.nodeType !== "MemberAccess") return null;
  const ex = n.expression as N | undefined;
  const bt = String(ex?.typeDescriptions?.typeString ?? "");
  return (ex?.nodeType === "Identifier" && ex.name === "super") || bt.startsWith("type(contract ") ? fd : null;
}

export interface Reach {
  reach: Map<EntryKey, Set<number>>;
  changed: EntryKey[];
  reaches: Map<EntryKey, string[]>;
  ctor: string[];
}

export function reachOf(c: Compiled, contract: string, repaired: Set<string>): Reach {
  const I = index(c);
  const cd = target(I, contract);
  const lin = linOf(I, cd);
  const linIds = new Set(lin.map((b) => b.id));
  const group = (fd: N): N[] => {
    const own = I.owner.get(fd.id);
    if (!own || !linIds.has(own.id) || kindOf(fd) !== "function") return [fd];
    const s = sigOf(fd);
    return lin.flatMap((b) => (b.nodes as N[]).filter((m) => m.nodeType === "FunctionDefinition" && kindOf(m) === "function" && sigOf(m) === s));
  };
  const edges = (node: N): N[] => {
    const out: N[] = [];
    const scan = (x: unknown) =>
      walk(x, (n) => {
        const fd = internalRef(I, n);
        if (fd) out.push(...group(fd));
      });
    if (node.nodeType === "FunctionDefinition") {
      scan(node.body);
      for (const mi of (node.modifiers ?? []) as N[]) {
        scan(mi.arguments);
        const md = I.byId.get(mi.modifierName?.referencedDeclaration);
        if (md?.nodeType === "ModifierDefinition") out.push(md);
        if (md?.nodeType === "ContractDefinition") for (const m of md.nodes as N[]) if (m.nodeType === "FunctionDefinition" && kindOf(m) === "constructor") out.push(m);
      }
    } else if (node.nodeType === "ModifierDefinition") scan(node.body);
    else scan(node);
    return out;
  };
  const close = (starts: N[]): Set<number> => {
    const seen = new Set<number>();
    const q = [...starts];
    while (q.length) {
      const n = q.shift()!;
      if (seen.has(n.id)) continue;
      seen.add(n.id);
      q.push(...edges(n));
    }
    return seen;
  };
  const isRepaired = (id: number) => {
    const n = I.byId.get(id);
    if (n?.nodeType !== "FunctionDefinition") return null;
    const own = I.owner.get(id);
    if (!own || !linIds.has(own.id)) return null;
    const nm = kindOf(n) === "function" ? String(n.name) : kindOf(n);
    return repaired.has(nm) ? `${cd.name}.${nm}` : null;
  };
  const hits = (ids: Set<number>) => [...new Set([...ids].map(isRepaired).filter((x): x is string => x !== null))].sort();
  const reach = new Map<EntryKey, Set<number>>();
  const reaches = new Map<EntryKey, string[]>();
  const changed: EntryKey[] = [];
  for (const [k, fd] of entriesOf(c, contract)) {
    const ids = close([fd]);
    reach.set(k, ids);
    const h = hits(ids);
    reaches.set(k, h);
    if (h.length > 0) changed.push(k);
  }
  const ctorStarts: N[] = [];
  for (const b of lin) {
    for (const m of b.nodes as N[]) {
      if (m.nodeType === "FunctionDefinition" && kindOf(m) === "constructor") ctorStarts.push(m);
      if (m.nodeType === "VariableDeclaration" && m.value) ctorStarts.push(m.value as N);
    }
    for (const bc of (b.baseContracts ?? []) as N[]) if (bc.arguments) ctorStarts.push(...(bc.arguments as N[]));
  }
  return { reach, changed, reaches, ctor: hits(close(ctorStarts)) };
}

export interface SelfSite {
  unit: string;
  line: number;
  what: string;
}
const SELF_LOW = new Set(["delegatecall", "staticcall", "callcode"]);

export function selfCallSites(c: Compiled, src?: Compiled): Map<number, SelfSite[]> {
  const scan = (cc: Compiled) => {
    const I = index(cc);
    const out = new Map<string, { id: number; name: string; sites: SelfSite[] }>();
    for (const u of I.units) {
      const lineOf = (pos: number) => u.text.subarray(0, pos).toString("utf8").split("\n").length;
      const text = (n: N) => {
        const { s, e } = rng(String(n.src));
        return u.text.subarray(s, e).toString("utf8");
      };
      for (const cd of (u.ast.nodes as N[]).filter((n) => n.nodeType === "ContractDefinition")) {
        let order = 0;
        for (const d of cd.nodes as N[]) {
          if (d.nodeType !== "FunctionDefinition" && d.nodeType !== "ModifierDefinition") continue;
          const found: { pos: number; site: SelfSite }[] = [];
          walk(d, (n) => {
            if (n.nodeType !== "FunctionCall" || n.kind !== "functionCall") return;
            let e = n.expression as N;
            for (;;) {
              const ex = e.expression as N | undefined;
              if (e.nodeType === "FunctionCall" && ex?.nodeType === "MemberAccess" && ["value", "gas"].includes(String(ex.memberName))) e = ex.expression as N;
              else if (e.nodeType === "FunctionCallOptions") e = e.expression as N;
              else break;
            }
            if (e.nodeType !== "MemberAccess") return;
            const base = e.expression as N;
            const mem = String(e.memberName);
            const bts = String(base.typeDescriptions?.typeString ?? "");
            const decl = typeof e.referencedDeclaration === "number" ? I.byId.get(e.referencedDeclaration) : undefined;
            let what: string | null = null;
            if (!decl && (bts.startsWith("address") || bts.startsWith("contract ")) && SELF_LOW.has(mem)) what = `低位の ${mem}（${text(e)}）`;
            else if (decl && bts.startsWith("contract ") && base.nodeType === "Identifier" && base.name === "this") what = `this.f()（${text(n)}）`;
            if (what) {
              const pos = rng(String(n.src)).s;
              found.push({ pos, site: { unit: u.name, line: lineOf(pos), what } });
            }
          });
          found.sort((a, b) => a.pos - b.pos);
          out.set(`${u.name}\0${cd.name}\0${order++}`, { id: d.id, name: String(d.name), sites: found.map((x) => x.site) });
        }
      }
    }
    return out;
  };
  const mine = scan(c);
  const theirs = src ? scan(src) : null;
  const res = new Map<number, SelfSite[]>();
  for (const [k, v] of mine) {
    if (v.sites.length === 0) continue;
    const t = theirs?.get(k);
    res.set(v.id, t && t.name === v.name && t.sites.length === v.sites.length ? t.sites : v.sites);
  }
  return res;
}

const OWN_ASM = /\b(codesize|codecopy)\s*\(|\bextcode(size|hash|copy)\s*\(\s*(address\s*\(\s*\)|this\b)/;
const CODE_OPS = /\b(codesize|codecopy|extcodesize|extcodehash|extcodecopy)\s*\(/g;
const YUL_CODE_OPS = /^(codesize|codecopy|extcode(size|hash|copy))$/;

function zeroOnlyRead(I: Info, parents: Map<number, N>, n: N): boolean {
  let v: string;
  let lhsSrc: string | null = null;
  if (typeof n.operations === "string") {
    const ops = n.operations.replace(/\s+/g, " ");
    if ((ops.match(CODE_OPS) ?? []).length !== 1) return false;
    const m = /(?:^|[^A-Za-z0-9_$])([A-Za-z_$][A-Za-z0-9_$]*) := extcodesize\( ?address\( ?\) ?\)/.exec(ops);
    if (!m) return false;
    v = m[1]!;
    const word = new RegExp(`(^|[^A-Za-z0-9_$])${v.replace(/\$/g, "\\$")}(?![A-Za-z0-9_$])`, "g");
    if ((ops.match(word) ?? []).length !== 1) return false;
  } else {
    const reads: N[] = [];
    const asg = new Map<N, N>();
    walk(n.AST, (y, p) => {
      if (y.nodeType === "YulFunctionCall" && YUL_CODE_OPS.test(String(y.functionName?.name ?? ""))) {
        reads.push(y);
        if (p?.nodeType === "YulAssignment" && p.value === y) asg.set(y, p);
      }
    });
    if (reads.length !== 1 || reads[0]!.functionName?.name !== "extcodesize") return false;
    const a0 = (reads[0]!.arguments ?? [])[0] as N | undefined;
    if (a0?.nodeType !== "YulFunctionCall" || a0.functionName?.name !== "address" || (a0.arguments ?? []).length !== 0) return false;
    const asn = asg.get(reads[0]!);
    const names = (asn?.variableNames ?? []) as N[];
    if (names.length !== 1) return false;
    v = String(names[0]!.name);
    lhsSrc = String(names[0]!.src);
    let uses = 0;
    walk(n.AST, (y) => {
      if (y.nodeType === "YulIdentifier" && y.name === v) uses++;
    });
    if (uses !== 1) return false;
  }
  let declId: number | null = null;
  for (const r of (n.externalReferences ?? []) as Record<string, any>[]) {
    if (typeof r.declaration === "number") {
      if (r.src === lhsSrc) declId = r.declaration;
    } else if (typeof r[v]?.declaration === "number") declId = r[v].declaration;
  }
  if (declId === null) return false;
  const decl = I.byId.get(declId);
  if (decl?.nodeType !== "VariableDeclaration" || decl.stateVariable) return false;
  const stmt = parents.get(decl.id);
  if (stmt?.nodeType !== "VariableDeclarationStatement" || stmt.initialValue) return false;
  const bits = /^uint(\d*)$/.exec(String(decl.typeDescriptions?.typeString ?? ""));
  if (!bits || (bits[1] ? Number(bits[1]) : 256) < 32) return false;
  const isZero = (x: N | undefined) =>
    x?.nodeType === "Literal" && x.kind === "number" && !x.subdenomination && /^(0+|0[xX]0+)$/.test(String(x.value));
  const zeroCmp = (use: N): boolean => {
    const p = parents.get(use.id);
    if (p?.nodeType !== "BinaryOperation") return false;
    const op = String(p.operator);
    if (p.leftExpression === use && isZero(p.rightExpression as N)) return op === "==" || op === "!=" || op === ">";
    if (p.rightExpression === use && isZero(p.leftExpression as N)) return op === "==" || op === "!=" || op === "<";
    return false;
  };
  let ok = true;
  for (const u of I.units)
    walk(u.ast, (y) => {
      if (!ok) return;
      if (y.nodeType === "Identifier" && y.referencedDeclaration === declId && !zeroCmp(y)) ok = false;
      if (y.nodeType === "InlineAssembly" && y !== n)
        for (const r of (y.externalReferences ?? []) as Record<string, any>[])
          if (r.declaration === declId || Object.values(r).some((q) => (q as { declaration?: unknown } | null)?.declaration === declId)) ok = false;
    });
  return ok;
}

export function refusals(c: Compiled, contract: string, ctor: string[]): string[] {
  const I = index(c);
  const cd = target(I, contract);
  const why: string[] = [];
  if (cd.contractKind === "library") why.push(`修正の対象がライブラリ（${cd.name}）`);
  const shown = ctor.filter((x) => !x.endsWith(".constructor"));
  if (ctor.length > 0) why.push(`コンストラクタが直した関数（${(shown.length > 0 ? shown : ctor).join("、")}）に届く。作成時を確かめられない`);
  const named = [...I.byId.values()].filter((n) => n.nodeType === "FunctionDefinition" && String(n.name).startsWith("__cei_")).map((n) => String(n.name));
  if (named.length > 0) why.push(`__cei_ で始まる名前の関数がある（${[...new Set(named)].join("、")}）。写しの名前がぶつかる`);
  const isThis = (x: N | undefined) => x?.nodeType === "Identifier" && x.name === "this";
  const own: string[] = [];
  const parents = new Map<number, N>();
  for (const u of I.units)
    walk(u.ast, (n, p) => {
      if (p && typeof n.id === "number") parents.set(n.id, p);
    });
  for (const b of linOf(I, cd)) {
    for (const m of b.nodes as N[]) {
      const where = `${b.name}.${m.name || kindOf(m)}`;
      walk(m, (n) => {
        if (n.nodeType === "InlineAssembly") {
          if (zeroOnlyRead(I, parents, n)) return;
          if (typeof n.operations === "string" && OWN_ASM.test(n.operations)) own.push(`${where} のインラインアセンブリ`);
          walk(n.AST, (y) => {
            if (y.nodeType !== "YulFunctionCall") return;
            const f = String(y.functionName?.name ?? "");
            const a0 = (y.arguments ?? [])[0] as N | undefined;
            if (f === "codesize" || f === "codecopy" || (/^extcode(size|hash|copy)$/.test(f) && a0?.nodeType === "YulFunctionCall" && a0.functionName?.name === "address")) own.push(`${where} のインラインアセンブリ（${f}）`);
          });
        }
        if (n.nodeType === "MemberAccess" && (n.memberName === "code" || n.memberName === "codehash")) {
          const ex = n.expression as N | undefined;
          if (isThis(ex) || (ex?.nodeType === "FunctionCall" && isThis((ex.arguments ?? [])[0] as N))) own.push(`${where} の ${n.memberName}`);
        }
      });
    }
  }
  if (own.length > 0) why.push(`自分のコードを読む形がある（${[...new Set(own)].join("、")}）。入口ごとの比べで確かめられない`);
  return why;
}

export type Edit = { s: number; e: number; t: string };

export function apply(buf: Buffer, edits: Edit[], enc: "latin1" | "utf8"): string {
  const es = [...edits].sort((a, b) => b.s - a.s || b.e - a.e);
  for (let i = 1; i < es.length; i++) {
    const a = es[i]!, b = es[i - 1]!;
    if (a.e > b.s && a.s !== a.e && b.s !== b.e) throw new Error(`編集が重なる（${a.s}–${a.e} と ${b.s}–${b.e}）`);
  }
  let b = buf;
  for (const x of es) b = Buffer.concat([b.subarray(0, x.s), Buffer.from(x.t, "latin1"), b.subarray(x.e)]);
  return b.toString(enc);
}

export function noEmitCalls(c: Compiled): { s: number; e: number; f: number }[] {
  const [maj, min] = c.solc.version;
  if (maj === 0 && min < 5) return [];
  const out: { s: number; e: number; f: number }[] = [];
  for (const u of c.sources)
    walk(u.ast, (n, p) => {
      if (n.nodeType === "FunctionCall" && p?.nodeType === "ExpressionStatement" && String(n.expression?.typeDescriptions?.typeIdentifier ?? "").startsWith("t_function_event")) out.push(rng(n.src));
    });
  return out;
}

export function entryPair(c: Compiled, contract: string, keep: EntryKey, mode: ClosedMode = "calldata"): Map<string, string> {
  const noEmit = noEmitCalls(c);
  const I = index(c);
  const cd = target(I, contract);
  const isLib = (fd: N) => I.owner.get(fd.id)?.contractKind === "library";
  const pub = new Set<number>();
  for (const [id, n] of I.byId) if (n.nodeType === "FunctionDefinition" && kindOf(n) === "function" && vis(n) === "public" && !isLib(n)) pub.add(id);
  const refs: { n: N; member: boolean }[] = [];
  const extVars = new Set<number>();
  for (const u of I.units)
    walk(u.ast, (n) => {
      const rd = n.referencedDeclaration;
      if (typeof rd !== "number") return;
      if (n.nodeType === "MemberAccess") {
        const ex = n.expression as N | undefined;
        const bt = String(ex?.typeDescriptions?.typeString ?? "");
        const internal = (ex?.nodeType === "Identifier" && ex.name === "super") || bt.startsWith("type(contract ");
        if (!internal) {
          if (I.byId.get(rd)?.nodeType === "VariableDeclaration") extVars.add(rd);
          return;
        }
        if (pub.has(rd)) refs.push({ n, member: true });
      } else if (n.nodeType === "Identifier" && pub.has(rd)) refs.push({ n, member: false });
    });
  const sigs = new Set(refs.map((r) => sigOf(I.byId.get(r.n.referencedDeclaration)!)));
  const copied = [...pub].map((id) => I.byId.get(id)!).filter((fd) => sigs.has(sigOf(fd)));
  const copiedIds = new Set(copied.map((fd) => fd.id));
  const lin = linOf(I, cd);
  const fnNames = new Set<string>();
  for (const b of lin) for (const m of b.nodes as N[]) if (m.nodeType === "FunctionDefinition") fnNames.add(String(m.name));
  const close: N[] = [];
  const hide: N[] = [];
  for (const b of lin) {
    for (const m of b.nodes as N[]) {
      if (m.nodeType === "FunctionDefinition") {
        if (m.body && isEntryFn(m) && entryKey(m) !== keep) close.push(m);
      } else if (m.nodeType === "VariableDeclaration" && m.visibility === "public" && !m.overrides && !extVars.has(m.id) && !fnNames.has(String(m.name))) hide.push(m);
    }
  }
  const byUnit = new Map<number, Edit[]>();
  const put = (f: number, e: Edit) => {
    if (!byUnit.has(f)) byUnit.set(f, []);
    byUnit.get(f)!.push(e);
  };
  const textOf = (f: number) => I.units.find((u) => u.idx === f)!.text;
  const refEdit = (r: { n: N; member: boolean }): Edit => {
    const q = rng(r.n.src);
    if (!r.member) return { s: q.s, e: q.e, t: `__cei_${r.n.name}` };
    const nm = String(r.n.memberName);
    return { s: q.e - nm.length, e: q.e, t: `__cei_${nm}` };
  };
  for (const fd of copied) {
    const R = rng(fd.src);
    const txt = textOf(R.f);
    const inner: Edit[] = [];
    for (const r of refs) {
      const q = rng(r.n.src);
      if (q.f === R.f && q.s >= R.s && q.e <= R.e) inner.push(refEdit(r));
    }
    for (const q of noEmit) if (q.f === R.f && q.s >= R.s && q.e <= R.e) inner.push({ s: q.s, e: q.s, t: "emit " });
    const headEnd = fd.body ? rng(fd.body.src).s : R.e;
    const prot: { s: number; e: number }[] = [];
    for (const k of ["parameters", "returnParameters"]) if (fd[k]?.src) prot.push(rng(fd[k].src));
    for (const m of (fd.modifiers ?? []) as N[]) prot.push(rng(m.src));
    const ovr = fd.overrides?.src ? rng(fd.overrides.src) : null;
    if (ovr) prot.push(ovr);
    const free = (s: number, e: number) => !prot.some((p) => s < p.e && e > p.s);
    const head = txt.subarray(R.s, headEnd).toString("latin1");
    const hit = (re: RegExp) => {
      const out: { s: number; e: number }[] = [];
      const g = new RegExp(re.source, "g");
      let m: RegExpExecArray | null;
      while ((m = g.exec(head))) {
        const s = R.s + m.index, e = s + m[0].length;
        if (free(s, e)) out.push({ s, e });
      }
      return out;
    };
    const nm = hit(new RegExp(`\\bfunction\\s+${fd.name}\\b`))[0];
    if (!nm) throw new Error(`写しを作れない（${I.owner.get(fd.id)?.name}.${sigOf(fd)} の名前の位置が分からない）`);
    inner.push({ s: nm.s, e: nm.e, t: `function __cei_${fd.name}` });
    const pubs = hit(/\bpublic\b/);
    for (const p of pubs) inner.push({ s: p.s, e: p.e, t: "internal" });
    if (pubs.length === 0) {
      const pe = rng(fd.parameters.src).e;
      inner.push({ s: pe, e: pe, t: " internal" });
    }
    for (const p of hit(/\bpayable\b/)) inner.push({ s: p.s, e: p.e, t: "" });
    if (ovr) {
      const bases = ((fd.baseFunctions ?? []) as number[]).filter((id) => copiedIds.has(id)).map((id) => I.owner.get(id)!.name);
      inner.push({ s: ovr.s, e: ovr.e, t: bases.length === 0 ? "" : bases.length === 1 ? "override" : `override(${bases.join(", ")})` });
    }
    const body = apply(txt.subarray(R.s, R.e), inner.map((x) => ({ s: x.s - R.s, e: x.e - R.s, t: x.t })), "latin1");
    put(R.f, { s: R.e, e: R.e, t: "\n    " + body });
  }
  for (const m of close) {
    const b = rng(m.body.src);
    put(b.f, { s: b.s, e: b.e, t: "{ revert(); }" });
    for (const mi of (m.modifiers ?? []) as N[]) {
      const q = rng(mi.src);
      put(q.f, { s: q.s, e: q.e, t: "" });
    }
  }
  if (mode !== "none") {
    const [maj, min, pat] = c.solc.version;
    const ver = maj * 10000 + min * 100 + pat;
    const headWord = (fd: N, word: string): { s: number; e: number; f: number } | null => {
      const R = rng(fd.src);
      const from = rng(fd.parameters.src).e;
      const to = fd.body ? rng(fd.body.src).s : R.e;
      const prot: { s: number; e: number }[] = [];
      if (fd.returnParameters?.src) prot.push(rng(fd.returnParameters.src));
      for (const mi of (fd.modifiers ?? []) as N[]) prot.push(rng(mi.src));
      if (fd.overrides?.src) prot.push(rng(fd.overrides.src));
      const head = textOf(R.f).subarray(from, to).toString("latin1");
      const g = new RegExp(`\\b${word}\\b`, "g");
      let x: RegExpExecArray | null;
      while ((x = g.exec(head))) {
        const s = from + x.index, e = s + word.length;
        if (!prot.some((p) => s < p.e && e > p.s)) return { s, e, f: R.f };
      }
      return null;
    };
    const toCalldata = (p: N) => {
      const q = rng(p.src);
      const t = textOf(q.f).subarray(q.s, q.e).toString("latin1");
      const i = t.search(/\bmemory\b/);
      if (i >= 0) put(q.f, { s: q.s + i, e: q.s + i + 6, t: ver < 500 ? "" : "calldata" });
    };
    const toExternal = (fd: N) => {
      if (ver >= 609 || vis(fd) !== "public") return;
      const w = headWord(fd, "public");
      if (w) put(w.f, { s: w.s, e: w.e, t: "external" });
      else if (ver < 500) {
        const pe = rng(fd.parameters.src).e;
        put(rng(fd.src).f, { s: pe, e: pe, t: " external" });
      }
    };
    const declDone = new Set<number>();
    for (const m of closedArgTargets(c, I, cd, keep)) {
      const ps = (m.parameters?.parameters ?? []) as N[];
      if (mode === "drop") {
        const q = rng(m.parameters.src);
        put(q.f, { s: q.s, e: q.e, t: "()" });
        continue;
      }
      const idx = ps.map((p, i) => [p, i] as const).filter(([p]) => (p.storageLocation === "memory" || p.storageLocation === "default") && hasDynArray(I, p.typeName as N)).map(([, i]) => i);
      if (idx.length === 0) continue;
      for (const i of idx) toCalldata(ps[i]!);
      toExternal(m);
      const q0 = [...((m.baseFunctions ?? []) as number[])];
      const seen = new Set<number>();
      while (q0.length) {
        const bid = q0.shift()!;
        if (seen.has(bid)) continue;
        seen.add(bid);
        const bd = I.byId.get(bid);
        if (!bd) continue;
        q0.push(...((bd.baseFunctions ?? []) as number[]));
        if (bd.body || vis(bd) !== "public" || declDone.has(bid)) continue;
        declDone.add(bid);
        const bps = (bd.parameters?.parameters ?? []) as N[];
        for (const i of idx) if (bps[i]) toCalldata(bps[i]!);
        toExternal(bd);
      }
    }
  }
  for (const v of hide) {
    const q = rng(v.src);
    const t = textOf(q.f).subarray(q.s, q.e).toString("latin1");
    const i = t.search(/\bpublic\b/);
    if (i >= 0) put(q.f, { s: q.s + i, e: q.s + i + 6, t: "internal" });
  }
  const inside = (q: { s: number; e: number; f: number }, m: N) => {
    const r = rng(m.src);
    return q.f === r.f && q.s >= r.s && q.e <= r.e;
  };
  for (const r of refs) {
    const q = rng(r.n.src);
    if (close.some((m) => inside(q, m.body))) continue;
    put(q.f, refEdit(r));
  }
  for (const q of noEmit) {
    if (close.some((m) => inside(q, m.body))) continue;
    put(q.f, { s: q.s, e: q.s, t: "emit " });
  }
  const out = new Map<string, string>();
  for (const u of I.units) out.set(u.name, apply(u.text, byUnit.get(u.idx) ?? [], "utf8"));
  return out;
}

export interface PairBin {
  runtime: string;
  sourceMap: string;
  ast: Map<string, N>;
  error: string | null;
}

export function compilePairs(c: Compiled, pairs: Map<string, string>[], contract: string): PairBin[] {
  const cname = contract.slice(contract.lastIndexOf(":") + 1);
  const unitOf = contract.slice(0, contract.lastIndexOf(":"));
  const run = (ps: Map<string, string>[], offset: number): PairBin[] => {
    const sources: Record<string, string> = {};
    ps.forEach((p, i) => {
      for (const [u, t] of p) sources[`v${i + offset}/${u}`] = t;
    });
    const sel: Record<string, unknown> = {};
    ps.forEach((_, i) => {
      for (const u of c.sources) sel[`v${i + offset}/${u.name}`] = { "": ["ast"], ...(u.name === unitOf ? { [cname]: ["evm.deployedBytecode.object", "evm.deployedBytecode.sourceMap"] } : {}) };
    });
    const o = runStandardJson(c.solc, sources, sel);
    return ps.map((_, i) => {
      const ast = new Map<string, N>();
      for (const u of c.sources) {
        const s = o.sources?.[`v${i + offset}/${u.name}`];
        if (s?.ast) ast.set(u.name, s.ast as N);
      }
      const x = o.contracts?.[`v${i + offset}/${unitOf}`]?.[cname] as { evm?: { deployedBytecode?: { object?: string; sourceMap?: string } } } | undefined;
      return { runtime: x?.evm?.deployedBytecode?.object ?? "", sourceMap: x?.evm?.deployedBytecode?.sourceMap ?? "", ast, error: o.errorTexts.length > 0 ? o.errorTexts.join(" / ") : null };
    });
  };
  const all = run(pairs, 0);
  if (all.every((x) => x.error === null)) return all;
  return pairs.map((p, i) => run([p], i)[0]!);
}

export function checkClosed(ast: Map<string, N>, contract: string, keep: EntryKey): string[] {
  const byId = new Map<number, N>();
  const owner = new Map<number, N>();
  for (const a of ast.values()) walk(a, (n) => byId.set(n.id, n));
  for (const a of ast.values()) for (const cd of (a.nodes as N[]).filter((n) => n.nodeType === "ContractDefinition")) for (const m of cd.nodes as N[]) owner.set(m.id, cd);
  const unit = contract.slice(0, contract.lastIndexOf(":"));
  const cname = contract.slice(contract.lastIndexOf(":") + 1);
  const cd = ((ast.get(unit)?.nodes ?? []) as N[]).find((n) => n.nodeType === "ContractDefinition" && n.name === cname);
  if (!cd) return [`対に契約 ${cname} が無い`];
  const lin = (cd.linearizedBaseContracts as number[]).map((id) => byId.get(id)!).filter(Boolean);
  const closed = new Set<number>();
  for (const b of lin) for (const m of b.nodes as N[]) if (m.nodeType === "FunctionDefinition" && m.body && isEntryFn(m) && entryKey(m) !== keep) closed.add(m.id);
  const bad: string[] = [];
  for (const b of lin) {
    for (const m of b.nodes as N[]) {
      if (closed.has(m.id)) continue;
      walk(m, (n) => {
        const rd = n.referencedDeclaration;
        if (typeof rd !== "number") return;
        if (n.nodeType === "MemberAccess") {
          const ex = n.expression as N | undefined;
          const bt = String(ex?.typeDescriptions?.typeString ?? "");
          if (!((ex?.nodeType === "Identifier" && ex.name === "super") || bt.startsWith("type(contract "))) return;
        } else if (n.nodeType !== "Identifier") return;
        const fd = byId.get(rd);
        if (fd?.nodeType === "FunctionDefinition" && closed.has(fd.id)) bad.push(`${b.name}.${m.name || kindOf(m)} → ${owner.get(rd)?.name}.${fd.name || kindOf(fd)}`);
      });
    }
  }
  return bad;
}

export interface WrapUse {
  reaches: boolean;
  touches: string[];
}

const isPlainState = (d: N | undefined): boolean =>
  !!d &&
  d.nodeType === "VariableDeclaration" &&
  d.stateVariable === true &&
  d.constant !== true &&
  d.mutability !== "constant" &&
  d.mutability !== "immutable" &&
  !String(d.typeDescriptions?.typeString ?? "").startsWith("mapping(");

function asmTouchesStorage(n: N): boolean {
  if (typeof n.operations === "string") return /\bs(load|store)\s*\(/.test(n.operations);
  let hit = false;
  walk(n.AST, (y) => {
    const f = y.functionName as N | undefined;
    if (y.nodeType === "YulFunctionCall" && (f?.name === "sload" || f?.name === "sstore")) hit = true;
  });
  return hit;
}

export function wrapUse(c: Compiled, ids: Set<number>, helpers: Set<string>): WrapUse {
  const I = index(c);
  let reaches = false;
  const touches = new Set<string>();
  for (const id of ids) {
    const fd = I.byId.get(id);
    if (!fd || (fd.nodeType !== "FunctionDefinition" && fd.nodeType !== "ModifierDefinition")) continue;
    if (helpers.has(String(fd.name))) continue;
    const scan = (x: unknown) =>
      walk(x, (n) => {
        const rd = n.referencedDeclaration;
        if (typeof rd === "number" && (n.nodeType === "Identifier" || n.nodeType === "MemberAccess")) {
          const d = I.byId.get(rd);
          if (n.nodeType === "Identifier" && d?.nodeType === "FunctionDefinition" && String(d.name).startsWith("__ceiNw_") && helpers.has(String(d.name))) reaches = true;
          if (isPlainState(d)) touches.add(`${I.owner.get(d!.id)?.name}.${d!.name}`);
        }
        if (n.nodeType === "InlineAssembly" && asmTouchesStorage(n)) touches.add(`${I.owner.get(fd.id)?.name}.${fd.name} のアセンブリ`);
      });
    scan(fd.body);
    if (fd.nodeType === "FunctionDefinition") for (const mi of (fd.modifiers ?? []) as N[]) scan(mi.arguments);
  }
  return { reaches, touches: [...touches].sort() };
}

const isThisExpr = (e: N | undefined): boolean =>
  !!e &&
  ((e.nodeType === "Identifier" && e.name === "this") ||
    (e.nodeType === "FunctionCall" && e.kind === "typeConversion" && Array.isArray(e.arguments) && e.arguments.length === 1 && isThisExpr(e.arguments[0] as N)));

function asmTouchesBalance(n: N): boolean {
  const words = new Set(["selfbalance", "balance", "selfdestruct", "suicide"]);
  if (typeof n.operations === "string") return /\b(selfbalance|balance|selfdestruct|suicide)\s*\(/.test(n.operations.replace(/\bbalance\s*\(\s*0xcec0\s*\)/g, ""));
  let hit = false;
  walk(n.AST, (y) => {
    const f = y.functionName as N | undefined;
    if (y.nodeType !== "YulFunctionCall" || !words.has(String(f?.name))) return;
    const a0 = ((y.arguments ?? []) as N[])[0];
    if (f?.name === "balance" && a0?.nodeType === "YulLiteral" && /^0x0*cec0$/i.test(String(a0.value ?? a0.hexValue ?? ""))) return;
    hit = true;
  });
  return hit;
}

export function balanceUse(c: Compiled, ids: Set<number>, helpers: Set<string>): string[] {
  const I = index(c);
  const out = new Set<string>();
  for (const id of ids) {
    const fd = I.byId.get(id);
    if (!fd || (fd.nodeType !== "FunctionDefinition" && fd.nodeType !== "ModifierDefinition")) continue;
    if (helpers.has(String(fd.name))) continue;
    const name = `${I.owner.get(fd.id)?.name}.${fd.name || (fd.kind ?? "function")}`;
    const scan = (x: unknown) =>
      walk(x, (n) => {
        if (n.nodeType === "MemberAccess" && n.memberName === "balance" && isThisExpr(n.expression as N)) out.add(name);
        if (n.nodeType === "FunctionCall" && /^__ceiEnv_/.test(String((n.expression as N | undefined)?.name ?? "")) && ((n.arguments ?? []) as N[])[0]?.value === "1") out.add(name);
        if (n.nodeType === "Identifier" && (n.name === "selfdestruct" || n.name === "suicide")) out.add(name);
        if (n.nodeType === "InlineAssembly" && asmTouchesBalance(n)) out.add(name);
      });
    scan(fd.body);
    if (fd.nodeType === "FunctionDefinition") for (const mi of (fd.modifiers ?? []) as N[]) scan(mi.arguments);
  }
  return [...out].sort();
}

export function boundEntrySources(c: Compiled, contract: string, key: EntryKey, count = 2): { sources: Map<string, string>; bounds: string[] } | null {
  const fd = entriesOf(c, contract).get(key);
  if (!fd || !fd.body) return null;
  const params = ((fd.parameters?.parameters ?? []) as N[]).filter((p) => p.name);
  const pid = new Map(params.map((p) => [p.id as number, p]));
  const fixes = new Map<number, bigint>();
  walk(fd.body, (n) => {
    if (n.nodeType !== "ForStatement") return;
    const init = n.initializationExpression as N | null;
    const cond = n.condition as N | null;
    const decl = init?.nodeType === "VariableDeclarationStatement" && (init.declarations as N[])?.length === 1 ? (init.declarations as N[])[0]! : null;
    const A = init?.initialValue as N | null;
    if (!decl || !A || cond?.nodeType !== "BinaryOperation" || !["<", "<="].includes(String(cond.operator))) return;
    const left = cond.leftExpression as N;
    const B = cond.rightExpression as N;
    if (left.nodeType !== "Identifier" || left.referencedDeclaration !== decl.id) return;
    let start: bigint | null = null;
    if (A.nodeType === "Identifier" && pid.has(A.referencedDeclaration)) start = fixes.get(A.referencedDeclaration) ?? 0n;
    else if (A.nodeType === "Literal" && A.kind === "number" && /^\d+$/.test(String(A.value))) start = BigInt(String(A.value));
    if (start === null || B.nodeType !== "Identifier" || !pid.has(B.referencedDeclaration)) return;
    if (A.nodeType === "Identifier") fixes.set(A.referencedDeclaration, start);
    fixes.set(B.referencedDeclaration, start + BigInt(count) - (cond.operator === "<=" ? 1n : 0n));
  });
  if (fixes.size === 0) return null;
  const tOf = (p: N) => String(p.typeDescriptions?.typeString ?? "");
  if ([...fixes.keys()].some((id) => !/^u?int\d*$/.test(tOf(pid.get(id)!)))) return null;
  const I = index(c);
  const fr = rng(fd.src as string);
  const unit = I.units.find((u) => u.idx === fr.f);
  if (!unit) return null;
  const enc = "utf8" as const;
  const edits: Edit[] = [];
  const fixed = [...fixes.entries()].map(([id, v], i) => ({ p: pid.get(id)!, v, alias: `__ceiArg${i}` }));
  for (const x of fixed) {
    const r = rng(x.p.src as string);
    const decl = unit.text.subarray(r.s, r.e).toString(enc);
    const at = decl.lastIndexOf(String(x.p.name));
    if (at < 0) return null;
    const s = r.s + Buffer.byteLength(decl.slice(0, at), enc);
    edits.push({ s, e: s + Buffer.byteLength(String(x.p.name), enc), t: x.alias });
  }
  const br = rng(fd.body.src as string);
  const pre =
    `\n        require(${fixed.map((x) => `${x.alias} == ${x.v}`).join(" && ")});\n` + fixed.map((x) => `        ${tOf(x.p)} ${x.p.name} = ${x.v};\n`).join("");
  edits.push({ s: br.s + 1, e: br.s + 1, t: pre });
  const name = String(fd.name || kindOf(fd));
  const sources = new Map(I.units.map((u) => [u.name, u.idx === fr.f ? apply(u.text, edits, enc) : u.text.toString(enc)]));
  const bounds = [`${name} の ${fixed.map((x) => `${x.p.name} を ${x.v}`).join("、")} に固定した（ループ ${count} 回）`];
  return { sources, bounds };
}
