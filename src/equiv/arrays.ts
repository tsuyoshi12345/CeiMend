import type { Compiled } from "../frontend/solc.ts";
import { apply, index, kindOf, rng, type Edit, type Info, type N } from "./pairs.ts";

export interface ArrSite {
  at: string;
  text: string;
  why?: string;
}
export interface ArrPass {
  orig: Map<string, string> | null;
  fixed: Map<string, string> | null;
  map: ArrSite[];
  check: ArrSite[];
  kept: ArrSite[];
  why: string | null;
}

const START_LIM = "0x" + "f".repeat(45) + "e" + "0".repeat(18);
const LEN_LIM = "0x10000000000000000";

const tsOf = (n: N | undefined | null): string => String(n?.typeDescriptions?.typeString ?? "");
export const isDynStorageArray = (ts: string): boolean => /\[\] storage (ref|pointer)$/.test(ts);
const isN = (x: unknown): x is N => typeof x === "object" && x !== null && typeof (x as { nodeType?: unknown }).nodeType === "string";

function post(n: unknown, f: (n: N) => void): void {
  if (Array.isArray(n)) {
    for (const x of n) post(x, f);
    return;
  }
  if (!isN(n)) return;
  for (const k of Object.keys(n)) {
    if (k === "typeDescriptions") continue;
    const v = (n as Record<string, unknown>)[k];
    if (v && typeof v === "object") post(v, f);
  }
  f(n);
}

function sideEffects(e: N): boolean {
  let bad = false;
  post(e, (n) => {
    if (n.nodeType === "FunctionCall" && n.kind !== "typeConversion") bad = true;
    else if (n.nodeType === "Assignment" || n.nodeType === "NewExpression") bad = true;
    else if (n.nodeType === "UnaryOperation" && ["++", "--", "delete"].includes(String(n.operator))) bad = true;
  });
  return bad;
}

export interface ArrUse {
  kind: "index" | "push" | "pop" | "lenw";
  node: N;
  base: N;
}

interface Ctx {
  c: Compiled;
  I: Info;
  parent: Map<number, N>;
  edits: Map<number, Edit[]>;
  helpers: Map<number, Map<string, string>>;
  ver: [number, number, number];
  v05: boolean;
  v06: boolean;
  v07: boolean;
}

function ctxOf(c: Compiled): Ctx {
  const I = index(c);
  const parent = new Map<number, N>();
  const visit = (n: unknown, p: N | null): void => {
    if (Array.isArray(n)) return n.forEach((x) => visit(x, p));
    if (!isN(n)) return;
    if (p && typeof n.id === "number") parent.set(n.id, p);
    for (const k of Object.keys(n)) {
      if (k === "typeDescriptions") continue;
      const v = (n as Record<string, unknown>)[k];
      if (v && typeof v === "object") visit(v, n);
    }
  };
  for (const u of I.units) visit(u.ast, null);
  const [maj, min] = c.solc.version;
  return { c, I, parent, edits: new Map(), helpers: new Map(), ver: c.solc.version, v05: maj > 0 || min >= 5, v06: maj > 0 || min >= 6, v07: maj > 0 || min >= 7 };
}
const unitOf = (C: Ctx, n: N) => C.I.units.find((u) => u.idx === rng(n.src as string).f)!;
const text = (C: Ctx, n: N): string => {
  const r = rng(n.src as string);
  return unitOf(C, n).text.subarray(r.s, r.e).toString("utf8");
};
const at = (C: Ctx, n: N): string => {
  const r = rng(n.src as string);
  const u = unitOf(C, n);
  return `${u.name}:${u.text.subarray(0, r.s).toString("utf8").split("\n").length}`;
};
const add = (C: Ctx, f: number, e: Edit) => C.edits.set(f, [...(C.edits.get(f) ?? []), e]);
const helper = (C: Ctx, cd: N, name: string, def: string) => {
  const m = C.helpers.get(cd.id) ?? new Map<string, string>();
  C.helpers.set(cd.id, m);
  if (!m.has(name)) m.set(name, def);
};
const viewOf = (C: Ctx) => (C.ver[0] > 0 || C.ver[1] > 4 || (C.ver[1] === 4 && C.ver[2] >= 17) ? " view" : "");
function fnOf(C: Ctx, n: N): N | null {
  let cur: N | undefined = n;
  while (cur) {
    if (cur.nodeType === "FunctionDefinition" || cur.nodeType === "ModifierDefinition") return cur;
    cur = C.parent.get(cur.id);
  }
  return null;
}

function usesIn(C: Ctx, root: unknown): ArrUse[] {
  const out: ArrUse[] = [];
  post(root, (n) => {
    if (n.nodeType === "IndexAccess" && n.indexExpression && isDynStorageArray(tsOf(n.baseExpression as N))) out.push({ kind: "index", node: n, base: n.baseExpression as N });
    else if (n.nodeType === "MemberAccess" && isDynStorageArray(tsOf(n.expression as N))) {
      const mem = String(n.memberName);
      if (mem === "push" || mem === "pop") out.push({ kind: mem, node: n, base: n.expression as N });
      else if (mem === "length") {
        const p = C.parent.get(n.id);
        const lv = (p?.nodeType === "Assignment" && p.leftHandSide === n) || (p?.nodeType === "UnaryOperation" && ["++", "--", "delete"].includes(String(p.operator)));
        if (lv) out.push({ kind: "lenw", node: n, base: n.expression as N });
      }
    }
  });
  return out;
}

export function reachesArrayUse(I: Info, reach: Set<number>): boolean {
  let hit = false;
  const visit = (n: unknown, p: N | null): void => {
    if (hit) return;
    if (Array.isArray(n)) return n.forEach((x) => visit(x, p));
    if (!isN(n)) return;
    if (n.nodeType === "IndexAccess" && n.indexExpression && isDynStorageArray(tsOf(n.baseExpression as N))) hit = true;
    else if (n.nodeType === "MemberAccess" && isDynStorageArray(tsOf(n.expression as N))) {
      const mem = String(n.memberName);
      if (mem === "push" || mem === "pop") hit = true;
      else if (mem === "length" && p && ((p.nodeType === "Assignment" && p.leftHandSide === n) || (p.nodeType === "UnaryOperation" && ["++", "--", "delete"].includes(String(p.operator))))) hit = true;
    }
    for (const k of Object.keys(n)) {
      if (k === "typeDescriptions") continue;
      const v = (n as Record<string, unknown>)[k];
      if (v && typeof v === "object") visit(v, n);
    }
  };
  for (const id of reach) {
    const fd = I.byId.get(id);
    if (!fd || !fd.body || (fd.nodeType !== "FunctionDefinition" && fd.nodeType !== "ModifierDefinition")) continue;
    visit(fd.body, null);
    if (hit) return true;
  }
  return false;
}

type MapUse =
  | { kind: "index"; node: N; idx: N; id: N; keys: N[]; x: N }
  | { kind: "length"; node: N; id: N; keys: N[]; x: N }
  | { kind: "push"; node: N; call: N; id: N; keys: N[]; x: N }
  | { kind: "pop"; node: N; call: N; id: N; keys: N[]; x: N }
  | { kind: "inc"; node: N; id: N; keys: N[]; x: N }
  | { kind: "dec"; node: N; id: N; keys: N[]; x: N };

interface Cand {
  decl: N;
  cd: N;
  key: string;
  arr: N;
  keyTypes: N[];
  uses: MapUse[];
  others: { why: string; fn: N | null }[];
}

function plainElem(C: Ctx, bt: N): boolean {
  const valueT = (t: N): boolean => {
    if (t.nodeType === "ElementaryTypeName") return !/^(string|bytes)$/.test(String(t.name ?? tsOf(t)));
    if (t.nodeType === "UserDefinedTypeName") return ["EnumDefinition", "ContractDefinition"].includes(String(C.I.byId.get(t.referencedDeclaration as number)?.nodeType));
    return false;
  };
  if (valueT(bt)) return true;
  if (bt.nodeType !== "UserDefinedTypeName") return false;
  const sd = C.I.byId.get(bt.referencedDeclaration as number);
  if (sd?.nodeType !== "StructDefinition") return false;
  return ((sd.members ?? []) as N[]).every((m) => !!m.typeName && valueT(m.typeName as N));
}

function candsOf(C: Ctx): Map<string, Cand> {
  const { I, parent } = C;
  const out = new Map<string, Cand>();
  const byDecl = new Map<number, Cand>();
  for (const n of I.byId.values()) {
    if (n.nodeType !== "VariableDeclaration" || n.stateVariable !== true) continue;
    let tn = n.typeName as N | undefined;
    const keyTypes: N[] = [];
    let okKeys = true;
    while (tn?.nodeType === "Mapping") {
      const kt = tn.keyType as N;
      const okK =
        (kt.nodeType === "ElementaryTypeName" && !/^(string|bytes)$/.test(String(kt.name ?? tsOf(kt)))) ||
        (kt.nodeType === "UserDefinedTypeName" && ["EnumDefinition", "ContractDefinition"].includes(String(I.byId.get(kt.referencedDeclaration as number)?.nodeType)));
      if (!okK) okKeys = false;
      keyTypes.push(kt);
      tn = tn.valueType as N;
    }
    if (tn?.nodeType !== "ArrayTypeName" || tn.length || !okKeys) continue;
    const bt = tn.baseType as N;
    let ok = false;
    if (bt.nodeType === "ElementaryTypeName") ok = !/^(string|bytes)$/.test(String(bt.name ?? tsOf(bt)));
    else if (bt.nodeType === "UserDefinedTypeName") ok = ["StructDefinition", "EnumDefinition", "ContractDefinition"].includes(String(I.byId.get(bt.referencedDeclaration as number)?.nodeType));
    if (!ok) continue;
    const cd = I.owner.get(n.id);
    if (!cd || cd.nodeType !== "ContractDefinition") continue;
    const c: Cand = { decl: n, cd, key: `${cd.name}.${n.name}`, arr: tn, keyTypes, uses: [], others: [] };
    if (n.value) c.others.push({ why: "初期値がある", fn: null });
    out.set(c.key, c);
    byDecl.set(n.id, c);
  }
  if (byDecl.size === 0) return out;
  const plainKey = (k: N): boolean => {
    if (sideEffects(k)) return false;
    let bad = false;
    post(k, (x) => {
      if (x.nodeType === "Identifier" && byDecl.has(x.referencedDeclaration as number)) bad = true;
      else if (x.nodeType === "IndexAccess" && isDynStorageArray(tsOf(x.baseExpression as N))) bad = true;
      else if (x.nodeType === "MemberAccess" && isDynStorageArray(tsOf(x.expression as N))) bad = true;
    });
    return !bad;
  };
  for (const u of I.units)
    post(u.ast, (n) => {
      if (n.nodeType === "InlineAssembly") {
        const refs: number[] = [];
        for (const r of (n.externalReferences ?? []) as Record<string, any>[]) {
          if (typeof r.declaration === "number") refs.push(r.declaration);
          for (const q of Object.values(r)) if (q && typeof q === "object" && typeof (q as { declaration?: unknown }).declaration === "number") refs.push((q as { declaration: number }).declaration);
        }
        for (const id of refs) byDecl.get(id)?.others.push({ why: "インラインアセンブリから参照される", fn: fnOf(C, n) });
        return;
      }
      if (n.nodeType === "MemberAccess" && byDecl.has(n.referencedDeclaration as number)) {
        byDecl.get(n.referencedDeclaration as number)!.others.push({ why: `\`${text(C, n)}\` で参照される`, fn: fnOf(C, n) });
        return;
      }
      if (n.nodeType !== "Identifier") return;
      const c = byDecl.get(n.referencedDeclaration as number);
      if (!c) return;
      const fn = fnOf(C, n);
      const no = (w: N | undefined) => void c.others.push({ why: `\`${text(C, w ?? n).slice(0, 80)}\``, fn });
      let x: N = n;
      const keys: N[] = [];
      for (let i = 0; i < c.keyTypes.length; i++) {
        const p = parent.get(x.id);
        if (p?.nodeType !== "IndexAccess" || p.baseExpression !== x || !p.indexExpression) return no(p);
        keys.push(p.indexExpression as N);
        x = p;
      }
      if (!keys.every(plainKey)) return no(x);
      const p = parent.get(x.id);
      const gp = p ? parent.get(p.id) : undefined;
      const ggp = gp ? parent.get(gp.id) : undefined;
      const base = { id: n, keys, x };
      if (p?.nodeType === "IndexAccess" && p.baseExpression === x && p.indexExpression) return void c.uses.push({ kind: "index", node: p, idx: p.indexExpression as N, ...base });
      if (p?.nodeType === "MemberAccess" && p.expression === x) {
        const mem = String(p.memberName);
        const isStmt = ggp?.nodeType === "ExpressionStatement";
        if (mem === "length") {
          if (gp?.nodeType === "UnaryOperation" && gp.subExpression === p) {
            if (gp.operator === "++" && (gp.prefix === false || isStmt)) return void c.uses.push({ kind: "inc", node: gp, ...base });
            if (gp.operator === "--" && isStmt) return void c.uses.push({ kind: "dec", node: gp, ...base });
            return no(gp);
          }
          if (gp?.nodeType === "Assignment" && gp.leftHandSide === p) {
            const rhs = gp.rightHandSide as N;
            const one = (e: N | undefined) => e?.nodeType === "Literal" && String(e.value) === "1";
            if (isStmt && gp.operator === "-=" && one(rhs)) return void c.uses.push({ kind: "dec", node: gp, ...base });
            if (isStmt && gp.operator === "=" && rhs.nodeType === "BinaryOperation" && rhs.operator === "-" && one(rhs.rightExpression as N)) {
              const L = rhs.leftExpression as N;
              if (L.nodeType === "MemberAccess" && L.memberName === "length" && text(C, L.expression as N) === text(C, x)) return void c.uses.push({ kind: "dec", node: gp, ...base });
            }
            return no(gp);
          }
          return void c.uses.push({ kind: "length", node: p, ...base });
        }
        const stmt = gp?.nodeType === "FunctionCall" && gp.expression === p && isStmt;
        if (mem === "push" && stmt && (gp!.arguments as N[]).length === 1) return void c.uses.push({ kind: "push", node: p, call: gp!, ...base });
        if (mem === "pop" && stmt && (gp!.arguments as N[]).length === 0) return void c.uses.push({ kind: "pop", node: p, call: gp!, ...base });
      }
      no(p);
    });
  let asm = false;
  for (const u of I.units)
    post(u.ast, (n) => {
      if (n.nodeType !== "InlineAssembly") return;
      if (typeof n.operations === "string" ? /\bs(load|store)\s*\(/.test(n.operations) : false) asm = true;
      post(n.AST, (y) => {
        const f = y.functionName as N | undefined;
        if (y.nodeType === "YulFunctionCall" && (f?.name === "sload" || f?.name === "sstore")) asm = true;
      });
    });
  if (asm) for (const c of out.values()) c.others.push({ why: "storage を読み書きするインラインアセンブリがファイルにある（状態変数の位置を変えない）", fn: null });
  for (const c of out.values())
    if (c.uses.some((u) => u.kind === "pop" || u.kind === "dec") && !plainElem(C, c.arr.baseType as N)) c.others.push({ why: "長さを縮める使い方があり、要素が値型でも、欄がすべて値型の struct でもない", fn: null });
  return out;
}

function deadFns(C: Ctx): Map<string, N> {
  const refd = new Set<number>();
  const names = new Map<string, number>();
  const fds: N[] = [];
  for (const n of C.I.byId.values()) {
    if (typeof n.referencedDeclaration === "number") refd.add(n.referencedDeclaration);
    for (const id of (n.overloadedDeclarations ?? []) as number[]) refd.add(id);
    if (n.nodeType === "FunctionDefinition") {
      fds.push(n);
      names.set(String(n.name), (names.get(String(n.name)) ?? 0) + 1);
    }
  }
  const out = new Map<string, N>();
  for (const fd of fds) {
    if (!fd.body || kindOf(fd) !== "function" || !["internal", "private"].includes(String(fd.visibility))) continue;
    if (fd.virtual === true || fd.overrides || ((fd.baseFunctions ?? []) as number[]).length > 0) continue;
    if (refd.has(fd.id) || names.get(String(fd.name)) !== 1) continue;
    const cd = C.I.owner.get(fd.id);
    if (!cd) continue;
    out.set(`${cd.name}.${fd.name}`, fd);
  }
  return out;
}

const flat = (s: string) => s.replace(/\s*\n\s*/g, " ").trim();

function mapEdits(C: Ctx, c: Cand, lenName: string, skip: Set<number>): void {
  const d = c.decl;
  const x = String(d.name);
  const D = String(c.cd.name);
  const bt = c.arr.baseType as N;
  const btText = text(C, bt);
  const isStruct = bt.nodeType === "UserDefinedTypeName" && C.I.byId.get(bt.referencedDeclaration as number)?.nodeType === "StructDefinition";
  const kts = c.keyTypes.map((k) => text(C, k));
  const ar = rng(c.arr.src as string);
  add(C, ar.f, { s: ar.s, e: ar.e, t: `mapping(uint256 => ${btText})` });
  const dr = rng(d.src as string);
  const u = unitOf(C, d);
  const semi = u.text.indexOf(";", dr.e);
  const lenT = kts.reduceRight((acc, k) => `mapping(${k} => ${acc})`, "uint256");
  add(C, dr.f, { s: semi + 1, e: semi + 1, t: ` ${lenT} internal ${lenName};` });
  const v = viewOf(C);
  const v08 = C.ver[0] > 0 || C.ver[1] >= 8;
  const ps = kts.map((k, i) => `${k} __k${i}`);
  const sub = kts.map((_, i) => `[__k${i}]`).join("");
  const lenAt = `${lenName}${sub}`;
  const elAt = `${x}${sub}`;
  const pre = (extra: string[]) => [...ps, ...extra].join(", ");
  const ix = `__ceiIx_${D}_${x}`, push = `__ceiPush_${D}_${x}`, pop = `__ceiPop_${D}_${x}`, inc = `__ceiInc_${D}_${x}`, dec = `__ceiDec_${D}_${x}`;
  const ky = `__ceiKy_${D}_${x}`;
  const kyDef = flat(`function ${ky}(uint256 __i) internal${v} returns (uint256 __r) { assembly { __r := add(__i, ${C.v05 ? "callvalue()" : "callvalue"}) } }`);
  const keysOf = (us: MapUse) => us.keys.map((k) => text(C, k));
  const whole = c.uses.filter((u) => u.kind === "inc" || u.kind === "dec").map((u) => rng(u.node.src as string));
  const inWhole = (n: N) => {
    const r = rng(n.src as string);
    return whole.some((w) => w.f === r.f && w.s <= r.s && r.e <= w.e && !(w.s === r.s && w.e === r.e));
  };
  for (const us of c.uses) {
    const fn = fnOf(C, us.node);
    if (fn && skip.has(fn.id)) continue;
    if (inWhole(us.node)) continue;
    const ks = keysOf(us);
    if (us.kind === "index") {
      const r = rng(us.idx.src as string);
      add(C, r.f, { s: r.s, e: r.s, t: `${ix}(${ks.map((k) => `${k}, `).join("")}` });
      add(C, r.f, { s: r.e, e: r.e, t: `)` });
      helper(C, c.cd, ky, kyDef);
      helper(C, c.cd, ix, flat(`function ${ix}(${pre(["uint256 __i"])}) internal${v} returns (uint256) { if (__i >= ${lenAt}) { assembly { revert(0, 0) } } return ${ky}(__i); }`));
    } else if (us.kind === "length") {
      const ir = rng(us.id.src as string), xr = rng(us.x.src as string), r = rng(us.node.src as string);
      add(C, ir.f, { s: ir.s, e: ir.e, t: lenName });
      add(C, r.f, { s: xr.e, e: r.e, t: `` });
    } else if (us.kind === "push") {
      const r = rng(us.node.src as string);
      add(C, r.f, { s: r.s, e: r.e, t: push });
      const a0 = rng(((us.call.arguments as N[])[0]!).src as string);
      if (ks.length > 0) add(C, a0.f, { s: a0.s, e: a0.s, t: ks.map((k) => `${k}, `).join("") });
      helper(C, c.cd, ky, kyDef);
      helper(C, c.cd, push, flat(`function ${push}(${pre([`${btText}${isStruct ? " memory" : ""} __v`])}) internal { ${elAt}[${ky}(${lenAt})] = __v; ${v08 ? `unchecked { ${lenAt} += 1; }` : `${lenAt} += 1;`} }`));
    } else if (us.kind === "pop") {
      const r = rng(us.node.src as string);
      add(C, r.f, { s: r.s, e: r.e, t: push.replace("__ceiPush_", "__ceiPop_") });
      const cr = rng(us.call.src as string);
      if (ks.length > 0) add(C, cr.f, { s: cr.e - 1, e: cr.e - 1, t: ks.join(", ") });
      helper(C, c.cd, ky, kyDef);
      helper(C, c.cd, pop, flat(`function ${pop}(${pre([])}) internal { if (${lenAt} == 0) { assembly { revert(0, 0) } } delete ${elAt}[${ky}(${lenAt} - 1)]; ${lenAt} -= 1; }`));
    } else if (us.kind === "inc") {
      const r = rng(us.node.src as string);
      add(C, r.f, { s: r.s, e: r.e, t: `${inc}(${ks.join(", ")})` });
      helper(C, c.cd, inc, flat(`function ${inc}(${pre([])}) internal returns (uint256 __o) { __o = ${lenAt}; if (__o + 1 == 0) { assembly { revert(0, 0) } } ${lenAt} = __o + 1; }`));
    } else {
      const r = rng(us.node.src as string);
      add(C, r.f, { s: r.s, e: r.e, t: `${dec}(${ks.join(", ")})` });
      helper(C, c.cd, ky, kyDef);
      helper(C, c.cd, dec, flat(`function ${dec}(${pre([])}) internal { uint256 __o = ${lenAt}; if (__o != 0) { delete ${elAt}[${ky}(__o - 1)]; } ${lenAt} = __o - 1; }`));
    }
  }
}

function arrTypeName(ts: string): string | null {
  const t = ts.replace(/ storage (ref|pointer)/g, "").replace(/\b(struct|enum|contract) /g, "");
  if (/mapping\(|function |\bstorage\b|\bmemory\b|\bcalldata\b/.test(t) || !/\[\]$/.test(t)) return null;
  return t;
}
const mangle = (t: string) => t.replace(/\[\]$/, "").replace(/\[\]/g, "A").replace(/[^A-Za-z0-9_]/g, "_");

function awFn(C: Ctx, name: string, t: string): string {
  const slot = C.v07 ? "a.slot" : "a_slot";
  return flat(
    `function ${name}(${t} storage a) internal${viewOf(C)} returns (${t} storage) { uint256 __n = a.length; bool __bad; ` +
      `assembly { mstore(0x00, ${slot}) __bad := iszero(lt(keccak256(0x00, 0x20), ${START_LIM})) mstore(0x00, 0) } ` +
      `if (__bad || __n >= ${LEN_LIM}) { assembly { revert(0, 0) } } return a; }`,
  );
}

function decStmt(C: Ctx, us: ArrUse): N | null {
  if (us.kind !== "lenw") return null;
  const p = C.parent.get(us.node.id);
  const st = p ? C.parent.get(p.id) : undefined;
  if (!p || st?.nodeType !== "ExpressionStatement") return null;
  const one = (e: N | undefined) => e?.nodeType === "Literal" && String(e.value) === "1";
  if (p.nodeType === "UnaryOperation" && p.operator === "--") return st;
  if (p.nodeType === "Assignment" && p.operator === "-=" && one(p.rightHandSide as N)) return st;
  if (p.nodeType === "Assignment" && p.operator === "=") {
    const rhs = p.rightHandSide as N;
    const L = rhs.leftExpression as N | undefined;
    if (rhs.nodeType === "BinaryOperation" && rhs.operator === "-" && one(rhs.rightExpression as N) && L?.nodeType === "MemberAccess" && L.memberName === "length" && text(C, L.expression as N) === text(C, us.base)) return st;
  }
  return null;
}

function checkEdits(C: Ctx, converted: Set<number>, skip: Set<number>, check: ArrSite[], kept: ArrSite[]): void {
  const rootConverted = (e: N): boolean => {
    let cur = e;
    while (cur.nodeType === "IndexAccess") cur = cur.baseExpression as N;
    return cur.nodeType === "Identifier" && converted.has(cur.referencedDeclaration as number);
  };
  for (const u of C.I.units) {
    for (const us of usesIn(C, u.ast)) {
      if (rootConverted(us.base)) continue;
      const fd = fnOf(C, us.node);
      if (!fd || skip.has(fd.id)) continue;
      const shown = { at: at(C, us.node), text: text(C, us.base).slice(0, 120) };
      const cd = C.I.owner.get(fd.id);
      if (!cd || cd.nodeType !== "ContractDefinition") {
        kept.push({ ...shown, why: "契約・ライブラリの外の関数の中にある" });
        continue;
      }
      if (String(fd.stateMutability ?? "") === "pure") {
        kept.push({ ...shown, why: "pure の関数の中にある" });
        continue;
      }
      const t = arrTypeName(tsOf(us.base));
      if (!t) {
        kept.push({ ...shown, why: `型 ${tsOf(us.base)} の名前を書けない` });
        continue;
      }
      const name = `__ceiAw_${cd.name}_${mangle(t)}`;
      helper(C, cd, name, awFn(C, name, t));
      check.push(shown);
      const br = rng(us.base.src as string);
      const st = !C.v06 ? decStmt(C, us) : null;
      let plain = !!st && !sideEffects(us.base);
      if (plain) post(us.base, (x) => { if ((x.nodeType === "IndexAccess" && isDynStorageArray(tsOf(x.baseExpression as N))) || (x.nodeType === "MemberAccess" && isDynStorageArray(tsOf(x.expression as N)))) plain = false; });
      if (st && plain) {
        const sr = rng(st.src as string);
        const buf = unitOf(C, st).text;
        const end = buf.subarray(sr.s, sr.e).toString("latin1").trimEnd().endsWith(";") ? sr.e : buf.indexOf(";", sr.e) + 1;
        add(C, sr.f, { s: sr.s, e: sr.s, t: `{ ${name}(${text(C, us.base)}); ` });
        add(C, sr.f, { s: end, e: end, t: ` }` });
      } else {
        add(C, br.f, { s: br.s, e: br.s, t: `${name}(` });
        add(C, br.f, { s: br.e, e: br.e, t: `)` });
      }
    }
  }
}

export const ARR_BOUND = "storage の動的配列は、長さが 2^64 未満で、要素の位置が 2^256 を越えて折り返さない範囲";
export const ARR_NONE = "書き換える配列が無い";
const none = (why: string, x: Partial<ArrPass> = {}): ArrPass => ({ orig: null, fixed: null, map: [], check: [], kept: [], why, ...x });

export function arrPass(orig: Compiled, fixed: Compiled): ArrPass {
  const CO = ctxOf(orig), CF = ctxOf(fixed);
  const co = candsOf(CO), cf = candsOf(CF);
  const dO = deadFns(CO), dF = deadFns(CF);
  const fnKey = (C: Ctx, fd: N) => `${C.I.owner.get(fd.id)?.name ?? "?"}.${fd.name}`;
  const needs = (C: Ctx, c: Cand, dead: Map<string, N>): Set<string> | null => {
    const out = new Set<string>();
    for (const o of c.others) {
      if (!o.fn || o.fn.nodeType !== "FunctionDefinition") return null;
      const k = fnKey(C, o.fn);
      if (dead.get(k) !== o.fn) return null;
      out.add(k);
    }
    return out;
  };
  const names = new Set<string>();
  for (const C of [CO, CF]) for (const n of C.I.byId.values()) if (typeof n.name === "string" && n.name !== "") names.add(n.name);
  const conv: { a: Cand; b: Cand; len: string }[] = [];
  const blank = new Set<string>();
  for (const [k, a] of co) {
    const b = cf.get(k);
    if (!b) continue;
    const na = needs(CO, a, dO), nb = needs(CF, b, dF);
    if (!na || !nb) continue;
    const all = [...new Set([...na, ...nb])];
    if (!all.every((f) => dO.has(f) && dF.has(f))) continue;
    for (const f of all) blank.add(f);
    conv.push({ a, b, len: names.has(`${a.decl.name}_len`) ? `__ceiLen_${a.decl.name}` : `${a.decl.name}_len` });
  }
  const map: ArrSite[] = [], check: ArrSite[] = [], kept: ArrSite[] = [];
  const side = (C: Ctx, dead: Map<string, N>, pick: (x: { a: Cand; b: Cand }) => Cand, chk: ArrSite[], kp: ArrSite[]): Map<string, string> => {
    const skip = new Set<number>();
    for (const f of blank) {
      const fd = dead.get(f)!;
      skip.add(fd.id);
      const br = rng(fd.body.src as string);
      const body = unitOf(C, fd).text.subarray(br.s, br.e).toString("latin1");
      add(C, br.f, { s: br.s, e: br.e, t: `{ revert(); ${"\n".repeat((body.match(/\n/g) ?? []).length)}}` });
    }
    for (const x of conv) mapEdits(C, pick(x), x.len, skip);
    checkEdits(C, new Set(conv.map((x) => pick(x).decl.id)), skip, chk, kp);
    for (const [cid, hs] of C.helpers) {
      const cd = C.I.byId.get(cid)!;
      const r = rng(cd.src as string);
      add(C, r.f, { s: r.e - 1, e: r.e - 1, t: ` ${[...hs.keys()].sort().map((n) => hs.get(n)!).join(" ")} ` });
    }
    return new Map(C.I.units.map((u) => [u.name, apply(u.text, C.edits.get(u.idx) ?? [], "utf8")]));
  };
  for (const x of conv) map.push({ at: at(CO, x.a.decl), text: text(CO, x.a.decl) });
  let so: Map<string, string>, sf: Map<string, string>;
  try {
    so = side(CO, dO, (x) => x.a, check, kept);
    sf = side(CF, dF, (x) => x.b, [], []);
  } catch (x) {
    return none(`配列の書き換えが重なる（${(x as Error).message}）`);
  }
  const byAt = (a: ArrSite, b: ArrSite) => a.at.localeCompare(b.at, undefined, { numeric: true }) || a.text.localeCompare(b.text);
  map.sort(byAt);
  check.sort(byAt);
  kept.sort(byAt);
  if (map.length === 0 && check.length === 0) return none(ARR_NONE, { kept });
  return { orig: so, fixed: sf, map, check, kept, why: null };
}
