import type { Compiled } from "../frontend/solc.ts";
import { lineOf, sideOf, type Side } from "./loops.ts";
import { apply, kindOf, rng, walk, type Edit, type EntryKey, type N } from "./pairs.ts";
import { bare, srcName, wordOf } from "./stub.ts";

export type S3Kind = "arr" | "len" | "dw" | "uf";
export interface S3Note {
  kind: S3Kind;
  at: string;
  text: string;
}
export interface S3Rerun {
  orig: Map<string, string> | null;
  fixed: Map<string, string> | null;
  applied: S3Kind[];
  sites: S3Note[];
  bounds: string[];
  why: string | null;
}

export const DW_LIM = "0x" + "f".repeat(45) + "e" + "0".repeat(18);
export const UF_TAG = 0x300000000;

const tsOf = (n: N | undefined | null): string => String(n?.typeDescriptions?.typeString ?? "");
const isDynStorageArray = (ts: string): boolean => /\[\] storage (ref|pointer)$/.test(ts);
const isMsgSender = (e: N): boolean => e.nodeType === "MemberAccess" && e.memberName === "sender" && (e.expression as N)?.nodeType === "Identifier" && (e.expression as N).name === "msg";

function sideEffects(e: N): boolean {
  let bad = false;
  walk(e, (n) => {
    if (n.nodeType === "FunctionCall" && n.kind !== "typeConversion") bad = true;
    else if (n.nodeType === "Assignment" || n.nodeType === "NewExpression") bad = true;
    else if (n.nodeType === "UnaryOperation" && ["++", "--", "delete"].includes(String(n.operator))) bad = true;
  });
  return bad;
}

interface Ctx {
  S: Side;
  parent: Map<number, N>;
  edits: Map<number, Edit[]>;
  helpers: Map<number, Map<string, string>>;
  ver: [number, number, number];
}
const text = (C: Ctx, n: N): string => {
  const r = rng(n.src as string);
  return C.S.I.units.find((u) => u.idx === r.f)!.text.subarray(r.s, r.e).toString("utf8");
};
const add = (C: Ctx, f: number, e: Edit) => C.edits.set(f, [...(C.edits.get(f) ?? []), e]);
const at = (C: Ctx, n: N): string => {
  const l = lineOf(C.S, n);
  return `${l.unit}:${l.line}`;
};
const view = (ver: [number, number, number]) => (ver[0] > 0 || ver[1] > 4 || (ver[1] === 4 && ver[2] >= 17) ? " view" : "");
const helper = (C: Ctx, cd: N, name: string, def: string) => {
  const m = C.helpers.get(cd.id) ?? new Map<string, string>();
  C.helpers.set(cd.id, m);
  if (!m.has(name)) m.set(name, def);
};
const reachBodies = (S: Side): N[] =>
  [...S.reach].map((id) => S.I.byId.get(id)).filter((fd): fd is N => !!fd && !!fd.body && (fd.nodeType === "FunctionDefinition" || fd.nodeType === "ModifierDefinition"));
const declNames = (S: Side): Set<string> => {
  const s = new Set<string>();
  for (const n of S.I.byId.values()) if (typeof n.name === "string" && n.name !== "") s.add(n.name);
  return s;
};

interface ArrUse {
  kind: "index" | "length" | "push" | "pop";
  node: N;
}
interface ArrCand {
  decl: N;
  cd: N;
  key: string;
  uses: ArrUse[];
  other: string | null;
  used: boolean;
}

function arrCands(C: Ctx, key: EntryKey): Map<string, ArrCand> {
  const { S, parent } = C;
  const out = new Map<string, ArrCand>();
  const byDecl = new Map<number, ArrCand>();
  for (const n of S.I.byId.values()) {
    if (n.nodeType !== "VariableDeclaration" || n.stateVariable !== true) continue;
    const tn = n.typeName as N | undefined;
    if (tn?.nodeType !== "ArrayTypeName" || tn.length) continue;
    const bt = tn.baseType as N;
    let ok = false;
    if (bt.nodeType === "ElementaryTypeName") ok = !/^(string|bytes)$/.test(String(bt.name ?? tsOf(bt)));
    else if (bt.nodeType === "UserDefinedTypeName") ok = ["StructDefinition", "EnumDefinition", "ContractDefinition"].includes(String(S.I.byId.get(bt.referencedDeclaration as number)?.nodeType));
    if (!ok) continue;
    const cd = S.I.owner.get(n.id);
    if (!cd || cd.nodeType !== "ContractDefinition") continue;
    const c: ArrCand = { decl: n, cd, key: `${cd.name}.${n.name}`, uses: [], other: null, used: false };
    if (n.value) c.other = "初期値がある";
    if (n.visibility === "public" && key === `${n.name}(uint256)`) c.other = "比べる入口がその getter";
    out.set(c.key, c);
    byDecl.set(n.id, c);
  }
  if (byDecl.size === 0) return out;
  const inReach = new Set<number>();
  for (const b of reachBodies(S)) walk(b, (x) => inReach.add(x.id));
  for (const u of S.I.units)
    walk(u.ast, (n) => {
      if (n.nodeType === "InlineAssembly") {
        const refs: number[] = [];
        for (const r of (n.externalReferences ?? []) as Record<string, any>[]) {
          if (typeof r.declaration === "number") refs.push(r.declaration);
          for (const q of Object.values(r)) if (q && typeof q === "object" && typeof (q as { declaration?: unknown }).declaration === "number") refs.push((q as { declaration: number }).declaration);
        }
        for (const id of refs) {
          const c = byDecl.get(id);
          if (c) c.other ??= "インラインアセンブリから参照される";
        }
        return;
      }
      if (n.nodeType === "MemberAccess" && byDecl.has(n.referencedDeclaration as number)) {
        byDecl.get(n.referencedDeclaration as number)!.other ??= `\`${text(C, n)}\` で参照される`;
        return;
      }
      if (n.nodeType !== "Identifier") return;
      const c = byDecl.get(n.referencedDeclaration as number);
      if (!c) return;
      if (inReach.has(n.id)) c.used = true;
      const p = parent.get(n.id);
      const gp = p ? parent.get(p.id) : undefined;
      const ggp = gp ? parent.get(gp.id) : undefined;
      if (p?.nodeType === "IndexAccess" && p.baseExpression === n && p.indexExpression) return void c.uses.push({ kind: "index", node: p.indexExpression as N });
      if (p?.nodeType === "MemberAccess" && p.expression === n) {
        const mem = String(p.memberName);
        if (mem === "length") {
          const lv = (gp?.nodeType === "Assignment" && gp.leftHandSide === p) || (gp?.nodeType === "UnaryOperation" && ["++", "--", "delete"].includes(String(gp.operator)));
          if (!lv) return void c.uses.push({ kind: "length", node: p });
        }
        const stmt = gp?.nodeType === "FunctionCall" && gp.expression === p && ggp?.nodeType === "ExpressionStatement";
        if (mem === "push" && stmt && (gp!.arguments as N[]).length === 1) return void c.uses.push({ kind: "push", node: p });
        if (mem === "pop" && stmt && (gp!.arguments as N[]).length === 0) return void c.uses.push({ kind: "pop", node: p });
      }
      c.other ??= `\`${text(C, p ?? n)}\``;
    });
  return out;
}

function arrEdits(C: Ctx, c: ArrCand, lenName: string): void {
  const { S } = C;
  const d = c.decl;
  const x = String(d.name);
  const D = String(c.cd.name);
  const tn = d.typeName as N;
  const bt = tn.baseType as N;
  const btText = text(C, bt);
  const isStruct = bt.nodeType === "UserDefinedTypeName" && S.I.byId.get(bt.referencedDeclaration as number)?.nodeType === "StructDefinition";
  const tr = rng(tn.src as string);
  add(C, tr.f, { s: tr.s, e: tr.e, t: `mapping(uint256 => ${btText})` });
  const dr = rng(d.src as string);
  const u = S.I.units.find((y) => y.idx === dr.f)!;
  const semi = u.text.indexOf(";", dr.e);
  add(C, dr.f, { s: semi + 1, e: semi + 1, t: ` uint256 internal ${lenName};` });
  const v = view(C.ver);
  const ix = `__ceiIx_${D}_${x}`, push = `__ceiPush_${D}_${x}`, pop = `__ceiPop_${D}_${x}`;
  for (const us of c.uses) {
    const r = rng(us.node.src as string);
    if (us.kind === "index") {
      add(C, r.f, { s: r.s, e: r.s, t: `${ix}(` });
      add(C, r.f, { s: r.e, e: r.e, t: `)` });
      helper(C, c.cd, ix, `\n    function ${ix}(uint256 __i) internal${v} returns (uint256) {\n        if (__i >= ${lenName}) { assembly { revert(0, 0) } }\n        return __i;\n    }\n`);
    } else if (us.kind === "length") add(C, r.f, { s: r.s, e: r.e, t: lenName });
    else if (us.kind === "push") {
      add(C, r.f, { s: r.s, e: r.e, t: push });
      helper(C, c.cd, push, `\n    function ${push}(${btText}${isStruct ? " memory" : ""} __v) internal {\n        ${x}[${lenName}] = __v;\n        ${lenName} += 1;\n    }\n`);
    } else {
      add(C, r.f, { s: r.s, e: r.e, t: pop });
      helper(C, c.cd, pop, `\n    function ${pop}() internal {\n        if (${lenName} == 0) { assembly { revert(0, 0) } }\n        delete ${x}[${lenName} - 1];\n        ${lenName} -= 1;\n    }\n`);
    }
  }
}

function mapChain(C: Ctx, e: N): { root: N; keys: N[] } | null {
  const keys: N[] = [];
  let cur = e;
  while (cur.nodeType === "IndexAccess" && bare(tsOf(cur.baseExpression as N)).startsWith("mapping(")) {
    keys.unshift(cur.indexExpression as N);
    cur = cur.baseExpression as N;
  }
  if (cur.nodeType !== "Identifier") return null;
  const root = C.S.I.byId.get(cur.referencedDeclaration as number);
  if (!root || root.nodeType !== "VariableDeclaration" || root.stateVariable !== true) return null;
  return { root, keys };
}
function changesLength(C: Ctx, body: N, root: N): boolean {
  let bad = false;
  const rootOf = (e: N): number | null => {
    let cur = e;
    while (cur.nodeType === "IndexAccess" || cur.nodeType === "MemberAccess") cur = (cur.nodeType === "IndexAccess" ? cur.baseExpression : cur.expression) as N;
    return cur.nodeType === "Identifier" ? (cur.referencedDeclaration as number) : null;
  };
  walk(body, (n) => {
    if (n.nodeType === "MemberAccess" && ["push", "pop", "length"].includes(String(n.memberName)) && rootOf(n.expression as N) === root.id) {
      const p = C.parent.get(n.id);
      if (n.memberName !== "length" || (p?.nodeType === "Assignment" && p.leftHandSide === n) || (p?.nodeType === "UnaryOperation" && ["++", "--", "delete"].includes(String(p.operator)))) bad = true;
    }
  });
  return bad;
}

function lenEdits(C: Ctx, conv: Map<number, string>, notes: S3Note[], bounds: Set<string>): void {
  for (const fd of reachBodies(C.S)) {
    walk(fd.body, (loop) => {
      if (loop.nodeType !== "ForStatement") return;
      const init = loop.initializationExpression as N | null;
      const cond = loop.condition as N | null;
      const decl = init?.nodeType === "VariableDeclarationStatement" && (init.declarations as N[])?.length === 1 ? (init.declarations as N[])[0]! : null;
      const A = init?.initialValue as N | null;
      if (!decl || !A || A.nodeType !== "Literal" || String(A.value) !== "0" || cond?.nodeType !== "BinaryOperation" || cond.operator !== "<") return;
      const left = cond.leftExpression as N, right = cond.rightExpression as N;
      if (left.nodeType !== "Identifier" || left.referencedDeclaration !== decl.id) return;
      if (right.nodeType !== "MemberAccess" || right.memberName !== "length") return;
      const X = right.expression as N;
      if (!isDynStorageArray(tsOf(X))) return;
      let xt: string;
      let root: N;
      if (X.nodeType === "Identifier") {
        const d = C.S.I.byId.get(X.referencedDeclaration as number);
        if (!d || d.nodeType !== "VariableDeclaration" || d.stateVariable !== true) return;
        root = d;
        xt = conv.get(d.id) ?? `${text(C, X)}.length`;
      } else {
        const ch = mapChain(C, X);
        if (!ch || ch.keys.some(sideEffects)) return;
        root = ch.root;
        xt = `${text(C, X)}.length`;
      }
      if (changesLength(C, loop.body as N, root)) return;
      const r = rng(loop.src as string);
      add(C, r.f, { s: r.s, e: r.s, t: `{ require(${xt} == 1); ` });
      add(C, r.f, { s: r.e, e: r.e, t: ` }` });
      const fn = `${C.S.I.owner.get(fd.id)?.name ?? "?"}.${fd.nodeType === "ModifierDefinition" ? `modifier ${fd.name}` : fd.name || kindOf(fd)}`;
      notes.push({ kind: "len", at: at(C, loop), text: `${fn} の ${text(C, X)}.length` });
      bounds.add(`${fn} の ${text(C, X)} の長さを 1 に固定した（ループ 1 回）`);
    });
  }
}

function writesOf(fd: N): Set<number> {
  const w = new Set<number>();
  const rootId = (e: N | undefined): void => {
    if (e?.nodeType === "Identifier") w.add(e.referencedDeclaration as number);
    else if (e?.nodeType === "TupleExpression") for (const x of (e.components ?? []) as N[]) rootId(x ?? undefined);
  };
  walk(fd.body, (n) => {
    if (n.nodeType === "Assignment") rootId(n.leftHandSide as N);
    else if (n.nodeType === "UnaryOperation" && ["++", "--", "delete"].includes(String(n.operator))) rootId(n.subExpression as N);
  });
  return w;
}

function dwFn(C: Ctx, D: string, v: string, keyTs: string[]): string {
  const [maj, min] = C.ver;
  const v05 = maj > 0 || min >= 5;
  const slot = maj > 0 || min >= 7 ? `${v}.slot` : `${v}_slot`;
  const ps = keyTs.map((t, i) => `${srcName(t)} __k${i}`).join(", ");
  const ws = keyTs.map((t, i) => `        uint256 __w${i} = ${wordOf(`__k${i}`, t, v05)};\n`).join("");
  let asm = `            mstore(0x00, __w0) mstore(0x20, ${slot})\n`;
  for (let i = 1; i < keyTs.length; i++) asm += `            mstore(0x20, keccak256(0x00, 0x40)) mstore(0x00, __w${i})\n`;
  asm += `            mstore(0x00, keccak256(0x00, 0x40))\n`;
  asm += `            if iszero(lt(keccak256(0x00, 0x20), ${DW_LIM})) { revert(0, 0) }\n`;
  asm += `            mstore(0x00, 0) mstore(0x20, 0)\n`;
  const last = keyTs.length - 1;
  return `\n    function __ceiDw_${D}_${v}(${ps}) internal${view(C.ver)} returns (${srcName(keyTs[last]!)}) {\n${ws}        assembly {\n${asm}        }\n        return __k${last};\n    }\n`;
}

function dwEdits(C: Ctx, notes: S3Note[]): void {
  const { S } = C;
  const v05 = C.ver[0] > 0 || C.ver[1] >= 5;
  for (const fd of reachBodies(S)) {
    const params = new Set((((fd.parameters as N | undefined)?.parameters as N[]) ?? []).map((p) => p.id));
    const written = writesOf(fd);
    const startable = (e: N): boolean => {
      if (e.nodeType === "Literal" || isMsgSender(e)) return true;
      if (e.nodeType !== "Identifier") return false;
      const d = S.I.byId.get(e.referencedDeclaration as number);
      if (!d || d.nodeType !== "VariableDeclaration") return false;
      if (d.constant === true && d.stateVariable === true) return true;
      return params.has(d.id) && !written.has(d.id);
    };
    const starts = new Map<string, N>();
    const shownOf = new Map<string, string>();
    walk(fd.body, (n) => {
      if (n.nodeType !== "IndexAccess" || !n.indexExpression) return;
      const B = n.baseExpression as N;
      if (!isDynStorageArray(tsOf(B)) || B.nodeType !== "IndexAccess") return;
      const ch = mapChain(C, B);
      if (!ch || ch.keys.length === 0) return;
      const keyTs: string[] = [];
      let tn = ch.root.typeName as N | undefined;
      for (let i = 0; i < ch.keys.length; i++) {
        if (tn?.nodeType !== "Mapping") return;
        keyTs.push(tsOf(tn.keyType as N));
        tn = tn.valueType as N;
      }
      if (tn?.nodeType !== "ArrayTypeName" || tn.length || keyTs.some((t) => wordOf("x", t, v05) === null)) return;
      const cd = S.I.owner.get(ch.root.id)!;
      const name = `__ceiDw_${cd.name}_${ch.root.name}`;
      helper(C, cd, name, dwFn(C, String(cd.name), String(ch.root.name), keyTs));
      const shown = `${ch.root.name}[${ch.keys.map((k) => text(C, k)).join("][")}]`;
      if (ch.keys.every(startable)) {
        const call = `${name}(${ch.keys.map((k) => text(C, k)).join(", ")});`;
        const old = starts.get(call);
        if (!old || rng(n.src as string).s < rng(old.src as string).s) starts.set(call, n);
        shownOf.set(call, shown);
        return;
      }
      if (ch.keys.slice(0, -1).some(sideEffects)) return;
      const lastK = ch.keys[ch.keys.length - 1]!;
      const r = rng(lastK.src as string);
      add(C, r.f, { s: r.s, e: r.s, t: `${name}(${ch.keys.slice(0, -1).map((k) => `${text(C, k)}, `).join("")}` });
      add(C, r.f, { s: r.e, e: r.e, t: `)` });
      notes.push({ kind: "dw", at: at(C, n), text: shown });
    });
    if (starts.size > 0) {
      const br = rng(fd.body.src as string);
      add(C, br.f, { s: br.s + 1, e: br.s + 1, t: [...starts.keys()].map((x) => `\n        ${x}`).join("") });
      for (const [call, n] of starts) notes.push({ kind: "dw", at: at(C, n), text: shownOf.get(call)! });
    }
  }
}

const BUILTIN_CALLS = new Set(["require", "assert", "revert"]);

function ufTarget(S: Side, fd: N): string | null {
  const cd = S.I.owner.get(fd.id);
  if (!cd || cd.contractKind !== "library" || fd.nodeType !== "FunctionDefinition" || !fd.body || kindOf(fd) !== "function") return null;
  if (fd.visibility !== "internal" && fd.visibility !== "private") return null;
  const ps = ((fd.parameters as N).parameters ?? []) as N[];
  const rs = ((fd.returnParameters as N).parameters ?? []) as N[];
  if (ps.length < 2 || ps.length > 3 || rs.length !== 1) return null;
  if (!ps.every((p) => p.name)) return null;
  if (bare(tsOf(ps[0])) !== "uint256" || bare(tsOf(ps[1])) !== "uint256" || bare(tsOf(rs[0])) !== "uint256") return null;
  if (ps.length === 3 && (bare(tsOf(ps[2])) !== "string" || ps[2]!.storageLocation !== "memory")) return null;
  if ((fd.modifiers ?? []).length > 0) return null;
  const own = new Set<number>();
  walk(fd, (n) => {
    if (n.nodeType === "VariableDeclaration") own.add(n.id);
  });
  let ok = true;
  let arith = false;
  walk(fd.body, (n) => {
    switch (n.nodeType) {
      case "Identifier": {
        const d = S.I.byId.get(n.referencedDeclaration as number);
        if (d ? !own.has(d.id) : !BUILTIN_CALLS.has(String(n.name))) ok = false;
        break;
      }
      case "FunctionCall": {
        const fe = n.expression as N;
        if (n.kind === "typeConversion") break;
        if (!(fe.nodeType === "Identifier" && BUILTIN_CALLS.has(String(fe.name)) && !S.I.byId.has(fe.referencedDeclaration as number))) ok = false;
        break;
      }
      case "MemberAccess":
      case "InlineAssembly":
      case "IndexAccess":
      case "NewExpression":
      case "FunctionCallOptions":
        ok = false;
        break;
      case "BinaryOperation":
        if (["*", "/", "%"].includes(String(n.operator)) && !/^(int_const|rational_const) /.test(tsOf(n))) arith = true;
        break;
    }
  });
  if (!ok || !arith) return null;
  const sig = ps.map((p) => bare(tsOf(p))).join(",");
  return `${cd.name}.${fd.name}(${sig})`;
}

function ufTargets(S: Side): Map<string, N> {
  const m = new Map<string, N>();
  for (const id of S.reach) {
    const fd = S.I.byId.get(id);
    if (!fd) continue;
    const k = ufTarget(S, fd);
    if (k) m.set(k, fd);
  }
  return m;
}

export function ufHelpers(ver: [number, number, number]): string {
  const v05 = ver[0] > 0 || ver[1] >= 5;
  const mut = view(ver) !== "";
  const org = v05 ? "origin()" : "origin";
  const body = `        assembly {\n            let __ceiUk := blockhash(add(blockhash(add(blockhash(add(${org}, tag)), a)), b))\n            if and(blockhash(add(__ceiUk, 1)), 1) { revert(0, 0) }\n            r := blockhash(__ceiUk)\n        }\n`;
  if (!mut) return `\n    function __ceiUfS(uint256 tag, uint256 a, uint256 b) private returns (uint256 r) {\n${body}    }\n`;
  return (
    `\n    function __ceiUfV(uint256 tag, uint256 a, uint256 b) private view returns (uint256 r) {\n${body}    }\n` +
    `\n    function __ceiUfS(uint256 tag, uint256 a, uint256 b) private pure returns (uint256 r) {\n` +
    `        function(uint256, uint256, uint256) internal view returns (uint256) f = __ceiUfV;\n` +
    `        function(uint256, uint256, uint256) internal pure returns (uint256) g;\n` +
    `        assembly { g := f }\n` +
    `        r = g(tag, a, b);\n    }\n`
  );
}

const none = (why: string): S3Rerun => ({ orig: null, fixed: null, applied: [], sites: [], bounds: [], why });

export function s3RerunSources(orig: Compiled, fixed: Compiled, contract: string, key: EntryKey): S3Rerun {
  const O = sideOf(orig, contract, key), F = sideOf(fixed, contract, key);
  if (!O || !F) return none("入口を見つけられない");
  const ctx = (S: Side): Ctx => ({ S, parent: S.parent, edits: new Map(), helpers: new Map(), ver: S.c.solc.version });
  const CO = ctx(O), CF = ctx(F);
  const notes: S3Note[] = [];
  const bounds = new Set<string>();
  const applied = new Set<S3Kind>();

  const ao = arrCands(CO, key), af = arrCands(CF, key);
  const names = new Set([...declNames(O), ...declNames(F)]);
  const convO = new Map<number, string>(), convF = new Map<number, string>();
  for (const [k, a] of ao) {
    const b = af.get(k);
    if (!b || a.other || b.other || !(a.used || b.used)) continue;
    const len = names.has(`${a.decl.name}_len`) ? `__ceiLen_${a.decl.name}` : `${a.decl.name}_len`;
    arrEdits(CO, a, len);
    arrEdits(CF, b, len);
    convO.set(a.decl.id, len);
    convF.set(b.decl.id, len);
    notes.push({ kind: "arr", at: at(CO, a.decl), text: text(CO, a.decl) });
    applied.add("arr");
  }
  const nO: S3Note[] = [], nF: S3Note[] = [];
  lenEdits(CO, convO, nO, bounds);
  lenEdits(CF, convF, nF, bounds);
  notes.push(...nO);
  if (nO.length + nF.length > 0) applied.add("len");
  const dO: S3Note[] = [], dF: S3Note[] = [];
  dwEdits(CO, dO);
  dwEdits(CF, dF);
  notes.push(...dO);
  if (dO.length + dF.length > 0) applied.add("dw");
  const uo = ufTargets(O), uf = ufTargets(F);
  const both = [...uo.keys()].filter((k) => uf.has(k)).sort();
  both.forEach((k, i) => {
    const tag = `0x${(UF_TAG + i + 1).toString(16)}`;
    for (const [C, fd] of [[CO, uo.get(k)!], [CF, uf.get(k)!]] as const) {
      const ps = ((fd.parameters as N).parameters ?? []) as N[];
      const br = rng(fd.body.src as string);
      add(C, br.f, { s: br.s, e: br.e, t: `{\n        return __ceiUfS(${tag}, ${ps[0]!.name}, ${ps[1]!.name});\n    }` });
      helper(C, C.S.I.owner.get(fd.id)!, "__ceiUfS", ufHelpers(C.ver));
    }
    notes.push({ kind: "uf", at: at(CO, uo.get(k)!), text: k });
    applied.add("uf");
  });

  if (applied.size === 0) return none("当たる形が無い");
  const build = (C: Ctx): Map<string, string> => {
    for (const [cid, hs] of C.helpers) {
      const cd = C.S.I.byId.get(cid)!;
      const r = rng(cd.src as string);
      add(C, r.f, { s: r.e - 1, e: r.e - 1, t: [...hs.keys()].sort().map((n) => hs.get(n)!).join("") });
    }
    return new Map(C.S.I.units.map((u) => [u.name, apply(u.text, C.edits.get(u.idx) ?? [], "utf8")]));
  };
  let so: Map<string, string>, sf: Map<string, string>;
  try {
    so = build(CO);
    sf = build(CF);
  } catch (x) {
    return none(`書き換えが重なる（${(x as Error).message}）`);
  }
  const order: S3Kind[] = ["arr", "len", "dw", "uf"];
  notes.sort((a, b) => order.indexOf(a.kind) - order.indexOf(b.kind) || a.at.localeCompare(b.at, undefined, { numeric: true }));
  return { orig: so, fixed: sf, applied: order.filter((k) => applied.has(k)), sites: notes, bounds: [...bounds].sort(), why: null };
}
