import type { Compiled } from "../frontend/solc.ts";
import { lineOf, sideOf, type Side } from "./loops.ts";
import { apply, internalRef, kindOf, rng, sigOf, walk, type Edit, type EntryKey, type N } from "./pairs.ts";
import { UF_TAG, ufHelpers } from "./s3.ts";

export const STEP_KEY: EntryKey = "__ceiStep()";
const STEP_TAG = UF_TAG + 0x10000;

export interface SplitSite {
  side: "orig" | "fixed";
  at: string;
  text: string;
}
export interface StepPair {
  orig: Map<string, string>;
  fixed: Map<string, string>;
}
export type StepSources =
  | { ok: true; fn: string; step: StepPair; swap: StepPair; opaque: SplitSite[] }
  | { ok: false; fn: string | null; why: string; absent?: true };

const isN = (x: unknown): x is N => typeof x === "object" && x !== null && typeof (x as { nodeType?: unknown }).nodeType === "string";
const tsOf = (n: N | undefined | null): string => String(n?.typeDescriptions?.typeString ?? "");
const SKIP = new Set(["src", "id", "referencedDeclaration", "scope", "nameLocation", "nameLocations", "memberLocation", "documentation", "overloadedDeclarations", "typeDescriptions", "argumentTypes", "functionReturnParameters", "hexValue", "isConstant", "isLValue", "isPure", "lValueRequested", "assignments", "baseFunctions", "functionSelector", "contractScope"]);

function normR(x: unknown, ren: Map<number, string>): unknown {
  if (Array.isArray(x)) return x.map((y) => normR(y, ren));
  if (!x || typeof x !== "object") return x;
  const n = x as Record<string, unknown>;
  if (n.nodeType === "TupleExpression" && Array.isArray(n.components) && n.components.length === 1 && !n.isInlineArray) return normR(n.components[0], ren);
  if (n.nodeType === "Block" && Array.isArray(n.statements) && n.statements.length === 1) return normR(n.statements[0], ren);
  const out: Record<string, unknown> = {};
  for (const k of Object.keys(n).sort()) if (!SKIP.has(k)) out[k] = normR(n[k], ren);
  if (n.nodeType === "Identifier" && typeof n.referencedDeclaration === "number" && ren.has(n.referencedDeclaration)) out.name = ren.get(n.referencedDeclaration);
  if (n.nodeType === "VariableDeclaration" && typeof n.id === "number" && ren.has(n.id)) out.name = ren.get(n.id);
  return out;
}
const same = (a: unknown, b: unknown, ren: Map<number, string> = new Map()): boolean => JSON.stringify(normR(a, ren)) === JSON.stringify(normR(b, ren));
const unwrap = (n: N | undefined | null): N | null => {
  let x = n ?? null;
  while (x && x.nodeType === "TupleExpression" && Array.isArray(x.components) && x.components.length === 1 && !x.isInlineArray) x = x.components[0] as N;
  return x;
};

const unitOf = (S: Side, n: N) => {
  const r = rng(n.src as string);
  return { r, u: S.I.units.find((x) => x.idx === r.f)! };
};
const raw = (S: Side, n: N): string => {
  const { r, u } = unitOf(S, n);
  return u.text.subarray(r.s, r.e).toString("latin1");
};
const show = (S: Side, n: N): string => {
  const { r, u } = unitOf(S, n);
  const s = u.text.subarray(r.s, r.e).toString("utf8").replace(/\s+/g, " ").trim();
  return s.length > 80 ? `${s.slice(0, 77)}…` : s;
};
const at = (S: Side, n: N): string => {
  const l = lineOf(S, n);
  return `${l.unit}:${l.line}`;
};
const FIXED_SIDE = new WeakSet<Side>();
const where = (S: Side, n: N): string => `${FIXED_SIDE.has(S) ? "修正後の " : ""}${at(S, n)}`;
const quote = (S: Side, n: N): string => `\`${show(S, n)}\`（${where(S, n)}）`;

function contractOf(S: Side, t: string): N | null {
  const i = t.lastIndexOf(":");
  const u = S.I.units.find((x) => x.name === t.slice(0, i));
  return ((u?.ast.nodes ?? []) as N[]).find((n) => n.nodeType === "ContractDefinition" && n.name === t.slice(i + 1)) ?? null;
}

function callIn(x: unknown, re: RegExp): N | null {
  let hit: N | null = null;
  walk(x, (m) => {
    if (!hit && m.nodeType === "FunctionCall" && (m.expression as N)?.nodeType === "Identifier" && re.test(String((m.expression as N).name))) hit = m;
  });
  return hit;
}

function closure(S: Side, cd: N, seeds: N[], nodes: unknown[]): Set<number> {
  const I = S.I;
  const lin = ((cd.linearizedBaseContracts ?? []) as number[]).map((id) => I.byId.get(id)).filter((b): b is N => !!b);
  const linIds = new Set(lin.map((b) => b.id));
  const group = (fd: N): N[] => {
    const own = I.owner.get(fd.id);
    if (!own || !linIds.has(own.id) || kindOf(fd) !== "function") return [fd];
    const s = sigOf(fd);
    return lin.flatMap((b) => (b.nodes as N[]).filter((m) => m.nodeType === "FunctionDefinition" && kindOf(m) === "function" && sigOf(m) === s));
  };
  const q: N[] = [...seeds];
  const scan = (x: unknown) =>
    walk(x, (n) => {
      const fd = internalRef(I, n);
      if (fd) q.push(...group(fd));
      if (n.nodeType === "ModifierInvocation") {
        const md = I.byId.get((n.modifierName as N)?.referencedDeclaration as number);
        if (md?.nodeType === "ModifierDefinition") q.push(md);
      }
    });
  scan(nodes);
  const seen = new Set<number>();
  while (q.length) {
    const n = q.shift()!;
    if (seen.has(n.id)) continue;
    seen.add(n.id);
    scan(n.nodeType === "FunctionDefinition" ? [n.modifiers, n.body] : n.body);
  }
  return seen;
}
const defKey = (S: Side, fd: N): string =>
  `${S.I.owner.get(fd.id)?.name ?? "?"}.${fd.nodeType === "ModifierDefinition" ? `modifier ${fd.name}` : kindOf(fd) === "function" ? sigOf(fd) : kindOf(fd)}`;

interface Shape {
  O: Side;
  F: Side;
  ownO: N;
  ownF: N;
  f: N;
  eff: N;
  snd: N;
  fn: string;
}

function readsOnly(S: Side, e: unknown, allowed: Set<number>): N | null {
  let bad: N | null = null;
  const visit = (x: unknown): void => {
    if (bad || !isN(x)) return;
    switch (x.nodeType) {
      case "Literal":
      case "ElementaryTypeNameExpression":
        return;
      case "Identifier": {
        const d = S.I.byId.get(x.referencedDeclaration as number);
        if (d?.nodeType === "VariableDeclaration" && (allowed.has(d.id) || d.constant === true || d.mutability === "constant")) return;
        bad = x;
        return;
      }
      case "MemberAccess": {
        const ex = x.expression as N;
        if (ex?.nodeType === "Identifier" && ex.name === "msg" && !S.I.byId.has(ex.referencedDeclaration as number)) {
          if (x.memberName === "sender" || x.memberName === "value") return;
          bad = x;
          return;
        }
        if (/ storage( |$)/.test(tsOf(ex))) {
          bad = x;
          return;
        }
        return visit(ex);
      }
      case "IndexAccess":
        visit(x.baseExpression);
        return visit(x.indexExpression);
      case "BinaryOperation":
        visit(x.leftExpression);
        return visit(x.rightExpression);
      case "UnaryOperation":
        if (["-", "!", "~"].includes(String(x.operator))) return visit(x.subExpression);
        bad = x;
        return;
      case "Conditional":
        visit(x.condition);
        visit(x.trueExpression);
        return visit(x.falseExpression);
      case "TupleExpression":
        for (const c of (x.components ?? []) as unknown[]) visit(c);
        return;
      case "FunctionCall":
        if (x.kind === "typeConversion") {
          for (const a of (x.arguments ?? []) as unknown[]) visit(a);
          return;
        }
        bad = x;
        return;
      default:
        bad = x;
    }
  };
  if (Array.isArray(e)) e.forEach(visit);
  else visit(e);
  return bad;
}

function typeWhy(S: Side, decl: N): string | null {
  const tn = decl.typeName as N | undefined;
  if (!tn) return "型が書かれていない";
  if (convOf(S, tn, () => "0") !== null) return null;
  return `型 \`${show(S, tn)}\` は扱わない（値型と、要素が値型だけの struct だけを扱う）`;
}

function convOf(S: Side, tn: N, word: () => string): string | null {
  const v06 = S.c.solc.version[0] > 0 || S.c.solc.version[1] >= 6;
  const addr = (w: string, pay: boolean) => (pay && v06 ? `payable(address(uint160(${w})))` : `address(uint160(${w}))`);
  if (tn.nodeType === "ElementaryTypeName") {
    const nm = String(tn.name);
    if (nm === "bool") return `(${word()} != 0)`;
    if (nm === "address") return addr(word(), tn.stateMutability === "payable");
    if (/^uint\d*$/.test(nm)) return `${nm}(${word()})`;
    if (/^int\d*$/.test(nm)) return `${nm}(int256(${word()}))`;
    if (/^bytes\d+$/.test(nm) || nm === "byte") return `${nm}(bytes32(${word()}))`;
    return null;
  }
  if (tn.nodeType === "UserDefinedTypeName") {
    const d = S.I.byId.get(tn.referencedDeclaration as number);
    const name = raw(S, tn);
    if (d?.nodeType === "EnumDefinition") return `${name}(${word()})`;
    if (d?.nodeType === "ContractDefinition") return `${name}(${addr(word(), true)})`;
    if (d?.nodeType === "StructDefinition") {
      const ms = (d.members ?? []) as N[];
      if (ms.length === 0) return null;
      const parts: string[] = [];
      for (const m of ms) {
        if ((m.typeName as N | undefined)?.nodeType !== "ElementaryTypeName") return null;
        const c = convOf(S, m.typeName as N, word);
        if (c === null) return null;
        parts.push(c);
      }
      return `${name}(${parts.join(", ")})`;
    }
  }
  return null;
}
function leavesOf(S: Side, tn: N, x: string): string[] {
  if (tn.nodeType === "UserDefinedTypeName") {
    const d = S.I.byId.get(tn.referencedDeclaration as number);
    if (d?.nodeType === "ContractDefinition") return [`address(${x})`];
    if (d?.nodeType === "StructDefinition") return ((d.members ?? []) as N[]).map((m) => `${x}.${m.name}`);
  }
  return [x];
}
const isStruct = (S: Side, decl: N): boolean => {
  const tn = decl.typeName as N | undefined;
  return tn?.nodeType === "UserDefinedTypeName" && S.I.byId.get(tn.referencedDeclaration as number)?.nodeType === "StructDefinition";
};
const declText = (S: Side, decl: N, name: string): string => `${raw(S, decl.typeName as N)}${isStruct(S, decl) ? " memory" : ""} ${name}`;
const paramsOf = (fd: N, k: "parameters" | "returnParameters"): N[] => ((fd[k] as N | undefined)?.parameters ?? []) as N[];

export function splitShape(orig: Compiled, fixed: Compiled, contract: string, key: EntryKey): Shape | { fn: string | null; why: string; absent?: true } {
  const O = sideOf(orig, contract, key), F = sideOf(fixed, contract, key);
  if (!O || !F) return { fn: null, why: "入口を見つけられない" };
  FIXED_SIDE.add(F);
  const cdO = contractOf(O, contract), cdF = contractOf(F, contract);
  if (!cdO || !cdF) return { fn: null, why: "契約を見つけられない" };
  const stO = ((O.entry.body as N | undefined)?.statements ?? []) as N[];
  const stF = ((F.entry.body as N | undefined)?.statements ?? []) as N[];
  const RE_EFF = /^__ceiSplit_\w+_effects$/, RE_SND = /^__ceiSplit_\w+_send$/;
  const js = stF.map((s, i) => (s.nodeType === "ForStatement" && callIn(s, RE_EFF) ? i : -1)).filter((i) => i >= 0);
  if (js.length === 0) {
    if (callIn(F.entry.body, RE_EFF)) return { fn: null, why: "ループの呼び出しを 2 つの関数に分けた修正のループが、入口の関数の本体の直下の文でない" };
    return { fn: null, why: "入口の関数に、ループの呼び出しを 2 つの関数に分けた修正が無い", absent: true };
  }
  if (js.length > 1) return { fn: null, why: "入口の関数に、ループの呼び出しを 2 つの関数に分けた修正のループが 2 組以上ある" };
  const j1 = js[0]!;
  const L1 = stF[j1]!, L2 = stF[j1 + 1];
  const effCall = callIn(L1, RE_EFF)!;
  const sndCall = L2?.nodeType === "ForStatement" ? callIn(L2, RE_SND) : null;
  if (!L2 || !sndCall) return { fn: null, why: `書き込みの部分を呼ぶループ ${quote(F, L1)} の直後に、送金の部分を呼ぶループが無い` };
  let d0 = j1;
  while (d0 > 0) {
    const s = stF[d0 - 1]!;
    const ds = (s.declarations ?? []) as (N | null)[];
    if (s.nodeType === "VariableDeclarationStatement" && ds.length === 1 && ds[0] && String(ds[0].name).startsWith("__ceiVal")) d0--;
    else break;
  }
  const D = stF.slice(d0, j1);
  const m = D.length;
  if (stO.length !== stF.length - m - 1) return { fn: null, why: "元と修正後の入口の関数で、ループの外の文の数が違う" };
  const Lo = stO[d0]!;
  for (let i = 0; i < d0; i++) if (!same(stO[i], stF[i])) return { fn: null, why: `ループの前の文が元と修正後で違う（${quote(F, stF[i]!)}）` };
  for (let i = d0 + 1; i < stO.length; i++) if (!same(stO[i], stF[i + m + 1])) return { fn: null, why: `ループの後の文が元と修正後で違う（${quote(F, stF[i + m + 1]!)}）` };
  for (const k of ["parameters", "returnParameters", "modifiers", "visibility", "stateMutability", "kind", "name"]) {
    if (!same(O.entry[k], F.entry[k])) return { fn: null, why: "入口の関数の見出し（引数・戻り値・modifier）が元と修正後で違う" };
  }
  if (Lo.nodeType !== "ForStatement") return { fn: null, why: `元の入口の関数の ${quote(O, Lo)} が for 文でない` };
  const bodyO = Lo.body as N;
  const sts = bodyO?.nodeType === "Block" ? ((bodyO.statements ?? []) as N[]) : [bodyO];
  if (sts.length !== 1 || sts[0]?.nodeType !== "ExpressionStatement") return { fn: null, why: `元のループ ${quote(O, Lo)} の本体が、呼び出しの文 1 つでない` };
  const s = sts[0]!;
  const ex = s.expression as N;
  const lhs = ex.nodeType === "Assignment" ? (ex.leftHandSide as N) : null;
  if (ex.nodeType === "Assignment" && ex.operator !== "=") return { fn: null, why: `元のループの本体 ${quote(O, s)} の代入が \`=\` でない` };
  const call = unwrap(ex.nodeType === "Assignment" ? (ex.rightHandSide as N) : ex);
  const f = call?.nodeType === "FunctionCall" && call.kind === "functionCall" && (call.expression as N)?.nodeType === "Identifier" ? internalRef(O.I, call.expression as N) : null;
  if (!call || !f || !f.body) return { fn: null, why: `元のループの本体 ${quote(O, s)} が、本体のある内部関数の呼び出しでない` };
  const fOwn = O.I.owner.get(f.id);
  if (fOwn?.nodeType !== "ContractDefinition") return { fn: null, why: `呼び先 ${quote(O, f)} が契約の中の関数でない` };
  const fn = `${fOwn.name}.${f.name}`;
  if (String((effCall.expression as N).name) !== `__ceiSplit_${f.name}_effects` || String((sndCall.expression as N).name) !== `__ceiSplit_${f.name}_send`) {
    return { fn, why: `修正後のループが呼ぶ関数が、元のループの呼び先 \`${f.name}\` を分けた関数でない` };
  }
  const eff = F.I.byId.get((effCall.expression as N).referencedDeclaration as number);
  const snd = F.I.byId.get((sndCall.expression as N).referencedDeclaration as number);
  if (eff?.nodeType !== "FunctionDefinition" || snd?.nodeType !== "FunctionDefinition" || !eff.body || !snd.body) return { fn, why: "分けた 2 つの関数の定義を見つけられない" };
  const head = (L: N): { v: N; e0: N; x: N } | null => {
    const init = L.initializationExpression as N | undefined;
    const ds = (init?.declarations ?? []) as (N | null)[];
    if (init?.nodeType !== "VariableDeclarationStatement" || ds.length !== 1 || !ds[0] || !init.initialValue) return null;
    const v = ds[0];
    const isV = (n: N | undefined) => n?.nodeType === "Identifier" && n.referencedDeclaration === v.id;
    const c = L.condition as N | undefined;
    if (c?.nodeType !== "BinaryOperation" || c.operator !== "<" || !isV(c.leftExpression as N)) return null;
    const st = (L.loopExpression as N | undefined)?.expression as N | undefined;
    const step =
      (st?.nodeType === "UnaryOperation" && st.operator === "++" && isV(st.subExpression as N)) ||
      (st?.nodeType === "Assignment" && st.operator === "+=" && isV(st.leftHandSide as N) && (st.rightHandSide as N)?.nodeType === "Literal" && (st.rightHandSide as N).value === "1");
    if (!step) return null;
    return { v, e0: init.initialValue as N, x: c.rightExpression as N };
  };
  const hO = head(Lo), h1 = head(L1), h2 = head(L2);
  if (!hO) return { fn, why: `元のループ ${quote(O, Lo)} の見出しが \`for (uint256 i = 初め; i < 終わり; i++)\` の形でない` };
  if (!h1 || !h2) return { fn, why: "修正後の 2 つのループの見出しが、元のループと同じ形でない" };
  const ren = (...vs: N[]) => new Map(vs.map((v) => [v.id as number, "$i"] as const));
  for (const k of ["initializationExpression", "condition", "loopExpression"]) {
    if (!same(Lo[k], L1[k], ren(hO.v, h1.v)) || !same(Lo[k], L2[k], ren(hO.v, h2.v))) return { fn, why: "修正後の 2 つのループの見出しが、元のループと同じでない" };
  }
  const isIdx = (n: N | undefined, v: N) => {
    const b = unwrap(n);
    return b?.nodeType === "BinaryOperation" && b.operator === "-" && (b.leftExpression as N)?.nodeType === "Identifier" && (b.leftExpression as N).referencedDeclaration === v.id && same(b.rightExpression, hO.e0);
  };
  const b1 = ((L1.body as N)?.statements ?? []) as N[];
  const effSt = b1[0];
  const pass = paramsOf(eff, "returnParameters");
  const effDecls = (effSt?.declarations ?? []) as (N | null)[];
  const effOk =
    m === 0
      ? effSt?.nodeType === "ExpressionStatement" && effSt.expression === effCall
      : effSt?.nodeType === "VariableDeclarationStatement" && effSt.initialValue === effCall && effDecls.length === m && effDecls.every((d) => !!d);
  if (!effOk || b1.length !== m + 1 || pass.length !== m) return { fn, why: `書き込みの部分を呼ぶループ ${quote(F, L1)} の本体が、呼び出しと渡す値を配列に入れる文だけでない` };
  for (let q = 0; q < m; q++) {
    const dq = (D[q]!.declarations as N[])[0]!;
    const a = b1[q + 1]!.expression as N | undefined;
    const l = a?.leftHandSide as N | undefined;
    const ok =
      a?.nodeType === "Assignment" &&
      a.operator === "=" &&
      l?.nodeType === "IndexAccess" &&
      (l.baseExpression as N)?.nodeType === "Identifier" &&
      (l.baseExpression as N).referencedDeclaration === dq.id &&
      isIdx(l.indexExpression as N, h1.v) &&
      (a.rightHandSide as N)?.nodeType === "Identifier" &&
      (a.rightHandSide as N).referencedDeclaration === effDecls[q]!.id;
    if (!ok) return { fn, why: `渡す値を配列に入れる文 ${quote(F, b1[q + 1]!)} が、\`配列[i - 初め] = 値\` の形でない` };
    const nw = D[q]!.initialValue as N | undefined;
    const len = unwrap(((nw?.arguments ?? []) as N[])[0]);
    const cond = unwrap(len?.condition as N), tr = unwrap(len?.trueExpression as N), fl = unwrap(len?.falseExpression as N);
    const lenOk =
      nw?.nodeType === "FunctionCall" &&
      (nw.expression as N)?.nodeType === "NewExpression" &&
      len?.nodeType === "Conditional" &&
      cond?.nodeType === "BinaryOperation" &&
      cond.operator === ">" &&
      same(cond.leftExpression, hO.x) &&
      same(cond.rightExpression, hO.e0) &&
      tr?.nodeType === "BinaryOperation" &&
      tr.operator === "-" &&
      same(tr.leftExpression, hO.x) &&
      same(tr.rightExpression, hO.e0) &&
      fl?.nodeType === "Literal" &&
      fl.value === "0";
    if (!lenOk) return { fn, why: `渡す値の配列 ${quote(F, D[q]!)} の長さが、ループの回数と合う形でない` };
  }
  if (!same(effCall.arguments, call.arguments, ren(hO.v, h1.v))) return { fn, why: "書き込みの部分に渡す引数が、元の呼び出しの引数と違う" };
  const b2 = (L2.body as N)?.nodeType === "Block" ? (((L2.body as N).statements ?? []) as N[]) : [L2.body as N];
  const s2 = b2[0];
  const ex2 = s2?.expression as N | undefined;
  const ok2 =
    b2.length === 1 &&
    s2?.nodeType === "ExpressionStatement" &&
    (lhs
      ? ex2?.nodeType === "Assignment" && ex2.operator === "=" && unwrap(ex2.rightHandSide as N) === sndCall && same(ex2.leftHandSide, lhs, ren(hO.v, h2.v))
      : unwrap(ex2) === sndCall);
  if (!ok2) return { fn, why: `送金の部分を呼ぶループ ${quote(F, L2)} の本体が、元のループの文の呼び出しを替えた文でない` };
  const n = ((call.arguments ?? []) as N[]).length;
  const sArgs = (sndCall.arguments ?? []) as N[];
  if (sArgs.length !== n + m || !same(sArgs.slice(0, n), call.arguments, ren(hO.v, h2.v))) return { fn, why: "送金の部分に渡す引数が、元の呼び出しの引数と違う" };
  for (let q = 0; q < m; q++) {
    const a = sArgs[n + q]!;
    const dq = (D[q]!.declarations as N[])[0]!;
    if (!(a.nodeType === "IndexAccess" && (a.baseExpression as N)?.nodeType === "Identifier" && (a.baseExpression as N).referencedDeclaration === dq.id && isIdx(a.indexExpression as N, h2.v))) {
      return { fn, why: `送金の部分に渡す値 ${quote(F, a)} が、\`配列[i - 初め]\` の形でない` };
    }
  }
  const c4 = (S: Side, loops: N[], extra: N[], v: N[]): string | null => {
    const allowed = new Set<number>();
    for (const p of [...paramsOf(S.entry, "parameters"), ...paramsOf(S.entry, "returnParameters")]) if (p.storageLocation !== "storage") allowed.add(p.id);
    const inLoop = new Set<number>();
    walk([loops, extra], (x) => void inLoop.add(x.id));
    walk(S.entry.body, (x) => {
      if (x.nodeType === "VariableDeclaration" && !inLoop.has(x.id) && x.storageLocation !== "storage") allowed.add(x.id);
    });
    if (lhs) {
      const l = S === O ? lhs : (ex2!.leftHandSide as N);
      const base = unwrap(l.nodeType === "IndexAccess" ? (l.baseExpression as N) : l);
      const d = base?.nodeType === "Identifier" ? S.I.byId.get(base.referencedDeclaration as number) : null;
      if (!d || !allowed.has(d.id)) return `ループの本体の代入の左辺 ${quote(S, l)} が、入口の関数の局所変数でない`;
      allowed.delete(d.id);
      const bad = l.nodeType === "IndexAccess" ? readsOnly(S, l.indexExpression, new Set([...allowed, ...v.map((x) => x.id as number)])) : null;
      if (bad) return `ループの本体の代入の左辺が ${quote(S, bad)} を読む`;
    }
    const withV = new Set([...allowed, ...v.map((x) => x.id as number)]);
    const exprs: [N | undefined, Set<number>][] = [];
    for (const L of loops) {
      const h = head(L)!;
      exprs.push([h.e0, allowed], [h.x, allowed]);
    }
    exprs.push(...((S === O ? call.arguments : effCall.arguments) as N[]).map((a) => [a, withV] as [N, Set<number>]));
    if (S === F) exprs.push(...sArgs.slice(0, n).map((a) => [a, withV] as [N, Set<number>]));
    for (const [e, al] of exprs) {
      const bad = readsOnly(S, e, al);
      if (bad) return `ループの回数か呼び出しの引数が ${quote(S, bad)} を読む（入口の引数・ループの外の局所変数・定数だけを読む形を扱う）`;
    }
    return null;
  };
  const w4 = c4(O, [Lo], [], [hO.v]) ?? c4(F, [L1, L2], D, [h1.v, h2.v]);
  if (w4) return { fn, why: w4 };
  const ownO = O.I.owner.get(O.entry.id), ownF = F.I.owner.get(F.entry.id);
  if (!ownO || !ownF) return { fn, why: "入口を定義した契約を見つけられない" };
  const outO = closure(O, cdO, [], [O.entry.modifiers, ...stO.filter((x) => x !== Lo), Lo.initializationExpression, Lo.condition, Lo.loopExpression]);
  const outF = closure(F, cdF, [], [F.entry.modifiers, ...stF.filter((x) => x !== L1 && x !== L2), L1.initializationExpression, L1.condition, L1.loopExpression, L2.initializationExpression, L2.condition, L2.loopExpression]);
  const keyed = (S: Side, ids: Set<number>) => new Map([...ids].map((id) => S.I.byId.get(id)!).map((d) => [defKey(S, d), d] as const));
  const kO = keyed(O, outO), kF = keyed(F, outF);
  for (const [k, d] of kO) {
    const e = kF.get(k);
    if (!e || !same(d, e)) return { fn, why: `ループの外から呼ぶ \`${k}\` が元と修正後で違う` };
  }
  for (const k of kF.keys()) if (!kO.has(k)) return { fn, why: `ループの外から呼ぶ \`${k}\` が修正後にだけある` };
  const vars = (S: Side, cd: N) =>
    ((cd.linearizedBaseContracts ?? []) as number[]).flatMap((id) => ((S.I.byId.get(id)?.nodes ?? []) as N[]).filter((x) => x.nodeType === "VariableDeclaration"));
  if (!same(vars(O, cdO), vars(F, cdF))) return { fn, why: "状態変数の宣言が元と修正後で違う" };
  for (const S of [O, F]) {
    for (const id of S.reach) {
      const d = S.I.byId.get(id);
      let asm: N | null = null;
      walk(d?.body, (x) => void (x.nodeType === "InlineAssembly" && !asm && (asm = x)));
      if (asm) return { fn, why: `入口から届く関数にインラインアセンブリがある（${where(S, asm)}）` };
    }
  }
  const typed = [...paramsOf(f, "parameters"), ...paramsOf(f, "returnParameters")].map((x) => [O, x] as const);
  typed.push(...[...paramsOf(eff, "parameters"), ...pass, ...paramsOf(snd, "parameters"), ...paramsOf(snd, "returnParameters")].map((x) => [F, x] as const));
  for (const [S, d] of typed) {
    const w = typeWhy(S, d);
    if (w) return { fn, why: `${quote(S, d)} の${w}` };
  }
  if (paramsOf(eff, "parameters").length !== n || paramsOf(snd, "parameters").length !== n + m) return { fn, why: "分けた 2 つの関数の引数の数が、元の呼び先と合わない" };
  for (const p of paramsOf(snd, "parameters").slice(n)) {
    if (!isStruct(F, p)) continue;
    let bad: N | null = null;
    walk(snd.body, (x) => {
      if (bad || x.nodeType !== "Identifier" || x.referencedDeclaration !== p.id) return;
      let cur: N = x;
      for (;;) {
        const up = F.parent.get(cur.id);
        if (up?.nodeType === "MemberAccess" && up.expression === cur) cur = up;
        else break;
      }
      const up = F.parent.get(cur.id);
      const lv = (up?.nodeType === "Assignment" && up.leftHandSide === cur) || (up?.nodeType === "UnaryOperation" && ["++", "--", "delete"].includes(String(up.operator)));
      if (cur === x || lv || tsOf(cur).startsWith("struct ")) bad = x;
    });
    if (bad) return { fn, why: `送金の部分が、書き込みの部分から受けた \`${p.name}\` を読む以外に使う（${where(F, bad)}）` };
  }
  for (const S of [O, F]) {
    for (const x of S.I.byId.values()) if (typeof x.name === "string" && /^__ceiStep/.test(x.name)) return { fn, why: `ソースに \`${x.name}\` という名前が既にある` };
  }
  const [maj, min] = O.c.solc.version;
  if (maj === 0 && min < 5) return { fn, why: "solc 0.5 より前のソースは扱わない" };
  return { O, F, ownO, ownF, f, eff, snd, fn };
}

interface Arith {
  edits: Map<number, Edit[]>;
  owners: Set<number>;
  sites: SplitSite[];
}

const ARITH = new Map([["*", 1], ["/", 2], ["%", 3], ["*=", 1], ["/=", 2], ["%=", 3]]);
const ufName = (cd: N) => `__ceiStepUf_${cd.name}`;

function opaqueArith(S: Side, fns: Set<number>, side: SplitSite["side"]): Arith | string {
  const out: Arith = { edits: new Map(), owners: new Set(), sites: [] };
  const v08 = S.c.solc.version[0] > 0 || S.c.solc.version[1] >= 8;
  const isTarget = (n: N): boolean =>
    (n.nodeType === "BinaryOperation" && ARITH.has(String(n.operator)) && !String(n.operator).endsWith("=") && !/^(int_const|rational_const) /.test(tsOf(n))) ||
    (n.nodeType === "Assignment" && ARITH.has(String(n.operator)) && String(n.operator).endsWith("="));
  for (const id of [...fns].sort((a, b) => a - b)) {
    const fd = S.I.byId.get(id);
    if (!fd || (fd.nodeType !== "FunctionDefinition" && fd.nodeType !== "ModifierDefinition")) continue;
    const own = S.I.owner.get(fd.id);
    if (!own) continue;
    const targets: N[] = [];
    walk([fd.modifiers, fd.body], (n) => void (isTarget(n) && targets.push(n)));
    if (targets.length === 0) continue;
    const range = (n: N) => rng(n.src as string);
    const inside = (a: N, b: N) => {
      const x = range(a), y = range(b);
      return x.f === y.f && x.s >= y.s && x.e <= y.e && a !== b;
    };
    const checkedAt = (n: N): boolean => {
      if (!v08) return false;
      for (let p = S.parent.get(n.id); p; p = S.parent.get(p.id)) if (p.nodeType === "UncheckedBlock") return false;
      return true;
    };
    const conv = (t: string) => {
      const m = /^(u?)int(\d+)$/.exec(t);
      return m ? { signed: m[1] === "", bits: Number(m[2]) } : null;
    };
    let why: string | null = null;
    const textWith = (n: N): string => {
      const r = range(n);
      const inner = targets.filter((t) => inside(t, n) && !targets.some((u) => u !== t && inside(t, u) && inside(u, n))).sort((a, b) => range(a).s - range(b).s);
      const { u } = unitOf(S, n);
      let s = "";
      let pos = r.s;
      for (const t of inner) {
        const tr = range(t);
        s += u.text.subarray(pos, tr.s).toString("latin1") + rewrite(t);
        pos = tr.e;
      }
      return s + u.text.subarray(pos, r.e).toString("latin1");
    };
    const sub = (n: N): string => (targets.includes(n) ? rewrite(n) : textWith(n));
    const rewrite = (n: N): string => {
      const asg = n.nodeType === "Assignment";
      const t = tsOf(asg ? (n.leftHandSide as N) : n);
      const c = conv(t);
      if (!c) {
        why ??= `掛け算・割り算 ${quote(S, n)} の型 \`${t}\` が整数でない`;
        return raw(S, n);
      }
      const opIdx = ARITH.get(String(n.operator))!;
      const tag = `0x${(STEP_TAG + (opIdx << 12) + (c.signed ? 0x800 : 0) + (checkedAt(n) ? 0x400 : 0) + c.bits).toString(16)}`;
      const toU = (x: string) => (c.signed ? `uint256(int256(${x}))` : `uint256(${x})`);
      const back = (x: string) => (c.signed ? (c.bits === 256 ? `int256(${x})` : `${t}(int256(${x}))`) : c.bits === 256 ? x : `${t}(${x})`);
      const a = sub(asg ? (n.leftHandSide as N) : (n.leftExpression as N));
      const b = sub(asg ? (n.rightHandSide as N) : (n.rightExpression as N));
      const v = back(`${ufName(own)}(${tag}, ${toU(a)}, ${toU(b)})`);
      if (!asg) return v;
      let fx = false;
      walk(n.leftHandSide, (x) => {
        if ((x.nodeType === "FunctionCall" && x.kind !== "typeConversion") || x.nodeType === "Assignment" || (x.nodeType === "UnaryOperation" && ["++", "--", "delete"].includes(String(x.operator)))) fx = true;
      });
      if (fx) why ??= `複合代入 ${quote(S, n)} の左辺に呼び出し・代入がある`;
      return `${a} = ${v}`;
    };
    for (const t of targets) out.sites.push({ side, at: at(S, t), text: show(S, t) });
    const outer = targets.filter((t) => !targets.some((u) => inside(t, u)));
    for (const t of outer) {
      const r = range(t);
      const text = rewrite(t);
      out.edits.set(r.f, [...(out.edits.get(r.f) ?? []), { s: r.s, e: r.e, t: text }]);
    }
    if (why) return why;
    out.owners.add(own.id);
  }
  return out;
}

export function stepSources(orig: Compiled, fixed: Compiled, contract: string, key: EntryKey): StepSources {
  const sh = splitShape(orig, fixed, contract, key);
  if (!("O" in sh)) return { ok: false, fn: sh.fn, why: sh.why, ...(sh.absent ? { absent: true as const } : {}) };
  const { O, F, ownO, ownF, f, eff, snd, fn } = sh;
  const args = paramsOf(f, "parameters");
  const effArgs = paramsOf(eff, "parameters");
  const pass = paramsOf(eff, "returnParameters");
  const fRets = paramsOf(f, "returnParameters");
  const sRets = paramsOf(snd, "returnParameters");
  let w = 0;
  const word = () => `__ceiStepIn(${w++})`;
  const conv = (S: Side, ds: N[]) => ds.map((d) => convOf(S, d.typeName as N, word)!);
  const X = conv(F, effArgs), V = conv(F, pass), Y = conv(F, effArgs);
  w = 0;
  const XO = conv(O, args);
  const decl = (S: Side, ds: N[], names: string[], callText: string): string => {
    if (ds.length === 0) return `${callText};`;
    if (ds.length === 1) return `${declText(S, ds[0]!, names[0]!)} = ${callText};`;
    return `(${ds.map((d, i) => declText(S, d, names[i]!)).join(", ")}) = ${callText};`;
  };
  const leaves = (S: Side, ds: N[], names: string[]) => ds.flatMap((d, i) => leavesOf(S, d.typeName as N, names[i]!));
  const R = fRets.map((_, i) => `__ceiStepR${i}`);
  const E = pass.map((_, i) => `__ceiStepE${i}`);
  const pay = O.entry.stateMutability === "payable" ? " payable" : "";
  const fnText = (body: string[]) => `\n    function __ceiStep() external${pay} returns (bytes memory) {\n${body.map((l) => `        ${l}\n`).join("")}    }\n`;
  const effT = (x: string[]) => `${eff.name}(${x.join(", ")})`;
  const sndT = (x: string[], v: string[]) => `${snd.name}(${[...x, ...v].join(", ")})`;
  const stepIn = `\n    function __ceiStepIn(uint256 k) private view returns (uint256 w) {\n        assembly { w := calldataload(add(4, mul(32, k))) }\n    }\n`;
  const encode = (S: Side, parts: [N[], string[]][]) => `return abi.encode(${parts.flatMap(([ds, ns]) => leaves(S, ds, ns)).join(", ")});`;
  const aO = fnText([decl(O, fRets, R, `${f.name}(${XO.join(", ")})`), encode(O, [[fRets, R]])]);
  const aF = fnText([decl(F, pass, E, effT(X)), decl(F, sRets, R, sndT(X, E)), encode(F, [[sRets, R]])]);
  const bO = fnText([decl(F, sRets, R, sndT(X, V)), decl(F, pass, E, effT(Y)), encode(F, [[sRets, R], [pass, E]])]);
  const bF = fnText([decl(F, pass, E, effT(Y)), decl(F, sRets, R, sndT(X, V)), encode(F, [[sRets, R], [pass, E]])]);
  const cdO = contractOf(O, contract)!, cdF = contractOf(F, contract)!;
  const arO = opaqueArith(O, closure(O, cdO, [f], []), "orig");
  if (typeof arO === "string") return { ok: false, fn, why: arO };
  const arF = opaqueArith(F, closure(F, cdF, [eff, snd], []), "fixed");
  if (typeof arF === "string") return { ok: false, fn, why: arF };
  const build = (S: Side, ar: Arith, own: N, step: string): Map<string, string> => {
    const edits = new Map<number, Edit[]>([...ar.edits].map(([k, v]) => [k, [...v]]));
    const ins = new Map<number, string>();
    const ver = S.c.solc.version;
    for (const cid of ar.owners) {
      const cd = S.I.byId.get(cid)!;
      ins.set(cid, (ins.get(cid) ?? "") + ufHelpers(ver).replace(/__ceiUfV/g, `__ceiStepUfV_${cd.name}`).replace(/__ceiUfS/g, ufName(cd)));
    }
    ins.set(own.id, (ins.get(own.id) ?? "") + stepIn + step);
    for (const [cid, text] of ins) {
      const r = rng(S.I.byId.get(cid)!.src as string);
      edits.set(r.f, [...(edits.get(r.f) ?? []), { s: r.e - 1, e: r.e - 1, t: text }]);
    }
    return new Map(S.I.units.map((u) => [u.name, apply(u.text, edits.get(u.idx) ?? [], "utf8")]));
  };
  try {
    return {
      ok: true,
      fn,
      step: { orig: build(O, arO, ownO, aO), fixed: build(F, arF, ownF, aF) },
      swap: { orig: build(F, arF, ownF, bO), fixed: build(F, arF, ownF, bF) },
      opaque: [...arO.sites, ...arF.sites],
    };
  } catch (x) {
    return { ok: false, fn, why: `書き換えが重なる（${(x as Error).message}）` };
  }
}
