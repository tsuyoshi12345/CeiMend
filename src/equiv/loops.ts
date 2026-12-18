import type { Compiled } from "../frontend/solc.ts";
import { apply, entriesOf, index, internalRef, kindOf, reachOf, rng, sigOf, unitAbiV2, walk, type Edit, type EntryKey, type Info, type N } from "./pairs.ts";

export interface LoopNote {
  fn: string;
  unit: string;
  line: number;
  kind: "summarized" | "bounded" | "kept";
  why: string;
}

export interface LoopRerun {
  orig: Map<string, string> | null;
  fixed: Map<string, string> | null;
  notes: LoopNote[];
  bounds: string[];
  summarized: number;
  calldata: string[];
}

export interface LoopRerunOpts {
  calldata: boolean;
  why?: string;
}

const LOOPS = new Set(["ForStatement", "WhileStatement", "DoWhileStatement"]);
const isN = (x: unknown): x is N => typeof x === "object" && x !== null && typeof (x as { nodeType?: unknown }).nodeType === "string";
const tsOf = (n: N | undefined | null): string => String(n?.typeDescriptions?.typeString ?? "");
const READ_OK = /^(u?int\d*|address( payable)?|bool|bytes\d+|contract [\w.$]+)$/;
const WRITE_OK = /^(u?int\d*|address|bool|bytes\d+)$/;
const NORM_SKIP = new Set(["src", "id", "referencedDeclaration", "scope", "nameLocation", "nameLocations", "memberLocation", "documentation", "overloadedDeclarations", "typeDescriptions", "argumentTypes", "functionReturnParameters", "hexValue", "isConstant", "isLValue", "isPure", "lValueRequested", "tryCall", "assignments", "baseFunctions", "functionSelector", "constant", "mutability", "storageLocation", "stateVariable", "visibility", "typeName"]);

function norm(x: unknown): unknown {
  if (Array.isArray(x)) return x.map(norm);
  if (!x || typeof x !== "object") return x;
  const n = x as Record<string, unknown>;
  if (n.nodeType === "TupleExpression" && Array.isArray(n.components) && n.components.length === 1 && !n.isInlineArray) return norm(n.components[0]);
  if (n.nodeType === "Block" && Array.isArray(n.statements) && n.statements.length === 1) return norm(n.statements[0]);
  const out: Record<string, unknown> = {};
  for (const k of Object.keys(n).sort()) if (!NORM_SKIP.has(k)) out[k] = norm(n[k]);
  return out;
}

export interface Side {
  c: Compiled;
  I: Info;
  parent: Map<number, N>;
  reach: Set<number>;
  entry: N;
  v05: boolean;
  v07: boolean;
}
interface LoopInfo {
  node: N;
  fn: N;
  fnKey: string;
  sig: string;
  nested: boolean;
}

export function sideOf(c: Compiled, contract: string, key: EntryKey): Side | null {
  const I = index(c);
  const parent = new Map<number, N>();
  for (const u of I.units) walk(u.ast, (n, p) => { if (p && typeof n.id === "number") parent.set(n.id, p); });
  const es = entriesOf(c, contract);
  let k = key;
  if (!es.has(k)) {
    const name = key.replace(/\(.*$/, "");
    const arity = (s: string) => (s.includes("()") ? 0 : s.replace(/^[^(]*\(|\)$/g, "").split(",").length);
    const same = [...es.keys()].filter((x) => x.replace(/\(.*$/, "") === name && arity(x) === arity(key));
    if (same.length !== 1) return null;
    k = same[0]!;
  }
  const entry = es.get(k);
  const reach = reachOf(c, contract, new Set()).reach.get(k);
  if (!entry || !reach) return null;
  const [maj, min] = c.solc.version;
  return { c, I, parent, reach, entry, v05: maj > 0 || min >= 5, v07: maj > 0 || min >= 7 };
}

const ownerName = (S: Side, fd: N): string => String(S.I.owner.get(fd.id)?.name ?? "?");
const fnKeyOf = (S: Side, fd: N): string => `${ownerName(S, fd)}.${fd.nodeType === "ModifierDefinition" ? `modifier ${fd.name}` : kindOf(fd) === "function" ? sigOf(fd) : kindOf(fd)}`;
const fnShow = (S: Side, fd: N): string => `${ownerName(S, fd)}.${fd.nodeType === "ModifierDefinition" ? `modifier ${fd.name}` : fd.name || kindOf(fd)}`;

function loopsOf(S: Side): LoopInfo[] {
  const out: LoopInfo[] = [];
  for (const id of S.reach) {
    const fd = S.I.byId.get(id);
    if (!fd || !fd.body || (fd.nodeType !== "FunctionDefinition" && fd.nodeType !== "ModifierDefinition")) continue;
    const fnKey = fnKeyOf(S, fd);
    const visit = (x: unknown, inLoop: boolean): void => {
      if (Array.isArray(x)) return x.forEach((y) => visit(y, inLoop));
      if (!isN(x)) return;
      const isLoop = LOOPS.has(x.nodeType);
      if (isLoop) out.push({ node: x, fn: fd, fnKey, sig: JSON.stringify(norm(x)), nested: inLoop });
      for (const k of Object.keys(x)) if (k !== "typeDescriptions") visit((x as Record<string, unknown>)[k], inLoop || isLoop);
    };
    visit(fd.body, false);
  }
  return out.sort((a, b) => rng(a.node.src as string).f - rng(b.node.src as string).f || rng(a.node.src as string).s - rng(b.node.src as string).s);
}

function pairLoops(O: Side, F: Side): { pairs: [LoopInfo, LoopInfo][]; lone: LoopInfo[] } {
  const lo = loopsOf(O), lf = loopsOf(F);
  const pairs: [LoopInfo, LoopInfo][] = [];
  const lone: LoopInfo[] = [];
  const keys = new Set(lo.map((l) => `${l.fnKey}\n${l.sig}`));
  for (const k of keys) {
    const a = lo.filter((l) => `${l.fnKey}\n${l.sig}` === k);
    const b = lf.filter((l) => `${l.fnKey}\n${l.sig}` === k);
    if (a.length === b.length) a.forEach((x, i) => pairs.push([x, b[i]!]));
    else lone.push(...a);
  }
  pairs.sort((x, y) => rng(x[0].node.src as string).s - rng(y[0].node.src as string).s);
  return { pairs, lone };
}

interface FP {
  top: string | null;
  refR: Map<number, string>;
  refW: Map<number, string>;
  valR: Map<number, N>;
  valW: Map<number, N>;
  locR: Map<number, N>;
  locW: Map<number, N>;
  ptrR: Map<number, N>;
  hasReturn: boolean;
  balance: boolean;
  atR: Map<number, N>;
  atW: Map<number, N>;
}
const newFP = (): FP => ({ top: null, refR: new Map(), refW: new Map(), valR: new Map(), valW: new Map(), locR: new Map(), locW: new Map(), ptrR: new Map(), hasReturn: false, balance: false, atR: new Map(), atW: new Map() });

function ptrBases(S: Side, d: N, seen = new Set<number>()): Set<number> | null {
  if (seen.has(d.id)) return new Set();
  seen.add(d.id);
  if (S.parent.get(d.id)?.nodeType === "ParameterList") return null;
  let fn: N | undefined = S.parent.get(d.id);
  while (fn && fn.nodeType !== "FunctionDefinition" && fn.nodeType !== "ModifierDefinition") fn = S.parent.get(fn.id);
  if (!fn) return null;
  const exprs: N[] = [];
  let bad = false;
  walk(fn.body, (n) => {
    if (n.nodeType === "VariableDeclarationStatement" && ((n.declarations ?? []) as (N | null)[]).some((x) => x?.id === d.id)) {
      if ((n.declarations as unknown[]).length !== 1 || !n.initialValue) bad = true;
      else exprs.push(n.initialValue as N);
    }
    if (n.nodeType === "Assignment") {
      const l = n.leftHandSide as N;
      if (l.nodeType === "Identifier" && l.referencedDeclaration === d.id) exprs.push(n.rightHandSide as N);
      if (l.nodeType === "TupleExpression") walk(l, (x) => { if (x.nodeType === "Identifier" && x.referencedDeclaration === d.id) bad = true; });
    }
  });
  if (bad || exprs.length === 0) return null;
  const out = new Set<number>();
  const base = (e: N): boolean => {
    if (e.nodeType === "IndexAccess") return base(e.baseExpression as N);
    if (e.nodeType === "MemberAccess") return base(e.expression as N);
    if (e.nodeType === "TupleExpression" && (e.components as unknown[])?.length === 1) return base((e.components as N[])[0]!);
    if (e.nodeType === "Conditional") return base(e.trueExpression as N) && base(e.falseExpression as N);
    if (e.nodeType !== "Identifier") return false;
    const x = S.I.byId.get(e.referencedDeclaration as number);
    if (x?.nodeType !== "VariableDeclaration") return false;
    if (x.stateVariable) return out.add(x.id), true;
    const r = ptrBases(S, x, seen);
    if (!r) return false;
    for (const v of r) out.add(v);
    return true;
  };
  return exprs.every(base) ? out : null;
}

function footprint(S: Side, nodes: unknown[], opt: { own?: N; skip?: Set<N>; skipEmit?: boolean } = {}): FP {
  const fp = newFP();
  const seenFns = new Set<number>();
  const ownR = opt.own ? rng(opt.own.src as string) : null;
  const inOwn = (d: N): boolean => {
    if (!ownR) return false;
    const r = rng(d.src as string);
    return r.f === ownR.f && r.s >= ownR.s && r.e <= ownR.e;
  };
  const record = (d: N, lv: boolean, direct: boolean, own: boolean, at: N): void => {
    const t = tsOf(d);
    const ref = (id: number, name: string) => {
      fp.refR.set(id, name);
      if (!fp.atR.has(id)) fp.atR.set(id, at);
      if (lv) {
        fp.refW.set(id, name);
        if (!fp.atW.has(id)) fp.atW.set(id, at);
      }
    };
    if (d.stateVariable) {
      if (d.constant || d.mutability === "constant" || d.mutability === "immutable") return;
      if (READ_OK.test(t) || /^enum /.test(t)) {
        fp.valR.set(d.id, d);
        if (lv) fp.valW.set(d.id, d);
      } else ref(d.id, String(d.name));
      return;
    }
    if (/ storage (pointer|ref)$/.test(t) || d.storageLocation === "storage") {
      const b = ptrBases(S, d);
      if (!b) {
        fp.top ??= `storage を指す変数 \`${d.name}\` が、どの状態変数を指すかを決められない`;
        return;
      }
      for (const id of b) ref(id, String(S.I.byId.get(id)!.name));
      if (own && !inOwn(d)) {
        if (lv && direct) fp.top ??= `storage を指す変数 \`${d.name}\` に、ループの中で代入する`;
        fp.ptrR.set(d.id, d);
      }
      return;
    }
    if (!own || inOwn(d)) return;
    fp.locR.set(d.id, d);
    if (lv) fp.locW.set(d.id, d);
  };
  const visit = (x: unknown, lv: boolean, own: boolean, direct = false): void => {
    if (Array.isArray(x)) return x.forEach((y) => visit(y, lv, own, direct));
    if (!isN(x) || opt.skip?.has(x)) return;
    const n = x;
    const rest = (skipKeys: string[] = []) => {
      for (const k of Object.keys(n)) if (k !== "typeDescriptions" && !skipKeys.includes(k)) visit((n as Record<string, unknown>)[k], false, own);
    };
    switch (n.nodeType) {
      case "InlineAssembly":
        fp.top ??= "インラインアセンブリがある";
        return;
      case "Assignment":
        visit(n.leftHandSide, true, own, true);
        visit(n.rightHandSide, false, own);
        return;
      case "UnaryOperation":
        if (["++", "--", "delete"].includes(String(n.operator))) visit(n.subExpression, true, own, true);
        else visit(n.subExpression, lv, own);
        return;
      case "TupleExpression":
        visit(n.components, lv, own, direct);
        return;
      case "IndexAccess":
        visit(n.baseExpression, lv, own);
        visit(n.indexExpression, false, own);
        return;
      case "MemberAccess":
        if (n.memberName === "balance" && /^address|^contract /.test(tsOf(n.expression as N))) fp.balance = true;
        visit(n.expression, lv, own);
        return;
      case "Identifier": {
        const d = S.I.byId.get(n.referencedDeclaration as number);
        if (d?.nodeType === "VariableDeclaration") record(d, lv, direct, own, n);
        return;
      }
      case "Return":
        if (own) fp.hasReturn = true;
        return rest();
      case "PlaceholderStatement":
        if (own) fp.top ??= "modifier の `_;` がループの中にある";
        return;
      case "EmitStatement": {
        if (opt.skipEmit) {
          let call = false;
          walk((n.eventCall as N).arguments, (y) => { if (y.nodeType === "FunctionCall" && y.kind !== "typeConversion") call = true; });
          if (!call) return;
        }
        return rest();
      }
      case "FunctionCall": {
        const e = n.expression as N;
        const callee = e.nodeType === "FunctionCallOptions" ? (e.expression as N) : e;
        if (callee.nodeType === "MemberAccess" && ["push", "pop"].includes(String(callee.memberName)) && /storage/.test(tsOf(callee.expression as N))) {
          visit(callee.expression, true, own);
          visit(n.arguments, false, own);
          return;
        }
        if (callee.nodeType === "MemberAccess" && ["delegatecall", "callcode"].includes(String(callee.memberName))) fp.top ??= `${callee.memberName} がある`;
        if (callee.nodeType === "Identifier" && ["selfdestruct", "suicide"].includes(String(callee.name))) fp.top ??= "selfdestruct がある";
        const rd = callee.referencedDeclaration;
        const target = typeof rd === "number" ? S.I.byId.get(rd) : undefined;
        if (target?.nodeType === "FunctionDefinition") {
          const fd = internalRef(S.I, callee);
          if (!fd) {
            if (S.I.owner.get(target.id)?.contractKind === "library") fp.top ??= `ライブラリの関数 \`${target.name}\` の呼び出し（DELEGATECALL）がある`;
          } else enter(fd);
        }
        return rest();
      }
      default:
        return rest();
    }
  };
  const enter = (fd: N): void => {
    const group = [...S.I.byId.values()].filter((m) => m.nodeType === "FunctionDefinition" && m.body && kindOf(m) === "function" && kindOf(fd) === "function" && sigOf(m) === sigOf(fd) && S.reach.has(m.id));
    for (const g of group.length ? group : [fd]) {
      if (seenFns.has(g.id)) continue;
      seenFns.add(g.id);
      for (const p of ((g.parameters?.parameters ?? []) as N[])) if (p.storageLocation === "storage") fp.top ??= `内部関数 \`${g.name}\` が storage を指す引数を取る`;
      visit(g.body, false, false);
      for (const mi of (g.modifiers ?? []) as N[]) {
        visit(mi.arguments, false, false);
        const md = S.I.byId.get(mi.modifierName?.referencedDeclaration as number);
        if (md?.nodeType === "ModifierDefinition" && !seenFns.has(md.id)) {
          seenFns.add(md.id);
          visit(md.body, false, false);
        }
      }
    }
  };
  for (const x of nodes) visit(x, false, !!opt.own);
  return fp;
}

interface Around {
  before: unknown[];
  after: unknown[];
  skip: Set<N>;
  top: string | null;
}

function around(S: Side, L: LoopInfo): Around {
  const A: Around = { before: [], after: [], skip: new Set(), top: null };
  const both = (x: unknown) => { A.before.push(x); A.after.push(x); };
  const within = (node: N, fd: N): void => {
    let cur = node;
    for (let p = S.parent.get(cur.id); p && cur !== fd; cur = p, p = S.parent.get(cur.id)) {
      if (Array.isArray(p.statements) && (p.statements as N[]).includes(cur)) {
        const i = (p.statements as N[]).indexOf(cur);
        A.before.push(...(p.statements as N[]).slice(0, i));
        A.after.push(...(p.statements as N[]).slice(i + 1));
      } else if (LOOPS.has(p.nodeType)) both(p);
      else if (p.nodeType === "IfStatement" && p.condition !== cur) A.before.push(p.condition);
      else if (p.nodeType === "TryStatement" && p.externalCall !== cur) A.before.push(p.externalCall);
    }
  };
  const modifiersOf = (fd: N): void => {
    for (const mi of (fd.modifiers ?? []) as N[]) {
      A.before.push(mi.arguments);
      const md = S.I.byId.get(mi.modifierName?.referencedDeclaration as number);
      if (md?.nodeType === "ModifierDefinition") both(md.body);
    }
  };
  const seen = new Set<number>();
  const up = (fd: N): void => {
    if (seen.has(fd.id)) {
      A.top ??= "ループのある関数に、再帰で届く";
      return;
    }
    seen.add(fd.id);
    if (fd.nodeType === "ModifierDefinition") {
      const users = [...S.reach].map((id) => S.I.byId.get(id)!).filter((h) => h?.nodeType === "FunctionDefinition" && ((h.modifiers ?? []) as N[]).some((mi) => mi.modifierName?.referencedDeclaration === fd.id));
      if (users.length === 0) A.top ??= "ループのある modifier を使う関数を決められない";
      for (const h of users) {
        both(h.body);
        for (const mi of (h.modifiers ?? []) as N[]) {
          A.before.push(mi.arguments);
          const md = S.I.byId.get(mi.modifierName?.referencedDeclaration as number);
          if (md?.nodeType === "ModifierDefinition" && md.id !== fd.id) both(md.body);
        }
        up(h);
      }
      return;
    }
    modifiersOf(fd);
    const sites: { ref: N; host: N }[] = [];
    for (const id of S.reach) {
      const h = S.I.byId.get(id);
      if (!h?.body) continue;
      walk(h.body, (n) => {
        const t = internalRef(S.I, n);
        if (t && (t.id === fd.id || (kindOf(t) === "function" && kindOf(fd) === "function" && sigOf(t) === sigOf(fd)))) sites.push({ ref: n, host: h });
      });
    }
    if (sites.length === 0 && fd.id !== S.entry.id) A.top ??= "ループのある関数の呼び出しの所を決められない";
    for (const { ref, host } of sites) {
      const call = S.parent.get(ref.id);
      if (!call || call.nodeType !== "FunctionCall" || call.expression !== ref) {
        A.top ??= `関数 \`${fd.name}\` を、呼び出しでない形（関数の値）で使う`;
        continue;
      }
      let st: N = call;
      for (let p = S.parent.get(st.id); p && !(Array.isArray(p.statements) && (p.statements as N[]).includes(st)) && p !== host; p = S.parent.get(st.id)) st = p;
      if (st.nodeType === "ExpressionStatement" && st.expression === call) A.before.push(call.arguments);
      else {
        A.skip.add(call);
        A.before.push(call.arguments);
        both(st);
      }
      within(st, host);
      up(host);
    }
  };
  within(L.node, L.fn);
  up(L.fn);
  return A;
}

const names = (m: Map<number, string>, ids: Iterable<number>): string => [...new Set([...ids].map((id) => `\`${m.get(id)}\``))].sort().join("・");
const hit = (a: Map<number, unknown>, b: Map<number, unknown>): number[] => [...a.keys()].filter((k) => b.has(k));

interface Cand {
  O: LoopInfo;
  F: LoopInfo;
  fpO: FP;
  fpF: FP;
  why: string | null;
  text?: { iface: string; call: string };
}

export const lineOf = (S: Side, n: N): { unit: string; line: number } => {
  const r = rng(n.src as string);
  const u = S.I.units.find((x) => x.idx === r.f)!;
  return { unit: u.name, line: u.text.subarray(0, r.s).toString("utf8").split("\n").length };
};

function whyKept(S: Side, L: LoopInfo, fp: FP, balance: boolean): string | null {
  if (L.nested) return "ほかのループの中にある";
  if (fp.top) return `ループの中に、読む・書く場所を決められない形がある（${fp.top}）`;
  if (fp.hasReturn) return "ループの本体に return がある";
  const mut = String(L.fn.stateMutability ?? (L.fn.constant ? "view" : ""));
  if (mut === "view" || mut === "pure") return "view・pure の関数の中にある";
  if (balance) return "入口が残高（balance）を読むので、ループの中の送金を消せない";
  for (const d of fp.locR.values()) if (!READ_OK.test(tsOf(d))) return `値型でない局所変数 \`${d.name}\`（${tsOf(d)}）を読む・書く`;
  for (const d of fp.locW.values()) if (!WRITE_OK.test(tsOf(d))) return `局所変数 \`${d.name}\`（${tsOf(d)}）に書く（整数・address・bool・bytesN だけを受けられる）`;
  for (const d of fp.valR.values()) if (!READ_OK.test(tsOf(d))) return `状態変数 \`${d.name}\`（${tsOf(d)}）を読む・書く`;
  for (const d of fp.valW.values()) if (!WRITE_OK.test(tsOf(d))) return `状態変数 \`${d.name}\`（${tsOf(d)}）に書く（整数・address・bool・bytesN だけを受けられる）`;
  if (fp.ptrR.size > 0 && !S.v05) return "storage を指す局所変数を読む（solc 0.5 より前では位置を渡せない）";
  const A = around(S, L);
  if (A.top) return A.top;
  const before = footprint(S, A.before, { skip: A.skip });
  if (before.top) return `ループより前に実行されうる所に、書く場所を決められない形がある（${before.top}）`;
  const at = (n: N | undefined) => (n ? `（${lineOf(S, n).unit}:${lineOf(S, n).line}）` : "");
  const w = hit(before.refW, new Map([...fp.refR, ...fp.refW]));
  if (w.length > 0) return `ループが読む・書く ${names(before.refW, w)} に、ループより前に実行されうる所${at(before.atW.get(w[0]!))}が書く`;
  const after = footprint(S, A.after, { skip: A.skip, skipEmit: true });
  if (after.top) return `ループより後に実行されうる所に、読む場所を決められない形がある（${after.top}）`;
  const r = hit(after.refR, fp.refW);
  if (r.length > 0) return `ループが書く ${names(after.refR, r)} を、ループより後に実行されうる所${at(after.atR.get(r[0]!))}が読む・書く`;
  return null;
}

function summaryText(S: Side, fp: FP, n: number): { iface: string; call: string } {
  const byName = (a: N, b: N) => String(a.name).localeCompare(String(b.name)) || a.id - b.id;
  const argT = (t: string) => (/^contract /.test(t) || t === "address payable" ? "address" : t);
  const argX = (d: N) => (/^contract /.test(tsOf(d)) ? `address(${d.name})` : String(d.name));
  const reads = [...new Map([...fp.locR, ...fp.valR]).values()].sort(byName);
  const ptrs = [...fp.ptrR.values()].sort(byName);
  const writes = [...new Map([...fp.locW, ...fp.valW]).values()].sort(byName);
  const params = [...reads.map((d, i) => `${argT(tsOf(d))} a${i}`), ...ptrs.map((_, i) => `uint256 p${i}`)];
  const iface = `interface __CeiLoop${n} { function run(${params.join(", ")}) external returns (${["bool", ...writes.map((d) => tsOf(d))].join(", ")}); }`;
  const pre = ptrs.map((d, i) => `uint256 __ceiLp${n}_${i}; assembly { __ceiLp${n}_${i} := ${S.v07 ? `${d.name}.slot` : `${d.name}_slot`} } `).join("");
  const args = [...reads.map(argX), ...ptrs.map((_, i) => `__ceiLp${n}_${i}`)].join(", ");
  const target = `__CeiLoop${n}(address(0x${(0xce1000 + n).toString(16).toUpperCase()})).run(${args})`;
  const call = writes.length === 0 ? `{ ${pre}bool __ceiLok${n} = ${target}; require(__ceiLok${n}); }` : `{ ${pre}bool __ceiLok${n}; (__ceiLok${n}, ${writes.map((d) => d.name).join(", ")}) = ${target}; require(__ceiLok${n}); }`;
  return { iface, call };
}

const isArrayParam = (p: N): boolean => /\[\]( memory| calldata)?$/.test(tsOf(p)) && p.storageLocation !== "storage";

function lengthBound(S: Side, loop: N): N | null {
  if (loop.nodeType !== "ForStatement") return null;
  const init = loop.initializationExpression as N | null;
  const cond = loop.condition as N | null;
  const decl = init?.nodeType === "VariableDeclarationStatement" && (init.declarations as N[])?.length === 1 ? (init.declarations as N[])[0]! : null;
  const A = init?.initialValue as N | null;
  if (!decl || !A || A.nodeType !== "Literal" || String(A.value) !== "0" || cond?.nodeType !== "BinaryOperation" || cond.operator !== "<") return null;
  const left = cond.leftExpression as N, right = cond.rightExpression as N;
  if (left.nodeType !== "Identifier" || left.referencedDeclaration !== decl.id) return null;
  if (right.nodeType !== "MemberAccess" || right.memberName !== "length" || (right.expression as N).nodeType !== "Identifier") return null;
  const p = S.I.byId.get((right.expression as N).referencedDeclaration as number);
  const isParam = ((S.entry.parameters?.parameters ?? []) as N[]).some((x) => x.id === p?.id);
  return p && isParam && isArrayParam(p) ? p : null;
}

function valueTypeName(S: Side, tn: N | undefined): boolean {
  if (!tn) return false;
  if (tn.nodeType === "ElementaryTypeName") return !/^(string|bytes)$/.test(String(tn.name));
  if (tn.nodeType === "UserDefinedTypeName") {
    const d = S.I.byId.get(tn.referencedDeclaration as number);
    return d?.nodeType === "EnumDefinition" || d?.nodeType === "ContractDefinition" || d?.nodeType === "UserDefinedValueTypeDefinition";
  }
  return false;
}

function writeOf(S: Side, n: N): N | null {
  let x = n;
  let up = S.parent.get(x.id as number);
  while (up?.nodeType === "TupleExpression") {
    x = up;
    up = S.parent.get(x.id as number);
  }
  if (up?.nodeType === "Assignment" && up.leftHandSide === x) return up;
  return up?.nodeType === "UnaryOperation" && ["++", "--", "delete"].includes(String(up.operator)) ? up : null;
}

function snippet(S: Side, n: N): string {
  const r = rng(n.src as string);
  const u = S.I.units.find((x) => x.idx === r.f)!;
  const t = u.text.subarray(r.s, r.e).toString("utf8").replace(/\s+/g, " ").trim();
  return t.length > 60 ? `${t.slice(0, 57)}…` : t;
}

function argCalldataWhy(S: Side, p: N): { apply: boolean; why: string | null } {
  const cd = S.I.owner.get(S.entry.id as number);
  if (!cd || !unitAbiV2(S.c, S.I, cd)) return { apply: false, why: null };
  if (p.storageLocation !== "memory" && p.storageLocation !== "default") return { apply: false, why: null };
  const name = String(p.name);
  if (!valueTypeName(S, (p.typeName as N | undefined)?.baseType as N | undefined)) return { apply: false, why: `引数 ${name} の要素が値型でない` };
  const roots = [S.entry.body as N, ...((S.entry.modifiers ?? []) as N[])];
  const other: { n: N | null } = { n: null };
  for (const r of roots)
    walk(r, (n) => {
      if (other.n || n.nodeType !== "Identifier" || n.referencedDeclaration !== p.id) return;
      const up = S.parent.get(n.id as number);
      if (up?.nodeType === "MemberAccess" && up.memberName === "length" && up.expression === n) return;
      if (up?.nodeType === "IndexAccess" && up.baseExpression === n) {
        other.n = writeOf(S, up);
        return;
      }
      other.n = up ?? n;
    });
  if (other.n) {
    const at = lineOf(S, other.n);
    return { apply: false, why: `引数 ${name} を、長さと要素の読みのほかに使う（${snippet(S, other.n)}（${at.unit}:${at.line}））` };
  }
  for (const id of [...S.reach].sort((a, b) => a - b)) {
    const fd = S.I.byId.get(id);
    if (!fd?.body) continue;
    const asm = { hit: false };
    walk(fd.body as N, (n) => {
      if (n.nodeType === "InlineAssembly") asm.hit = true;
    });
    if (asm.hit) return { apply: false, why: `入口から届く ${fnShow(S, fd)} にアセンブリがある（memory の配置が変わると動きが変わりうる）` };
  }
  return { apply: true, why: null };
}

function calldataEdits(S: Side, p: N): { f: number; e: Edit }[] {
  const [maj, min, pat] = S.c.solc.version;
  const ver = maj * 10000 + min * 100 + pat;
  const textOf = (f: number): Buffer => S.I.units.find((x) => x.idx === f)!.text;
  const out: { f: number; e: Edit }[] = [];
  const q = rng(p.src as string);
  const i = textOf(q.f).subarray(q.s, q.e).toString("latin1").search(/\bmemory\b/);
  if (i >= 0) out.push({ f: q.f, e: { s: q.s + i, e: q.s + i + 6, t: ver < 500 ? "" : "calldata" } });
  const fd = S.entry;
  if (ver >= 609 || (fd.visibility ?? "public") !== "public") return out;
  const R = rng(fd.src as string);
  const from = rng((fd.parameters as N).src as string).e;
  const to = rng((fd.body as N).src as string).s;
  const prot: { s: number; e: number }[] = [];
  if ((fd.returnParameters as N | undefined)?.src) prot.push(rng((fd.returnParameters as N).src as string));
  for (const mi of (fd.modifiers ?? []) as N[]) prot.push(rng(mi.src as string));
  if ((fd.overrides as N | undefined)?.src) prot.push(rng((fd.overrides as N).src as string));
  const head = textOf(R.f).subarray(from, to).toString("latin1");
  const g = /\bpublic\b/g;
  let x: RegExpExecArray | null;
  while ((x = g.exec(head))) {
    const s = from + x.index, e = s + 6;
    if (!prot.some((r) => s < r.e && e > r.s)) {
      out.push({ f: R.f, e: { s, e, t: "external" } });
      return out;
    }
  }
  if (ver < 500) out.push({ f: R.f, e: { s: from, e: from, t: " external" } });
  return out;
}

export function loopRerunSources(orig: Compiled, fixed: Compiled, contract: string, key: EntryKey, count = 2, opts: LoopRerunOpts = { calldata: true }): LoopRerun {
  const none: LoopRerun = { orig: null, fixed: null, notes: [], bounds: [], summarized: 0, calldata: [] };
  const O = sideOf(orig, contract, key), F = sideOf(fixed, contract, key);
  if (!O || !F) return none;
  const { pairs, lone } = pairLoops(O, F);
  if (pairs.length === 0 && lone.length === 0) return none;
  const note = (L: LoopInfo, kind: LoopNote["kind"], why: string): LoopNote => ({ fn: fnShow(O, L.fn), ...lineOf(O, L.node), kind, why });
  const balanceOf = (S: Side) => footprint(S, [...S.reach].map((id) => S.I.byId.get(id)?.body)).balance;
  const bal = balanceOf(O) || balanceOf(F);
  const cands: Cand[] = pairs.map(([o, f]) => {
    const fpO = footprint(O, [o.node], { own: o.node }), fpF = footprint(F, [f.node], { own: f.node });
    const wo = whyKept(O, o, fpO, bal);
    const wf = wo ? null : whyKept(F, f, fpF, bal);
    return { O: o, F: f, fpO, fpF, why: wo ?? (wf ? `修正後のソースで、${wf}` : null) };
  });
  const live = () => cands.filter((c) => !c.why);
  for (const a of live())
    for (const b of live()) {
      if (a === b) continue;
      const x = [...hit(a.fpO.refW, new Map([...b.fpO.refR, ...b.fpO.refW])), ...hit(a.fpF.refW, new Map([...b.fpF.refR, ...b.fpF.refW]))];
      if (x.length > 0) {
        const t = `ほかのループ（${fnShow(O, b.O.fn)}、${lineOf(O, b.O.node).line} 行）と、読む・書く場所 ${names(new Map([...a.fpO.refW, ...a.fpF.refW]), x)} が重なる`;
        a.why = t;
        b.why ??= `ほかのループ（${fnShow(O, a.O.fn)}、${lineOf(O, a.O.node).line} 行）と、読む・書く場所 ${names(new Map([...a.fpO.refW, ...a.fpF.refW]), x)} が重なる`;
      }
    }
  let n = 0;
  for (const c of live()) {
    const tO = summaryText(O, c.fpO, n), tF = summaryText(F, c.fpF, n);
    if (tO.iface !== tF.iface || tO.call !== tF.call) c.why = "元と修正後で、ループが読む・書く変数が違う";
    else {
      c.text = tO;
      n++;
    }
  }
  const notes: LoopNote[] = [];
  const edits = new Map<Side, Map<number, Edit[]>>([[O, new Map()], [F, new Map()]]);
  const add = (S: Side, f: number, e: Edit) => edits.get(S)!.set(f, [...(edits.get(S)!.get(f) ?? []), e]);
  const firstContract = (S: Side, f: number): number => {
    const u = S.I.units.find((x) => x.idx === f)!;
    const cd = (u.ast.nodes as N[]).find((x) => x.nodeType === "ContractDefinition")!;
    return rng(cd.src as string).s;
  };
  for (const c of cands) {
    if (c.why || !c.text) {
      notes.push(note(c.O, "kept", c.why ?? ""));
      continue;
    }
    for (const [S, L] of [[O, c.O], [F, c.F]] as const) {
      const r = rng(L.node.src as string);
      add(S, r.f, { s: r.s, e: r.e, t: c.text.call });
      const at = firstContract(S, r.f);
      add(S, r.f, { s: at, e: at, t: `${c.text.iface}\n` });
    }
    notes.push(note(c.O, "summarized", ""));
  }
  for (const L of lone) notes.push(note(L, "kept", L.nested ? "ほかのループの中にある" : "修正後に、同じ関数の同じ形のループが無い（修正でループが変わる）"));
  const bounds: string[] = [];
  const kept = [...cands.filter((c) => c.why).map((c) => c.O), ...lone];
  const fixedLen = new Set<string>();
  const calldata: string[] = [];
  for (const L of kept) {
    if (L.fn.id !== O.entry.id || L.nested) continue;
    const p = lengthBound(O, L.node);
    if (!p || fixedLen.has(String(p.name))) continue;
    const q = ((F.entry.parameters?.parameters ?? []) as N[]).find((x) => x.name === p.name && isArrayParam(x));
    if (!q) continue;
    fixedLen.add(String(p.name));
    for (const S of [O, F]) {
      const br = rng(S.entry.body.src as string);
      add(S, br.f, { s: br.s + 1, e: br.s + 1, t: `\n        require(${p.name}.length == ${count});` });
    }
    const wo = argCalldataWhy(O, p);
    const wf = wo.apply ? argCalldataWhy(F, q) : { apply: false, why: null };
    let cdWhy = wo.why ?? (wf.why ? `修正後のソースで、${wf.why}` : null);
    const toCd = wo.apply && wf.apply;
    if (toCd && opts.calldata) {
      for (const [S, x] of [[O, p], [F, q]] as const) for (const { f, e } of calldataEdits(S, x)) add(S, f, e);
      calldata.push(String(p.name));
    } else if (toCd) cdWhy = `calldata にすると${opts.why ?? "対を作れない"}`;
    const i = notes.findIndex((x) => x.kind === "kept" && x.line === lineOf(O, L.node).line && x.unit === lineOf(O, L.node).unit);
    const nt = note(L, "bounded", cdWhy ? `引数 ${p.name} は calldata にしなかった — ${cdWhy}` : "");
    if (i >= 0) notes[i] = nt;
    else notes.push(nt);
    bounds.push(`${O.entry.name || kindOf(O.entry)} の ${p.name} の長さを ${count} に固定した（ループ ${count} 回${toCd && opts.calldata ? "。引数を calldata にして比べた" : ""}）`);
  }
  const summarized = notes.filter((x) => x.kind === "summarized").length;
  notes.sort((a, b) => a.unit.localeCompare(b.unit) || a.line - b.line);
  if (summarized === 0 && bounds.length === 0) return { ...none, notes };
  const build = (S: Side): Map<string, string> => new Map(S.I.units.map((u) => [u.name, apply(u.text, edits.get(S)!.get(u.idx) ?? [], "utf8")]));
  return { orig: build(O), fixed: build(F), notes, bounds, summarized, calldata };
}
