import type { Compiled } from "../frontend/solc.ts";
import type { SolNode } from "../frontend/solc_ast.ts";
import { isNode, walk } from "../frontend/solc_ast.ts";
import { viewHelperOf } from "../frontend/view_helper.ts";
import { collectComments } from "../emit/comments.ts";

export interface StubCall {
  at: string;
  kind: "call" | "send" | "transfer" | "external" | "library";
  text: string;
}

export interface StubResult {
  sources: Map<string, string>;
  calls: StubCall[];
  blockValues: number;
  refused: string[];
  fixed: FixedParam[];
  checks: WrapCheck[];
  unchecked: WrapUnchecked[];
  va: VaSite[];
  sel: SelSite[];
  dropEmit: SelSite[];
  lenDec: SelSite[];
  constKey: SelSite[];
  env: SelSite[];
  helpers: string[];
}

export interface WrapCheck {
  kind: "start" | "hoisted" | "access";
  fn: string;
  at: string;
  text: string;
  mapping: string;
  slots: number;
  from: string[];
}

export interface WrapUnchecked {
  at: string;
  text: string;
  why: string;
}

export interface DynParam {
  contract: string;
  func: string;
  sig: string;
  param: string;
  paramId: number;
  type: "string" | "bytes";
  external: boolean;
  file: number;
  declStart: number;
  declEnd: number;
  bodyStart: number;
  readOnly: boolean;
  decl: boolean;
}

export interface FixedParam {
  contract: string;
  func: string;
  param: string;
  type: "string" | "bytes";
  bytes: number;
  mode: "local" | "inline";
}

export interface VaSite {
  at: string;
  text: string;
}

export interface SelSite {
  at: string;
  text: string;
}

export const FIX_WORDS = 5;

const RC = [
  0x0000000000000001n, 0x0000000000008082n, 0x800000000000808an, 0x8000000080008000n, 0x000000000000808bn, 0x0000000080000001n,
  0x8000000080008081n, 0x8000000000008009n, 0x000000000000008an, 0x0000000000000088n, 0x0000000080008009n, 0x000000008000000an,
  0x000000008000808bn, 0x800000000000008bn, 0x8000000000008089n, 0x8000000000008003n, 0x8000000000008002n, 0x8000000000000080n,
  0x000000000000800an, 0x800000008000000an, 0x8000000080008081n, 0x8000000000008080n, 0x0000000080000001n, 0x8000000080008008n,
];
const ROT = [
  [0, 36, 3, 41, 18],
  [1, 44, 10, 45, 2],
  [62, 6, 43, 15, 61],
  [28, 55, 25, 21, 56],
  [27, 20, 39, 8, 14],
];
const M64 = (1n << 64n) - 1n;
const rol = (x: bigint, n: number) => (n === 0 ? x : ((x << BigInt(n)) | (x >> BigInt(64 - n))) & M64);

export function keccak256(data: Uint8Array): Uint8Array {
  const rate = 136;
  const p = [...data, 0x01];
  while (p.length % rate !== 0) p.push(0);
  p[p.length - 1]! |= 0x80;
  let S: bigint[][] = Array.from({ length: 5 }, () => Array<bigint>(5).fill(0n));
  for (let off = 0; off < p.length; off += rate) {
    for (let i = 0; i < rate / 8; i++) {
      let lane = 0n;
      for (let b = 7; b >= 0; b--) lane = (lane << 8n) | BigInt(p[off + 8 * i + b]!);
      S[i % 5]![Math.floor(i / 5)]! ^= lane;
    }
    for (const rc of RC) {
      const C = [0, 1, 2, 3, 4].map((x) => S[x]![0]! ^ S[x]![1]! ^ S[x]![2]! ^ S[x]![3]! ^ S[x]![4]!);
      const D = [0, 1, 2, 3, 4].map((x) => C[(x + 4) % 5]! ^ rol(C[(x + 1) % 5]!, 1));
      S = S.map((col, x) => col.map((v) => v ^ D[x]!));
      const B: bigint[][] = Array.from({ length: 5 }, () => Array<bigint>(5).fill(0n));
      for (let x = 0; x < 5; x++) for (let y = 0; y < 5; y++) B[y]![(2 * x + 3 * y) % 5] = rol(S[x]![y]!, ROT[x]![y]!);
      S = B.map((col, x) => col.map((v, y) => v ^ (~B[(x + 1) % 5]![y]! & M64 & B[(x + 2) % 5]![y]!)));
      S[0]![0] = S[0]![0]! ^ rc;
    }
  }
  const out = new Uint8Array(32);
  for (let i = 0; i < 4; i++) {
    let lane = S[i % 5]![Math.floor(i / 5)]!;
    for (let b = 0; b < 8; b++) {
      out[8 * i + b] = Number(lane & 0xffn);
      lane >>= 8n;
    }
  }
  return out;
}

const selectorHex = (sig: string) => Buffer.from(keccak256(Buffer.from(sig, "utf8")).slice(0, 4)).toString("hex");

export const REC_ADDR = "0xcec0";
export const CHEAT = "0x7109709ecfa91a80626ff3989d68f67f5b1dd12d";
export const REC_READ = `balance(${REC_ADDR})`;
export const recordAsm = (v05: boolean, k = "k") =>
  `{ let __fp := mload(0x40) mstore(0x00, 0xc88a5e6d) mstore(0x20, ${REC_ADDR}) mstore(0x40, add(${REC_READ}, ${k})) pop(call(${v05 ? "gas()" : "gas"}, ${CHEAT}, 0, 0x1c, 0x44, 0, 0)) mstore(0x40, __fp) }`;
export function cecLiteral(c: Compiled): { unit: string; line: number } | null {
  const RE = /0x0*cec0(?![0-9a-fA-F])/i;
  for (const src of c.sources) {
    let at: number | null = null;
    walk(src.ast, (n) => {
      if (at !== null || typeof n.src !== "string") return;
      if (n.nodeType === "Literal" && n.kind === "number" && /^0x0*cec0$/i.test(String(n.value ?? ""))) at = span(n)[0];
      else if (n.nodeType === "InlineAssembly") {
        const [s, e] = span(n);
        const t = src.content.subarray(s, e).toString("utf8");
        const m = RE.exec(t);
        if (m) at = s + Buffer.byteLength(t.slice(0, m.index), "utf8");
      }
    });
    if (at !== null) return { unit: src.name, line: src.content.subarray(0, at).toString("utf8").split("\n").length };
  }
  return null;
}

export function stubFn(n: number, v05: boolean, key: boolean, xfer = false): string {
  const addr = v05 ? "address()" : "address";
  const gasw = v05 ? "gas()" : "gas";
  const org = v05 ? "origin()" : "origin";
  const send = !key && xfer
    ? `
            if v {
                if eq(t, ${addr}) { revert(0, 0) }
                switch kind
                case 1 { if r { if iszero(call(${gasw}, 4, v, 0, 0, 0, 0)) { r := 0 } } }
                default { if iszero(call(${gasw}, 4, v, 0, 0, 0, 0)) { revert(0, 0) } }
            }`
    : "";
  const ps = Array.from({ length: n }, (_, i) => `, uint256 a${i}`).join("");
  let second = "";
  for (let st = 0; st < n; st += 3) {
    const as = [0, 1, 2].map((i) => (st + i < n ? `a${st + i}` : "0"));
    second += `\n            k := blockhash(add(blockhash(add(blockhash(add(k, ${as[0]})), ${as[1]})), ${as[2]}))`;
  }
  return `
    function stub${key ? "Key" : "Call"}${n}(uint256 kind, address t, uint256 v${ps}) internal returns (uint256 r) {
        assembly {
            let k := blockhash(add(blockhash(add(blockhash(add(${org}, kind)), t)), v))${second}
            r := ${key ? "k" : "blockhash(k)"}
            ${recordAsm(v05)}${send}
        }
    }
`;
}
export const AT = `
    function stubAt(uint256 k, uint256 i) internal view returns (uint256 r) {
        assembly {
            r := blockhash(add(blockhash(k), i))
        }
    }
`;
export const NOW = `
    function stubNow(uint256 tag) internal view returns (uint256 r) {
        assembly {
            r := and(blockhash(add(add(calldataload(0), tag), 0x100000000)), 0xffffffffffffffff)
        }
    }
`;
export function selFn(contract: string, ts: string): { name: string; def: string } {
  const name = `__ceiSel_${contract}_${ts.replace(/ /g, "_")}`;
  return {
    name,
    def: `
    function ${name}(bool c, ${ts} a, ${ts} b) private pure returns (${ts} r) {
        assembly { r := xor(b, mul(xor(a, b), iszero(iszero(c)))) }
    }
`,
  };
}
export function lenFn(contract: string, elemKey: string, paramTs: string, k: number): { name: string; def: string } {
  const name = `__ceiLen_${contract}_${elemKey.replace(/[^A-Za-z0-9_]/g, "_")}`;
  const clear = Array.from({ length: k }, (_, j) => (j === 0 ? "sstore(__ceiLp, 0)" : `sstore(add(__ceiLp, ${j}), 0)`)).join(" ");
  return {
    name,
    def: `
    function ${name}(${paramTs} storage __ceiLx) private {
        assembly {
            let __ceiLs := __ceiLx_slot
            let __ceiLl := sload(__ceiLs)
            let __ceiLn := sub(__ceiLl, 1)
            sstore(__ceiLs, __ceiLn)
            if lt(__ceiLn, __ceiLl) {
                mstore(0x00, __ceiLs)
                let __ceiLd := keccak256(0x00, 0x20)
                let __ceiLp := add(__ceiLd, mul(__ceiLn, ${k}))
                if gt(add(__ceiLd, mul(__ceiLl, ${k})), __ceiLp) { ${clear} }
            }
        }
    }
`,
  };
}
export function ckFn(contract: string, v: string, keyTs: string[], valTs: string, ver: [number, number, number]): { name: string; def: string } {
  const [maj, min, patch] = ver;
  const v05 = maj > 0 || min >= 5;
  const slot = maj > 0 || min >= 7 ? `${v}.slot` : `${v}_slot`;
  const view = maj > 0 || min > 4 || (min === 4 && patch >= 17) ? " view" : "";
  const name = `__ceiCk_${contract}_${v}`;
  const ps = keyTs.map((t, i) => `${srcName(t)} __k${i}`).join(", ");
  const ws = keyTs.map((t, i) => `        uint256 __w${i} = ${wordOf(`__k${i}`, t, v05)};\n`).join("");
  let asm = `            mstore(0x00, __w0) mstore(0x20, ${slot})\n`;
  for (let i = 1; i < keyTs.length; i++) asm += `            mstore(0x20, keccak256(0x00, 0x40)) mstore(0x00, __w${i})\n`;
  asm += `            __v := sload(add(keccak256(0x00, 0x40), 0))\n`;
  return { name, def: `\n    function ${name}(${ps}) private${view} returns (${srcName(valTs)} __v) {\n${ws}        assembly {\n${asm}        }\n    }\n` };
}
const CLAMP = `
    function stubRet_clamp(uint256 x, uint256 n) internal pure returns (uint256) { return x < n ? x : 0; }
`;

export function staticFn(n: number): string {
  const ps = Array.from({ length: n }, (_, i) => `, uint256 a${i}`).join("");
  const ts = Array.from({ length: n }, () => ", uint256").join("");
  const as = Array.from({ length: n }, (_, i) => `, a${i}`).join("");
  return `
    function stubStatic${n}(uint256 kind, address t, uint256 v${ps}) internal pure returns (uint256 r) {
        function(uint256, address, uint256${ts}) internal returns (uint256) f = stubCall${n};
        function(uint256, address, uint256${ts}) internal pure returns (uint256) g;
        assembly { g := f }
        r = g(kind, t, v${as});
    }
`;
}
export function staticRetFn(name: string, def: string): string {
  const m = /function \S+\(([^)]*)\) internal returns \(([^)]*)\)/.exec(def);
  if (!m) throw new Error(`stubRet_ の定義を読めない: ${name}`);
  const params = m[1]!.split(",").map((x) => x.trim());
  const outs = m[2]!.split(",").map((x) => x.trim());
  const ptypes = params.map((x) => x.split(" ").slice(0, -1).join(" ")).join(", ");
  const otypes = outs.map((x) => x.split(" ").slice(0, -1).join(" ")).join(", ");
  const args = params.map((x) => x.split(" ").pop()).join(", ");
  const sname = name.replace(/^stubRet_/, "stubRetS_");
  return `
    function ${sname}(${m[1]}) internal pure returns (${m[2]}) {
        function(${ptypes}) internal returns (${otypes}) f = ${name};
        function(${ptypes}) internal pure returns (${otypes}) g;
        assembly { g := f }
        return g(${args});
    }
`;
}

interface Uses {
  call: Set<number>;
  stat: Set<number>;
  key: Set<number>;
  at: boolean;
  now: boolean;
  clamp: boolean;
  helpers: Map<string, string>;
}
const newUses = (): Uses => ({ call: new Set(), stat: new Set(), key: new Set(), at: false, now: false, clamp: false, helpers: new Map() });
function defsOf(u: Uses, v05: boolean, xfer = false): string {
  const asc = (s: Set<number>) => [...s].sort((a, b) => a - b);
  return (
    asc(u.call).map((n) => stubFn(n, v05, false, xfer)).join("") +
    asc(u.stat).map((n) => staticFn(n)).join("") +
    asc(u.key).map((n) => stubFn(n, v05, true)).join("") +
    (u.at ? AT : "") +
    (u.now ? NOW : "") +
    (u.clamp ? CLAMP : "") +
    [...u.helpers.keys()].sort().map((k) => u.helpers.get(k)!).join("")
  );
}
function stubNames(u: Uses): string[] {
  const asc = (s: Set<number>) => [...s].sort((a, b) => a - b);
  return [
    ...asc(u.call).map((n) => `stubCall${n}`),
    ...asc(u.stat).map((n) => `stubStatic${n}`),
    ...asc(u.key).map((n) => `stubKey${n}`),
    ...(u.at ? ["stubAt"] : []),
    ...(u.now ? ["stubNow"] : []),
    ...(u.clamp ? ["stubRet_clamp"] : []),
    ...[...u.helpers.keys()].sort(),
  ];
}
function overlapNames(usesOf: Map<SolNode, Uses>, contracts: SolNode[]): Map<SolNode, Set<string>> {
  const ren = new Map<SolNode, Set<string>>();
  const lins = contracts.map((e) => new Set((e.linearizedBaseContracts as number[] | undefined) ?? []));
  const users = [...usesOf].filter(([cn]) => cn.contractKind !== "library").map(([cn, u]) => ({ cn, names: new Set(stubNames(u)) }));
  for (const a of users) {
    for (const b of users) {
      if (a === b || !lins.some((l) => l.has(a.cn.id) && l.has(b.cn.id))) continue;
      for (const n of a.names) if (b.names.has(n)) (ren.get(a.cn) ?? ren.set(a.cn, new Set()).get(a.cn)!).add(n);
    }
  }
  return ren;
}
function renameStubs(text: string, names: Set<string>, contract: string): string {
  if (names.size === 0) return text;
  const re = new RegExp(`\\b(${[...names].sort((x, y) => y.length - x.length).join("|")})\\b`, "g");
  return text.replace(re, (x) => `${x}_${contract}`);
}

export const bare = (ts: string) => ts.replace(/ (memory|storage|calldata)( pointer| ref)?/g, "").replace(/ payable/g, "");
const VALUE = /^(u?int\d*|address|bool|bytes\d+|byte|contract [\w.]+|enum [\w.]+)$/;
const isValue = (ts: string) => VALUE.test(bare(ts)) || /^(int_const|rational_const) /.test(ts);
const isFixedBytesShort = (b: string) => (/^bytes\d+$/.test(b) && b !== "bytes32") || b === "byte";
export function srcName(ts: string): string {
  const b = bare(ts);
  if (b.startsWith("contract ") || b.startsWith("enum ")) return b.split(" ")[1]!;
  if (b === "uint") return "uint256";
  if (b === "int") return "int256";
  if (b === "byte") return "bytes1";
  return b;
}
function abiName(ts: string): string {
  const b = bare(ts);
  const m = /^(.*?)((\[\d*\])*)$/.exec(b)!;
  let e = m[1]!;
  if (e.startsWith("contract ")) e = "address";
  else if (e.startsWith("enum ")) e = "uint8";
  else if (e === "uint") e = "uint256";
  else if (e === "int") e = "int256";
  else if (e === "byte") e = "bytes1";
  return e + m[2]!;
}

const WRAP_LIM = "0x" + "f".repeat(62) + "00";
const WRAP_MAX_SLOTS = 256;

function slotBound(t: SolNode | undefined, byId: Map<number, SolNode>, seen: Set<number> = new Set()): number {
  if (!t) return Infinity;
  switch (t.nodeType) {
    case "ElementaryTypeName":
    case "Mapping":
    case "FunctionTypeName":
      return 1;
    case "ArrayTypeName": {
      const len = t.length as SolNode | null | undefined;
      if (!len) return 1;
      const n = len.nodeType === "Literal" ? Number(len.value) : NaN;
      return Number.isFinite(n) ? n * slotBound(t.baseType as SolNode, byId, seen) : Infinity;
    }
    case "UserDefinedTypeName": {
      const d = byId.get(t.referencedDeclaration as number);
      if (!d || d.nodeType !== "StructDefinition") return 1;
      if (seen.has(d.id)) return Infinity;
      const next = new Set(seen).add(d.id);
      return (d.members as SolNode[]).reduce((a, m) => a + slotBound(m.typeName as SolNode, byId, next), 0);
    }
    default:
      return Infinity;
  }
}

export function wordOf(r: string, ts: string, v05: boolean): string | null {
  const b = bare(ts);
  if (b === "uint256" || b === "uint") return r;
  if (/^int\d*$/.test(b)) return `uint256(int256(${r}))`;
  if (b === "bool") return `(${r} ? uint256(1) : uint256(0))`;
  if (b.startsWith("contract ")) return v05 ? `uint256(uint160(address(${r})))` : `uint256(address(${r}))`;
  if (b === "address") return v05 ? `uint256(uint160(${r}))` : `uint256(${r})`;
  if (isFixedBytesShort(b)) return `uint256(bytes32(${r}))`;
  if (VALUE.test(b)) return `uint256(${r})`;
  return null;
}

function nwFn(cname: string, v: string, keyTs: string[], ver: [number, number, number]): string {
  const [maj, min, patch] = ver;
  const v05 = maj > 0 || min >= 5;
  const slot = maj > 0 || min >= 7 ? `${v}.slot` : `${v}_slot`;
  const view = maj > 0 || min > 4 || (min === 4 && patch >= 17) ? " view" : "";
  const ps = keyTs.map((t, i) => `${srcName(t)} __k${i}`).join(", ");
  const ws = keyTs.map((t, i) => `        uint256 __w${i} = ${wordOf(`__k${i}`, t, v05)};\n`).join("");
  let asm = `            mstore(0x00, __w0) mstore(0x20, ${slot})\n`;
  for (let i = 1; i < keyTs.length; i++) asm += `            mstore(0x20, keccak256(0x00, 0x40)) mstore(0x00, __w${i})\n`;
  const last = keyTs.length - 1;
  return (
    `\n    function __ceiNw_${cname}_${v}(${ps}) internal${view} returns (${srcName(keyTs[last]!)}) {\n${ws}        assembly {\n${asm}` +
    `            if iszero(lt(keccak256(0x00, 0x40), ${WRAP_LIM})) { revert(0, 0) }\n` +
    `            mstore(0x00, 0) mstore(0x20, 0)\n        }\n        return __k${last};\n    }\n`
  );
}

interface Target {
  file: number;
  start: number;
  end: number;
  node: SolNode | null;
  build: (render: (n: SolNode) => string) => string;
  contract: SolNode | null;
  uses: (u: Uses) => void;
}

const span = (n: SolNode): [number, number] => {
  const [s, l] = n.src.split(":").map(Number) as [number, number];
  return [s, s + l];
};

function walkWithParents(x: unknown, f: (n: SolNode, parents: SolNode[]) => void, parents: SolNode[] = []): void {
  if (Array.isArray(x)) {
    for (const y of x) walkWithParents(y, f, parents);
    return;
  }
  if (!isNode(x)) {
    if (x && typeof x === "object") for (const v of Object.values(x)) walkWithParents(v, f, parents);
    return;
  }
  f(x, parents);
  const next = [...parents, x];
  for (const [k, v] of Object.entries(x)) if (k !== "typeDescriptions") walkWithParents(v, f, next);
}

export function baseKeys(c: Compiled): Map<string, Set<string>> {
  const keyOf = new Map<number, string>();
  const lin = new Map<string, number[]>();
  for (const s of c.sources) {
    walkWithParents(s.ast, (n) => {
      if (n.nodeType !== "ContractDefinition") return;
      const k = `${s.name}:${n.name}`;
      keyOf.set(n.id, k);
      lin.set(k, (n.linearizedBaseContracts as number[]) ?? [n.id]);
    });
  }
  return new Map([...lin].map(([k, ids]) => [k, new Set(ids.map((i) => keyOf.get(i)!).filter(Boolean))]));
}

const typeOf = (n: SolNode) => String((n.typeDescriptions as { typeString?: string })?.typeString ?? "");
const HASH = new Set(["keccak256", "sha3", "sha256", "ripemd160", "require", "assert", "revert"]);

interface ROCtx {
  byId: Map<number, SolNode>;
  fns: Map<string, SolNode[]>;
  visiting: Set<number>;
}

const ASM_WRITE = new Set(["mstore", "mstore8", "calldatacopy", "codecopy", "extcodecopy", "returndatacopy", "mcopy", "call", "callcode", "delegatecall", "staticcall"]);

function asmRefs(n: SolNode): number[] {
  return ((n.externalReferences as Record<string, unknown>[]) ?? []).map((r) => Number("declaration" in r ? r.declaration : (Object.values(r)[0] as { declaration: number }).declaration));
}

function asmWrites(n: SolNode, name: string): boolean {
  if (typeof n.operations === "string") {
    const t = n.operations;
    return [...ASM_WRITE].some((op) => new RegExp(`\\b${op}\\s*\\(`).test(t)) || new RegExp(`\\b${name}\\s*:=`).test(t);
  }
  let w = false;
  const walk = (x: unknown): void => {
    if (Array.isArray(x)) return x.forEach(walk);
    if (!x || typeof x !== "object") return;
    const o = x as Record<string, unknown>;
    if (o.nodeType === "YulFunctionCall" && ASM_WRITE.has(String((o.functionName as { name?: string })?.name))) w = true;
    if (o.nodeType === "YulAssignment" && ((o.variableNames as { name?: string }[]) ?? []).some((v) => v.name === name)) w = true;
    for (const v of Object.values(o)) walk(v);
  };
  walk(n.AST);
  return w;
}

function paramReadOnly(fn: SolNode, param: SolNode, ctx: ROCtx, inCallee: boolean): boolean {
  if (inCallee) {
    if (ctx.visiting.has(param.id)) return true;
    ctx.visiting.add(param.id);
  }
  let ok = true;
  if (inCallee) {
    walkWithParents(fn.modifiers, (n) => {
      if (n.nodeType === "Identifier" && n.referencedDeclaration === param.id) ok = false;
    });
  }
  walkWithParents(fn.body, (n, parents) => {
    if (!ok) return;
    if (n.nodeType === "Identifier" && n.referencedDeclaration === param.id && !isReadOnlyUse(n, parents, ctx, inCallee)) ok = false;
    if (n.nodeType === "InlineAssembly" && asmRefs(n).includes(param.id) && (!inCallee || asmWrites(n, String(param.name)))) ok = false;
  });
  if (inCallee) ctx.visiting.delete(param.id);
  return ok;
}

function isReadOnlyUse(id: SolNode, parents: SolNode[], ctx: ROCtx, inCallee: boolean): boolean {
  const byId = ctx.byId;
  let node = id;
  let i = parents.length - 1;
  let p = parents[i];
  for (;;) {
    const conv = !!p && p.nodeType === "FunctionCall" && p.kind === "typeConversion" && (p.arguments as SolNode[])[0] === node;
    const paren = !!p && p.nodeType === "TupleExpression" && p.isInlineArray !== true && ((p.components as (SolNode | null)[]) ?? []).length === 1 && (p.components as (SolNode | null)[])[0] === node;
    if (!conv && !paren) break;
    node = p!;
    p = parents[--i];
  }
  if (!p) return false;
  const magic = (e: SolNode) => e.nodeType === "Identifier" && typeof e.referencedDeclaration === "number" && !byId.has(e.referencedDeclaration as number);
  switch (p.nodeType) {
    case "MemberAccess":
      return p.memberName === "length" && p.expression === node;
    case "IndexAccess": {
      if (p.baseExpression !== node) return false;
      const g = parents[i - 1];
      if (g?.nodeType === "Assignment" && g.leftHandSide === p) return false;
      if (g?.nodeType === "UnaryOperation" && ["++", "--", "delete"].includes(String(g.operator))) return false;
      return true;
    }
    case "Return":
      return !inCallee && p.expression === node;
    case "Assignment":
      return p.rightHandSide === node && p.operator === "=" && typeOf(p.leftHandSide as SolNode).includes("storage");
    case "FunctionCall": {
      const args = p.arguments as SolNode[];
      if (p.kind !== "functionCall" || !args.includes(node)) return false;
      let e = p.expression as SolNode;
      for (;;) {
        if (e.nodeType === "FunctionCall" && (e.expression as SolNode).nodeType === "MemberAccess" && ["value", "gas"].includes(String((e.expression as SolNode).memberName))) e = (e.expression as SolNode).expression as SolNode;
        else if (e.nodeType === "FunctionCallOptions") e = e.expression as SolNode;
        else break;
      }
      const internal = (d: SolNode | undefined, name: string): boolean => {
        const k = args.indexOf(node);
        const cs = (ctx.fns.get(name) ?? []).filter((f) => ((f.parameters as SolNode).parameters as SolNode[]).length === args.length);
        if (!d || cs.length === 0) return false;
        return cs.every((f) => !!f.body && paramReadOnly(f, ((f.parameters as SolNode).parameters as SolNode[])[k]!, ctx, true));
      };
      if (e.nodeType === "Identifier") {
        if (magic(e)) return HASH.has(String(e.name));
        const d = byId.get(e.referencedDeclaration as number);
        if (d?.nodeType === "EventDefinition") return true;
        return d?.nodeType === "FunctionDefinition" && internal(d, String(e.name));
      }
      if (e.nodeType !== "MemberAccess") return false;
      const base = e.expression as SolNode;
      if (magic(base) && base.name === "abi") return String(e.memberName).startsWith("encode");
      const d = typeof e.referencedDeclaration === "number" ? byId.get(e.referencedDeclaration as number) : undefined;
      if (d?.nodeType === "EventDefinition") return true;
      const bts = typeOf(base);
      if (bts.startsWith("contract super")) return d?.nodeType === "FunctionDefinition" && internal(d, String(e.memberName));
      if (bts.startsWith("address") || bts.startsWith("contract ")) return true;
      if (bts.startsWith("type(contract") && d?.nodeType === "FunctionDefinition") return internal(d, String(e.memberName));
      if (bts.startsWith("type(library") && d?.nodeType === "FunctionDefinition") return ["public", "external"].includes(String(d.visibility)) || internal(d, String(e.memberName));
      return false;
    }
    default:
      return false;
  }
}

const isSpecialFn = (fn: SolNode, cn: SolNode) => (fn.kind ? fn.kind !== "function" : fn.isConstructor === true || fn.name === "" || fn.name === cn.name);
const paramsOf = (fn: SolNode) => ((fn.parameters as SolNode).parameters as SolNode[]) ?? [];
function modifierRefs(fn: SolNode): Set<number> {
  const inMod = new Set<number>();
  walkWithParents(fn.modifiers, (n) => {
    if (n.nodeType === "Identifier" && typeof n.referencedDeclaration === "number") inMod.add(n.referencedDeclaration as number);
  });
  return inMod;
}

export function findDynParams(c: Compiled, inScope: Set<string>): DynParam[] {
  const byId = new Map<number, SolNode>();
  for (const s of c.sources) walkWithParents(s.ast, (n) => byId.set(n.id, n));
  const bases = baseKeys(c);
  const eligible = new Set<string>();
  for (const k of inScope) for (const b of bases.get(k) ?? []) eligible.add(b);

  const calledInternally = new Set<string>();
  for (const s of c.sources) {
    walkWithParents(s.ast, (n) => {
      if (n.nodeType !== "FunctionCall" || n.kind !== "functionCall") return;
      const e = n.expression as SolNode;
      const ref = (x: SolNode) => (typeof x.referencedDeclaration === "number" ? byId.get(x.referencedDeclaration as number) : undefined);
      if (e.nodeType === "Identifier" && ref(e)?.nodeType === "FunctionDefinition") calledInternally.add(String(e.name));
      if (e.nodeType === "MemberAccess" && ref(e)?.nodeType === "FunctionDefinition") {
        const bt = typeOf(e.expression as SolNode);
        if (bt.startsWith("type(contract") || bt.startsWith("contract super")) calledInternally.add(String(e.memberName));
      }
    });
  }

  const fns = new Map<string, SolNode[]>();
  for (const n of byId.values()) if (n.nodeType === "FunctionDefinition") fns.set(String(n.name), [...(fns.get(String(n.name)) ?? []), n]);
  const ctx: ROCtx = { byId, fns, visiting: new Set() };

  const out: DynParam[] = [];
  c.sources.forEach((s, file) => {
    walkWithParents(s.ast, (cn) => {
      if (cn.nodeType !== "ContractDefinition") return;
      const key = `${s.name}:${cn.name}`;
      if (!eligible.has(key) || cn.contractKind !== "contract") return;
      for (const fn of cn.nodes as SolNode[]) {
        if (fn.nodeType !== "FunctionDefinition" || !fn.body) continue;
        if (isSpecialFn(fn, cn) || !["public", "external"].includes(String(fn.visibility))) continue;
        if (calledInternally.has(String(fn.name))) continue;
        const ps = paramsOf(fn);
        const inMod = modifierRefs(fn);
        const sig = `${fn.name}(${ps.map((p) => abiName(typeOf(p))).join(",")})`;
        for (const p of ps) {
          const b = bare(typeOf(p));
          if ((b !== "string" && b !== "bytes") || inMod.has(p.id) || !p.name) continue;
          const readOnly = paramReadOnly(fn, p, ctx, false);
          const [ds, de] = span(p);
          out.push({
            contract: key,
            func: String(fn.name),
            sig,
            param: String(p.name),
            paramId: p.id,
            type: b,
            external: fn.visibility === "external",
            file,
            declStart: ds,
            declEnd: de,
            bodyStart: span(fn.body as SolNode)[0],
            readOnly,
            decl: false,
          });
        }
      }
    });
  });
  return closeGroups(c, out, ctx);
}

function closeGroups(c: Compiled, out: DynParam[], ctx: ROCtx): DynParam[] {
  type Fn = { fn: SolNode; cn: SolNode; file: number; key: string };
  const all: Fn[] = [];
  c.sources.forEach((s, file) => {
    walkWithParents(s.ast, (cn) => {
      if (cn.nodeType !== "ContractDefinition" || cn.contractKind === "library") return;
      for (const fn of (cn.nodes as SolNode[]) ?? []) if (fn.nodeType === "FunctionDefinition" && !isSpecialFn(fn, cn)) all.push({ fn, cn, file, key: `${s.name}:${cn.name}` });
    });
  });
  const parent = new Map<number, number>(all.map((f) => [f.fn.id, f.fn.id]));
  const find = (x: number): number => {
    let r = x;
    while (parent.get(r) !== r) r = parent.get(r)!;
    parent.set(x, r);
    return r;
  };
  const shape = (fn: SolNode) => `${fn.name}(${paramsOf(fn).map((p) => bare(typeOf(p))).join(",")})`;
  const byContract = new Map<number, Fn[]>();
  for (const f of all) byContract.set(f.cn.id, [...(byContract.get(f.cn.id) ?? []), f]);
  for (const f of all) {
    const k = shape(f.fn);
    for (const b of ((f.cn.linearizedBaseContracts as number[]) ?? []).slice(1)) {
      for (const g of byContract.get(b) ?? []) if (shape(g.fn) === k) parent.set(find(f.fn.id), find(g.fn.id));
    }
  }
  const fnOfParam = new Map<number, Fn>();
  for (const f of all) for (const p of paramsOf(f.fn)) fnOfParam.set(p.id, f);
  const rootOf = (p: DynParam) => find(fnOfParam.get(p.paramId)!.fn.id);

  const U = new Map<number, Set<number>>();
  const have = new Set<string>();
  for (const p of out) {
    const f = fnOfParam.get(p.paramId)!;
    const i = paramsOf(f.fn).findIndex((x) => x.id === p.paramId);
    const r = find(f.fn.id);
    U.set(r, (U.get(r) ?? new Set()).add(i));
    have.add(`${f.fn.id}:${i}`);
  }
  const drop = new Set<number>();
  const add: DynParam[] = [];
  for (const [r, pos] of U) {
    const more: DynParam[] = [];
    let ok = true;
    for (const m of all.filter((f) => find(f.fn.id) === r)) {
      const ps = paramsOf(m.fn);
      const inMod = modifierRefs(m.fn);
      const sig = `${m.fn.name}(${ps.map((p) => abiName(typeOf(p))).join(",")})`;
      for (const i of [...pos].sort((a, b) => a - b)) {
        if (have.has(`${m.fn.id}:${i}`)) continue;
        const p = ps[i]!;
        const b = bare(typeOf(p));
        const body = m.fn.body as SolNode | null | undefined;
        if ((b !== "string" && b !== "bytes") || !["public", "external"].includes(String(m.fn.visibility)) || (body && inMod.has(p.id))) {
          ok = false;
          break;
        }
        const decl = !body || !p.name;
        const [ds, de] = span(p);
        more.push({
          contract: m.key,
          func: String(m.fn.name),
          sig,
          param: String(p.name ?? ""),
          paramId: p.id,
          type: b,
          external: m.fn.visibility === "external",
          file: m.file,
          declStart: ds,
          declEnd: de,
          bodyStart: decl ? -1 : span(body!)[0],
          readOnly: decl ? true : paramReadOnly(m.fn, p, ctx, false),
          decl,
        });
      }
      if (!ok) break;
    }
    if (ok) add.push(...more);
    else drop.add(r);
  }
  add.sort((a, b) => a.file - b.file || a.declStart - b.declStart);
  return [...out.filter((p) => !drop.has(rootOf(p))), ...add];
}

export function docParamSites(buf: Buffer, fnStart: number, names: Set<string>): { start: number; end: number }[] {
  const out: { start: number; end: number }[] = [];
  let pos = fnStart;
  for (const c of collectComments(buf).filter((x) => x.end <= fnStart).sort((a, b) => b.start - a.start)) {
    if (buf.subarray(c.end, pos).toString("latin1").trim() !== "") break;
    pos = c.start;
    if (!c.natspec) continue;
    const text = buf.subarray(c.start, c.end).toString("latin1");
    for (const m of text.matchAll(/@param(\s+)([A-Za-z_$][A-Za-z0-9_$]*)/g)) {
      if (!names.has(m[2]!)) continue;
      const start = c.start + m.index! + "@param".length + m[1]!.length;
      out.push({ start, end: start + m[2]!.length });
    }
  }
  return out.sort((a, b) => a.start - b.start);
}

function assemble(p: DynParam): string {
  const e = `abi.encodePacked(${Array.from({ length: FIX_WORDS }, (_, i) => `${p.param}_w[${i}]`).join(", ")})`;
  return p.type === "string" ? `string(${e})` : e;
}

export function stubSources(
  c: Compiled,
  s3?: { params: DynParam[]; inline: Set<string> },
  opts: { wrap?: boolean; xfer?: boolean; sel?: boolean; dropEmit?: boolean; lenDec?: boolean; constKey?: boolean; env?: boolean } = {},
): StubResult {
  const [maj, min] = c.solc.version;
  const v05 = maj > 0 || min >= 5;
  const doLen = opts.lenDec !== false && maj === 0 && min < 6;
  const wrap = opts.wrap !== false;
  const xfer = opts.xfer === true;
  const doSel = opts.sel !== false;
  const doDrop = opts.dropEmit !== false;
  const doCk = opts.constKey !== false;
  const doEnv = opts.env !== false;

  const byId = new Map<number, SolNode>();
  const owner = new Map<number, SolNode>();
  const enums = new Map<string, number>();
  const fileOf = new Map<SolNode, number>();
  let curFile = 0;
  const walkDecl = (x: unknown, cont: SolNode | null) => {
    if (Array.isArray(x)) {
      for (const y of x) walkDecl(y, cont);
      return;
    }
    if (!isNode(x)) {
      if (x && typeof x === "object") for (const v of Object.values(x)) walkDecl(v, cont);
      return;
    }
    const here = x.nodeType === "ContractDefinition" ? x : cont;
    byId.set(x.id, x);
    if (here) owner.set(x.id, here);
    if (x.nodeType === "ContractDefinition") fileOf.set(x, curFile);
    if (x.nodeType === "EnumDefinition") {
      const n = (x.members as unknown[]).length;
      enums.set(String(x.canonicalName ?? x.name), n);
      enums.set(String(x.name), n);
    }
    for (const [k, v] of Object.entries(x)) if (k !== "typeDescriptions") walkDecl(v, here);
  };
  c.sources.forEach((s, fi) => {
    curFile = fi;
    walkDecl(s.ast, null);
  });

  const tryCalls = new Set<number>();
  for (const s of c.sources) {
    walkWithParents(s.ast, (n) => {
      if (n.nodeType === "TryStatement" && isNode(n.externalCall)) tryCalls.add((n.externalCall as SolNode).id);
    });
  }

  const staticCtx = new Set<number>();
  if (v05) {
    const isStatic = (f: SolNode) => f.nodeType === "FunctionDefinition" && (f.stateMutability === "view" || f.stateMutability === "pure");
    for (const d of byId.values()) {
      if (!isStatic(d)) continue;
      staticCtx.add(d.id);
      for (const m of (d.modifiers as SolNode[] | undefined) ?? []) {
        const r = (m.modifierName as SolNode | undefined)?.referencedDeclaration;
        if (typeof r === "number" && byId.get(r)?.nodeType === "ModifierDefinition") staticCtx.add(r);
      }
    }
  }

  const targets: Target[] = [];
  const refused: { file: number; pos: number; text: string }[] = [];
  const calls: StubCall[] = [];
  let blockValues = 0;
  const vaSites: (VaSite & { file: number; pos: number })[] = [];
  const selSites: (SelSite & { file: number; pos: number })[] = [];
  const dropSites: (SelSite & { file: number; pos: number })[] = [];
  const lenSites: (SelSite & { file: number; pos: number })[] = [];
  const ckSites: (SelSite & { file: number; pos: number })[] = [];
  const envSites: (SelSite & { file: number; pos: number })[] = [];
  const structDefs = new Map<string, SolNode>();
  for (const d of byId.values()) if (d.nodeType === "StructDefinition") structDefs.set(String(d.canonicalName ?? d.name), d);

  type WKey = { param?: number; text: string };
  type WStart = { kind: "start" | "hoisted"; helper: string; root: string; keys: WKey[]; mapping: string; slots: number; file: number; pos: number; at: string; from: Map<string, [number, number]> };
  const wStarts = new Map<number, Map<string, WStart>>();
  const wFns = new Map<number, SolNode>();
  const wAccess: (WrapCheck & { file: number; pos: number })[] = [];
  const wUnchecked: (WrapUnchecked & { file: number; pos: number })[] = [];
  const wCalls: { caller: SolNode; callee: SolNode; args: SolNode[]; file: number; pos: number; at: string }[] = [];
  const wHelpers = new Map<SolNode, Map<string, string>>();
  const wKeyStr = (helper: string, keys: WKey[]) => `${helper}(${keys.map((k) => k.text).join(", ")})`;
  const fnName = (f: SolNode | null) => (f ? `${owner.get(f.id)?.name ?? ""}.${String(f.name || f.kind || "")}` : "—");
  const isMsgSender = (e: SolNode) =>
    e.nodeType === "MemberAccess" &&
    e.memberName === "sender" &&
    (e.expression as SolNode).nodeType === "Identifier" &&
    (e.expression as SolNode).name === "msg" &&
    !byId.has((e.expression as SolNode).referencedDeclaration as number);
  const writesMemo = new Map<number, Set<number>>();
  const writesOf = (f: SolNode): Set<number> => {
    let w = writesMemo.get(f.id);
    if (w) return w;
    w = new Set();
    const ids = (x: unknown) => {
      const n = x as SolNode | null;
      if (!n || !isNode(n)) return;
      if (n.nodeType === "Identifier" && typeof n.referencedDeclaration === "number") w!.add(n.referencedDeclaration as number);
      else if (n.nodeType === "TupleExpression") for (const y of (n.components as (SolNode | null)[]) ?? []) ids(y);
    };
    walkWithParents(f.body, (n) => {
      if (n.nodeType === "Assignment") ids(n.leftHandSide);
      else if (n.nodeType === "UnaryOperation" && ["++", "--", "delete"].includes(String(n.operator))) ids(n.subExpression);
      else if (n.nodeType === "InlineAssembly") for (const r of asmRefs(n)) w!.add(r);
    });
    writesMemo.set(f.id, w);
    return w;
  };
  const startable = (e: SolNode, f: SolNode): boolean => {
    if (e.nodeType === "Literal" || isMsgSender(e)) return true;
    if (e.nodeType !== "Identifier") return false;
    const d = byId.get(e.referencedDeclaration as number);
    if (!d || d.nodeType !== "VariableDeclaration") return false;
    if (d.constant === true && d.stateVariable === true) return true;
    const ps = (((f.parameters as SolNode | undefined)?.parameters as SolNode[]) ?? []).map((p) => p.id);
    return ps.includes(d.id) && !writesOf(f).has(d.id);
  };
  const sideEffects = (e: SolNode): boolean => {
    let bad = false;
    walkWithParents(e, (n) => {
      if (n.nodeType === "FunctionCall" && n.kind !== "typeConversion") {
        const fe = n.expression as SolNode;
        const pure = fe.nodeType === "Identifier" && HASH.has(String(fe.name)) && !byId.has(fe.referencedDeclaration as number) && fe.name !== "require" && fe.name !== "assert" && fe.name !== "revert";
        if (!pure) bad = true;
      } else if (n.nodeType === "Assignment" || n.nodeType === "NewExpression") bad = true;
      else if (n.nodeType === "UnaryOperation" && ["++", "--", "delete"].includes(String(n.operator))) bad = true;
    });
    return bad;
  };

  for (let fi = 0; fi < c.sources.length; fi++) {
    const src = c.sources[fi]!;
    const text = (n: SolNode) => {
      const [s, e] = span(n);
      return src.content.subarray(s, e).toString("utf8");
    };
    const lineOf = (pos: number) => src.content.subarray(0, pos).toString("utf8").split("\n").length;
    const refuse = (n: SolNode, what: string) => refused.push({ file: fi, pos: span(n)[0], text: `${src.name}:${lineOf(span(n)[0])} ${what}` });
    const add = (n: SolNode, contract: SolNode | null, build: Target["build"], uses: Target["uses"], call?: StubCall["kind"]) => {
      const [s, e] = span(n);
      targets.push({ file: fi, start: s, end: e, node: n, build, contract, uses });
      if (call) calls.push({ at: `${src.name}:${lineOf(s)}`, kind: call, text: text(n) });
      else blockValues++;
    };

    const castArg = (r: string, ts: string): string | null => {
      const b = bare(ts);
      if (/^(int_const|rational_const) /.test(ts)) return `uint256(${r})`;
      if (b === "uint256" || b === "uint") return r;
      if (b === "bool") return `(${r} ? uint256(1) : uint256(0))`;
      if (b.startsWith("contract ")) return v05 ? `uint256(uint160(address(${r})))` : `uint256(address(${r}))`;
      if (b === "address") return v05 ? `uint256(uint160(${r}))` : `uint256(${r})`;
      if (isFixedBytesShort(b)) return `uint256(bytes32(${r}))`;
      if (VALUE.test(b)) return `uint256(${r})`;
      return null;
    };
    const hashArg = (r: string, ts: string): string | null => {
      const b = bare(ts);
      const ok =
        b === "string" ||
        b === "bytes" ||
        ts.startsWith("literal_string") ||
        (/^([^[\]]+)\[\d*\]$/.test(b) && VALUE.test(b.replace(/\[\d*\]$/, "")) && !/^(contract|enum) /.test(b));
      if (!ok) return null;
      return v05 ? `uint256(keccak256(abi.encodePacked(${r})))` : `uint256(keccak256(${r}))`;
    };
    const badArg = (ts: string): string | null => {
      const b = bare(ts);
      if (b.startsWith("struct ")) return "struct ";
      if ((b.match(/\[/g) ?? []).length > 1) return "多次元の配列";
      const el = /^(.+)\[\d*\]$/.exec(b)?.[1];
      if (el?.startsWith("contract ")) return "要素が契約型の配列";
      if (el?.startsWith("enum ")) return "要素が enum の配列";
      return "この型（" + b + "）";
    };
    const conv = (x: string, ts: string, uses: Uses): string => {
      const b = bare(ts);
      if (b === "bool") return `(${x} != 0)`;
      if (b === "address") return v05 ? `address(uint160(${x}))` : `address(${x})`;
      if (b.startsWith("contract ")) return `${srcName(ts)}(${v05 ? `address(uint160(${x}))` : `address(${x})`})`;
      if (b.startsWith("enum ")) {
        uses.clamp = true;
        return `${srcName(ts)}(stubRet_clamp(${x}, ${enums.get(srcName(ts)) ?? enums.get(srcName(ts).split(".").pop()!)}))`;
      }
      if (isFixedBytesShort(b)) return `${srcName(ts)}(bytes32(${x}))`;
      return `${srcName(ts)}(${x})`;
    };

    const visit = (x: unknown, cont: SolNode | null, fnN: SolNode | null) => {
      if (Array.isArray(x)) {
        for (const y of x) visit(y, cont, fnN);
        return;
      }
      if (!isNode(x)) return;
      const semi = doDrop && dropEmitOf(x) ? semiAfter(x) : -1;
      if (semi >= 0) {
        const [s] = span(x);
        targets.push({ file: fi, start: s, end: semi + 1, node: x, build: () => "{}", contract: null, uses: () => {} });
        dropSites.push({ at: `${src.name}:${lineOf(s)}`, text: `${text(x).replace(/\s+/g, " ")};`, file: fi, pos: s });
        return;
      }
      const here = x.nodeType === "ContractDefinition" ? x : cont;
      const fnHere = x.nodeType === "FunctionDefinition" || x.nodeType === "ModifierDefinition" ? x : fnN;
      classify(x, here, fnHere);
      if (doSel) selClassify(x, here, fnHere);
      if (doLen) lenClassify(x, here, fnHere);
      if (doCk) ckClassify(x, here, fnHere);
      if (doEnv) envClassify(x, here, fnHere);
      if (!v05) vaClassify(x);
      if (wrap) wrapClassify(x, fnHere);
      for (const [k, v] of Object.entries(x)) if (k !== "typeDescriptions") visit(v, here, fnHere);
    };

    const simple = (e: SolNode | null | undefined, allowString: boolean): boolean => {
      if (!e || !isNode(e)) return false;
      const ts = typeOf(e);
      switch (e.nodeType) {
        case "Identifier":
          return !/^(function|type\()/.test(ts);
        case "Literal":
          return e.kind === "number" || e.kind === "bool" || (allowString && ["string", "hexString", "unicodeString"].includes(String(e.kind)));
        case "MemberAccess":
          return !/^(function|type\()/.test(ts) && simple(e.expression as SolNode, allowString);
        case "IndexAccess":
          return bare(typeOf(e.baseExpression as SolNode)).startsWith("mapping(") && simple(e.baseExpression as SolNode, allowString) && simple(e.indexExpression as SolNode, allowString);
        case "FunctionCall": {
          if (e.kind !== "typeConversion" || /^enum /.test(bare(ts))) return false;
          const xs = (e.arguments as SolNode[] | undefined) ?? [];
          return xs.length === 1 && simple(xs[0], allowString);
        }
        case "TupleExpression": {
          const cs = (e.components as (SolNode | null)[] | undefined) ?? [];
          return e.isInlineArray !== true && cs.length === 1 && simple(cs[0], allowString);
        }
        default:
          return false;
      }
    };
    const semiAfter = (x: SolNode): number => {
      let p = span(x)[1];
      while (p < src.content.length && /\s/.test(String.fromCharCode(src.content[p]!))) p++;
      return src.content[p] === 0x3b ? p : -1;
    };
    const dropEmitOf = (x: SolNode): boolean => {
      let call: SolNode | null = null;
      if (x.nodeType === "EmitStatement") call = x.eventCall as SolNode;
      else if (x.nodeType === "ExpressionStatement" && (x.expression as SolNode | undefined)?.nodeType === "FunctionCall") {
        const fe = (x.expression as SolNode).expression as SolNode;
        if (fe?.nodeType === "Identifier" && byId.get(fe.referencedDeclaration as number)?.nodeType === "EventDefinition") call = x.expression as SolNode;
      }
      if (!call) return false;
      return ((call.arguments as SolNode[] | undefined) ?? []).every((a) => simple(a, true));
    };
    const hasWrapped = (e: SolNode): boolean => {
      let hit = false;
      walkWithParents(e, (n) => {
        if (n.nodeType !== "IndexAccess" || !bare(typeOf(n.baseExpression as SolNode)).startsWith("mapping(")) return;
        const own = bare(typeOf(n));
        if (own.startsWith("struct ") || /\[\d+\]$/.test(own)) hit = true;
      });
      return hit;
    };
    const selClassify = (n: SolNode, cont: SolNode | null, fnN: SolNode | null) => {
      if (n.nodeType !== "Conditional" || !fnN || !cont) return;
      const ts = typeOf(n).replace(/ (memory|storage|calldata)( pointer| ref)?/g, "");
      if (!/^(u?int\d+|address( payable)?|bool|bytes\d+|byte)$/.test(ts)) return;
      const cnd = n.condition as SolNode, a = n.trueExpression as SolNode, b = n.falseExpression as SolNode;
      if (!simple(a, false) || !simple(b, false) || hasWrapped(a) || hasWrapped(b) || sideEffects(cnd)) return;
      const { name, def } = selFn(String(cont.name), ts);
      const [s, e] = span(n);
      targets.push({ file: fi, start: s, end: e, node: n, build: (render) => `${name}(${render(cnd)}, ${render(a)}, ${render(b)})`, contract: cont, uses: (u) => u.helpers.set(name, def) });
      selSites.push({ at: `${src.name}:${lineOf(s)}`, text: text(n).replace(/\s+/g, " "), file: fi, pos: s });
    };

    const lenElem = (ts: string): { k: number; key: string; param: string } | null => {
      const t = ts.replace(/ (storage|memory|calldata)( pointer| ref)?/g, "");
      if (!t.endsWith("[]")) return null;
      const el = t.slice(0, -2);
      if (el.includes("[") || el.startsWith("mapping(")) return null;
      const b = bare(el);
      let bytes = 0;
      if (b === "uint" || b === "int") bytes = 32;
      else if (/^u?int(\d+)$/.test(b)) bytes = Number(/(\d+)$/.exec(b)![1]) / 8;
      else if (b === "address" || b.startsWith("contract ")) bytes = 20;
      else if (/^bytes(\d+)$/.test(b)) bytes = Number(/(\d+)$/.exec(b)![1]);
      if (bytes > 16) {
        const param = b.startsWith("contract ") ? `${b.split(" ")[1]}[]` : `${el}[]`;
        return { k: 1, key: b.startsWith("contract ") ? b.split(" ")[1]! : el, param };
      }
      if (!b.startsWith("struct ")) return null;
      const name = b.slice("struct ".length);
      const sd = structDefs.get(name);
      const ms = (sd?.members as SolNode[] | undefined) ?? [];
      if (ms.length === 0) return null;
      const full = ms.every((m) => /^(uint256|int256|bytes32|uint|int)$/.test(bare(typeOf(m))));
      return full ? { k: ms.length, key: `struct_${name}`, param: `${name}[]` } : null;
    };
    const lenTarget = (x: SolNode): SolNode | null => {
      if (x.nodeType !== "ExpressionStatement") return null;
      const e = x.expression as SolNode | undefined;
      if (!e) return null;
      const lenOf = (m: SolNode | undefined): SolNode | null =>
        m?.nodeType === "MemberAccess" && m.memberName === "length" && / storage (ref|pointer)$/.test(typeOf(m.expression as SolNode)) ? (m.expression as SolNode) : null;
      const one = (l: SolNode | undefined) => l?.nodeType === "Literal" && l.kind === "number" && String(l.value) === "1" && !l.subdenomination;
      if (e.nodeType === "UnaryOperation" && e.operator === "--") return lenOf(e.subExpression as SolNode);
      if (e.nodeType !== "Assignment") return null;
      const X = lenOf(e.leftHandSide as SolNode);
      if (!X) return null;
      if (e.operator === "-=") return one(e.rightHandSide as SolNode) ? X : null;
      if (e.operator !== "=") return null;
      const r = e.rightHandSide as SolNode;
      if (r.nodeType !== "BinaryOperation" || r.operator !== "-" || !one(r.rightExpression as SolNode)) return null;
      const X2 = lenOf(r.leftExpression as SolNode);
      if (!X2 || sideEffects(X) || text(X).replace(/\s+/g, " ") !== text(X2).replace(/\s+/g, " ")) return null;
      return X;
    };
    const lenClassify = (x: SolNode, cont: SolNode | null, fnN: SolNode | null) => {
      if (!fnN || !cont) return;
      const X = lenTarget(x);
      if (!X) return;
      const el = lenElem(typeOf(X));
      if (!el) return;
      const { name, def } = lenFn(String(cont.name), el.key, el.param, el.k);
      const e = x.expression as SolNode;
      const [s, end] = span(e);
      targets.push({ file: fi, start: s, end, node: e, build: (render) => `${name}(${render(X)})`, contract: cont, uses: (u) => u.helpers.set(name, def) });
      lenSites.push({ at: `${src.name}:${lineOf(s)}`, text: text(e).replace(/\s+/g, " "), file: fi, pos: s });
    };

    const lvals = new Set<number>();
    if (doCk) {
      const mark = (e: SolNode | null | undefined) => {
        if (!e || !isNode(e)) return;
        if (e.nodeType === "TupleExpression") for (const y of (e.components as (SolNode | null)[] | undefined) ?? []) mark(y);
        else lvals.add(e.id);
      };
      walkWithParents(src.ast, (n) => {
        if (n.nodeType === "Assignment") mark(n.leftHandSide as SolNode);
        else if (n.nodeType === "UnaryOperation" && ["++", "--", "delete"].includes(String(n.operator))) mark(n.subExpression as SolNode);
      });
    }
    const constLit = (e: SolNode | null | undefined): boolean => {
      if (!e || !isNode(e)) return false;
      switch (e.nodeType) {
        case "Literal":
          return e.kind === "number" || e.kind === "bool";
        case "Identifier": {
          const d = byId.get(e.referencedDeclaration as number);
          return !!d && d.nodeType === "VariableDeclaration" && d.stateVariable === true && (d.constant === true || d.mutability === "constant");
        }
        case "FunctionCall": {
          const xs = (e.arguments as SolNode[] | undefined) ?? [];
          return e.kind === "typeConversion" && xs.length === 1 && constLit(xs[0]);
        }
        case "UnaryOperation":
          return e.operator === "-" && constLit(e.subExpression as SolNode);
        case "BinaryOperation":
          return constLit(e.leftExpression as SolNode) && constLit(e.rightExpression as SolNode);
        case "TupleExpression": {
          const cs = (e.components as (SolNode | null)[] | undefined) ?? [];
          return e.isInlineArray !== true && cs.length === 1 && constLit(cs[0]);
        }
        default:
          return false;
      }
    };
    const ckClassify = (n: SolNode, cont: SolNode | null, fnN: SolNode | null) => {
      if (n.nodeType !== "IndexAccess" || !fnN || !cont || lvals.has(n.id)) return;
      const valTs = bare(typeOf(n));
      if (!/^(uint256|uint|int256|int|bytes32)$/.test(valTs)) return;
      const keys: SolNode[] = [];
      let cur: SolNode = n;
      while (cur.nodeType === "IndexAccess" && bare(typeOf(cur.baseExpression as SolNode)).startsWith("mapping(")) {
        keys.unshift(cur.indexExpression as SolNode);
        cur = cur.baseExpression as SolNode;
      }
      if (keys.length === 0 || cur.nodeType !== "Identifier") return;
      const root = byId.get(cur.referencedDeclaration as number);
      if (!root || root.nodeType !== "VariableDeclaration" || root.stateVariable !== true) return;
      if (!keys.every(constLit)) return;
      const keyTs: string[] = [];
      let tn = root.typeName as SolNode | undefined;
      for (let i = 0; i < keys.length; i++) {
        if (tn?.nodeType !== "Mapping") return;
        keyTs.push(typeOf(tn.keyType as SolNode));
        tn = tn.valueType as SolNode;
      }
      if (keyTs.some((t) => wordOf("x", t, v05) === null)) return;
      const { name, def } = ckFn(String(cont.name), String(root.name), keyTs, valTs, c.solc.version);
      const [s, e] = span(n);
      targets.push({ file: fi, start: s, end: e, node: n, build: (render) => `${name}(${keys.map(render).join(", ")})`, contract: cont, uses: (u) => u.helpers.set(name, def) });
      ckSites.push({ at: `${src.name}:${lineOf(s)}`, text: text(n).replace(/\s+/g, " "), file: fi, pos: s });
    };

    const ORG = v05 ? "origin()" : "origin";
    const ADDR = v05 ? "address()" : "address";
    const ENV_OPS: Record<string, number> = { balance: 1, extcodesize: 2, extcodehash: 3 };
    const isSelfAddr = (e: SolNode): boolean => {
      if (e.nodeType === "Identifier") return e.name === "this" && !byId.has(e.referencedDeclaration as number);
      if (e.nodeType === "FunctionCall" && e.kind === "typeConversion") {
        const xs = (e.arguments as SolNode[] | undefined) ?? [];
        return xs.length === 1 && isSelfAddr(xs[0]!);
      }
      if (e.nodeType === "TupleExpression") {
        const cs = (e.components as (SolNode | null)[] | undefined) ?? [];
        return e.isInlineArray !== true && cs.length === 1 && !!cs[0] && isSelfAddr(cs[0]);
      }
      return false;
    };
    const isConstAddr = (e: SolNode): boolean => {
      if (e.nodeType === "Literal" || constLit(e)) return true;
      if (e.nodeType === "FunctionCall" && e.kind === "typeConversion") {
        const xs = (e.arguments as SolNode[] | undefined) ?? [];
        return xs.length === 1 && isConstAddr(xs[0]!);
      }
      return false;
    };
    const isAddrTs = (ts: string) => /^(address|contract .*)$/.test(bare(ts));
    const envExpr = (tag: string, x: string) => `blockhash(add(blockhash(add(blockhash(add(${ORG}, ${tag})), ${x})), ${REC_READ}))`;
    const envAsm = (kind: number, x: string) => {
      const e = envExpr(String(0x200000000 + kind), x);
      return kind === 1 ? `xor(${e}, mul(xor(${e}, balance(${ADDR})), eq(${x}, ${ADDR})))` : e;
    };
    const envFn = (name: string) => `
    function ${name}(uint256 t, address a) internal view returns (uint256 r) {
        assembly {
            r := ${envExpr("add(0x200000000, t)", "a")}
            if and(eq(t, 1), eq(a, ${ADDR})) { r := balance(${ADDR}) }
        }
    }
`;
    const envClassify = (n: SolNode, cont: SolNode | null, fnN: SolNode | null) => {
      if (!cont || !fnN || viewHelperOf(fnN)) return;
      if (n.nodeType === "MemberAccess") {
        const mem = String(n.memberName);
        const ex = n.expression as SolNode;
        let base: SolNode | null = null;
        let kind = 0;
        if (mem === "balance" && isAddrTs(typeOf(ex))) (base = ex), (kind = 1);
        else if (mem === "codehash" && isAddrTs(typeOf(ex))) (base = ex), (kind = 3);
        else if (mem === "length" && ex.nodeType === "MemberAccess" && ex.memberName === "code" && isAddrTs(typeOf(ex.expression as SolNode))) (base = ex.expression as SolNode), (kind = 2);
        if (!base || isSelfAddr(base) || isConstAddr(base)) return;
        const name = `__ceiEnv_${String(cont.name)}`;
        const def = envFn(name);
        const b = base;
        const [s, e] = span(n);
        targets.push({
          file: fi,
          start: s,
          end: e,
          node: n,
          build: (render) => (kind === 3 ? `bytes32(${name}(3, address(${render(b)})))` : `${name}(${kind}, address(${render(b)}))`),
          contract: cont,
          uses: (u) => u.helpers.set(name, def),
        });
        envSites.push({ at: `${src.name}:${lineOf(s)}`, text: text(n).replace(/\s+/g, " "), file: fi, pos: s });
        return;
      }
      if (n.nodeType !== "InlineAssembly") return;
      const [s, e] = span(n);
      const t0 = text(n);
      const rx = /(?<![A-Za-z0-9_$])(balance|extcodesize|extcodehash)\s*\(/g;
      let out = "";
      let last = 0;
      const hits: (SelSite & { file: number; pos: number })[] = [];
      for (let m = rx.exec(t0); m; m = rx.exec(t0)) {
        let depth = 1;
        let i = m.index + m[0].length;
        for (; i < t0.length && depth > 0; i++) depth += t0[i] === "(" ? 1 : t0[i] === ")" ? -1 : 0;
        const arg = t0.slice(m.index + m[0].length, i - 1).trim();
        if (/^(address(\s*\(\s*\))?|0x[0-9a-fA-F]+|\d+)$/.test(arg) || !/^[A-Za-z_$][A-Za-z0-9_$]*(\s*\(\s*\))?$/.test(arg)) continue;
        out += t0.slice(last, m.index) + envAsm(ENV_OPS[m[1]!]!, arg);
        last = i;
        rx.lastIndex = i;
        hits.push({ at: `${src.name}:${lineOf(s + Buffer.byteLength(t0.slice(0, m.index), "utf8"))}`, text: `${m[1]}(${arg})`, file: fi, pos: s + m.index });
      }
      if (hits.length === 0) return;
      const res = out + t0.slice(last);
      targets.push({ file: fi, start: s, end: e, node: n, build: () => res, contract: cont, uses: () => {} });
      envSites.push(...hits);
    };

    const wrapClassify = (n: SolNode, fnN: SolNode | null) => {
      const [s, e] = span(n);
      const at = `${src.name}:${lineOf(s)}`;
      if (n.nodeType === "FunctionCall" && n.kind === "functionCall") {
        const fe = n.expression as SolNode;
        const d = fe.nodeType === "Identifier" ? byId.get(fe.referencedDeclaration as number) : undefined;
        if (fnN && d?.nodeType === "FunctionDefinition") wCalls.push({ caller: fnN, callee: d, args: n.arguments as SolNode[], file: fi, pos: s, at });
        return;
      }
      if (n.nodeType !== "IndexAccess") return;
      if (!bare(typeOf(n.baseExpression as SolNode)).startsWith("mapping(")) return;
      const own = bare(typeOf(n));
      if (!own.startsWith("struct ") && !/\[\d+\]$/.test(own)) return;
      const skip = (why: string) => {
        wUnchecked.push({ at, text: text(n), why, file: fi, pos: s });
      };
      const keys: SolNode[] = [];
      let cur: SolNode = n;
      while (cur.nodeType === "IndexAccess" && bare(typeOf(cur.baseExpression as SolNode)).startsWith("mapping(")) {
        keys.unshift(cur.indexExpression as SolNode);
        cur = cur.baseExpression as SolNode;
      }
      const root = cur.nodeType === "Identifier" ? byId.get(cur.referencedDeclaration as number) : undefined;
      if (!root || root.nodeType !== "VariableDeclaration" || root.stateVariable !== true) return skip("根が状態変数でない");
      const keyTs: string[] = [];
      let tn = root.typeName as SolNode | undefined;
      for (let i = 0; i < keys.length; i++) {
        if (tn?.nodeType !== "Mapping") return skip("根が状態変数でない");
        keyTs.push(typeOf(tn.keyType as SolNode));
        tn = tn.valueType as SolNode;
      }
      if (keyTs.some((t) => wordOf("x", t, v05) === null)) return skip("鍵が値型でない");
      const slots = slotBound(tn, byId);
      if (slots > WRAP_MAX_SLOTS) return skip(`型の slot 数の上限 ${Number.isFinite(slots) ? slots : "（数えられない）"} が ${WRAP_MAX_SLOTS} を超える`);
      const decl = owner.get(root.id)!;
      const helper = `__ceiNw_${decl.name}_${root.name}`;
      const mapping = `${decl.name}.${root.name}`;
      const hs = wHelpers.get(decl) ?? new Map<string, string>();
      wHelpers.set(decl, hs);
      if (!hs.has(helper)) hs.set(helper, nwFn(String(decl.name), String(root.name), keyTs, c.solc.version));
      if (fnN && keys.every((k) => startable(k, fnN))) {
        const ks: WKey[] = keys.map((k) => {
          const d = k.nodeType === "Identifier" ? byId.get(k.referencedDeclaration as number) : undefined;
          return d && d.stateVariable !== true ? { param: d.id, text: text(k) } : { text: text(k) };
        });
        const m = wStarts.get(fnN.id) ?? new Map<string, WStart>();
        wStarts.set(fnN.id, m);
        wFns.set(fnN.id, fnN);
        const ks2 = wKeyStr(helper, ks);
        const old = m.get(ks2);
        if (!old || old.kind !== "start" || s < old.pos) m.set(ks2, { kind: "start", helper, root: String(root.name), keys: ks, mapping, slots, file: fi, pos: s, at, from: new Map() });
        return;
      }
      if (keys.slice(0, -1).some(sideEffects)) return skip("入れ子の外側の鍵に副作用がありうる");
      wAccess.push({ kind: "access", fn: fnName(fnN), at, text: `${root.name}[${keys.map(text).join("][")}]`, mapping, slots, from: [], file: fi, pos: s });
      const outer = keys.slice(0, -1);
      targets.push({
        file: fi,
        start: s,
        end: e,
        node: n,
        build: (render) => `${render(n.baseExpression as SolNode)}[${helper}(${[...outer.map(render), render(n.indexExpression as SolNode)].join(", ")})]`,
        contract: null,
        uses: () => {},
      });
    };

    const isMagic = (n: SolNode | null, name: string) =>
      !!n && n.nodeType === "Identifier" && n.name === name && typeof n.referencedDeclaration === "number" && !byId.has(n.referencedDeclaration as number);

    const classify = (n: SolNode, cont: SolNode | null, fnN: SolNode | null = null) => {
      const stat = !!fnN && staticCtx.has(fnN.id);
      const callName = (k: number) => (stat ? `stubStatic${k}` : `stubCall${k}`);
      const useCall = (u: Uses, k: number) => {
        u.call.add(k);
        if (stat) u.stat.add(k);
      };
      if (n.nodeType === "Identifier" && isMagic(n, "now")) {
        add(n, cont, () => "stubNow(0x6e6f77)", (u) => (u.now = true));
        return;
      }
      if (n.nodeType === "MemberAccess") {
        const base = n.expression as SolNode;
        const mem = String(n.memberName);
        if (isMagic(base, "block")) {
          if (mem === "timestamp") add(n, cont, () => "stubNow(0x6e6f77)", (u) => (u.now = true));
          else if (mem === "number") add(n, cont, () => "stubNow(0x6e756d)", (u) => (u.now = true));
          else refuse(n, mem === "blockhash" ? "blockhash" : `block.${mem}`);
          return;
        }
        if (isMagic(base, "msg") && mem === "gas") return refuse(n, "msg.gas");
        if (isMagic(base, "tx") && mem === "gasprice") return refuse(n, "tx.gasprice");
        return;
      }
      if (n.nodeType !== "FunctionCall" || n.kind !== "functionCall") return;
      const fexpr = n.expression as SolNode;
      if (isMagic(fexpr, "blockhash")) return refuse(n, "blockhash");
      if (isMagic(fexpr, "gasleft")) return refuse(n, "gasleft");

      let e = fexpr;
      let value: SolNode | null = null;
      for (;;) {
        if (e.nodeType === "FunctionCall" && (e.expression as SolNode).nodeType === "MemberAccess" && ["value", "gas"].includes(String((e.expression as SolNode).memberName))) {
          if ((e.expression as SolNode).memberName === "value") value = (e.arguments as SolNode[])[0]!;
          e = (e.expression as SolNode).expression as SolNode;
        } else if (e.nodeType === "FunctionCallOptions") {
          const names = e.names as string[];
          const opts = e.options as SolNode[];
          const vi = names.indexOf("value");
          if (vi >= 0) value = opts[vi]!;
          e = e.expression as SolNode;
        } else break;
      }
      if (e.nodeType === "Identifier" && typeof e.referencedDeclaration === "number") {
        const vh = viewHelperOf(byId.get(e.referencedDeclaration as number));
        const as = n.arguments as SolNode[];
        if (!vh || as.length !== vh.params.length + 1) return;
        const nv = vh.params.length;
        const holder = newUses();
        add(
          n,
          cont,
          (render) => {
            const keys = as.slice(1).map((a, i) => castArg(render(a), String((a.typeDescriptions as { typeString?: string })?.typeString ?? vh.params[i]!)) ?? `uint256(${render(a)})`);
            const call = `${callName(nv)}(0x${vh.selector}, address(${render(as[0]!)}), 0${keys.map((k) => `, ${k}`).join("")})`;
            return conv(call, vh.ret, holder);
          },
          (u) => useCall(u, nv),
          "external",
        );
        return;
      }
      if (e.nodeType !== "MemberAccess") return;
      const base = e.expression as SolNode;
      const mem = String(e.memberName);
      const bts = String((base.typeDescriptions as { typeString?: string })?.typeString ?? "");
      const args = n.arguments as SolNode[];
      const decl = typeof e.referencedDeclaration === "number" ? byId.get(e.referencedDeclaration as number) : undefined;
      const val = (render: (m: SolNode) => string) => (value ? render(value) : "0");

      if (!decl && (bts.startsWith("address") || bts.startsWith("contract "))) {
        const tgt = (render: (m: SolNode) => string) => (bts.startsWith("contract ") ? `address(${render(base)})` : render(base));
        if (["delegatecall", "callcode", "staticcall"].includes(mem)) return refuse(n, `低位の ${mem}（${text(e)}）`);
        if (mem === "call") {
          const empty = args.length === 0 || (args.length === 1 && args[0]!.nodeType === "Literal" && args[0]!.value === "");
          const k = empty ? 0 : 1;
          add(
            n,
            cont,
            (render) => {
              const data = empty ? "" : `, uint256(keccak256(${args.map(render).join(", ")}))`;
              const call = `stubCall${k}(1, ${tgt(render)}, ${val(render)}${data}) != 0`;
              return v05 ? `(${call}, bytes(""))` : `(${call})`;
            },
            (u) => u.call.add(k),
            "call",
          );
          return;
        }
        if ((mem === "send" || mem === "transfer") && args.length === 1) {
          add(
            n,
            cont,
            (render) => {
              const call = `stubCall0(1, ${tgt(render)}, ${render(args[0]!)}) != 0`;
              return mem === "transfer" ? `require(${call})` : `(${call})`;
            },
            (u) => u.call.add(0),
            mem,
          );
          return;
        }
        return;
      }

      if (!decl) return;
      const pc = owner.get(decl.id);
      const isLib = pc?.contractKind === "library";
      const isGetter = decl.nodeType === "VariableDeclaration" && decl.stateVariable === true && !isLib;
      if (!isGetter && decl.nodeType !== "FunctionDefinition") return;
      let kind: "external" | "library";
      let recv: SolNode | null = null;
      if (isLib) {
        if (!["public", "external"].includes(String(decl.visibility))) return;
        kind = "library";
        if (!bts.startsWith("type(library")) recv = base;
      } else if (bts.startsWith("contract ")) {
        if (base.nodeType === "Identifier" && base.name === "super") return;
        if (base.nodeType === "Identifier" && base.name === "this") return refuse(n, `this.f()（${text(n)}）`);
        kind = "external";
      } else return;
      if (tryCalls.has(n.id)) return refuse(n, `try の呼び出し（${text(n).replace(/\s+/g, " ")}）`);

      const what = kind === "library" ? "ライブラリの呼び出し" : "高位の呼び出し";
      const tsOf = (x: SolNode) => String((x.typeDescriptions as { typeString?: string })?.typeString ?? "");
      let params: string[];
      let rets: string[];
      let storageParam = false;
      if (isGetter) {
        params = [];
        let t = decl.typeName as SolNode;
        for (;;) {
          if (t.nodeType === "Mapping") {
            params.push(tsOf(t.keyType as SolNode));
            t = t.valueType as SolNode;
          } else if (t.nodeType === "ArrayTypeName") {
            params.push("uint256");
            t = t.baseType as SolNode;
          } else break;
        }
        rets = [tsOf(t)];
      } else {
        params = ((decl.parameters as SolNode).parameters as SolNode[]).map(tsOf);
        rets = ((decl.returnParameters as SolNode).parameters as SolNode[]).map(tsOf);
        storageParam = ((decl.parameters as SolNode).parameters as SolNode[]).some(
          (p) => p.storageLocation === "storage" || String((p.typeDescriptions as { typeIdentifier?: string }).typeIdentifier ?? "").includes("_storage"),
        );
      }
      if (kind === "library" && storageParam) return refuse(n, `storage の引数を受け取るライブラリの呼び出し（${text(n)}）`);
      const argList: SolNode[] = recv ? [recv, ...args] : args;
      const argTs = argList.map((a) => String((a.typeDescriptions as { typeString?: string })?.typeString ?? ""));
      for (const ts of argTs) {
        if (isValue(ts)) continue;
        if (hashArg("x", ts) !== null) continue;
        return refuse(n, `${badArg(ts)}を引数に持つ${what}（${text(n)}）`);
      }
      for (const ts of rets) {
        const b = bare(ts);
        if (isValue(ts)) continue;
        const fixed = /^(.+)\[(\d+)\]$/.exec(b);
        if (fixed && VALUE.test(fixed[1]!) && !fixed[1]!.includes("[")) continue;
        const kindName = b === "string" ? "string " : b === "bytes" ? "bytes " : b.startsWith("struct ") ? "struct " : /\[\]$/.test(b) ? "動的配列" : `${b} `;
        return refuse(n, `${kindName}を返す${what}（${text(n)}）`);
      }
      const sel = selectorHex(`${decl.name}(${params.map(abiName).join(",")})`);
      const nv = argList.length;
      const target = (render: (m: SolNode) => string) => (kind === "library" ? "address(0)" : `address(${render(base)})`);
      const keyArgs = (render: (m: SolNode) => string) => argList.map((a, i) => (isValue(argTs[i]!) ? castArg(render(a), argTs[i]!)! : hashArg(render(a), argTs[i]!)!));
      const lead = (render: (m: SolNode) => string) => [target(render), kind === "library" ? "0" : val(render), ...keyArgs(render)].join(", ");

      if (rets.length === 0 || (rets.length === 1 && isValue(rets[0]!))) {
        const holder = newUses();
        add(
          n,
          cont,
          (render) => {
            const call = `${callName(nv)}(0x${sel}, ${lead(render)})`;
            return rets.length === 0 ? call : conv(call, rets[0]!, holder);
          },
          (u) => {
            useCall(u, nv);
            if (rets.length === 1 && bare(rets[0]!).startsWith("enum ")) u.clamp = true;
          },
          kind,
        );
        return;
      }
      const name = `stubRet_${sel}_${nv}`;
      const helperUses = newUses();
      let body = "";
      let i = 0;
      const outs: string[] = [];
      rets.forEach((ts, j) => {
        const b = bare(ts);
        const fixed = /^(.+)\[(\d+)\]$/.exec(b);
        if (fixed) {
          outs.push(`${srcName(fixed[1]!)}[${fixed[2]}] memory r${j}`);
          for (let q = 0; q < Number(fixed[2]); q++) body += `        r${j}[${q}] = ${conv(`stubAt(k, ${i++})`, fixed[1]!, helperUses)};\n`;
        } else {
          outs.push(`${srcName(ts)} r${j}`);
          body += `        r${j} = ${conv(`stubAt(k, ${i++})`, ts, helperUses)};\n`;
        }
      });
      const ps = Array.from({ length: nv }, (_, q) => `, uint256 a${q}`).join("");
      const as = Array.from({ length: nv }, (_, q) => `, a${q}`).join("");
      const def = `\n    function ${name}(address t, uint256 v${ps}) internal returns (${outs.join(", ")}) {\n        uint256 k = stubKey${nv}(0x${sel}, t, v${as});\n${body}    }\n`;
      const sname = `stubRetS_${sel}_${nv}`;
      add(
        n,
        cont,
        (render) => `${stat ? sname : name}(${lead(render)})`,
        (u) => {
          u.helpers.set(name, def);
          if (stat) u.helpers.set(sname, staticRetFn(name, def));
          u.key.add(nv);
          u.at = true;
          if (helperUses.clamp) u.clamp = true;
        },
        kind,
      );
    };

    const vaClassify = (n: SolNode) => {
      if (n.nodeType !== "FunctionCall" || n.kind !== "functionCall") return;
      const fe = n.expression as SolNode;
      if (!isMagic(fe, "keccak256") && !isMagic(fe, "sha3")) return;
      const outer = (n.arguments as SolNode[] | undefined) ?? [];
      if (outer.length !== 1) return;
      const inner = outer[0]!;
      if (inner.nodeType !== "FunctionCall" || inner.kind !== "functionCall") return;
      const me = inner.expression as SolNode;
      if (me.nodeType !== "MemberAccess" || me.memberName !== "encodePacked" || !isMagic(me.expression as SolNode, "abi")) return;
      const xs = (inner.arguments as SolNode[] | undefined) ?? [];
      if (xs.length === 0) return;
      const [s, e] = span(n);
      const open = src.content.indexOf("(", span(me)[1]);
      const close = span(inner)[1] - 1;
      const raw = (a: number, b: number) => src.content.subarray(a, b).toString("utf8");
      const name = text(fe);
      targets.push({
        file: fi,
        start: s,
        end: e,
        node: n,
        build: (render) => {
          let out = `${name}(${raw(open + 1, span(xs[0]!)[0])}`;
          xs.forEach((x, i) => {
            out += render(x) + raw(span(x)[1], i + 1 < xs.length ? span(xs[i + 1]!)[0] : close);
          });
          return `${out})`;
        },
        contract: null,
        uses: () => {},
      });
      vaSites.push({ at: `${src.name}:${lineOf(s)}`, text: text(n).replace(/\s+/g, " "), file: fi, pos: s });
    };

    visit(src.ast, null, null);
  }

  if (wrap) {
    const before = (a: [number, number], b: [number, number]) => a[0] < b[0] || (a[0] === b[0] && a[1] < b[1]);
    for (let changed = true; changed; ) {
      changed = false;
      for (const call of wCalls) {
        const cs = wStarts.get(call.callee.id);
        if (!cs) continue;
        const ps = (((call.callee.parameters as SolNode | undefined)?.parameters as SolNode[]) ?? []).map((p) => p.id);
        for (const w of [...cs.values()]) {
          const nk: WKey[] = [];
          let ok = true;
          for (const k of w.keys) {
            if (k.param === undefined) {
              nk.push(k);
              continue;
            }
            const arg = call.args[ps.indexOf(k.param)];
            if (!arg || !startable(arg, call.caller)) {
              ok = false;
              break;
            }
            const d = arg.nodeType === "Identifier" ? byId.get(arg.referencedDeclaration as number) : undefined;
            const src = c.sources[call.file]!;
            const [as, ae] = span(arg);
            const t = src.content.subarray(as, ae).toString("utf8");
            nk.push(d && d.stateVariable !== true ? { param: d.id, text: t } : { text: t });
          }
          if (!ok) continue;
          const m = wStarts.get(call.caller.id) ?? new Map<string, WStart>();
          wStarts.set(call.caller.id, m);
          wFns.set(call.caller.id, call.caller);
          const ks = wKeyStr(w.helper, nk);
          const callee = fnName(call.callee);
          const old = m.get(ks);
          if (!old) {
            m.set(ks, { ...w, kind: "hoisted", keys: nk, file: call.file, pos: call.pos, at: call.at, from: new Map([[callee, [call.file, call.pos]]]) });
            changed = true;
          } else if (old.kind === "hoisted") {
            const f = old.from.get(callee);
            if (!f) {
              old.from.set(callee, [call.file, call.pos]);
              changed = true;
            } else if (before([call.file, call.pos], f)) old.from.set(callee, [call.file, call.pos]);
            if (before([call.file, call.pos], [old.file, old.pos])) Object.assign(old, { file: call.file, pos: call.pos, at: call.at });
          }
        }
      }
    }
  }
  const wInserts: { file: number; pos: number; text: string }[] = [];
  const wDefs: { file: number; pos: number; text: string }[] = [];
  for (const [id, m] of wStarts) {
    const f = wFns.get(id)!;
    const body = f.body as SolNode | null | undefined;
    if (!body) continue;
    const cont = owner.get(f.id);
    const file = cont ? fileOf.get(cont) ?? 0 : 0;
    wInserts.push({ file, pos: span(body)[0] + 1, text: [...m.keys()].sort().map((k) => `\n        ${k};`).join("") });
  }
  for (const [cont, hs] of wHelpers) wDefs.push({ file: fileOf.get(cont) ?? 0, pos: span(cont)[1] - 1, text: [...hs.keys()].sort().map((k) => hs.get(k)!).join("") });

  const s3Inserts: { file: number; pos: number; text: string }[] = [];
  const fixed: FixedParam[] = [];
  const fnOfParamId = new Map<number, SolNode>();
  for (const n of byId.values()) {
    if (n.nodeType !== "FunctionDefinition") continue;
    for (const q of ((n.parameters as SolNode).parameters as SolNode[]) ?? []) fnOfParamId.set(q.id, n);
  }
  const renamed = new Map<number, { file: number; fn: SolNode; names: Set<string> }>();
  for (const p of s3?.params ?? []) {
    const mode = s3!.inline.has(`${p.contract}|${p.sig}`) ? "inline" : "local";
    const loc = v05 ? (p.external ? " calldata" : " memory") : "";
    if (p.decl) {
      targets.push({ file: p.file, start: p.declStart, end: p.declEnd, node: byId.get(p.paramId)!, build: () => `bytes32[${FIX_WORDS}]${loc}${p.param ? ` ${p.param}` : ""}`, contract: null, uses: () => {} });
      continue;
    }
    targets.push({ file: p.file, start: p.declStart, end: p.declEnd, node: byId.get(p.paramId)!, build: () => `bytes32[${FIX_WORDS}]${loc} ${p.param}_w`, contract: null, uses: () => {} });
    const fnP = fnOfParamId.get(p.paramId);
    if (fnP) {
      const r = renamed.get(fnP.id) ?? { file: p.file, fn: fnP, names: new Set<string>() };
      r.names.add(p.param);
      renamed.set(fnP.id, r);
    }
    if (mode === "local") {
      s3Inserts.push({ file: p.file, pos: p.bodyStart + 1, text: `\n        ${p.type} memory ${p.param} = ${assemble(p)};` });
    } else {
      walkWithParents(c.sources[p.file]!.ast, (n) => {
        if (n.nodeType !== "Identifier" || n.referencedDeclaration !== p.paramId) return;
        const [s, e] = span(n);
        targets.push({ file: p.file, start: s, end: e, node: n, build: () => assemble(p), contract: null, uses: () => {} });
      });
    }
    fixed.push({ contract: p.contract, func: p.func, param: p.param, type: p.type, bytes: FIX_WORDS * 32, mode });
  }
  for (const r of renamed.values()) {
    for (const s of docParamSites(c.sources[r.file]!.content, span(r.fn)[0], r.names)) {
      const name = c.sources[r.file]!.content.subarray(s.start, s.end).toString("latin1");
      targets.push({ file: r.file, start: s.start, end: s.end, node: null, build: () => `${name}_w`, contract: null, uses: () => {} });
    }
  }

  const usesOf = new Map<SolNode, Uses>();
  for (const t of targets) {
    if (!t.contract) continue;
    const u = usesOf.get(t.contract) ?? newUses();
    t.uses(u);
    usesOf.set(t.contract, u);
  }
  const ren = maj > 0 || min >= 6 ? overlapNames(usesOf, [...byId.values()].filter((d) => d.nodeType === "ContractDefinition")) : new Map<SolNode, Set<string>>();
  for (const t of targets) {
    const names = t.contract ? ren.get(t.contract) : undefined;
    if (!names) continue;
    const build = t.build;
    const cname = String(t.contract!.name);
    t.build = (render) => renameStubs(build(render), names, cname);
  }

  const sources = new Map<string, string>();
  const helperNames = new Set<string>();
  for (const hs of wHelpers.values()) for (const k of hs.keys()) helperNames.add(k);
  for (let fi = 0; fi < c.sources.length; fi++) {
    const src = c.sources[fi]!;
    const mine = targets.filter((t) => t.file === fi);
    const inside = (t: Target, s: number, e: number) => t.start >= s && t.end <= e;
    const outer = (s: number, e: number) =>
      mine.filter((t) => inside(t, s, e) && !mine.some((o) => o !== t && inside(o, s, e) && o.start <= t.start && o.end >= t.end));
    const textWith = (s: number, e: number): string => {
      let out = "";
      let at = s;
      for (const t of outer(s, e).sort((a, b) => a.start - b.start)) {
        out += src.content.subarray(at, t.start).toString("utf8") + t.build(render);
        at = t.end;
      }
      return out + src.content.subarray(at, e).toString("utf8");
    };
    const render = (n: SolNode): string => {
      const [s, e] = span(n);
      const exact = mine.find((t) => t.start === s && t.end === e && t.node === n);
      if (exact) return exact.build(render);
      return textWith(s, e);
    };

    const perContract = new Map<SolNode, Uses>([...usesOf].filter(([cn]) => fileOf.get(cn) === fi));
    const inserts: { pos: number; text: string }[] = [];
    for (const [cn, u] of perContract) {
      const [, end] = span(cn);
      const pos = end - 1;
      const names = ren.get(cn) ?? new Set<string>();
      inserts.push({ pos, text: renameStubs(defsOf(u, v05, xfer), names, String(cn.name)) });
      for (const n of stubNames(u)) helperNames.add(names.has(n) ? `${n}_${String(cn.name)}` : n);
    }
    for (const i of s3Inserts) if (i.file === fi) inserts.push({ pos: i.pos, text: i.text });
    for (const i of wInserts) if (i.file === fi) inserts.push({ pos: i.pos, text: i.text });
    for (const i of wDefs) if (i.file === fi) inserts.push({ pos: i.pos, text: i.text });

    const len = src.content.length;
    const top = outer(0, len).sort((a, b) => a.start - b.start);
    let out = "";
    let at = 0;
    const events = [...top.map((t) => ({ pos: t.start, t })), ...inserts.map((i) => ({ pos: i.pos, i }))].sort((a, b) => a.pos - b.pos || ("i" in a ? -1 : 0) - ("i" in b ? -1 : 0));
    for (const ev of events) {
      if ("t" in ev && ev.t) {
        out += src.content.subarray(at, ev.t.start).toString("utf8") + ev.t.build(render);
        at = ev.t.end;
      } else if ("i" in ev && ev.i) {
        out += src.content.subarray(at, ev.i.pos).toString("utf8") + ev.i.text;
        at = ev.i.pos;
      }
    }
    sources.set(src.name, out + src.content.subarray(at).toString("utf8"));
  }

  refused.sort((a, b) => a.file - b.file || a.pos - b.pos);
  const lineNo = (at: string) => Number(at.slice(at.lastIndexOf(":") + 1));
  const order = (a: { file: number; at: string; kind?: string; fn?: string }, b: { file: number; at: string; kind?: string; fn?: string }) =>
    a.file - b.file || lineNo(a.at) - lineNo(b.at) || String(a.kind ?? "").localeCompare(String(b.kind ?? "")) || String(a.fn ?? "").localeCompare(String(b.fn ?? ""));
  const starts = [...wStarts].flatMap(([id, m]) =>
    [...m.values()].map((w) => ({
      file: w.file,
      kind: w.kind,
      fn: fnName(wFns.get(id)!),
      at: w.at,
      text: `${w.root}[${w.keys.map((k) => k.text).join("][")}]`,
      mapping: w.mapping,
      slots: w.slots,
      from: [...w.from].sort((x, y) => x[1][0] - y[1][0] || x[1][1] - y[1][1]).map(([n]) => n),
    })),
  );
  const checks: WrapCheck[] = [...starts, ...wAccess].sort(order).map(({ kind, fn, at, text, mapping, slots, from }) => ({ kind, fn, at, text, mapping, slots, from }));
  const unchecked: WrapUnchecked[] = wUnchecked.sort((a, b) => a.file - b.file || a.pos - b.pos).map(({ at, text, why }) => ({ at, text, why }));
  const va: VaSite[] = vaSites.sort((a, b) => a.file - b.file || a.pos - b.pos).map(({ at, text }) => ({ at, text }));
  const sites = (xs: (SelSite & { file: number; pos: number })[]): SelSite[] => xs.sort((a, b) => a.file - b.file || a.pos - b.pos).map(({ at, text }) => ({ at, text }));
  return { sources, calls, blockValues, refused: refused.map((r) => r.text), fixed, checks, unchecked, va, sel: sites(selSites), dropEmit: sites(dropSites), lenDec: sites(lenSites), constKey: sites(ckSites), env: sites(envSites), helpers: [...helperNames].sort() };
}
