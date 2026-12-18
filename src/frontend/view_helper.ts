import type { SolNode } from "./solc_ast.ts";
import { child, nodesOf, str, typeString } from "./solc_ast.ts";

export const VIEW_HELPER_RE = /^__ceiView_([0-9a-f]{8})_([A-Za-z_$][A-Za-z0-9_$]*)$/;

export const helperName = (selector: string, fn: string): string => `__ceiView_${selector}_${fn}`;

export const VIEW_TYPES = new Set(["uint256", "int256", "bytes32", "address"]);

export interface ViewHelperSpec {
  name: string;
  fn: string;
  selector: string;
  params: string[];
  ret: string;
}

const MASK160 = "0xffffffffffffffffffffffffffffffffffffffff";

function body(s: ViewHelperSpec): string {
  const args = s.params.map((t, i) => `mstore(add(_p, ${4 + 32 * i}), ${t === "address" ? `and(_a${i}, ${MASK160})` : `_a${i}`})`);
  const insize = `0x${(4 + 32 * s.params.length).toString(16)}`;
  return [
    "if iszero(extcodesize(_to)) { revert(0, 0) }",
    "let _p := mload(0x40)",
    `mstore(_p, 0x${s.selector}${"0".repeat(56)})`,
    ...args,
    `if iszero(staticcall(gas, _to, _p, ${insize}, _p, 0x20)) { returndatacopy(0, 0, returndatasize) revert(0, returndatasize) }`,
    "if lt(returndatasize, 0x20) { revert(0, 0) }",
    `_r := ${s.ret === "address" ? `and(mload(_p), ${MASK160})` : "mload(_p)"}`,
  ].join("\n");
}

export function helperSource(s: ViewHelperSpec): string {
  const ps = ["address _to", ...s.params.map((t, i) => `${t} _a${i}`)].join(", ");
  const b = body(s)
    .split("\n")
    .map((l) => `            ${l}`)
    .join("\n");
  return `    function ${s.name}(${ps}) private view returns (${s.ret} _r) {\n        assembly {\n${b}\n        }\n    }\n`;
}

const norm = (ops: string): string => ops.replace(/\s+/g, "").replace(/(gas|returndatasize)\(\)/g, "$1");

export function viewHelperOf(fd: SolNode | null | undefined): ViewHelperSpec | null {
  if (!fd || fd.nodeType !== "FunctionDefinition") return null;
  const m = VIEW_HELPER_RE.exec(str(fd, "name"));
  if (!m) return null;
  if (str(fd, "visibility") !== "private") return null;
  const ps = nodesOf(child(fd, "parameters"), "parameters");
  const rs = nodesOf(child(fd, "returnParameters"), "parameters");
  if (ps.length < 1 || rs.length !== 1) return null;
  const tOf = (v: SolNode) => typeString(v).replace(/ (memory|storage|calldata)( pointer| ref)?$/, "");
  if (str(ps[0]!, "name") !== "_to" || tOf(ps[0]!) !== "address") return null;
  const params: string[] = [];
  for (let i = 1; i < ps.length; i++) {
    const t = tOf(ps[i]!);
    if (str(ps[i]!, "name") !== `_a${i - 1}` || !VIEW_TYPES.has(t)) return null;
    params.push(t);
  }
  const ret = tOf(rs[0]!);
  if (str(rs[0]!, "name") !== "_r" || !VIEW_TYPES.has(ret)) return null;
  const stmts = nodesOf(child(fd, "body"), "statements");
  if (stmts.length !== 1 || stmts[0]!.nodeType !== "InlineAssembly") return null;
  const ops = typeof stmts[0]!.operations === "string" ? (stmts[0]!.operations as string) : null;
  if (!ops) return null;
  const sel = /mstore\(_p,0x([0-9a-f]{8})0{56}\)/.exec(norm(ops));
  if (!sel) return null;
  if (sel[1] !== m[1]) return null;
  const spec: ViewHelperSpec = { name: str(fd, "name"), fn: m[2]!, selector: sel[1]!, params, ret };
  return norm(`{${body(spec)}}`) === norm(ops) ? spec : null;
}
