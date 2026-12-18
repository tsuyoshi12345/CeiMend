import { bytecodes, CompileError, type Compiled } from "./frontend/solc.ts";
import type { FrontendResult } from "./frontend/to_surface.ts";

const OUT_OPS: Record<number, string> = { 0xf0: "CREATE", 0xf1: "CALL", 0xf2: "CALLCODE", 0xf4: "DELEGATECALL", 0xf5: "CREATE2", 0xfa: "STATICCALL", 0xff: "SELFDESTRUCT" };

export function outOps(hex: string): Record<string, number> {
  let h = hex.replace(/^0x/, "");
  if (h.length >= 4) {
    const n = parseInt(h.slice(-4), 16);
    if (n > 0 && n * 2 + 4 <= h.length) h = h.slice(0, -(n * 2 + 4));
  }
  const out: Record<string, number> = {};
  for (let i = 0; i + 2 <= h.length; ) {
    const op = parseInt(h.slice(i, i + 2), 16);
    const name = OUT_OPS[op];
    if (name) out[name] = (out[name] ?? 0) + 1;
    i += 2;
    if (op >= 0x60 && op <= 0x7f) i += (op - 0x5f) * 2;
  }
  return out;
}

export interface Quiet {
  quiet: Set<number>;
  why: Map<number, string>;
  error?: string;
}

export function quietContracts(compiled: Compiled, front: FrontendResult, ids: Set<number>): Quiet {
  const res: Quiet = { quiet: new Set(), why: new Map() };
  if (ids.size === 0) return res;
  let codes: ReturnType<typeof bytecodes>;
  try {
    codes = bytecodes(compiled, new Map());
  } catch (e) {
    const msg = e instanceof CompileError ? e.messages[0] ?? e.message : (e as Error).message;
    res.error = `solc でコードを作れない（${msg.split("\n")[0]}）`;
    for (const id of ids) res.why.set(id, res.error);
    return res;
  }
  for (const id of ids) {
    const fc = front.contracts.find((c) => c.astId === id);
    const code = fc ? codes.get(`${fc.file}:${fc.def.name}`) : undefined;
    if (!fc || !code || code.runtime === "") {
      res.why.set(id, "実行時のコードが無い");
      continue;
    }
    const ops = outOps(code.runtime);
    const names = Object.entries(ops).map(([k, v]) => `${k} ${v}`);
    if (names.length === 0) res.quiet.add(id);
    else res.why.set(id, `外へ呼び出す命令がある（${names.join("・")}）`);
  }
  return res;
}
