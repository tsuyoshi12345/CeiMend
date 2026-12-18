import { createHash } from "node:crypto";

export interface RevertNormSide {
  n: number;
  replaced: number;
  md5: string;
}

export type RevertNorm = ({ ok: true; hex: string } & RevertNormSide) | { ok: false; reason: string };

function metaStart(b: Uint8Array): number {
  if (b.length < 2) return b.length;
  const len = (b[b.length - 2]! << 8) | b[b.length - 1]!;
  const at = b.length - len - 2;
  return len > 0 && at >= 0 && b[at]! >= 0xa1 && b[at]! <= 0xa5 ? at : b.length;
}

export function revertNorm(runtime: string, sourceMap: string): RevertNorm {
  if (!sourceMap) return { ok: false, reason: "ソースマップが無い" };
  const b = Uint8Array.from(Buffer.from(runtime, "hex"));
  const end = metaStart(b);
  const n = sourceMap.split(";").length;
  let i = 0;
  let k = 0;
  let replaced = 0;
  while (k < n) {
    if (i >= end) return { ok: false, reason: `ソースマップの項目 ${n} 個に対して、メタデータの前までに命令が ${k} 個しかない` };
    const op = b[i]!;
    if (op === 0xfd) {
      b[i] = 0xfe;
      replaced++;
    }
    i += op >= 0x60 && op <= 0x7f ? op - 0x5f + 1 : 1;
    k++;
  }
  if (i > end) return { ok: false, reason: "最後の命令の即値がメタデータにかかる" };
  const next = i < end ? b[i]! : null;
  if (next !== 0xfe && next !== 0x00) {
    return { ok: false, reason: `自身のコードの後ろが区切り（0xfe・0x00）でない（${next === null ? "すぐメタデータ" : `0x${next.toString(16).padStart(2, "0")}`}）` };
  }
  const hex = Buffer.from(b).toString("hex");
  return { ok: true, hex, n, replaced, md5: createHash("md5").update(hex).digest("hex") };
}
