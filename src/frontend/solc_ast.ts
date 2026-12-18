import type { At } from "../ir/surface.ts";

export interface SolNode {
  nodeType: string;
  id: number;
  src: string;
  [k: string]: unknown;
}

export const isNode = (x: unknown): x is SolNode =>
  typeof x === "object" && x !== null && typeof (x as { nodeType?: unknown }).nodeType === "string";

export const str = (n: SolNode, k: string): string => (typeof n[k] === "string" ? (n[k] as string) : "");
export const num = (n: SolNode, k: string): number | null => (typeof n[k] === "number" ? (n[k] as number) : null);
export const bool = (n: SolNode, k: string): boolean => n[k] === true;
export const child = (n: SolNode, k: string): SolNode | null => (isNode(n[k]) ? (n[k] as SolNode) : null);
export const list = (n: SolNode, k: string): (SolNode | null)[] =>
  Array.isArray(n[k]) ? (n[k] as unknown[]).map((x) => (isNode(x) ? x : null)) : [];
export const nodesOf = (n: SolNode, k: string): SolNode[] => list(n, k).filter((x): x is SolNode => x !== null);

export function typeString(n: SolNode | null | undefined): string {
  if (!n) return "";
  const td = n.typeDescriptions as { typeString?: string | null } | null | undefined;
  return td?.typeString ?? "";
}

export function children(n: SolNode): SolNode[] {
  const out: SolNode[] = [];
  for (const [k, v] of Object.entries(n)) {
    if (k === "typeDescriptions") continue;
    if (Array.isArray(v)) {
      for (const x of v) if (isNode(x)) out.push(x);
    } else if (isNode(v)) {
      out.push(v);
    }
  }
  return out;
}

export function walk(n: SolNode, f: (n: SolNode, parent: SolNode | null) => void, parent: SolNode | null = null): void {
  f(n, parent);
  for (const c of children(n)) walk(c, f, n);
}

export function indexById(roots: SolNode[]): Map<number, SolNode> {
  const m = new Map<number, SolNode>();
  for (const r of roots) {
    walk(r, (n) => {
      if (typeof n.id === "number") m.set(n.id, n);
    });
  }
  return m;
}

export function nextId(roots: Iterable<SolNode>): number {
  let next = 0;
  for (const r of roots) {
    walk(r, (n) => {
      if (typeof n.id === "number") next = Math.max(next, n.id + 1);
    });
  }
  return next;
}

export function parseSrc(src: string): { start: number; len: number; fileIndex: number } {
  const [s, l, f] = src.split(":").map(Number);
  return { start: s ?? -1, len: l ?? -1, fileIndex: f ?? -1 };
}

export function atOf(n: SolNode): At {
  const { start, len } = parseSrc(n.src);
  return { astId: n.id, start, len };
}

export const sliceSrc = (buf: Buffer, n: SolNode): string => {
  const { start, len } = parseSrc(n.src);
  return start < 0 ? "" : buf.subarray(start, start + len).toString("utf8");
};

export function lineIndex(buf: Uint8Array): (offset: number) => number {
  const starts = [0];
  for (let i = 0; i < buf.length; i++) if (buf[i] === 0x0a) starts.push(i + 1);
  return (offset) => {
    if (offset < 0) return 0;
    let lo = 0;
    let hi = starts.length - 1;
    while (lo < hi) {
      const mid = (lo + hi + 1) >> 1;
      if (starts[mid]! <= offset) lo = mid;
      else hi = mid - 1;
    }
    return lo + 1;
  };
}
