import type { Summary } from "./summary.ts";
import type { DataLoc } from "./surface.ts";

export type NodeId = string;

export type Role = "Interaction" | "Effect" | "Check" | "Normal";

export type Space =
  | "storage"
  | "local"
  | "memory"
  | "balance"
  | "transient"
  | "returndata"
  | "out"
  | "exit"
  | "halt"
  | "gas"
  | "callee";

export const CHANNELS: ReadonlySet<Space> = new Set(["returndata", "out", "exit", "halt", "gas"]);

export type Seg = { k: "field"; f: string } | { k: "const"; v: string } | { k: "any" };

export interface AccessPath {
  space: Space;
  base: string;
  path: Seg[];
}

export const ANY_STORAGE: AccessPath = { space: "storage", base: "*", path: [] };

export const loc = (space: Space, base: string = space): AccessPath => ({ space, base, path: [] });

export const field = (f: string): Seg => ({ k: "field", f });
export const constant = (v: string): Seg => ({ k: "const", v });
export const anySeg: Seg = { k: "any" };

const segOverlap = (a: Seg, b: Seg): boolean => {
  if ((a.k === "field" && a.f === "length" && b.k !== "field") || (b.k === "field" && b.f === "length" && a.k !== "field")) return false;
  if (a.k === "any" || b.k === "any") return true;
  if (a.k === "field" && b.k === "field") return a.f === b.f;
  if (a.k === "const" && b.k === "const") return a.v === b.v;
  return true;
};

export function mayOverlap(a: AccessPath, b: AccessPath): boolean {
  if (a.space !== b.space) return false;
  if (a.base !== "*" && b.base !== "*" && a.base !== b.base) return false;
  const n = Math.min(a.path.length, b.path.length);
  for (let i = 0; i < n; i++) if (!segOverlap(a.path[i]!, b.path[i]!)) return false;
  return true;
}

export const showPath = (p: AccessPath): string => {
  const tail = p.path.map((s) => (s.k === "field" ? `.${s.f}` : s.k === "const" ? `[${s.v}]` : "[*]")).join("");
  if (CHANNELS.has(p.space)) return p.space;
  if (p.space === "balance" || p.space === "transient") return `${p.space}(${p.base}${tail})`;
  if (p.space === "callee") return `呼び先(${p.base})`;
  return p.base + tail + (p.space === "storage" ? "" : `:${p.space}`);
};

export const samePath = (a: AccessPath, b: AccessPath): boolean => showPath(a) === showPath(b);

export const addPath = (xs: AccessPath[], p: AccessPath): AccessPath[] =>
  xs.some((q) => samePath(q, p)) ? xs : [...xs, p];

export type IrKind =
  | "METHOD"
  | "LOCAL"
  | "ASSIGN"
  | "CALL"
  | "CHECK"
  | "BRANCH"
  | "LOOP_HEAD"
  | "UPDATE"
  | "JUMP"
  | "EXIT"
  | "REVERT";

export interface Src {
  file: string;
  astId: number;
  start: number;
  len: number;
}

export type Gen = "modifier" | "tmp" | "shortcircuit" | "loop" | "synthetic";

export interface IrNode {
  id: NodeId;
  kind: IrKind;
  code: string;
  roles: Set<Role>;
  reads: AccessPath[];
  writes: AccessPath[];
  plus?: { reads: AccessPath[]; writes: AccessPath[] };
  callee?: { name: string; args: AccessPath[]; bind?: (AccessPath | null)[]; argLoc?: DataLoc[]; unresolved?: boolean };
  creates?: { id: number; name: string };
  uncounted?: { v: string; name: string; contracts: string[]; at?: { file: string; line: number }; news: { file: string; line: number; init: boolean; contract: string }[] }[];
  src: Src | null;
  gen?: Gen;
  parent?: NodeId;
  invBreak?: boolean;
  sendOnly?: boolean;
}

export interface IrFunction {
  name: string;
  params: string[];
  paramLoc?: DataLoc[];
  entry: NodeId;
  exit: NodeId;
  revert: NodeId;
  nodes: IrNode[];
  succ: Record<NodeId, NodeId[]>;
  expandedModifiers: string[];
  failEdges?: FailEdge[];
  okEdges?: FailEdge[];
  retEdges?: RetEdge[];
  retExempt?: RetExempt[];
}

export interface Assumptions {
  externalEffect: "none" | "all-storage";
  cdg: "strict" | "revert-aware";
  obs: ("assign" | "call" | "revert" | "revert-data" | "return" | "emit" | "gas")[];
  check: "O1" | "O2" | "O5";
  interactions: string[];
  onInvBreak: "conservative" | "exclude";
  inlineAsm: "opaque-write" | "none";
  interproc: "summary" | "none";
}

export interface FailEdge {
  call: NodeId;
  from: NodeId;
  idx: number;
  via: { k: "flag"; x: string } | { k: "catch" };
}

export interface RetEdge {
  call: NodeId;
  from: NodeId;
  idx: number;
  unless: boolean;
  x: string;
}

export interface RetExempt {
  call: NodeId;
  from: NodeId;
  idx: number;
  x: string;
  v: boolean;
}

export interface IrUnit {
  name: string;
  functions: IrFunction[];
  assumptions: Assumptions;
  errata: { fn: string; node?: NodeId; what: string }[];
  creations?: Map<number, Creation>;
  libs?: Map<string, LibCallee>;
}

export interface LibCallee {
  contract: string;
  unit: IrUnit;
  fn: IrFunction;
  external: boolean;
}

export type LibResolver = (name: string) => LibCallee | string | undefined;

export interface Creation {
  contract: string;
  summary: Summary;
  unit: IrUnit;
}

export const nodeOf = (fn: IrFunction, id: NodeId): IrNode | undefined =>
  fn.nodes.find((n) => n.id === id);

export const primaryRole = (n: IrNode): Role =>
  n.roles.has("Interaction")
    ? "Interaction"
    : n.roles.has("Effect")
      ? "Effect"
      : n.roles.has("Check")
        ? "Check"
        : "Normal";

export const edgesOf = (fn: IrFunction): [NodeId, NodeId][] =>
  fn.nodes.flatMap((n) => (fn.succ[n.id] ?? []).map((m) => [n.id, m] as [NodeId, NodeId]));

export function backEdges(fn: IrFunction): [NodeId, NodeId][] {
  const color = new Map<NodeId, 0 | 1 | 2>();
  const out: [NodeId, NodeId][] = [];
  const start = fn.nodes.find((n) => n.kind === "METHOD")?.id ?? fn.entry;
  const dfs = (v: NodeId) => {
    color.set(v, 1);
    for (const w of fn.succ[v] ?? []) {
      const c = color.get(w) ?? 0;
      if (c === 1) out.push([v, w]);
      else if (c === 0) dfs(w);
    }
    color.set(v, 2);
  };
  dfs(start);
  return out;
}

export const edgeCount = (fn: IrFunction): number =>
  Object.values(fn.succ).reduce((n, ms) => n + ms.length, 0);
