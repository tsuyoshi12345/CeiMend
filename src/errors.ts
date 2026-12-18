import { dirname, relative, resolve, sep } from "node:path";
import { fileURLToPath } from "node:url";
import { CompileError } from "./frontend/solc.ts";
import type { IrFunction } from "./ir/types.ts";
import type { MoveOutcome } from "./move.ts";
import type { Recheck } from "./recheck.ts";

export type Stage = "D1" | "段 M" | "修復済みソースの組み立て" | "呼び出し元の見直し" | "hevm の段";

export class ToolError extends Error {
  readonly stage: Stage;
  constructor(stage: Stage, message: string, cause?: unknown) {
    super(message, cause === undefined ? undefined : { cause });
    this.name = "ToolError";
    this.stage = stage;
  }
}

export interface FnError {
  stage: Stage;
  contract: string | null;
  fn: string | null;
  fns: string[];
  message: string;
  where: string | null;
  stack: string | null;
  trace: string;
}

export type Outcome =
  | { kind: "repaired" }
  | { kind: "refused"; stage: Stage; reason: string }
  | { kind: "error"; stage: Stage; message: string; where: string | null; stack: string | null };

export interface RunExtra {
  outcomes: Map<IrFunction, Outcome | null>;
  errors: FnError[];
  rechecks?: Recheck[];
  remakes?: Remake[];
}

export interface Remake {
  fn: string;
  from: string;
  fromRecheck: boolean;
  round: number;
  why: string;
  move: MoveOutcome | null;
  result: "repaired" | "refused" | "error" | "no-t10";
  reason: string | null;
}

const ROOT = resolve(dirname(fileURLToPath(import.meta.url)), "..");
const SELF = fileURLToPath(import.meta.url);

export function messageOf(e: unknown): string {
  const raw = e instanceof ToolError ? e.message : e instanceof CompileError ? e.messages.join(" / ") : e instanceof Error ? `${e.name}: ${e.message}` : String(e);
  const one = raw.replace(/\s+/g, " ").trim();
  return one.length > 500 ? `${one.slice(0, 500)}…` : one;
}

export function whereOf(e: unknown): string | null {
  const stack = e instanceof Error ? (e.stack ?? "") : "";
  for (const line of stack.split("\n")) {
    const m = line.match(/\(?(?:file:\/\/)?(\/[^():]+\.ts):(\d+):\d+\)?\s*$/);
    if (!m) continue;
    const file = m[1]!;
    if (file === SELF || !file.startsWith(ROOT + sep) || file.includes(`${sep}node_modules${sep}`)) continue;
    return `${relative(ROOT, file).split(sep).join("/")}:${m[2]}`;
  }
  return null;
}

export function toFnError(stage: Stage, contract: string | null, fn: string | null, e: unknown, fns: string[] = []): FnError {
  const trace = e instanceof Error ? (e.stack ?? `${e.name}: ${e.message}`) : String(e);
  const cause = e instanceof Error && e.cause instanceof Error ? `\n原因: ${e.cause.stack ?? e.cause.message}` : "";
  return { stage, contract, fn, fns: fn ? [`${contract}.${fn}`] : fns, message: messageOf(e), where: whereOf(e), stack: null, trace: trace + cause };
}

export function faults(): string[] {
  const f = process.env.CEIMEND_FAULT;
  if (!f) return [];
  return f
    .split(/,(?=(?:d1:|move:|fixed(?:,|$)|equiv(?:,|$)|hevm-))/)
    .map((x) => x.trim())
    .filter((x) => x !== "");
}
const hasFault = (x: string) => faults().includes(x);

export type WitnessMode = "nusmv" | "first" | "last" | "mid";
export function witnessMode(): WitnessMode {
  const v = process.env.CEIMEND_WITNESS;
  if (v === undefined || v === "") return "nusmv";
  if (v === "first" || v === "last" || v === "mid") return v;
  throw new ToolError("段 M", `環境変数 CEIMEND_WITNESS の値 ${JSON.stringify(v)} は使えない（first・last・mid のどれか。テスト用）`);
}

export function fault(at: "d1" | "move" | "fixed" | "equiv", name = ""): void {
  const x = name ? `${at}:${name}` : at;
  if (hasFault(x)) throw new TypeError(`CEIMEND_FAULT ${x}`);
}

export function faultNotEquivalent(name: string): boolean {
  return hasFault(`hevm-ne:${name}`);
}

export function faultUnknown(name: string, remade: boolean): boolean {
  return hasFault(`hevm-unknown2:${name}`) || (!remade && hasFault(`hevm-unknown:${name}`));
}

export function faultZ3Unknown(name: string): boolean {
  return hasFault(`hevm-z3-unknown:${name}`);
}

export function faultArrFail(): boolean {
  return hasFault("hevm-arr-fail");
}

export function faultBodyFail(): boolean {
  return hasFault("hevm-body-fail");
}
