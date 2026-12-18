import { writeFileSync } from "node:fs";
import { performance } from "node:perf_hooks";

export interface TimingEvent {
  stage: string;
  fn: string | null;
  round: number | null;
  parent: string | null;
  atMs: number;
  ms: number;
  info?: Record<string, unknown>;
}

const out = process.env.CEIMEND_TIMING;
const events: TimingEvent[] = [];
const open: string[] = [];
const start = new Date().toISOString();

if (out) {
  process.on("exit", (code) => {
    const u = process.resourceUsage();
    const doc = {
      file: process.argv.slice(2).find((x) => !x.startsWith("-")) ?? null,
      argv: process.argv.slice(2),
      start,
      processMs: Math.round(performance.now()),
      exitCode: process.exitCode ?? code,
      cpu: { userMs: Math.round(u.userCPUTime / 1000), systemMs: Math.round(u.systemCPUTime / 1000), maxRssMb: Math.round(u.maxRSS / 1024) },
      events,
    };
    try {
      writeFileSync(out, `${JSON.stringify(doc, null, 1)}\n`);
    } catch (e) {
      console.error(`★ 時間の記録（CEIMEND_TIMING）を書けない: ${(e as Error).message}`);
    }
  });
}

function push(stage: string, fn: string | null, round: number | null, t0: number, info?: Record<string, unknown>) {
  events.push({
    stage, fn, round, parent: open.length > 1 ? open[open.length - 2]! : null, atMs: Math.round(t0 * 10) / 10, ms: Math.round((performance.now() - t0) * 10) / 10,
    ...(info ? { info } : {}),
  });
}

export function timed<T>(stage: string, fn: string | null, round: number | null, work: () => T): T {
  if (!out) return work();
  const t0 = performance.now();
  open.push(stage);
  try {
    return work();
  } finally {
    push(stage, fn, round, t0);
    open.pop();
  }
}

export async function timedAsync<T>(stage: string, fn: string | null, round: number | null, work: () => Promise<T>): Promise<T> {
  if (!out) return work();
  const t0 = performance.now();
  open.push(stage);
  try {
    return await work();
  } finally {
    push(stage, fn, round, t0);
    open.pop();
  }
}

export function tick(stage: string, fn: string | null, round: number | null): (info?: Record<string, unknown>) => void {
  if (!out) return () => {};
  const t0 = performance.now();
  open.push(stage);
  return (info) => {
    push(stage, fn, round, t0, info);
    open.pop();
  };
}
