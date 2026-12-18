import { spawnSync } from "node:child_process";
import { appendFileSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { homedir, platform, tmpdir } from "node:os";
import { basename, join } from "node:path";
import * as pty from "node-pty";
import { tick } from "../timing.ts";

export class HevmError extends Error {}

export interface HevmBinary {
  path: string;
  version: string;
  origin: "override" | "env" | "PATH" | "local";
}

export interface HevmRun {
  verdict: "equivalent" | "not-equivalent" | "unknown" | "killed" | "error";
  ms: number;
  exit: number | null;
  signal: number | null;
  selectors: string[];
  warnings: string[];
  cut: boolean;
  killed: "mem-limit" | "time-limit" | "sigkill" | null;
  killReason: string | null;
  peakGb: number | null;
}

export type HevmProfile = "default" | "ask0-naive" | "bounded" | "summary" | "s3" | "split" | "branch";
export const PROFILE_ARGS: Record<HevmProfile, string[]> = {
  default: [],
  "ask0-naive": ["--ask-smt-iterations", "0", "--loop-detection-heuristic", "Naive"],
  bounded: ["--ask-smt-iterations", "5"],
  summary: [],
  s3: ["--num-solvers", "4"],
  split: [],
  branch: [],
};

let bitwuzlaMemo: boolean | null = null;
export function hasBitwuzla(): boolean {
  if (bitwuzlaMemo === null) {
    try {
      const r = spawnSync("bitwuzla", ["--version"], { encoding: "utf8", timeout: 30_000 });
      bitwuzlaMemo = !r.error && r.status === 0;
    } catch {
      bitwuzlaMemo = false;
    }
  }
  return bitwuzlaMemo;
}

export interface RunOptions {
  create: boolean;
  profile?: HevmProfile;
  solver?: "bitwuzla";
  outPath: string;
  memLimitGb: number | null;
  timeLimitS: number | null;
}

function probe(path: string): string | null {
  try {
    const r = spawnSync(path, ["version"], { encoding: "utf8", timeout: 30_000 });
    if (r.error || r.status !== 0) return null;
    const m = /^\s*(\d+\.\d+\.\d+)/.exec(r.stdout ?? "");
    return m ? m[1]! : null;
  } catch {
    return null;
  }
}

export function findHevm(override?: string): HevmBinary | null {
  const explicit: [string | undefined, HevmBinary["origin"]][] = [
    [override, "override"],
    [process.env.CEIMEND_HEVM, "env"],
  ];
  for (const [path, origin] of explicit) {
    if (!path) continue;
    const version = probe(path);
    if (!version) throw new HevmError(`${path} を hevm として実行できない`);
    return { path, version, origin };
  }
  const onPath = probe("hevm");
  if (onPath) return { path: "hevm", version: onPath, origin: "PATH" };
  const local = join(homedir(), ".local", "bin", "hevm");
  const v = probe(local);
  if (v) return { path: local, version: v, origin: "local" };
  return null;
}

export function clean(s: string): string {
  return s.replace(/\x1b\[[0-9;]*m/g, "").replace(/\r/g, "");
}

export function selectorOf(line: string): string | null {
  const l = line.trim();
  const hex = /^0x([0-9a-fA-F]{8})/.exec(l);
  if (hex) return `0x${hex[1]!.toLowerCase()}`;
  const m = /^AbstractBuf .*cannot flatten buffer: Comp (.*)$/.exec(l);
  if (!m) return null;
  const body = m[1]!;
  const writes = [...body.matchAll(/Write \{byte = (\d+), idx = (0x[0-9a-fA-F]+)/g)].map((w) => ({ byte: Number(w[1]), idx: BigInt(w[2]!) }));
  const base = /Base \{byte = (\d+), length = (0x[0-9a-fA-F]+)\}/.exec(body);
  if (!base || writes.length !== (body.match(/Write \{/g) ?? []).length) return null;
  const out: number[] = [];
  for (let i = 0n; i < 4n; i++) {
    const w = writes.find((x) => x.idx === i);
    if (w) out.push(w.byte);
    else if (BigInt(base[2]!) > i) out.push(Number(base[1]));
    else return null;
  }
  if (out.some((b) => b > 255)) return null;
  return `0x${out.map((b) => b.toString(16).padStart(2, "0")).join("")}`;
}

function verdictOf(text: string): "not-equivalent" | "unknown" | "equivalent" | null {
  if (text.includes("do not behave")) return "not-equivalent";
  if (text.includes("may not behave")) return "unknown";
  if (text.includes("behave equivalently")) return "equivalent";
  return null;
}

const CUT = /do not behave[\s\S]*?\nCalldata:\n[^\n]*\n/;

function run(cmd: string, args: string[]): string {
  const r = spawnSync(cmd, args, { encoding: "utf8", timeout: 10_000 });
  return r.stdout ?? "";
}

function parseTopMem(s: string): number {
  const m = /^([\d.]+)([BKMG])[+-]?$/.exec(s.trim());
  if (!m) return 0;
  const unit = { B: 1, K: 1024, M: 1024 ** 2, G: 1024 ** 3 }[m[2] as "B" | "K" | "M" | "G"];
  return Number(m[1]) * unit;
}

export function footprint(pid: number): number {
  const kids = new Map<number, number[]>();
  const rss = new Map<number, number>();
  for (const line of run("ps", ["-A", "-o", "pid=,ppid=,rss="]).split("\n")) {
    const a = line.trim().split(/\s+/);
    if (a.length !== 3) continue;
    const [p, pp, r] = a.map(Number) as [number, number, number];
    rss.set(p, r * 1024);
    kids.set(pp, [...(kids.get(pp) ?? []), p]);
  }
  let self = rss.get(pid) ?? 0;
  if (platform() === "darwin") {
    const last = run("top", ["-l", "1", "-pid", String(pid), "-stats", "mem"]).trim().split("\n").pop() ?? "";
    self = Math.max(self, parseTopMem(last));
  }
  let sub = 0;
  const stack = [...(kids.get(pid) ?? [])];
  while (stack.length > 0) {
    const x = stack.pop()!;
    sub += rss.get(x) ?? 0;
    stack.push(...(kids.get(x) ?? []));
  }
  return self + sub;
}

const GB = 1024 ** 3;

function memorystatusLine(pid: number, t0: Date, t1: Date): string | null {
  if (platform() !== "darwin") return null;
  const fmt = (d: Date) => {
    const p = (n: number) => String(n).padStart(2, "0");
    return `${d.getFullYear()}-${p(d.getMonth() + 1)}-${p(d.getDate())} ${p(d.getHours())}:${p(d.getMinutes())}:${p(d.getSeconds())}`;
  };
  const end = new Date(t1.getTime() + 5_000);
  const r = spawnSync("log", ["show", "--start", fmt(t0), "--end", fmt(end), "--style", "compact", "--predicate", 'eventMessage CONTAINS "memorystatus"'], {
    encoding: "utf8",
    timeout: 60_000,
    maxBuffer: 64 * 1024 * 1024,
  });
  const hit = (r.stdout ?? "").split("\n").find((l) => l.includes(`[${pid}]`) && /kill/i.test(l));
  return hit ? hit.trim() : null;
}

function killGroup(proc: pty.IPty): void {
  try {
    process.kill(-proc.pid, "SIGKILL");
  } catch {
    try {
      proc.kill("SIGKILL");
    } catch {
    }
  }
}

export function runEquivalence(bin: HevmBinary, aHex: string, bHex: string, opts: RunOptions): Promise<HevmRun> {
  const dir = mkdtempSync(join(tmpdir(), "ceimend-hevm-"));
  const a = join(dir, "a.bin");
  const b = join(dir, "b.bin");
  writeFileSync(a, aHex);
  writeFileSync(b, bHex);
  writeFileSync(opts.outPath, "");
  const info = { log: basename(opts.outPath), profile: opts.profile ?? "default", solver: opts.solver ?? "z3", create: opts.create };
  const done = tick("hevm の 1 回", null, null);
  const args = ["equivalence", "--max-iterations", "30", ...PROFILE_ARGS[opts.profile ?? "default"], ...(opts.solver ? ["--solver", opts.solver] : []), "--code-a-file", a, "--code-b-file", b, ...(opts.create ? ["--create"] : [])];

  const t0 = new Date();
  let proc: pty.IPty;
  try {
    proc = pty.spawn(bin.path, args, { name: "xterm", cols: 32767, rows: 50, cwd: dir, env: process.env as Record<string, string> });
  } catch (e) {
    rmSync(dir, { recursive: true, force: true });
    done({ ...info, verdict: "spawn-error", killed: null, peakGb: null });
    throw new HevmError(`${bin.path} を起動できない: ${(e as Error).message}`);
  }

  return new Promise<HevmRun>((resolve) => {
    let raw = "";
    let text = "";
    let cut = false;
    let byUs: "cut" | "mem-limit" | "time-limit" | null = null;
    let peak: number | null = opts.memLimitGb === null ? null : 0;
    let memAt = 0;

    const onData = proc.onData((d) => {
      raw += d;
      appendFileSync(opts.outPath, d);
      text += clean(d);
      if (byUs === null && CUT.test(text)) {
        byUs = "cut";
        cut = true;
        killGroup(proc);
      }
    });

    const timer =
      opts.memLimitGb === null
        ? null
        : setInterval(() => {
            if (byUs !== null) return;
            const f = footprint(proc.pid);
            if (f > (peak ?? 0)) peak = f;
            if (f > opts.memLimitGb! * GB) {
              byUs = "mem-limit";
              memAt = f;
              killGroup(proc);
            }
          }, 1000);

    const clock =
      opts.timeLimitS === null
        ? null
        : setTimeout(() => {
            if (byUs !== null) return;
            byUs = "time-limit";
            killGroup(proc);
          }, opts.timeLimitS * 1000);

    const onExit = proc.onExit(({ exitCode, signal }) => {
      if (timer) clearInterval(timer);
      if (clock) clearTimeout(clock);
      onData.dispose();
      onExit.dispose();
      const t1 = new Date();
      const out = clean(raw);
      const v = verdictOf(out);
      const first = /\nCalldata:\n([^\n]*)/.exec(out);
      const sel = first ? selectorOf(first[1]!) : null;
      const selectors = sel ? [sel] : [];
      const warnings = out
        .split("\n")
        .filter((l) => l.includes("-> "))
        .map((l) => l.trim());

      let verdict: HevmRun["verdict"];
      let killed: HevmRun["killed"] = null;
      let killReason: string | null = null;
      if (v !== null) verdict = v;
      else if (byUs === "mem-limit") {
        verdict = "killed";
        killed = "mem-limit";
        killReason = `メモリの上限（${opts.memLimitGb} GB）を超えた（${(memAt / GB).toFixed(2)} GB）`;
      } else if (byUs === "time-limit") {
        verdict = "killed";
        killed = "time-limit";
        killReason = `時間の上限（${opts.timeLimitS} 秒）を超えた`;
      } else if (signal === 9) {
        verdict = "killed";
        killed = "sigkill";
        killReason = memorystatusLine(proc.pid, t0, t1) ?? "強制終了（SIGKILL）";
      } else verdict = "error";

      rmSync(dir, { recursive: true, force: true });
      const peakGb = peak === null ? null : Math.round((peak / GB) * 100) / 100;
      done({ ...info, verdict, killed, peakGb });
      resolve({
        verdict,
        ms: t1.getTime() - t0.getTime(),
        exit: exitCode ?? null,
        signal: signal ?? null,
        selectors,
        warnings,
        cut,
        killed,
        killReason,
        peakGb,
      });
    });
  });
}
