import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

export class Z3Error extends Error {}

export interface Z3Binary {
  path: string;
  version: string;
  origin: "override" | "env" | "PATH";
}

export type Z3Answer = "sat" | "unsat" | "unknown" | "error";

export interface Z3Run {
  answer: Z3Answer;
  ms: number;
  raw: string;
}

const TIMEOUT_S = 10;

function exec(path: string, args: string[], input?: string): { raw: string; status: number | null; ms: number } {
  const dir = mkdtempSync(join(tmpdir(), "ceimend-z3-"));
  try {
    const extra: string[] = [];
    if (input !== undefined) {
      const file = join(dir, "query.smt2");
      writeFileSync(file, input);
      extra.push(file);
    }
    const t0 = Date.now();
    const r = spawnSync(path, [...args, ...extra], { cwd: dir, encoding: "utf8", timeout: (TIMEOUT_S + 20) * 1000 });
    const ms = Date.now() - t0;
    if (r.error) throw new Z3Error(`${path} を実行できない: ${r.error.message}`);
    return { raw: `${r.stdout ?? ""}${r.stderr ?? ""}`, status: r.status, ms };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

export function runZ3(bin: Z3Binary, smt: string): Z3Run {
  const { raw, ms } = exec(bin.path, ["-smt2", `-T:${TIMEOUT_S}`], smt);
  const first = raw.split("\n").map((l) => l.trim()).find((l) => l !== "") ?? "";
  const answer: Z3Answer = first === "sat" || first === "unsat" ? first : first === "unknown" || first === "timeout" ? "unknown" : "error";
  return { answer, ms, raw };
}

function probe(path: string): string | null {
  try {
    const v = exec(path, ["-version"]);
    const m = /Z3 version (\S+)/.exec(v.raw);
    if (v.status !== 0 || !m) return null;
    const r = exec(path, ["-smt2"], "(check-sat)\n");
    return r.raw.trim() === "sat" ? m[1]! : null;
  } catch {
    return null;
  }
}

export function findZ3(override?: string): Z3Binary {
  const explicit: [string | undefined, Z3Binary["origin"]][] = [
    [override, "override"],
    [process.env.CEIMEND_Z3, "env"],
  ];
  for (const [path, origin] of explicit) {
    if (!path) continue;
    const version = probe(path);
    if (!version) throw new Z3Error(`${path} を z3 として実行できない`);
    return { path, version, origin };
  }
  const version = probe("z3");
  if (version) return { path: "z3", version, origin: "PATH" };
  throw new Z3Error("z3 が見つからない（--z3 / CEIMEND_Z3 / PATH のいずれにも無い）。Homebrew なら brew install z3");
}
