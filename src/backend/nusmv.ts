import { spawnSync } from "node:child_process";
import { existsSync, mkdtempSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { homedir, tmpdir } from "node:os";
import { join } from "node:path";

export class NusmvError extends Error {
  raw: string;
  constructor(message: string, raw = "") {
    super(message);
    this.raw = raw;
  }
}

export interface NusmvBinary {
  path: string;
  banner: string;
  origin: "override" | "env" | "PATH" | "local";
}

export interface SpecResult {
  text: string;
  value: boolean;
}

export interface NusmvRun {
  specs: SpecResult[];
  trace: string[];
  ms: number;
  raw: string;
}

const BANNER = /^\*\*\* This is ((?:NuSMV|nuXmv) .*)$/m;
const SPEC = /^-- (?:specification|invariant) (.*?)\s+is (true|false)\s*$/;
const STATE = /^\s*-> State: \d+\.\d+ <-\s*$/;
const PC = /^\s*pc = (\S+)\s*$/;
const VALUE = /^\s+\S+ = \S+\s*$/;
const UNTRUSTED = /not exhaustive|not trustable|error|warning/i;

export interface Parsed {
  specs: SpecResult[];
  trace: string[];
  untrusted: string[];
}

export function parseOutput(raw: string): Parsed {
  const specs: SpecResult[] = [];
  const trace: string[] = [];
  const untrusted: string[] = [];
  let capturing = false;
  let captured = false;
  let last = "";
  for (const line of raw.split("\n")) {
    const spec = SPEC.exec(line);
    if (spec) {
      specs.push({ text: spec[1]!, value: spec[2] === "true" });
      capturing = spec[2] === "false" && !captured;
      if (capturing) captured = true;
      continue;
    }
    if (capturing && STATE.test(line)) {
      trace.push(last);
      continue;
    }
    const pc = PC.exec(line);
    if (capturing && pc && trace.length > 0) {
      trace[trace.length - 1] = pc[1]!;
      last = pc[1]!;
      continue;
    }
    if (VALUE.test(line)) continue;
    if (UNTRUSTED.test(line)) untrusted.push(line.trim());
  }
  return { specs, trace, untrusted };
}

function exec(path: string, smv: string, args: string[] = []): { raw: string; status: number | null; ms: number } {
  const dir = mkdtempSync(join(tmpdir(), "ceimend-nusmv-"));
  try {
    const file = join(dir, "model.smv");
    writeFileSync(file, smv);
    const t0 = Date.now();
    const r = spawnSync(path, [...args, file], { cwd: dir, encoding: "utf8", timeout: 120_000, maxBuffer: 64 * 1024 * 1024 });
    const ms = Date.now() - t0;
    if (r.error) throw new NusmvError(`${path} を実行できない: ${r.error.message}`);
    return { raw: `${r.stdout ?? ""}${r.stderr ?? ""}`, status: r.status, ms };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

export function runNusmv(bin: NusmvBinary, smv: string, args: string[] = []): NusmvRun {
  const { raw, status, ms } = exec(bin.path, smv, args);
  const p = parseOutput(raw);
  if (status !== 0) throw new NusmvError(`NuSMV が終了コード ${status} で止まった（構文・型エラー）`, raw);
  if (p.untrusted.length > 0) throw new NusmvError(`判定を信用できない出力がある: ${p.untrusted.join(" / ")}`, raw);
  if (p.trace.includes("")) throw new NusmvError("反例の先頭状態に pc の値が無い", raw);
  return { specs: p.specs, trace: p.trace, ms, raw };
}

const PROBE = ["MODULE main", "VAR b : boolean;", "CTLSPEC AG (b | !b)", ""].join("\n");

function probe(path: string): string | null {
  try {
    const { raw, status } = exec(path, PROBE);
    const m = BANNER.exec(raw);
    if (status !== 0 || !m) return null;
    const p = parseOutput(raw);
    return p.specs.length === 1 && p.specs[0]!.value ? m[1]!.trim() : null;
  } catch {
    return null;
  }
}

function localCandidates(): string[] {
  const root = join(homedir(), ".local", "opt");
  if (!existsSync(root)) return [];
  return readdirSync(root)
    .filter((d) => /^(NuSMV|nuXmv)-/.test(d))
    .sort()
    .reverse()
    .flatMap((d) => [join(root, d, "bin", "NuSMV"), join(root, d, "bin", "nuXmv")])
    .filter((p) => existsSync(p));
}

export function findNusmv(override?: string): NusmvBinary {
  const explicit: [string | undefined, NusmvBinary["origin"]][] = [
    [override, "override"],
    [process.env.CEIMEND_NUSMV, "env"],
  ];
  for (const [path, origin] of explicit) {
    if (!path) continue;
    const banner = probe(path);
    if (!banner) throw new NusmvError(`${path} を NuSMV として実行できない`);
    return { path, banner, origin };
  }
  for (const name of ["NuSMV", "nuXmv"]) {
    const banner = probe(name);
    if (banner) return { path: name, banner, origin: "PATH" };
  }
  for (const path of localCandidates()) {
    const banner = probe(path);
    if (banner) return { path, banner, origin: "local" };
  }
  throw new NusmvError(
    "NuSMV が見つからない（--nusmv / CEIMEND_NUSMV / PATH / ~/.local/opt/NuSMV-*/bin のいずれにも無い）。" +
      "導入手順は README.md「NuSMV の導入」",
  );
}
