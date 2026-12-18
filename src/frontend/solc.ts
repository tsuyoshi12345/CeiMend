import { spawnSync } from "node:child_process";
import { existsSync, readdirSync, readFileSync } from "node:fs";
import { homedir } from "node:os";
import { dirname, relative, resolve, sep } from "node:path";
import type { SolNode } from "./solc_ast.ts";

export type Version = [number, number, number];

export function parseVersion(s: string): Version | null {
  const m = s.trim().match(/^v?(\d+)(?:\.(\d+))?(?:\.(\d+))?/);
  return m ? [Number(m[1]), Number(m[2] ?? 0), Number(m[3] ?? 0)] : null;
}

export const showVersion = (v: Version): string => v.join(".");

export const cmpVersion = (a: Version, b: Version): number => a[0] - b[0] || a[1] - b[1] || a[2] - b[2];

export function pragmaRanges(source: string): string[] {
  const stripped = source.replace(/\/\*[\s\S]*?\*\//g, "").replace(/\/\/[^\n]*/g, "");
  const out: string[] = [];
  for (const m of stripped.matchAll(/pragma\s+solidity\s+([^;]+);/g)) {
    const r = m[1]!.trim();
    if (r && !out.includes(r)) out.push(r);
  }
  return out;
}

export function satisfies(v: Version, range: string): boolean {
  return range.split("||").some((alt) => {
    const toks = alt
      .trim()
      .replace(/(>=|<=|>|<|=|\^|~)\s+/g, "$1")
      .split(/\s+/)
      .filter(Boolean);
    return toks.length > 0 && toks.every((t) => satisfiesOne(v, t));
  });
}

function satisfiesOne(v: Version, tok: string): boolean {
  const m = tok.match(/^(>=|<=|>|<|=|\^|~)?v?(\d+(?:\.\d+){0,2})$/);
  if (!m) return false;
  const op = m[1] ?? "=";
  const parts = m[2]!.split(".").length;
  const w = parseVersion(m[2]!)!;
  const c = cmpVersion(v, w);
  switch (op) {
    case ">=":
      return c >= 0;
    case ">":
      return c > 0;
    case "<=":
      return c <= 0;
    case "<":
      return c < 0;
    case "=":
      return parts === 3 ? c === 0 : v[0] === w[0] && (parts === 1 || v[1] === w[1]);
    case "^": {
      const upper: Version =
        w[0] > 0 || parts === 1
          ? [w[0] + 1, 0, 0]
          : w[1] > 0 || parts === 2
            ? [0, w[1] + 1, 0]
            : [0, 0, w[2] + 1];
      return c >= 0 && cmpVersion(v, upper) < 0;
    }
    case "~": {
      const upper: Version = parts === 1 ? [w[0] + 1, 0, 0] : [w[0], w[1] + 1, 0];
      return c >= 0 && cmpVersion(v, upper) < 0;
    }
    default:
      return false;
  }
}

export interface SolcBinary {
  version: Version;
  path: string;
  origin: "solc-select" | "svm" | "PATH" | "override";
}

function probeVersion(path: string): Version | null {
  const r = spawnSync(path, ["--version"], { encoding: "utf8" });
  if (r.error || r.status !== 0 || !r.stdout) return null;
  const m = r.stdout.match(/Version:\s*(\d+\.\d+\.\d+)/);
  return m ? parseVersion(m[1]!) : null;
}

export function findSolcBinaries(): SolcBinary[] {
  const out: SolcBinary[] = [];
  const add = (path: string, origin: SolcBinary["origin"], version: Version | null) => {
    if (!version || out.some((b) => cmpVersion(b.version, version) === 0)) return;
    out.push({ version, path, origin });
  };

  const artifacts = resolve(process.env.SOLC_SELECT_DIR ?? resolve(homedir(), ".solc-select"), "artifacts");
  if (existsSync(artifacts)) {
    for (const d of readdirSync(artifacts)) {
      const m = d.match(/^solc-(\d+\.\d+\.\d+)$/);
      const p = resolve(artifacts, d, d);
      if (m && existsSync(p)) add(p, "solc-select", parseVersion(m[1]!));
    }
  }
  const svm = resolve(homedir(), ".svm");
  if (existsSync(svm)) {
    for (const d of readdirSync(svm)) {
      const p = resolve(svm, d, `solc-${d}`);
      if (/^\d+\.\d+\.\d+$/.test(d) && existsSync(p)) add(p, "svm", parseVersion(d));
    }
  }
  add("solc", "PATH", probeVersion("solc"));
  return out.sort((a, b) => cmpVersion(b.version, a.version));
}

export function solcCandidates(ranges: string[], override?: string): SolcBinary[] {
  const spec = override ?? process.env.CEIMEND_SOLC;
  const bins = findSolcBinaries();
  if (spec) {
    if (/^\d+\.\d+\.\d+$/.test(spec)) {
      const v = parseVersion(spec)!;
      const b = bins.find((x) => cmpVersion(x.version, v) === 0);
      if (!b) throw new CompileError([`solc ${spec} が見つからない（solc-select install ${spec}）`]);
      return [b];
    }
    const v = probeVersion(spec);
    if (!v) throw new CompileError([`${spec} を solc として実行できない`]);
    return [{ version: v, path: spec, origin: "override" }];
  }
  if (bins.length === 0) {
    throw new CompileError([
      `solc が見つからない（solc-select / ~/.svm / PATH のいずれにも無い）。入れるには: pip3 install solc-select の後 solc-select install ${suggestSolc(ranges) ?? "<版>"}`,
    ]);
  }
  if (ranges.length === 0) return bins;
  const ok = bins.filter((b) => ranges.every((r) => satisfies(b.version, r)));
  if (ok.length === 0) throw new CompileError([missingSolcMessage(ranges, bins)]);
  return ok;
}

export function suggestSolc(ranges: string[]): string | null {
  const named = [...new Set(ranges.flatMap((r) => [...r.matchAll(/(\d+\.\d+\.\d+)/g)].map((m) => m[1]!)))];
  const ok = named.map((s) => parseVersion(s)!).filter((v) => ranges.every((r) => satisfies(v, r)));
  return ok.length > 0 ? showVersion(ok.sort(cmpVersion).at(-1)!) : null;
}

export function missingSolcMessage(ranges: string[], bins: SolcBinary[]): string {
  return (
    `pragma solidity ${ranges.join(" / ")} を満たす solc が入っていない（入っている版: ${bins.map((b) => showVersion(b.version)).join(", ")}）。` +
    `入れるには: solc-select install ${suggestSolc(ranges) ?? "<範囲を満たす版>"}（solc-select が無ければ pip3 install solc-select）。` +
    `--solc <版|パス> で指定することもできる`
  );
}

export class CompileError extends Error {
  messages: string[];
  constructor(messages: string[]) {
    super(messages.join("\n"));
    this.name = "CompileError";
    this.messages = messages;
  }
}

export interface SourceFile {
  name: string;
  absPath: string;
  content: Buffer;
  ast: SolNode;
  fileIndex: number;
}

export interface Compiled {
  entry: string;
  solc: SolcBinary;
  sources: SourceFile[];
  warnings: string[];
}

function collectFiles(entry: string): { absPath: string; content: Buffer }[] {
  const seen = new Map<string, Buffer>();
  const visit = (abs: string) => {
    if (seen.has(abs)) return;
    const content = readFileSync(abs);
    seen.set(abs, content);
    const text = content.toString("utf8");
    for (const m of text.matchAll(/^\s*import\s+(?:[^'";]*?\bfrom\s+)?["']([^"']+)["']/gm)) {
      const spec = m[1]!;
      if (!spec.startsWith("./") && !spec.startsWith("../")) continue;
      const target = resolve(dirname(abs), spec);
      if (existsSync(target)) visit(target);
    }
  };
  visit(resolve(entry));
  return [...seen].map(([absPath, content]) => ({ absPath, content }));
}

function commonDir(paths: string[]): string {
  const split = paths.map((p) => dirname(p).split(sep));
  const first = split[0]!;
  let n = first.length;
  for (const s of split) {
    let i = 0;
    while (i < n && i < s.length && s[i] === first[i]) i++;
    n = i;
  }
  return first.slice(0, n).join(sep) || sep;
}

function namedFiles(entry: string): Named[] {
  if (!existsSync(entry)) throw new CompileError([`ファイルが無い: ${entry}`]);
  const files = collectFiles(entry);
  const base = commonDir(files.map((f) => f.absPath));
  return files.map((f) => ({ ...f, name: relative(base, f.absPath).split(sep).join("/") }));
}

const rangesOf = (named: Named[]): string[] => [...new Set(named.flatMap((f) => pragmaRanges(f.content.toString("utf8"))))];

export function entryRanges(entry: string): string[] {
  return rangesOf(namedFiles(entry));
}

export function compile(entry: string, opts: { solc?: string } = {}): Compiled {
  const named = namedFiles(entry);
  const ranges = rangesOf(named);
  const cands = solcCandidates(ranges, opts.solc);
  const pragma = ranges.length > 0 ? `pragma solidity ${ranges.join(" / ")}` : "pragma なし";
  const failed: { solc: SolcBinary; err: CompileError }[] = [];
  for (const solc of cands) {
    try {
      const c = standardJson(resolve(entry), solc, named);
      if (failed.length > 0) {
        const vs = failed.map((f) => showVersion(f.solc.version)).join(", ");
        c.warnings.unshift(`solc ${vs} ではコンパイルできなかったので ${showVersion(solc.version)} を使った（${pragma}）`);
      }
      return c;
    } catch (e) {
      if (!(e instanceof CompileError)) throw e;
      failed.push({ solc, err: e });
    }
  }
  const first = failed[0]!.err;
  if (opts.solc ?? process.env.CEIMEND_SOLC) throw first;
  throw new CompileError([
    `${pragma} を満たす solc（${failed.map((f) => showVersion(f.solc.version)).join(", ")}）のどれでもコンパイルできなかった。` +
      `適切なコンパイルバージョンを --solc <版> で選択して下さい`,
    ...first.messages,
  ]);
}

export const solcStats = { recompile: 0 };

export function recompile(c: Compiled, replace: Map<string, Buffer>): Compiled {
  solcStats.recompile++;
  const named = c.sources.map((s) => ({ absPath: s.absPath, name: s.name, content: replace.get(s.name) ?? s.content }));
  return standardJson(c.entry, c.solc, named);
}

type Named = { absPath: string; name: string; content: Buffer };
type SolcMessage = { severity?: string; message?: string; formattedMessage?: string };
const solcMsg = (e: SolcMessage) => (e.formattedMessage ?? e.message ?? JSON.stringify(e)).trim();

export type StandardJsonOut = { errors?: SolcMessage[]; sources?: Record<string, { id: number; ast?: SolNode }>; contracts?: Record<string, Record<string, unknown>> };

export function runStandardJson(solc: SolcBinary, sources: Record<string, string>, outputSelection: unknown): StandardJsonOut & { errorTexts: string[] } {
  const named = Object.entries(sources).map(([name, content]) => ({ absPath: name, name, content: Buffer.from(content, "utf8") }));
  try {
    const out = runSolc(solc, named, outputSelection);
    return { ...out, errorTexts: [] };
  } catch (e) {
    if (!(e instanceof CompileError)) throw e;
    return { errorTexts: e.messages.slice(1) };
  }
}

function runSolc(solc: SolcBinary, named: Named[], outputSelection: unknown): StandardJsonOut {
  const input = {
    language: "Solidity",
    sources: Object.fromEntries(named.map((f) => [f.name, { content: f.content.toString("utf8") }])),
    settings: { outputSelection },
  };
  const r = spawnSync(solc.path, ["--standard-json"], {
    input: JSON.stringify(input),
    encoding: "utf8",
    maxBuffer: 1 << 30,
  });
  if (r.error) throw new CompileError([`solc ${showVersion(solc.version)} を起動できない: ${r.error.message}`]);

  let out: ReturnType<typeof runSolc>;
  try {
    out = JSON.parse(r.stdout);
  } catch {
    throw new CompileError([`solc の出力を JSON として読めない: ${(r.stderr || r.stdout).slice(0, 300)}`]);
  }
  const errors = (out.errors ?? []).filter((e) => e.severity === "error");
  if (errors.length > 0) {
    throw new CompileError([`solc ${showVersion(solc.version)} でコンパイルに失敗した`, ...errors.map(solcMsg)]);
  }
  return out;
}

function standardJson(entry: string, solc: SolcBinary, named: Named[]): Compiled {
  const out = runSolc(solc, named, { "*": { "": ["ast"] } });
  const sources: SourceFile[] = named.map((f) => {
    const s = out.sources?.[f.name];
    if (!s?.ast) throw new CompileError([`solc が ${f.name} の AST を返さなかった`]);
    return { name: f.name, absPath: f.absPath, content: f.content, ast: s.ast, fileIndex: s.id };
  });
  const warnings = (out.errors ?? []).filter((e) => e.severity !== "error").map(solcMsg);
  return { entry, solc, sources, warnings };
}

export interface Bytecode {
  runtime: string;
  creation: string;
  methodIdentifiers: Record<string, string>;
  kind: "contract" | "library" | "interface";
}

export function bytecodes(c: Compiled, replace: Map<string, Buffer>): Map<string, Bytecode> {
  const named = c.sources.map((s) => ({ absPath: s.absPath, name: s.name, content: replace.get(s.name) ?? s.content }));
  const out = runSolc(c.solc, named, { "*": { "*": ["evm.bytecode.object", "evm.deployedBytecode.object", "evm.methodIdentifiers"], "": ["ast"] } });
  const kinds = new Map<string, Bytecode["kind"]>();
  for (const [unit, s] of Object.entries(out.sources ?? {})) {
    for (const n of ((s.ast?.nodes as SolNode[] | undefined) ?? [])) {
      if (n.nodeType === "ContractDefinition") kinds.set(`${unit}:${String(n.name)}`, n.contractKind as Bytecode["kind"]);
    }
  }
  const res = new Map<string, Bytecode>();
  for (const [unit, cs] of Object.entries(out.contracts ?? {})) {
    for (const [name, v] of Object.entries(cs)) {
      const evm = (v as { evm: { bytecode: { object: string }; deployedBytecode: { object: string }; methodIdentifiers?: Record<string, string> } }).evm;
      const key = `${unit}:${name}`;
      res.set(key, {
        runtime: evm.deployedBytecode.object,
        creation: evm.bytecode.object,
        methodIdentifiers: evm.methodIdentifiers ?? {},
        kind: kinds.get(key) ?? "contract",
      });
    }
  }
  return res;
}
