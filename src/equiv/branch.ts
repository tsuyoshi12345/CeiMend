import type { Compiled } from "../frontend/solc.ts";
import { sideOf as loopSide, lineOf } from "./loops.ts";
import { stripMeta } from "./meta.ts";
import { apply, compilePairs, entryKey, kindOf, rng, walk, type EntryKey, type Edit, type N, type PairBin } from "./pairs.ts";

export type BranchKeep = "then" | "else";

export interface BranchSide {
  sources: Map<string, string>;
  ast: Map<string, N>;
}

export type BranchShape = { ok: true; ifs: { o: N; f: N }[] } | { ok: false; why: string; absent?: true };

const LOOPS = new Set(["ForStatement", "WhileStatement", "DoWhileStatement"]);
const vis = (fd: N): string => fd.visibility ?? "public";
const isEntryFn = (m: N) => {
  const k = kindOf(m);
  return (k === "function" && (vis(m) === "public" || vis(m) === "external")) || k === "fallback" || k === "receive";
};

interface SideIndex {
  byId: Map<number, N>;
  unitOfIdx: Map<number, string>;
  cd: N | null;
  fd: N | null;
}

function indexSide(ast: Map<string, N>, contract: string, key: EntryKey): SideIndex {
  const unit = contract.slice(0, contract.lastIndexOf(":"));
  const cname = contract.slice(contract.lastIndexOf(":") + 1);
  const byId = new Map<number, N>();
  const unitOfIdx = new Map<number, string>();
  for (const [u, a] of ast) {
    unitOfIdx.set(rng(String(a.src)).f, u);
    walk(a, (n) => {
      if (typeof n.id === "number") byId.set(n.id, n);
    });
  }
  const cd = ((ast.get(unit)?.nodes ?? []) as N[]).find((n) => n.nodeType === "ContractDefinition" && n.name === cname) ?? null;
  let fd: N | null = null;
  for (const id of (cd?.linearizedBaseContracts ?? []) as number[]) {
    for (const m of (byId.get(id)?.nodes ?? []) as N[]) {
      if (!fd && m.nodeType === "FunctionDefinition" && m.body && isEntryFn(m) && entryKey(m) === key) fd = m;
    }
    if (fd) break;
  }
  return { byId, unitOfIdx, cd, fd };
}

const directIfs = (fd: N): N[] => ((fd.body?.statements ?? []) as N[]).filter((s) => s.nodeType === "IfStatement");

function modifierWhys(S: SideIndex): string[] {
  const out: string[] = [];
  const lin = ((S.cd?.linearizedBaseContracts ?? []) as number[]).map((id) => S.byId.get(id)).filter((x): x is N => !!x);
  for (const mi of (S.fd?.modifiers ?? []) as N[]) {
    const first = S.byId.get(mi.modifierName?.referencedDeclaration);
    if (!first || first.nodeType !== "ModifierDefinition") continue;
    const defs = lin.flatMap((b) => ((b.nodes ?? []) as N[]).filter((m) => m.nodeType === "ModifierDefinition" && m.name === first.name && m.body).map((m) => ({ md: m, owner: String(b.name) })));
    for (const { md, owner } of defs) {
      let n = 0;
      let inLoop = false;
      const visit = (x: unknown, loop: boolean): void => {
        if (Array.isArray(x)) return x.forEach((y) => visit(y, loop));
        if (!x || typeof x !== "object") return;
        const node = x as N;
        if (node.nodeType === "PlaceholderStatement") {
          n++;
          if (loop) inLoop = true;
        }
        const l = loop || LOOPS.has(String(node.nodeType));
        for (const k of Object.keys(node)) if (k !== "typeDescriptions" && node[k] && typeof node[k] === "object") visit(node[k], l);
      };
      visit(md.body, false);
      if (n !== 1 || inLoop) {
        const why = inLoop ? "`_;` がループの中にある" : `\`_;\` が ${n} つある`;
        out.push(`入口の関数に付いた modifier \`${md.name}\`（契約 \`${owner}\` の定義）が、関数の本体を 2 度以上実行しうる（${why}）`);
      }
    }
  }
  return [...new Set(out)];
}

export function branchShape(o: Map<string, N>, f: Map<string, N>, contract: string, key: EntryKey, self: string[]): BranchShape {
  const O = indexSide(o, contract, key);
  const F = indexSide(f, contract, key);
  if (!O.fd || !F.fd) return { ok: false, why: "入口の関数を、比べるソースの中で見つけられない" };
  const io = directIfs(O.fd), jf = directIfs(F.fd);
  if (io.length === 0 && jf.length === 0) return { ok: false, why: "入口の関数の本体の直下に if 文が無い", absent: true };
  if (io.length !== jf.length) return { ok: false, why: `入口の関数の本体の直下の if 文の数が、元（${io.length}）と修正後（${jf.length}）で違う` };
  const mw = [...new Set([...modifierWhys(O), ...modifierWhys(F)])];
  if (mw.length > 0) return { ok: false, why: mw.join("、") };
  for (const [S, fd] of [[O, O.fd], [F, F.fd]] as const) {
    for (const n of S.byId.values()) {
      if ((n.nodeType === "Identifier" || n.nodeType === "MemberAccess") && n.referencedDeclaration === fd.id) {
        return { ok: false, why: "入口の関数が、契約の中から呼ばれている" };
      }
    }
  }
  if (self.length > 0) return { ok: false, why: `この入口から、この契約のコードをもう一度走らせうる呼び出しに届く（${self.join("、")}）` };
  return { ok: true, ifs: io.map((x, j) => ({ o: x, f: jf[j]! })) };
}

export function closeBranch(sources: Map<string, string>, ast: Map<string, N>, st: N, keep: BranchKeep): Map<string, string> {
  const unitOfIdx = new Map<number, string>();
  for (const [u, a] of ast) unitOfIdx.set(rng(String(a.src)).f, u);
  const unit = unitOfIdx.get(rng(String(st.src)).f);
  if (unit === undefined || !sources.has(unit)) throw new Error("if 文のあるユニットが見つからない");
  const buf = Buffer.from(sources.get(unit)!, "utf8");
  const body = (n: N): { s: number; e: number } => {
    const r = rng(String(n.src));
    if (n.nodeType === "Block" || buf[r.e - 1] === 0x3b || buf[r.e - 1] === 0x7d) return r;
    let i = r.e;
    while (i < buf.length && (buf[i] === 0x20 || buf[i] === 0x09 || buf[i] === 0x0a || buf[i] === 0x0d)) i++;
    return buf[i] === 0x3b ? { s: r.s, e: i + 1 } : r;
  };
  const REV = "{ revert(); }";
  const edits: Edit[] = [];
  const t = body(st.trueBody);
  if (keep === "else") edits.push({ s: t.s, e: t.e, t: REV });
  else if (st.falseBody) {
    const fb = body(st.falseBody);
    edits.push({ s: fb.s, e: fb.e, t: REV });
  } else if (st.trueBody.nodeType === "Block") edits.push({ s: t.e, e: t.e, t: ` else ${REV}` });
  else {
    edits.push({ s: t.s, e: t.s, t: "{ " });
    edits.push({ s: t.e, e: t.e, t: ` } else ${REV}` });
  }
  const out = new Map<string, string>();
  for (const [u, text] of sources) out.set(u, u === unit ? apply(buf, edits, "utf8") : text);
  return out;
}

export interface BranchCasePair {
  keep: BranchKeep;
  orig: { sources: Map<string, string>; bin: PairBin };
  fixed: { sources: Map<string, string>; bin: PairBin };
  same: boolean;
}

export type BranchPairs = { ok: true; j: number; cases: [BranchCasePair, BranchCasePair] } | { ok: false; why: string };

export function branchPairs(o: BranchSide, f: BranchSide, cO: Compiled, cF: Compiled, contract: string, ifs: { o: N; f: N }[]): BranchPairs {
  let compileWhy: string | null = null;
  let compiled = 0;
  for (let j = 0; j < ifs.length; j++) {
    const { o: so, f: sf } = ifs[j]!;
    const keeps: BranchKeep[] = ["then", "else"];
    const po = keeps.map((k) => closeBranch(o.sources, o.ast, so, k));
    const pf = keeps.map((k) => closeBranch(f.sources, f.ast, sf, k));
    const bo = compilePairs(cO, po, contract);
    const bf = compilePairs(cF, pf, contract);
    const bad = [...bo, ...bf].find((b) => b.error || !b.runtime);
    if (bad) {
      compileWhy ??= (bad.error ?? "バイトコードが無い").split("\n")[0]!.replace(/^\S+:\d+:\d+:\s*/, "").slice(0, 300);
      continue;
    }
    compiled++;
    const cases = keeps.map((keep, i) => ({
      keep,
      orig: { sources: po[i]!, bin: bo[i]! },
      fixed: { sources: pf[i]!, bin: bf[i]! },
      same: stripMeta(bo[i]!.runtime) === stripMeta(bf[i]!.runtime),
    })) as [BranchCasePair, BranchCasePair];
    if (cases[0].same !== cases[1].same) return { ok: true, j, cases };
  }
  if (compiled === 0 && compileWhy) return { ok: false, why: `if 文の枝を閉じたソースがコンパイルできない（${compileWhy}）` };
  return { ok: false, why: "入口の関数の if 文で 2 つの場合に分けても、元と修正後のバイトコードが同じになる場合が無い" };
}

export function ifAt(orig: Compiled, contract: string, key: EntryKey, j: number, count: number): string | null {
  try {
    const S = loopSide(orig, contract, key);
    if (!S) return null;
    const xs = directIfs(S.entry);
    if (xs.length !== count || !xs[j]) return null;
    const at = lineOf(S, xs[j]!);
    return `${at.unit}:${at.line}`;
  } catch {
    return null;
  }
}
