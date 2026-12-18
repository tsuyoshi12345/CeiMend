import type { KripkeLike } from "../pipeline.ts";

export class SmvError extends Error {}

export const SMV_KEYWORDS = new Set([
  "MODULE", "VAR", "IVAR", "FROZENVAR", "DEFINE", "CONSTANTS", "ASSIGN", "TRANS", "INIT",
  "INVAR", "SPEC", "CTLSPEC", "LTLSPEC", "INVARSPEC", "COMPUTE", "PSLSPEC", "FAIRNESS",
  "JUSTICE", "COMPASSION", "ISA", "MIRROR", "PRED", "PREDICATES",
  "process", "array", "of", "boolean", "integer", "real", "word", "signed", "unsigned",
  "case", "esac", "init", "next", "self", "mod", "in", "union", "xor", "xnor",
  "abs", "max", "min", "bool", "toint", "count", "swconst", "uwconst", "sizeof",
  "extend", "resize", "READ", "WRITE", "CONSTARRAY",
]);

const SMV_RESERVED_CONSTS = new Set(["TRUE", "FALSE"]);

const SMV_ID_OK = /^[A-Za-z_][A-Za-z0-9_$#-]*$/;

export interface Mangler {
  to(id: string): string;
  from(name: string): string;
  changed(): [string, string][];
}

export function mangler(): Mangler {
  const fwd = new Map<string, string>();
  const rev = new Map<string, string>();

  const to = (id: string): string => {
    const hit = fwd.get(id);
    if (hit) return hit;
    let n = id.replace(/[^A-Za-z0-9_$#-]/g, "_");
    if (!/^[A-Za-z_]/.test(n)) n = `n_${n}`;
    if (SMV_KEYWORDS.has(n) || SMV_RESERVED_CONSTS.has(n)) n = `n_${n}`;
    if (!SMV_ID_OK.test(n)) n = `n_${n.replace(/[^A-Za-z0-9_$#-]/g, "_")}`;
    let cand = n;
    for (let k = 2; rev.has(cand); k++) cand = `${n}__${k}`;
    fwd.set(id, cand);
    rev.set(cand, id);
    return cand;
  };

  return {
    to,
    from: (name) => rev.get(name) ?? name,
    changed: () => [...fwd].filter(([a, b]) => a !== b),
  };
}

export const VIOL_SMV = "EF (Interaction & EX EF Effect)";

export const COMPL_SMV = "AG (Interaction -> AX AG !Effect)";

export const ATOMS = ["Effect", "Interaction"] as const;

export function assertTotal(K: KripkeLike): void {
  const states = new Set(K.states);
  if (!states.has(K.init)) throw new SmvError(`${K.name}: 初期状態 ${K.init} が状態集合に無い`);
  for (const s of K.states) {
    const ss = K.succ[s] ?? [];
    if (ss.length === 0) {
      throw new SmvError(`${K.name}: ${s} に後続が無い（全域でない。終端の自己ループは toKripke が張る）`);
    }
    for (const t of ss) if (!states.has(t)) throw new SmvError(`${K.name}: 辺 ${s} → ${t} の行き先が状態集合に無い`);
  }
}

function defineOf(K: KripkeLike, m: Mangler, p: string): string {
  const ns = K.states.filter((s) => (K.label[s] ?? []).includes(p)).map(m.to);
  return ns.length === 0 ? `  ${p} := FALSE;` : `  ${p} := pc in { ${ns.join(", ")} };`;
}

export function d1Specs(K: KripkeLike, m: Mangler): { viol: string; compl: string } {
  const cs = K.calls ?? [];
  if (cs.length === 0) return { viol: VIOL_SMV, compl: COMPL_SMV };
  const sites = `pc in { ${cs.map((c) => m.to(c.site)).join(", ")} }`;
  const until = (c: { site: string; fail: string }) =>
    `E [ !${c.fail} U (Effect | (pc = ${m.to(c.site)} & EX EF Effect)) ]`;
  return {
    viol: [
      `EF ((Interaction & !(${sites})) & EX EF Effect)`,
      ...cs.map((c) => `EF (pc = ${m.to(c.site)} & EX ${until(c)})`),
    ].join(" | "),
    compl: [
      `AG ((Interaction & !(${sites})) -> AX AG !Effect)`,
      ...cs.map((c) => `AG (pc = ${m.to(c.site)} -> AX !${until(c)})`),
    ].join(" & "),
  };
}

export function encodeL1(K: KripkeLike, m: Mangler = mangler()): string {
  assertTotal(K);
  const names = K.states.map(m.to);
  const cases = K.states.map((s) => {
    const ss = [...new Set(K.succ[s]!)].map(m.to);
    const rhs = ss.length === 1 ? ss[0]! : `{ ${ss.join(", ")} }`;
    return `    pc = ${m.to(s)} : ${rhs};`;
  });
  const { viol, compl } = d1Specs(K, m);
  const failDefs = (K.calls ?? []).map((c) => defineOf(K, m, c.fail));
  return [
    "-- ============================================================",
    `-- ${K.name}  [L1 pc列挙 + ASSIGN]`,
    "--   状態 = CFG の頂点、遷移 = next(pc) の case",
    "--   生成: node ceimend.ts --format smv（手で編集しない）",
    "-- ============================================================",
    "",
    "MODULE main",
    "VAR",
    `  pc : { ${names.join(", ")} };`,
    "",
    "ASSIGN",
    `  init(pc) := ${m.to(K.init)};`,
    "  next(pc) := case",
    ...cases,
    "  esac;",
    "",
    "DEFINE",
    ...ATOMS.map((p) => defineOf(K, m, p)),
    ...(failDefs.length > 0 ? ["  -- 失敗枝のダミー状態（exempt。呼び出しごと）", ...failDefs] : []),
    "",
    "-- 違反。NuSMV は偽の spec にだけ反例を出すので否定を検査する",
    `CTLSPEC !(${viol})`,
    "-- 遵守",
    `CTLSPEC ${compl}`,
    "",
  ].join("\n");
}

export function backMap(
  trace: string[],
  m: Mangler,
  K: KripkeLike,
): { path: string[]; si: string | null; sj: string | null } {
  const path = trace.map(m.from);
  const failOf = new Map((K.calls ?? []).map((c) => [c.site, c.fail]));
  const has = (s: string, p: string) => (K.label[s] ?? []).includes(p);
  for (let i = 0; i < path.length; i++) {
    const si = path[i]!;
    if (!has(si, "Interaction")) continue;
    const fail = failOf.get(si);
    let again = false;
    for (let j = i + 1; j < path.length; j++) {
      const s = path[j]!;
      if (has(s, "Effect")) return { path, si, sj: s };
      if (fail === undefined || again) continue;
      if (s === si) again = true;
      else if (has(s, fail)) break;
    }
  }
  return { path, si: null, sj: null };
}
