import type { Compiled } from "../frontend/solc.ts";
import { apply, index, kindOf, rng, sigOf, type Edit, type Info, type N } from "./pairs.ts";

export interface Attached {
  sources: Map<string, string>;
  fns: string[];
  abstract: string[];
}

function contractOf(I: Info, key: string): N | null {
  const i = key.lastIndexOf(":");
  const unit = key.slice(0, i), name = key.slice(i + 1);
  const u = I.units.find((x) => x.name === unit);
  return ((u?.ast.nodes as N[] | undefined) ?? []).find((n) => n.nodeType === "ContractDefinition" && n.name === name) ?? null;
}
const linOf = (I: Info, cd: N): N[] => ((cd.linearizedBaseContracts ?? []) as number[]).map((id) => I.byId.get(id)!).filter(Boolean);
const fnKey = (m: N) => (kindOf(m) === "function" ? sigOf(m) : kindOf(m));
const unitOf = (I: Info, n: N) => I.units.find((u) => u.idx === rng(String(n.src)).f) ?? null;

export function attachBodies(c: Compiled, contracts: readonly string[]): Attached {
  const I = index(c);
  const edits = new Map<string, Edit[]>();
  const fns: { at: [string, number]; name: string }[] = [];
  const abstract: string[] = [];
  const done = new Set<number>();
  const add = (unit: string, e: Edit) => edits.set(unit, [...(edits.get(unit) ?? []), e]);
  for (const key of contracts) {
    const cd = contractOf(I, key);
    if (!cd) continue;
    for (const b of linOf(I, cd)) {
      if (b.contractKind !== "contract") continue;
      const u = unitOf(I, b);
      if (!u) continue;
      for (const m of b.nodes as N[]) {
        if (m.nodeType !== "FunctionDefinition" || m.implemented !== false || done.has(m.id)) continue;
        done.add(m.id);
        const { e } = rng(String(m.src));
        if (u.text[e - 1] !== 0x3b) continue;
        add(u.name, { s: e - 1, e, t: " {}" });
        fns.push({ at: [u.name, e], name: `${b.name}.${fnKey(m)}` });
      }
    }
    if (cd.abstract === true && !abstract.includes(String(cd.name))) {
      const u = unitOf(I, cd);
      const { s } = rng(String(cd.src));
      const m = u ? /^abstract\s+/.exec(u.text.subarray(s, s + 64).toString("latin1")) : null;
      if (u && m) {
        add(u.name, { s, e: s + m[0].length, t: "" });
        abstract.push(String(cd.name));
      }
    }
  }
  const sources = new Map<string, string>();
  for (const u of I.units) sources.set(u.name, edits.has(u.name) ? apply(u.text, edits.get(u.name)!, "utf8") : u.text.toString("utf8"));
  fns.sort((a, b) => a.at[0].localeCompare(b.at[0]) || a.at[1] - b.at[1]);
  return { sources, fns: fns.map((x) => x.name), abstract };
}

export function liveBodies(c: Compiled, contract: string, fns: readonly string[]): Map<number, { fn: string; label: string }> {
  const out = new Map<number, { fn: string; label: string }>();
  if (fns.length === 0) return out;
  const I = index(c);
  const cd = contractOf(I, contract);
  if (!cd) return out;
  const want = new Set(fns);
  const seen = new Set<string>();
  for (const b of linOf(I, cd)) {
    for (const m of b.nodes as N[]) {
      if (m.nodeType !== "FunctionDefinition") continue;
      const k = fnKey(m);
      if (seen.has(k)) continue;
      seen.add(k);
      if (!want.has(`${b.name}.${k}`)) continue;
      const u = unitOf(I, m);
      const line = u ? u.text.subarray(0, rng(String(m.src)).s).toString("utf8").split("\n").length : 0;
      out.set(m.id, { fn: `${b.name}.${k}`, label: `\`${m.name || kindOf(m)}\`（${u?.name ?? "?"}:${line}）` });
    }
  }
  return out;
}

export function bodylessWhy(c: Compiled, contract: string): string {
  const I = index(c);
  const cd = contractOf(I, contract);
  if (!cd) return "契約が見つからない";
  if (cd.contractKind !== "contract") return `${cd.contractKind} は配置されない`;
  const seen = new Set<string>();
  const left: string[] = [];
  for (const b of linOf(I, cd)) {
    for (const m of b.nodes as N[]) {
      if (m.nodeType === "ModifierDefinition" && !m.body) left.push(`契約 \`${b.name}\` の modifier \`${m.name}\``);
      if (m.nodeType !== "FunctionDefinition") continue;
      const k = fnKey(m);
      if (seen.has(k)) continue;
      seen.add(k);
      if (m.implemented === false) left.push(`${b.contractKind === "interface" ? "interface" : "契約"} \`${b.name}\` の \`${m.name || kindOf(m)}\``);
    }
  }
  if (left.length > 0) return `${left.join("、")} に本体が無い（interface の宣言には本体を付けない）`;
  const ctor = (cd.nodes as N[]).find((m) => m.nodeType === "FunctionDefinition" && kindOf(m) === "constructor");
  if (ctor?.visibility === "internal") return "コンストラクタが internal";
  if (cd.abstract === true) return "abstract と書いてある";
  return "バイトコードが無い（理由が分からない）";
}
