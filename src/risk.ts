import type { D1Result } from "./d1.ts";
import type { FnMeta } from "./frontend/to_surface.ts";
import { footprints } from "./ir/summary.ts";
import type { Cause } from "./ir/summary.ts";
import type { IrFunction, IrNode, IrUnit, NodeId } from "./ir/types.ts";
import type { MoveOutcome, Verdict } from "./move.ts";
import type { ContractAnalysis, FileAnalysis } from "./pipeline.ts";

const REPAIRED: Verdict[] = ["T0", "T1", "T2", "T3", "T4", "T5", "T6", "T7", "T8", "T9", "T10"];

const CTOR_FNS = (name: string) => name === "constructor" || name === "<create>" || name.startsWith("<ctor ");

const GUARD = /nonreentrant|noreentran|reentrancyguard|^lock$|^locked$|mutex/i;

export type TargetKind = "attacker" | "replaceable" | "fixed" | "self" | "constant" | "created" | "unknown";

export interface RiskSite {
  in?: string;
  fn: string;
  node: NodeId;
  line: number | null;
  call: string;
  target: { kind: TargetKind; text: string };
  gas: "2300" | "all";
}

export interface RiskReport {
  kind: "constructor" | "function";
  verdict: Verdict;
  sites: RiskSite[];
  guard: string[];
  effectVars: string[];
  items: { item: string; value: string }[];
}

export function unitOfContract(u: IrUnit, contract: string | undefined): IrUnit | undefined {
  if (contract === undefined) return u;
  for (const cr of u.creations?.values() ?? []) {
    if (cr.contract === contract) return cr.unit;
    const v = unitOfContract(cr.unit, contract);
    if (v) return v;
  }
  for (const l of u.libs?.values() ?? []) {
    if (l.contract === contract) return l.unit;
    const v = unitOfContract(l.unit, contract);
    if (v) return v;
  }
  return undefined;
}

const deepest = (c: Cause): Cause => (c.via ? deepest(c.via) : c);

function resolve(unit: IrUnit, fn: IrFunction, r: D1Result, id: NodeId): { in?: string; fn: IrFunction; node: IrNode } | null {
  const g = r.model.K.gadgets?.[id];
  if (g?.cause) {
    const c = deepest(g.cause);
    const u = unitOfContract(unit, c.in);
    const f = u?.functions.find((x) => x.name === c.fn);
    const n = f?.nodes.find((x) => x.id === c.node);
    return f && n ? { ...(c.in ? { in: c.in } : {}), fn: f, node: n } : null;
  }
  const site = g?.site ?? id;
  const n = fn.nodes.find((x) => x.id === site);
  return n ? { fn, node: n } : null;
}

const callText = (n: IrNode) => (n.callee?.name ?? n.code).replace(/\{[^}]*\}/g, "");

function targetOf(text: string, fn: IrFunction, unit: IrUnit): RiskSite["target"] {
  if (text.startsWith("new ")) return { kind: "created", text: `${text.slice(4)} の生成コード` };
  const cut = text.lastIndexOf(".");
  const recv = cut > 0 ? text.slice(0, cut) : text;
  if (recv === "msg.sender" || recv === "tx.origin") return { kind: "attacker", text: `${recv}（攻撃者が選べる）` };
  if (recv === "this") return { kind: "self", text: "this（自分自身）" };
  if (/^0x[0-9a-fA-F]+$/.test(recv)) return { kind: "constant", text: `定数アドレス ${recv}（選べない）` };
  if (fn.params.includes(recv)) return { kind: "attacker", text: `引数 ${recv}（攻撃者が選べる）` };
  const root = /^[A-Za-z_$][\w$]*/.exec(recv)?.[0] ?? recv;
  const writers = unit.functions.filter(
    (f) => !CTOR_FNS(f.name) && f.nodes.some((n) => n.writes.some((p) => p.space === "storage" && (p.base === root || p.base === "*"))),
  );
  const isState = unit.functions.some((f) => f.nodes.some((n) => [...n.reads, ...n.writes].some((p) => p.space === "storage" && p.base === root)));
  if (isState) {
    const what = root === recv ? `状態変数 ${recv}` : `状態変数 ${root} の中の ${recv}`;
    return writers.length > 0
      ? { kind: "replaceable", text: `${what}（${writers.map((f) => f.name).join(", ")} で書き換えられる。攻撃者が選べる）` }
      : { kind: "fixed", text: `${what}（constructor でだけ書く。選べない）` };
  }
  return { kind: "unknown", text: `${recv}（出所を追っていない。攻撃者が選べるとみなす）` };
}

const gasOf = (text: string): RiskSite["gas"] => (/\.(send|transfer)$/.test(text) ? "2300" : "all");

function reachable(unit: IrUnit, fn: IrFunction): IrFunction[] {
  const byName = new Map(unit.functions.map((f) => [f.name, f]));
  const out = new Map([[fn.name, fn]]);
  const work = [fn];
  while (work.length > 0) {
    for (const n of work.pop()!.nodes) {
      const c = n.callee && !n.roles.has("Interaction") ? byName.get(n.callee.name) : undefined;
      if (c && !out.has(c.name)) {
        out.set(c.name, c);
        work.push(c);
      }
    }
  }
  return [...out.values()];
}

export function riskOf(
  a: FileAnalysis,
  c: ContractAnalysis,
  fn: IrFunction,
  meta: FnMeta | undefined,
  r: D1Result | undefined,
  o: MoveOutcome | undefined,
): RiskReport | null {
  if (!r?.violation || !o || REPAIRED.includes(o.verdict)) return null;
  const unit = c.unit;
  const ctor = meta?.kind === "constructor";
  const lineIn = (f: IrFunction, n: IrNode): number | null => {
    for (let k: string | null = n.id; k; ) {
      const m = f.nodes.find((x) => x.id === k);
      if (m?.src && m.src.astId >= 0) return a.locate(m.src.astId)?.line ?? null;
      const cut = k.lastIndexOf("$");
      k = cut > 0 ? k.slice(0, cut) : null;
    }
    return null;
  };
  const lineOf = (n: IrNode) => lineIn(fn, n);

  const sites: RiskSite[] = [];
  const K = r.model.K;
  for (const s of K.states) {
    if (!(K.label[s] ?? []).includes("Interaction")) continue;
    const x = resolve(unit, fn, r, s);
    if (!x || sites.some((y) => y.in === x.in && y.fn === x.fn.name && y.node === x.node.id)) continue;
    const call = callText(x.node);
    const u = unitOfContract(unit, x.in) ?? unit;
    sites.push({
      ...(x.in ? { in: x.in } : {}),
      fn: x.fn.name,
      node: x.node.id,
      line: lineIn(x.fn, x.node),
      call,
      target: targetOf(call, x.fn, u),
      gas: gasOf(call),
    });
  }

  const sj = o.residual?.sj ?? r.nusmv?.sj ?? null;
  const e = sj ? resolve(unit, fn, r, sj) : null;
  const effectVars = [...new Set((e?.node.writes ?? []).filter((p) => p.space === "storage").map((p) => p.base))];
  const touches = (bases: string[]) => bases.some((b) => b === "*" || effectVars.includes("*") || effectVars.includes(b));

  const entries: string[] = [];
  const views: string[] = [];
  if (!ctor) {
    const fps = footprints(unit);
    for (const f of unit.functions) {
      const m = c.front.fns.find((x) => x.name === f.name);
      if (!m || m.kind === "constructor") continue;
      if (!["public", "external"].includes(m.visibility) && m.kind === "function") continue;
      const fp = fps.byFn.get(f.name);
      const reads = fp ? (fp.top ? ["*"] : fp.reads.filter((p) => p.space === "storage").map((p) => p.base)) : [];
      if (!touches(reads)) continue;
      (["view", "pure"].includes(m.stateMutability) ? views : entries).push(f.name);
    }
    for (const v of c.front.publicVars) if (touches([v])) views.push(`${v}()（public getter）`);
  }

  const guard = ctor ? [] : (meta?.modifiers ?? []).filter((m) => GUARD.test(m));

  const dg = reachable(unit, fn).flatMap((f) => f.nodes.filter((n) => /\.(delegatecall|callcode)$/.test(callText(n))).map((n) => lineIn(f, n)));
  const dgSites = [...dg, ...sites.filter((s) => /\.(delegatecall|callcode)$/.test(s.call)).map((s) => s.line)];
  const lines = (xs: (number | null)[]) => [...new Set(xs.filter((x): x is number => x !== null))].map((x) => `行${x}`).join(", ");

  const propagates = sites.filter((s) => !/\.(call|send|delegatecall|callcode)$/.test(s.call));
  const requireOk = (fn.failEdges ?? []).some((f) => fn.succ[f.from]?.[f.idx] === fn.revert);

  const siteText = (s: RiskSite) => `${s.line !== null ? `行${s.line} ` : ""}${s.in ? `${s.in}.` : ""}${s.call}`;
  const items: RiskReport["items"] = [];
  if (ctor) {
    items.push({ item: "自己再入", value: "成り立たない（構築中のアドレスにはまだコードが無く、呼び返しは何も実行しない）" });
  } else {
    items.push({ item: "自己再入", value: "成り立ちうる（下の 3 点で重みを付ける）" });
    items.push({ item: "└ 呼び先の決まり方", value: sites.map((s) => `${siteText(s)}: ${s.target.text}`).join(" / ") || "—" });
    items.push({ item: "└ 呼び先に渡る gas", value: sites.map((s) => `${siteText(s)}: ${s.gas === "2300" ? "2300 gas（再入しにくい。ガス表に相対的）" : "残りの gas をすべて渡す"}`).join(" / ") || "—" });
    items.push({ item: "└ 再入ガード", value: guard.length > 0 ? `あり（modifier ${guard.join(", ")}。名前で判定）` : "なし（名前で判定）" });
  }
  items.push({
    item: "再入で狙える入口",
    value: ctor ? "無い（構築が終わるまで関数が存在しない）" : entries.length > 0 ? `${entries.join(", ")}（${effectVars.join(", ") || "?"} を読む）` : `無い（${effectVars.join(", ") || "?"} を読む外部関数が無い）`,
  });
  items.push({
    item: "読み取り専用の再入",
    value: ctor ? "無い（getter がまだ無い）" : views.length > 0 ? `起こりうる: ${views.join(", ")}` : "無い（Effect の対象を返す view・getter が無い）",
  });
  items.push({ item: "作成者（new した側）への再入", value: ctor ? "作成者側の関数の判定に委ねる" : "—" });
  items.push({
    item: "delegatecall",
    value: dgSites.length > 0 ? `あり（${lines(dgSites)}）。呼び先のコードがこの契約の storage を書ける。要確認` : "なし",
  });
  items.push({
    item: "サービス妨害",
    value: ctor
      ? "起こりうる（呼び先の revert で生成全体が取り消される）"
      : propagates.length > 0
        ? `起こりうる（呼び出しの失敗が revert として伝わる: ${propagates.map(siteText).join(", ")}）`
        : requireOk
          ? "起こりうる（呼び出しの失敗で revert する形）"
          : "起こりにくい（呼び出しの失敗で revert しない）",
  });
  items.push({ item: "第三者への攻撃", value: "範囲外（呼び先が別の契約を攻撃しても、それは相手側の CEI の問題）" });
  items.push({
    item: "外から見える中間状態",
    value: ctor ? "残高だけ（構築中は storage を読む命令も getter も無い）" : `公開されている状態すべて${c.front.publicVars.length > 0 ? `（public: ${c.front.publicVars.join(", ")}）` : ""}`,
  });

  return { kind: ctor ? "constructor" : "function", verdict: o.verdict, sites, guard, effectVars, items };
}
