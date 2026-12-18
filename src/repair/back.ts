import type { Step } from "./types.ts";

export type BackCond = "B1" | "B2" | "B3" | "B4";

export const BACK_NAMES: Record<BackCond, string> = {
  B1: "回す先がある",
  B2: "外部呼び出しの結果を使わない",
  B3: "順を入れ替えてよい",
  B4: "元の値で渡せる",
};

export const backLabel = (c: BackCond): string => `条件 ${c}（${BACK_NAMES[c]}）`;
export const backNo = (c: BackCond | null, why: string): string => (c ? `${backLabel(c)}が揃わない — ${why}` : why);
export const backOk = (c: BackCond, text: string): string => `${backLabel(c)}: ${text}`;

export interface BackNo {
  cond: BackCond | null;
  why: string;
}
export const backFail = (cond: BackCond | null, why: string): BackNo => ({ cond, why });
export const isBackNo = (x: unknown): x is BackNo => typeof x === "object" && x !== null && "why" in x && "cond" in x && !("stmtId" in x);

export interface BackCheck {
  line: number | null;
  form: "基本" | "広げた形" | "呼び先を分ける形" | "送金";
  ok: boolean;
  failed: BackCond | null;
  conds: { cond: BackCond; text: string }[];
  pre: Step["rule"][];
  refused: Step["rule"] | null;
}
