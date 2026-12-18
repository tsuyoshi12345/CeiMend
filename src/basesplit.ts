import type { SolNode } from "./frontend/solc_ast.ts";
import { child, isNode, nodesOf, str, walk } from "./frontend/solc_ast.ts";
import type { IrNode, IrUnit } from "./ir/types.ts";
import { summarize, summaryAt } from "./ir/summary.ts";
import { TMP } from "./repair/sites.ts";
import type { BaseSplitEdit } from "./emit/inline_ast.ts";
import { refuse } from "./t1.ts";

const stmtsOf = (block: unknown): SolNode[] => (isNode(block) && Array.isArray(block.statements) ? (block.statements as unknown[]).filter(isNode) : []);
const tid = (n: SolNode | null | undefined): string => String((n?.typeDescriptions as { typeIdentifier?: string } | undefined)?.typeIdentifier ?? "");
export const isRefDecl = (n: SolNode) => /^t_(struct|array|string|bytes_|mapping)/.test(tid(n));

export interface BaseSplitCtx {
  unit: IrUnit;
  file: string;
  byId: Map<number, SolNode>;
  parent: Map<number, SolNode>;
  contracts: SolNode[];
  fileOf: (n: SolNode) => string;
  lineOf: (n: SolNode) => number;
}

export function planBaseSplit(ctx: BaseSplitCtx, C: SolNode, stmt: SolNode, head: string): BaseSplitEdit | null {
  const call = child(stmt, "expression");
  const ma = call?.nodeType === "FunctionCall" ? child(call, "expression") : null;
  const h = ma && typeof ma.referencedDeclaration === "number" ? ctx.byId.get(ma.referencedDeclaration) : undefined;
  const at = `\`super.${ma ? str(ma, "memberName") : "?"}(…)\`（${ctx.file}:${ctx.lineOf(stmt)}）`;
  if (h?.nodeType !== "FunctionDefinition") return refuse(`${head}の本体の ${at}が、関数を呼んでいない`);
  const B = ctx.parent.get(h.id);
  const hName = str(h, "name");
  if (B?.nodeType !== "ContractDefinition") return refuse(`${head}の本体の ${at}が呼ぶ \`${hName}\` が、契約の関数でない`);
  const hAt = `基底の関数 \`${str(B, "name")}.${hName}\`（${ctx.fileOf(h)}:${ctx.fileOf(h) === ctx.file ? ctx.lineOf(h) : "?"}）`;
  const no = (why: string) => refuse(`${head}の本体の ${at}を分けられない: ${hAt}${why}`);

  const hIr = ctx.unit.functions.find((x) => x.name === `<super ${str(B, "name")}.${hName}>`);
  if (!hIr) return no("の解析（呼び先の写し）が見つからない");
  const sums = summarize(ctx.unit);
  const interacts = (n: IrNode) => n.roles.has("Interaction") || (n.kind === "CALL" && ["q1", "q2"].includes(summaryAt(sums, n)?.delta.q0 ?? "q0"));
  if (!hIr.nodes.some(interacts)) return null;

  const hBody = child(h, "body");
  if (!hBody) return no("に本体が無い");
  if (ctx.fileOf(B) !== ctx.file) return no("を書いた契約が、呼び出し元と別のファイルにある（足す関数を同じファイルに書けない）");
  if (nodesOf(h, "modifiers").length > 0) return no("に modifier が付いている");
  if (nodesOf(child(h, "returnParameters") ?? {}, "parameters").length > 0) return no("が値を返す");
  const hs = stmtsOf(hBody);
  let bad: string | null = null;
  walk(hBody, (n) => {
    if (bad) return;
    if (n.nodeType === "InlineAssembly") bad = "にインラインアセンブリがある";
    else if (n.nodeType === "Return" && !(n === hs.at(-1) && !isNode(n.expression))) bad = `が途中で return する（${ctx.file}:${ctx.lineOf(n)}）`;
  });
  if (bad) return no(bad);
  const sig = (x: SolNode) => `${str(x, "name")}(${nodesOf(child(x, "parameters") ?? {}, "parameters").map(tid).join(",")})`;
  const mine = sig(h);
  for (const D of ctx.contracts) {
    const lin = Array.isArray(D.linearizedBaseContracts) ? (D.linearizedBaseContracts as number[]) : [];
    const i = lin.indexOf(C.id);
    if (i < 0) continue;
    const K = lin.slice(i + 1).map((id) => ctx.byId.get(id)).find((k) => k && nodesOf(k, "nodes").some((m) => m.nodeType === "FunctionDefinition" && sig(m) === mine && isNode(m.body)));
    if (K?.id !== B.id) {
      return no(`と、契約 \`${str(D, "name")}\` の継承の並びで \`super.${hName}\` が実際に呼ぶ関数${K ? `（\`${str(K, "name")}.${hName}\`）` : ""}が違う（分けた関数は \`${str(B, "name")}\` のものに決まる）`);
    }
  }

  const topOf = (astId: number): number => {
    let x: SolNode | undefined = ctx.byId.get(astId);
    while (x && !hs.includes(x)) x = ctx.parent.get(x.id);
    return x ? hs.indexOf(x) : -1;
  };
  const byIr = new Map(hIr.nodes.map((n) => [n.id, n]));
  const srcOf = (n: IrNode): number | null => {
    if (n.src && n.src.astId >= 0) return n.src.astId;
    const base = byIr.get(n.id.replace(TMP, ""));
    return base?.src && base.src.astId >= 0 ? base.src.astId : null;
  };
  let cut = Infinity;
  for (const n of hIr.nodes) {
    if (!interacts(n)) continue;
    const id = srcOf(n);
    const k = id === null ? -1 : topOf(id);
    if (k < 0) return no("の外部呼び出しが、本体のどの文にあるか分からない");
    cut = Math.min(cut, k);
  }
  if (!Number.isFinite(cut) || cut === 0) return no("の最初の文が外部呼び出しを持つ（書き込みの部分が無い）");

  const used = new Set<number>();
  for (const s of hs.slice(cut)) walk(s, (n) => void (typeof n.referencedDeclaration === "number" && used.add(n.referencedDeclaration)));
  const pass: BaseSplitEdit["pass"] = [];
  for (const s of hs.slice(0, cut)) {
    if (s.nodeType !== "VariableDeclarationStatement") continue;
    const ds = nodesOf(s, "declarations");
    const hit = ds.filter((d) => used.has(d.id));
    if (hit.length === 0) continue;
    if (ds.length !== 1) return no(`の、組で宣言した局所変数（${ctx.file}:${ctx.lineOf(s)}）を、外部呼び出しの後ろで使う`);
    const d = hit[0]!;
    if (isRefDecl(d)) return no(`の局所変数 \`${str(d, "name")}\`（${ctx.file}:${ctx.lineOf(d)}）が参照型（struct・配列・bytes・string）で、外部呼び出しの後ろで使う（分けると別名の局所変数になる）`);
    pass.push({ decl: d.id, name: str(d, "name") });
  }
  const args = nodesOf(child(h, "parameters") ?? {}, "parameters").map((q) => ({ param: q.id, name: str(q, "name") || "__ceiArg" }));
  return { stmtId: stmt.id, fnId: h.id, contractId: B.id, cut, pass, args, effects: `__ceiSplit_${hName}_effects`, send: `__ceiSplit_${hName}_send` };
}
