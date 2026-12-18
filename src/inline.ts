import type { SolNode } from "./frontend/solc_ast.ts";
import { child, isNode, nodesOf, parseSrc, str, typeString, walk } from "./frontend/solc_ast.ts";
import type { IrFunction, IrNode } from "./ir/types.ts";
import { callGraph, sccs, summarize, summaryAt } from "./ir/summary.ts";
import type { BaseSplitEdit, IfSplitEdit, InlineCall, InlineEdit, InlineMod } from "./emit/inline_ast.ts";
import { analyzeCompiled } from "./pipeline.ts";
import type { ContractAnalysis, FileAnalysis } from "./pipeline.ts";
import { planFrom, violationOf } from "./move.ts";
import type { MoveOptions, MoveOutcome, RoundIr, Verdict } from "./move.ts";
import type { Classes } from "./dep/classify.ts";
import { inlineSources } from "./t4.ts";
import { Refuse, refuse } from "./t1.ts";
import { VERDICT_TEXT } from "./render.ts";
import { TMP } from "./repair/sites.ts";
import { isRefDecl, planBaseSplit } from "./basesplit.ts";

export interface InlineResult {
  ok: boolean;
  reason: string | null;
  callee: string | null;
  call: number | null;
  calls: { callee: string; call: number }[];
  renamed: { from: string; to: string }[];
  baseSplits: { contract: string; fn: string; line: number; effects: string; send: string; pass: string[] }[];
  ifSplits: { line: number; cond: string; hoisted: string[] }[];
  then: Verdict | null;
  checks: string[];
  edit: InlineEdit | null;
  after: MoveOutcome | null;
}

type Progress = Omit<InlineResult, "ok" | "reason" | "edit">;

const DONE: Verdict[] = ["T0", "T1", "T2", "T3"];
const DONE_TEXT: Partial<Record<Verdict, string>> = { T0: "T0", T1: "T1（読みの退避）", T2: "T2（退避・復元）", T3: "T3（前へ出す）" };

export function planInline(a: FileAnalysis, c: ContractAnalysis, ir: RoundIr, classes: Classes, opts: MoveOptions): InlineResult | null {
  const st: Progress = { callee: null, call: null, calls: [], renamed: [], baseSplits: [], ifSplits: [], then: null, checks: [], after: null };
  try {
    const edit = build(a, c, ir, classes, opts, st);
    if (!edit) return null;
    return { ok: true, reason: null, ...st, edit };
  } catch (e) {
    if (!(e instanceof Refuse)) throw e;
    return { ok: false, reason: e.message, ...st, edit: null };
  }
}

const stmtsOf = (block: unknown): SolNode[] => (isNode(block) && Array.isArray(block.statements) ? (block.statements as unknown[]).filter(isNode) : []);
const tid = (n: SolNode | null | undefined): string => String((n?.typeDescriptions as { typeIdentifier?: string } | undefined)?.typeIdentifier ?? "");
const isValueParam = (q: SolNode) => str(q, "storageLocation") === "default" && /^(address( payable)?|bool|u?int\d*|bytes\d+|enum .+|contract .+)$/.test(typeString(q));

interface Target {
  ir: IrNode;
  stmt: SolNode;
  f: SolNode;
  fName: string;
  line: number;
  head: string;
  mods: SolNode[];
  bases: BaseSplitEdit[];
  ifs: IfSplitEdit[];
}

function build(a: FileAnalysis, c: ContractAnalysis, ir: RoundIr, classes: Classes, opts: MoveOptions, st: Progress): InlineEdit | null {
  const fn = ir.fn;

  const byIr = new Map(fn.nodes.map((n) => [n.id, n]));
  const gPairs = classes.pairs.filter((p) => p.use !== "fail" && classes.viaCallee.includes(p.g));
  const gs = [...new Set(gPairs.map((p) => p.g))]
    .map((g) => byIr.get(g))
    .filter((n): n is IrNode => !!n?.callee && !n.callee.unresolved && !!n.src && n.src.astId >= 0);
  if (gs.length === 0) return null;
  const gNode = gs.sort((x, y) => y.src!.start - x.src!.start)[0]!;
  const file = gNode.src!.file;
  const sf = a.compiled.sources.find((s) => s.name === file);
  if (!sf) return null;
  const byId = new Map<number, SolNode>();
  const parent = new Map<number, SolNode>();
  const fileOfId = new Map<number, string>();
  const contracts: SolNode[] = [];
  for (const s of a.compiled.sources) {
    walk(s.ast, (n, p) => {
      byId.set(n.id, n);
      fileOfId.set(n.id, s.name);
      if (p) parent.set(n.id, p);
      if (n.nodeType === "ContractDefinition") contracts.push(n);
    });
  }
  const lineOf = (n: SolNode): number => sf.content.subarray(0, parseSrc(String(n.src)).start).toString("utf8").split("\n").length;
  const callOf = (n: IrNode): { stmt: SolNode; fRef: SolNode; fnDef: SolNode } | null => {
    const stmt = byId.get(n.src!.astId);
    const call = stmt?.nodeType === "ExpressionStatement" ? child(stmt, "expression") : null;
    const fRef = call?.nodeType === "FunctionCall" && str(call, "kind") === "functionCall" ? child(call, "expression") : null;
    if (fRef?.nodeType !== "Identifier" || typeof fRef.referencedDeclaration !== "number") return null;
    let fnDef: SolNode | undefined = stmt;
    while (fnDef && fnDef.nodeType !== "FunctionDefinition") fnDef = parent.get(fnDef.id);
    const body = fnDef ? child(fnDef, "body") : null;
    if (!fnDef || !body || !stmtsOf(body).includes(stmt!)) return null;
    return { stmt: stmt!, fRef, fnDef };
  };
  const gc = callOf(gNode);
  if (!gc) return null;
  const fnDef = gc.fnDef;
  const myContract = parent.get(fnDef.id)!;
  const body = child(fnDef, "body")!;
  const es = [...new Set(gPairs.filter((p) => p.g === gNode.id && classes.viaCallee.includes(p.e)).map((p) => p.e))]
    .map((e) => byIr.get(e))
    .filter((n): n is IrNode => !!n?.callee && !n.callee.unresolved && !!n.src && n.src.astId >= 0 && n.src.file === file && n.src.start > gNode.src!.start)
    .map((n) => ({ n, c: callOf(n) }))
    .filter((x) => x.c && x.c.fnDef === fnDef && x.c.stmt !== gc.stmt)
    .sort((x, y) => x.n.src!.start - y.n.src!.start);
  const eTargets = es.length > 0 ? [es[0]!] : [];

  const v = a.compiled.solc.version;
  const cg = callGraph(ir.unit);
  const sums = summarize(ir.unit);
  const interacts = (n: IrNode) => n.roles.has("Interaction") || (n.kind === "CALL" && ["q1", "q2"].includes(summaryAt(sums, n)?.delta.q0 ?? "q0"));
  const check = (n: IrNode, cc: { stmt: SolNode; fRef: SolNode }, isG: boolean): Target | null => {
    const f = byId.get(cc.fRef.referencedDeclaration as number);
    if (f?.nodeType !== "FunctionDefinition" || f === fnDef) return null;
    const fName = str(f, "name");
    const fFile = fileOfId.get(f.id) ?? file;
    const fAt = `\`${fName}\`（${fFile}:${fFile === file ? lineOf(f) : "?"}）`;
    const line = lineOf(cc.stmt);
    const head = `呼び出し \`${fName}(…)\`（${file}:${line}）を書き写せない: 呼び先 ${fAt}`;
    const fContract = parent.get(f.id);
    if (fContract?.nodeType !== "ContractDefinition" || fContract !== myContract) refuse(`${head}が、呼び出し元と別の契約に定義されている（呼び先の契約の private の状態変数・関数が、呼び出し元から見えないことがある）`);
    const kind = str(f, "kind");
    if (kind && kind !== "function") refuse(`${head}が関数でない（${kind}）`);
    const fBody = child(f, "body");
    if (!fBody) refuse(`${head}に本体が無い`);
    if (nodesOf(child(f, "returnParameters") ?? {}, "parameters").length > 0) refuse(`${head}が値を返す（書き写すと、return の後ろの文を飛ばす形を作れない）`);
    if (f.virtual === true) refuse(`${head}が virtual で、派生の契約が上書きすると、呼び出し元の動きが変わる`);
    const redefined = (x: SolNode, type: string): SolNode | null => {
      if (!(v[0] === 0 && v[1] < 6)) return null;
      const sig = (y: SolNode) => `${str(y, "name")}(${nodesOf(child(y, "parameters") ?? {}, "parameters").map(tid).join(",")})`;
      const mine = sig(x);
      for (const D of contracts) {
        if (D === fContract) continue;
        const bases = Array.isArray(D.linearizedBaseContracts) ? (D.linearizedBaseContracts as number[]) : [];
        if (!bases.includes(fContract!.id)) continue;
        if (nodesOf(D, "nodes").some((m) => m.nodeType === type && sig(m) === mine)) return D;
      }
      return null;
    };
    const re = redefined(f, "FunctionDefinition");
    if (re) refuse(`${head}を、派生の契約 \`${str(re, "name")}\` が同じ名前と引数で定義し直している（solc 0.6 未満は、どの関数も上書きされうる）`);
    const mods: SolNode[] = [];
    for (const inv of nodesOf(f, "modifiers")) {
      const mName = str(child(inv, "modifierName") ?? inv, "name");
      const ref = child(inv, "modifierName")?.referencedDeclaration;
      const def = typeof ref === "number" ? byId.get(ref) : undefined;
      const mHead = `${head}の modifier \`${mName}\``;
      if (def?.nodeType !== "ModifierDefinition") refuse(`${mHead}の定義が見つからない`);
      const mAt = `${mHead}（${file}:${fileOfId.get(def!.id) === file ? lineOf(def!) : "?"}）`;
      if (parent.get(def!.id) !== myContract) refuse(`${mAt}が、呼び出し元と別の契約に定義されている（その契約の private の状態変数・関数が、呼び出し元から見えないことがある）`);
      if (def!.virtual === true || (def!.overrides !== undefined && def!.overrides !== null)) refuse(`${mAt}が virtual か override で、派生の契約で定義し直せる`);
      const reM = redefined(def!, "ModifierDefinition");
      if (reM) refuse(`${mAt}を、派生の契約 \`${str(reM, "name")}\` が同じ名前で定義し直している（solc 0.6 未満は、どの modifier も上書きされうる）`);
      const mBody = child(def!, "body");
      let ph = 0;
      let mBad: string | null = null;
      if (mBody) {
        walk(mBody, (x) => {
          if (x.nodeType === "PlaceholderStatement") ph++;
          if (mBad) return;
          if (x.nodeType === "Return") mBad = "に return がある（書き写すと、呼び先の本体を飛ばす形になる）";
          else if (x.nodeType === "InlineAssembly") mBad = "にインラインアセンブリがある（局所変数の名前の付け替えがアセンブリの中に届かない）";
          else if (x.nodeType === "Identifier" && str(x, "name") === "super") mBad = "で `super` を使う";
          else if (x.nodeType === "VariableDeclaration" && isRefDecl(x)) mBad = `の局所変数 \`${str(x, "name")}\` が参照型（struct・配列・bytes・string）`;
        });
      }
      if (!mBody || ph !== 1 || !stmtsOf(mBody).some((s) => s.nodeType === "PlaceholderStatement")) refuse(`${mAt}の \`_;\` が 1 つでないか、if やループの中にある（呼び先の本体が 2 回、または条件つきで実行される形になる）`);
      if (mBad) refuse(`${mAt}${mBad}`);
      const ps = nodesOf(child(def!, "parameters") ?? {}, "parameters");
      const refP = ps.find((q) => !isValueParam(q));
      if (refP) refuse(`${mAt}が、値でない引数 \`${str(refP, "name")}\`（配列・struct・文字列）を受け取る`);
      const given = Array.isArray(inv.arguments) ? (inv.arguments as unknown[]).filter(isNode) : [];
      if (given.length !== ps.length) refuse(`${mAt}に渡した値の数（${given.length}）が、引数の数（${ps.length}）と合わない`);
      mods.push(def!);
    }
    const ss = stmtsOf(fBody);
    let bad: string | null = null;
    const supers: SolNode[] = [];
    walk(fBody!, (x) => {
      if (bad) return;
      if (x.nodeType === "InlineAssembly") bad = "インラインアセンブリがある（局所変数の名前の付け替えがアセンブリの中に届かない）";
      else if (x.nodeType === "Identifier" && str(x, "name") === "super") {
        const ma = parent.get(x.id);
        const call = ma ? parent.get(ma.id) : undefined;
        const s = call ? parent.get(call.id) : undefined;
        if (ma?.nodeType === "MemberAccess" && call?.nodeType === "FunctionCall" && child(call, "expression") === ma && s?.nodeType === "ExpressionStatement" && ss.includes(s)) supers.push(s);
        else bad = "`super` を、本体の直接の文 `super.関数名(…);` でない形で使う（書き写すと、呼び出し元の契約の super を指す）";
      } else if (x.nodeType === "Return" && !(x === ss.at(-1) && !isNode(x.expression))) bad = `途中で return する（${file}:${lineOf(x)}。書き写すと、呼び出し元の後ろの文まで飛ばす）`;
    });
    if (bad) refuse(`${head}に${bad}`);
    const refDecl = [...nodesOf(child(f, "parameters") ?? {}, "parameters")].find(isRefDecl) ?? (() => {
      let hit: SolNode | undefined;
      walk(fBody!, (x) => {
        if (!hit && x.nodeType === "VariableDeclaration" && isRefDecl(x)) hit = x;
      });
      return hit;
    })();
    if (refDecl) refuse(`${head}の引数か局所変数 \`${str(refDecl, "name")}\` が参照型（struct・配列・bytes・string）で、書き写すと呼び出し元の値の別名の局所変数になる（別名を通した書き込みを、今の解析は追わない）`);
    for (const comp of sccs(ir.unit.functions.map((x) => x.name), cg)) {
      const loop = comp.length > 1 || (comp.length === 1 && cg.get(comp[0]!)?.has(comp[0]!));
      if (loop && (comp.includes(fName) || comp.includes(fn.name))) refuse(`${head}が、再帰の輪（${comp.map((x) => `\`${x}\``).join("・")}）にある`);
    }
    const ctx = { unit: ir.unit, file, byId, parent, contracts, fileOf: (x: SolNode) => fileOfId.get(x.id) ?? file, lineOf };
    const bases: BaseSplitEdit[] = [];
    for (const s of supers) {
      const b = planBaseSplit(ctx, myContract, s, head);
      if (b) bases.push(b);
    }
    const ifs: IfSplitEdit[] = isG ? ifSplitsOf(f, fName) : [];
    return { ir: n, stmt: cc.stmt, f, fName, line, head, mods, bases, ifs };
  };

  const ifSplitsOf = (f: SolNode, fName: string): IfSplitEdit[] => {
    const fIr: IrFunction | undefined = ir.unit.functions.find((x) => x.name === fName);
    if (!fIr) return [];
    const fById = new Map(fIr.nodes.map((n) => [n.id, n]));
    const srcOf = (n: IrNode): number | null => {
      if (n.src && n.src.astId >= 0) return n.src.astId;
      const base = fById.get(n.id.replace(TMP, ""));
      return base?.src && base.src.astId >= 0 ? base.src.astId : null;
    };
    const out: IfSplitEdit[] = [];
    for (const s of stmtsOf(child(f, "body"))) {
      if (s.nodeType !== "IfStatement" || isNode(s.falseBody) || child(s, "trueBody")?.nodeType !== "Block") continue;
      const ss = stmtsOf(child(s, "trueBody"));
      const idx = (astId: number): number => {
        let x: SolNode | undefined = byId.get(astId);
        while (x && !ss.includes(x)) x = parent.get(x.id);
        return x ? ss.indexOf(x) : -1;
      };
      let cut = Infinity;
      for (const n of fIr.nodes) {
        if (!interacts(n)) continue;
        const id = srcOf(n);
        const k = id === null ? -1 : idx(id);
        if (k >= 0) cut = Math.min(cut, k);
      }
      if (!Number.isFinite(cut) || cut === 0) continue;
      const writes = fIr.nodes.some((n) => n.roles.has("Effect") && (() => {
        const id = srcOf(n);
        const k = id === null ? -1 : idx(id);
        return k >= 0 && k < cut;
      })());
      if (!writes) continue;
      const used = new Set<number>();
      for (const t of ss.slice(cut)) walk(t, (x) => void (typeof x.referencedDeclaration === "number" && used.add(x.referencedDeclaration)));
      const hoist: number[] = [];
      let ok = true;
      for (const t of ss.slice(0, cut)) {
        if (t.nodeType !== "VariableDeclarationStatement") continue;
        const ds = nodesOf(t, "declarations");
        if (!ds.some((d) => used.has(d.id))) continue;
        if (ds.length !== 1 || isRefDecl(ds[0]!)) ok = false;
        else hoist.push(ds[0]!.id);
      }
      if (!ok) continue;
      out.push({ ifId: s.id, cut, cond: "__ceiCond", hoist });
    }
    return out;
  };

  const targets: Target[] = [];
  const tg = check(gNode, gc, true);
  if (!tg) return null;
  targets.push(tg);
  let eReason: string | null = null;
  for (const e of eTargets) {
    try {
      const t = check(e.n, e.c!, false);
      if (t) targets.push(t);
    } catch (x) {
      if (!(x instanceof Refuse)) throw x;
      eReason = x.message;
    }
  }
  st.callee = tg.fName;
  st.call = tg.line;
  st.calls = targets.map((t) => ({ callee: t.fName, call: t.line }));

  const taken = new Set<string>();
  const add = (n: SolNode) => {
    if (typeof n.name === "string" && n.name !== "") taken.add(n.name);
  };
  walk(fnDef, (n) => {
    if (n.nodeType === "VariableDeclaration") add(n);
  });
  const lin = Array.isArray(myContract.linearizedBaseContracts) ? (myContract.linearizedBaseContracts as number[]) : [myContract.id];
  for (const id of lin) {
    for (const m of nodesOf(byId.get(id) ?? {}, "nodes")) {
      if (/^(VariableDeclaration|FunctionDefinition|ModifierDefinition|EventDefinition|StructDefinition|EnumDefinition|ErrorDefinition|UserDefinedValueTypeDefinition)$/.test(m.nodeType)) add(m);
    }
  }
  for (const s of a.compiled.sources) for (const m of nodesOf(s.ast, "nodes")) if (m.nodeType === "ContractDefinition" || m.nodeType === "StructDefinition" || m.nodeType === "EnumDefinition") add(m);
  const source = sf.content.toString("utf8");
  const used = (name: string) => taken.has(name) || new RegExp(`(?<![A-Za-z0-9_$])${name}(?![A-Za-z0-9_$])`).test(source);
  const pick = (name: string): string => {
    if (!taken.has(name)) return name;
    for (let k = 2; ; k++) {
      const x = `${name}__${k}`;
      if (!used(x)) return x;
    }
  };
  const fresh = (name: string, numbered = false): string => {
    if (!numbered && !used(name)) return name;
    for (let k = numbered ? 0 : 2; ; k++) {
      const x = numbered ? `${name}${k}` : `${name}__${k}`;
      if (!used(x)) return x;
    }
  };
  const renamed: { from: string; to: string }[] = [];
  const named = (orig: string): string => {
    const name = pick(orig || "__ceiArg");
    taken.add(name);
    if (name !== orig) renamed.push({ from: orig, to: name });
    return name;
  };
  const calls: InlineCall[] = [];
  for (const t of targets) {
    const params = nodesOf(child(t.f, "parameters") ?? {}, "parameters");
    const args = params.map((q) => ({ param: q.id, name: named(str(q, "name")) }));
    const rename: { decl: number; name: string }[] = [];
    const local = (root: SolNode | null) => {
      if (!root) return;
      walk(root, (n) => {
        if (n.nodeType !== "VariableDeclaration" || typeof n.name !== "string" || n.name === "") return;
        const name = named(n.name);
        if (name !== n.name) rename.push({ decl: n.id, name });
      });
    };
    const mods: InlineMod[] = t.mods.map((def) => {
      const inv = nodesOf(t.f, "modifiers").find((x) => child(x, "modifierName")?.referencedDeclaration === def.id)!;
      const ps = nodesOf(child(def, "parameters") ?? {}, "parameters");
      const margs = ps.map((q) => ({ param: q.id, name: named(str(q, "name")) }));
      local(child(def, "body"));
      return { invocation: inv.id, def: def.id, args: margs };
    });
    local(child(t.f, "body"));
    for (const b of t.bases) {
      b.args = b.args.map((x) => ({ param: x.param, name: named(x.name) }));
      b.pass = b.pass.map((x) => ({ decl: x.decl, name: named(x.name) }));
      b.effects = fresh(b.effects);
      taken.add(b.effects);
      b.send = fresh(b.send);
      taken.add(b.send);
      const B = byId.get(b.contractId)!;
      const h = byId.get(b.fnId)!;
      st.baseSplits.push({ contract: str(B, "name"), fn: str(h, "name"), line: lineOf(h), effects: b.effects, send: b.send, pass: b.pass.map((x) => x.name) });
    }
    for (const s of t.ifs) {
      s.cond = fresh("__ceiCond", true);
      taken.add(s.cond);
      const ifNode = byId.get(s.ifId)!;
      st.ifSplits.push({ line: lineOf(ifNode), cond: s.cond, hoisted: s.hoist.map((d) => str(byId.get(d) ?? {}, "name")) });
    }
    calls.push({ callStmtId: t.stmt.id, calleeId: t.f.id, args, rename, mods, baseSplits: t.bases, ifSplits: t.ifs });
  }
  st.renamed = renamed;
  const edit: InlineEdit = { file, contract: c.front.def.name, fnName: fn.name, fnId: fnDef.id, callStmtId: calls[0]!.callStmtId, calls };
  const callText = targets.map((t) => `\`${t.fName}(…)\`（${file}:${t.line}）`).join("・");
  const fAts = targets.map((t) => `\`${t.fName}\`（${file}:${lineOf(t.f)}）`).join("・");
  const anyArgs = calls.some((x) => x.args.length > 0);
  st.checks.push(
    `呼び出し ${callText}を、呼び先 ${fAts}の本体で 1 段だけ書き写した（呼び先は残す）${anyArgs ? `。実引数は、呼び出しの位置で局所変数（${calls.flatMap((x) => x.args.map((y) => `\`${y.name}\``)).join("・")}）に置いた（元の順に 1 回だけ計算する）` : ""}`,
    ...(targets.some((t) => t.mods.length > 0) ? [`呼び先に付いた modifier（${[...new Set(targets.flatMap((t) => t.mods.map((m) => `\`${str(m, "name")}\``)))].join("・")}）は、\`_;\` の前の文・呼び先の本体・\`_;\` の後ろの文の順に書き写した`] : []),
    ...(renamed.length > 0 ? [`ぶつかる名前を付け替えた: ${renamed.map((x) => `\`${x.from}\` → \`${x.to}\``).join("・")}`] : []),
    ...st.baseSplits.map((b) => `基底の関数 \`${b.contract}.${b.fn}\`（${file}:${b.line}）を、外部呼び出しを持つ最初の文の前で 2 つに分け、\`${b.contract}\` に \`${b.effects}\`・\`${b.send}\` を足して、書き写した \`super.${b.fn}(…)\` をその 2 つの呼び出しにした${b.pass.length > 0 ? `（\`${b.pass.join("`・`")}\` を渡す）` : ""}`),
    ...st.ifSplits.map((s) => `if（${file}:${s.line}）の条件を \`${s.cond}\` に退避し、書き込みの if と外部呼び出しの if に分けた${s.hoisted.length > 0 ? `（\`${s.hoisted.join("`・`")}\` の宣言を前に出した）` : ""}`),
    `呼び先は、呼び出し元と同じ契約の関数で、値を返さず、virtual・インラインアセンブリ・途中の return が無く、再帰の輪に無い（modifier と \`super.関数名(…);\` は、書き写せる形だけ）`,
  );

  const p = inlineSources(a.compiled, [], a.locate, [], [], [], [], [], [edit]);
  if (typeof p === "string") refuse(p);
  const comp = (p as Exclude<typeof p, string>).comp;
  const contract = c.front.def.name;
  const a2 = analyzeCompiled(comp, { norm: a.norm, assumptions: c.unit.assumptions, contract });
  const c2 = a2.contracts.find((x) => x.front.def.name === contract);
  const fn2 = c2?.unit.functions.find((x) => x.name === fn.name);
  const built = fn2 && c2!.built.get(fn2.name);
  if (!c2 || !fn2 || !built) return refuse(`呼び出しを書き写したソースで、関数 \`${fn.name}\` を解析できない`);
  const r2: RoundIr = { unit: c2.unit, fn: fn2, built };
  const w = violationOf(r2);
  if (!w) {
    st.then = null;
    st.checks.push("呼び出しを書き写しただけで CEI の違反が無くなった");
    return edit;
  }
  const o2 = planFrom(a2, c2, r2, w, { ...opts, noT4: true, noBal: true, noSplit: true, noSendMove: true, noStatic: true, noCalleeSplit: true, noInline: true, depth: (opts.depth ?? 0) + 1 });
  st.after = o2;
  st.then = o2.verdict;
  if (!DONE.includes(o2.verdict) || (o2.verdict !== "T0" && !o2.repairEdit)) {
    if (eReason) refuse(eReason);
    const why = o2.repair?.reason ?? o2.rounds.at(-1)?.reason ?? null;
    refuse(`呼び出しを書き写した後も直らない（書き写したソースでの判定: ${VERDICT_TEXT[o2.verdict]}${why ? `。${why}` : ""}）`);
  }
  st.checks.push(`書き写したソースで直した: ${DONE_TEXT[o2.verdict] ?? VERDICT_TEXT[o2.verdict]}`);
  return edit;
}
