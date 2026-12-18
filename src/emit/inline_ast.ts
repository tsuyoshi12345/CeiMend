import type { SolNode } from "../frontend/solc_ast.ts";
import { child, isNode, nextId, nodesOf, parseSrc, walk } from "../frontend/solc_ast.ts";
import { findSeq } from "./reorder_ast.ts";
import { cloneFresh, ident, noComments, varDecl } from "./calleesplit_ast.ts";

export interface InlineMod {
  invocation: number;
  def: number;
  args: { param: number; name: string }[];
}

export interface BaseSplitEdit {
  stmtId: number;
  fnId: number;
  contractId: number;
  cut: number;
  pass: { decl: number; name: string }[];
  args: { param: number; name: string }[];
  effects: string;
  send: string;
}

export interface IfSplitEdit {
  ifId: number;
  cut: number;
  cond: string;
  hoist: number[];
}

export interface InlineCall {
  callStmtId: number;
  calleeId: number;
  args: { param: number; name: string }[];
  rename: { decl: number; name: string }[];
  mods: InlineMod[];
  baseSplits: BaseSplitEdit[];
  ifSplits: IfSplitEdit[];
}

export interface InlineEdit {
  file: string;
  contract: string;
  fnName: string;
  fnId: number;
  callStmtId: number;
  calls: InlineCall[];
}

const BOOL = { typeIdentifier: "t_bool", typeString: "bool" };

const added = new WeakMap<SolNode, Map<number, { effects: number; send: number }>>();

export function applyInline(ast: Map<string, SolNode>, e: InlineEdit): string | null {
  const root = ast.get(e.file);
  if (!root) return `書き写す先のファイル ${e.file} が無い（CeiMend の内部の不整合）`;
  const byId = new Map<number, SolNode>();
  for (const r of ast.values()) walk(r, (n) => void byId.set(n.id, n));
  const fn = byId.get(e.fnId);
  if (fn?.nodeType !== "FunctionDefinition" || !isNode(fn.body)) return `書き写す先の関数（CeiMend の内部の番号 ${e.fnId}）が無い（内部の不整合）`;
  const body = fn.body as SolNode;
  let next = nextId(ast.values());
  const fresh = () => next++;
  for (const c of e.calls) {
    const r = applyCall(ast, root, byId, fn, body, c, fresh);
    if (r) return r;
  }
  return null;
}

function applyCall(ast: Map<string, SolNode>, root: SolNode, byId: Map<number, SolNode>, fn: SolNode, body: SolNode, e: InlineCall, fresh: () => number): string | null {
  const callee = byId.get(e.calleeId);
  const callStmt = byId.get(e.callStmtId);
  if (callee?.nodeType !== "FunctionDefinition" || !isNode(callee.body)) return `呼び先の関数（CeiMend の内部の番号 ${e.calleeId}）に本体が無い（内部の不整合）`;
  const call = callStmt ? child(callStmt, "expression") : null;
  if (callStmt?.nodeType !== "ExpressionStatement" || call?.nodeType !== "FunctionCall") return `呼び出しの文（CeiMend の内部の番号 ${e.callStmtId}）が無い（内部の不整合）`;
  const seq = findSeq(root, callStmt.id);
  if (!seq) return `呼び出しの文（CeiMend の内部の番号 ${e.callStmtId}）が文の配列の直接の子でない（内部の不整合）`;
  const cBody = callee.body as SolNode;
  const params = nodesOf(child(callee, "parameters") ?? {}, "parameters");
  const given = nodesOf(call, "arguments");
  if (params.length !== e.args.length || given.length !== params.length) return `呼び先の引数の数が合わない（内部の不整合）`;

  const outer = new Map<number, number>([
    [callee.id, fn.id],
    [cBody.id, body.id],
  ]);
  const copy = (n: SolNode, map: Map<number, number>): SolNode => {
    const c = structuredClone(n);
    walk(c, (m) => {
      if (typeof m.id !== "number") return;
      const id = fresh();
      map.set(m.id, id);
      m.id = id;
    });
    return c;
  };
  const relink = (c: SolNode, map: Map<number, number>, names: Map<number, string>) => {
    walk(c, (m) => {
      if (typeof m.referencedDeclaration === "number") {
        const old = m.referencedDeclaration;
        if (map.has(old)) m.referencedDeclaration = map.get(old);
        const nm = names.get(old);
        if (nm !== undefined && m.nodeType === "Identifier") m.name = nm;
      }
      if (typeof m.scope === "number") m.scope = map.get(m.scope) ?? outer.get(m.scope) ?? m.scope;
      if (Array.isArray(m.assignments)) m.assignments = (m.assignments as unknown[]).map((x) => (typeof x === "number" ? (map.get(x) ?? x) : x));
    });
  };
  const names = new Map<number, string>([
    ...e.args.map((x) => [x.param, x.name] as [number, string]),
    ...e.mods.flatMap((m) => m.args.map((x) => [x.param, x.name] as [number, string])),
    ...e.rename.map((x) => [x.decl, x.name] as [number, string]),
  ]);

  const map = new Map<number, number>();
  const decls: SolNode[] = params.map((q, k) => {
    const d = copy(q, map);
    d.name = e.args[k]!.name;
    d.scope = body.id;
    return { assignments: [d.id], declarations: [d], id: fresh(), initialValue: given[k], nodeType: "VariableDeclarationStatement", src: given[k]!.src ?? callStmt.src };
  });
  const pre: SolNode[] = [];
  const post: SolNode[][] = [];
  const invs = nodesOf(callee, "modifiers");
  for (const m of e.mods) {
    const d = byId.get(m.def);
    const inv = invs.find((x) => x.id === m.invocation);
    if (d?.nodeType !== "ModifierDefinition" || !isNode(d.body) || !inv) return `書き写す modifier（CeiMend の内部の番号 ${m.def}）が無い（内部の不整合）`;
    const dBody = d.body as SolNode;
    outer.set(d.id, fn.id);
    outer.set(dBody.id, body.id);
    const ss = nodesOf(dBody, "statements");
    const at = ss.findIndex((s) => s.nodeType === "PlaceholderStatement");
    if (at < 0) return `modifier（CeiMend の内部の番号 ${m.def}）の \`_;\` が本体の直接の文に無い（内部の不整合。書き写す前の確かめで断る形）`;
    const mParams = nodesOf(child(d, "parameters") ?? {}, "parameters");
    const mGiven = Array.isArray(inv.arguments) ? (inv.arguments as unknown[]).filter(isNode) : [];
    if (mParams.length !== m.args.length || mGiven.length !== mParams.length) return `modifier（CeiMend の内部の番号 ${m.def}）の引数の数が合わない（内部の不整合）`;
    mParams.forEach((q, k) => {
      const dd = copy(q, map);
      dd.name = m.args[k]!.name;
      dd.scope = body.id;
      const init = copy(mGiven[k]!, map);
      pre.push({ assignments: [dd.id], declarations: [dd], id: fresh(), initialValue: init, nodeType: "VariableDeclarationStatement", src: mGiven[k]!.src ?? callStmt.src });
    });
    pre.push(...ss.slice(0, at).map((s) => copy(s, map)));
    post.unshift(ss.slice(at + 1).map((s) => copy(s, map)));
  }
  const ss = nodesOf(cBody, "statements");
  const last = ss.at(-1);
  const keep = last?.nodeType === "Return" && !isNode(last.expression) ? ss.slice(0, -1) : ss;
  const copied = keep.map((s) => copy(s, map));
  const all = [...decls, ...pre, ...copied, ...post.flat()];
  for (const s of all) relink(s, map, names);
  for (const [old, nm] of names) {
    const nid = map.get(old);
    if (nid === undefined) continue;
    for (const s of all) {
      walk(s, (m) => {
        if (m.id === nid && m.nodeType === "VariableDeclaration") m.name = nm;
      });
    }
  }
  seq.splice(seq.indexOf(callStmt), 1, ...all);

  for (const b of e.baseSplits) {
    const r = applyBaseSplit(ast, root, byId, body, b, map, fresh);
    if (r) return r;
  }
  for (const s of e.ifSplits) {
    const r = applyIfSplit(root, body, s, map, fresh);
    if (r) return r;
  }
  return null;
}

function applyBaseSplit(ast: Map<string, SolNode>, root: SolNode, byId: Map<number, SolNode>, body: SolNode, e: BaseSplitEdit, map: Map<number, number>, fresh: () => number): string | null {
  const B = byId.get(e.contractId);
  const h = byId.get(e.fnId);
  if (B?.nodeType !== "ContractDefinition" || !Array.isArray(B.nodes)) return `関数を足す基底の契約（CeiMend の内部の番号 ${e.contractId}）が無い（内部の不整合）`;
  if (h?.nodeType !== "FunctionDefinition" || !isNode(h.body)) return `分ける基底の関数（CeiMend の内部の番号 ${e.fnId}）が無い（内部の不整合）`;
  const sid = map.get(e.stmtId);
  const stmt = sid === undefined ? undefined : findIn(root, sid);
  const call = stmt ? child(stmt, "expression") : null;
  if (stmt?.nodeType !== "ExpressionStatement" || call?.nodeType !== "FunctionCall") return `分ける呼び出しの文（CeiMend の内部の番号 ${e.stmtId}）が写しに無い（内部の不整合）`;
  const seq = findSeq(root, stmt.id);
  if (!seq) return `分ける呼び出しの文が文の配列の直接の子でない（内部の不整合）`;
  const hParams = nodesOf(child(h, "parameters") ?? {}, "parameters");
  const given = nodesOf(call, "arguments");
  if (hParams.length !== e.args.length || given.length !== hParams.length) return `分ける基底の関数の引数の数が合わない（内部の不整合）`;
  const hs = nodesOf(h.body as SolNode, "statements");
  if (e.cut <= 0 || e.cut > hs.length) return `分ける位置が基底の関数の本体の外（内部の不整合）`;

  const bRoot = [...ast.values()].find((r) => findIn(r, B.id)) ?? root;
  let memo = added.get(bRoot);
  if (!memo) added.set(bRoot, (memo = new Map()));
  let ids = memo.get(e.fnId);
  const cs = parseSrc(String(B.src));
  const atEnd = `${cs.start + Math.max(0, cs.len - 1)}:0:${cs.fileIndex}`;
  if (!ids) {
    const r = buildBaseHelpers(h, e, atEnd, fresh);
    if (typeof r === "string") return r;
    (B.nodes as unknown[]).push(r.effects, r.send);
    ids = { effects: r.effects.id, send: r.send.id };
    memo.set(e.fnId, ids);
  }

  const at = String(stmt.src);
  const argDecls: SolNode[] = hParams.map((q, k) => {
    const d = cloneFresh(q, fresh, at);
    delete (d as { __remap?: unknown }).__remap;
    d.name = e.args[k]!.name;
    d.scope = body.id;
    return { assignments: [d.id], declarations: [d], id: fresh(), initialValue: given[k], nodeType: "VariableDeclarationStatement", src: at };
  });
  const argIdents = () => argDecls.map((s) => {
    const d = nodesOf(s, "declarations")[0]!;
    return ident(String(d.name), d.id, (d.typeDescriptions ?? {}) as object, at, fresh);
  });
  const passDecls: SolNode[] = e.pass.map((p) => {
    const orig = findIn(h.body as SolNode, p.decl);
    const d = cloneFresh(orig ?? {}, fresh, at);
    delete (d as { __remap?: unknown }).__remap;
    d.name = p.name;
    d.scope = body.id;
    return d;
  });
  const callTo = (name: string, decl: number, args: SolNode[]): SolNode => ({
    arguments: args,
    expression: { id: fresh(), name, nodeType: "Identifier", overloadedDeclarations: [], referencedDeclaration: decl, src: at, typeDescriptions: { typeIdentifier: "t_function_internal_nonpayable", typeString: "function ()" } },
    id: fresh(),
    isConstant: false,
    isLValue: false,
    isPure: false,
    kind: "functionCall",
    lValueRequested: false,
    names: [],
    nodeType: "FunctionCall",
    src: at,
    tryCall: false,
    typeDescriptions: { typeIdentifier: "t_tuple$__$", typeString: "tuple()" },
  });
  const effCall = callTo(e.effects, ids.effects, argIdents());
  const effStmt: SolNode =
    passDecls.length === 0
      ? { expression: effCall, id: fresh(), nodeType: "ExpressionStatement", src: at }
      : { assignments: passDecls.map((d) => d.id), declarations: passDecls, id: fresh(), initialValue: effCall, nodeType: "VariableDeclarationStatement", src: at };
  const sendArgs = [...argIdents(), ...passDecls.map((d) => ident(String(d.name), d.id, (d.typeDescriptions ?? {}) as object, at, fresh))];
  const sendStmt: SolNode = { expression: callTo(e.send, ids.send, sendArgs), id: fresh(), nodeType: "ExpressionStatement", src: at };
  seq.splice(seq.indexOf(stmt), 1, ...argDecls, effStmt, sendStmt);
  return null;
}

export interface SplitSpec {
  cut: number;
  pass: { decl: number }[];
  effects: string;
  send: string;
  ret?: boolean;
  moved?: number[];
}

function buildBaseHelpers(h: SolNode, e: BaseSplitEdit, at: string, fresh: () => number): { effects: SolNode; send: SolNode } | string {
  return buildSplitHelpers(h, e, at, fresh);
}

export function buildSplitHelpers(h: SolNode, e: SplitSpec, at: string, fresh: () => number): { effects: SolNode; send: SolNode } | string {
  const prep = (name: string): { f: SolNode; remap: Map<number, number> } | string => {
    const f = cloneFresh(h, fresh, at);
    const remap = (f as { __remap?: Map<number, number> }).__remap!;
    delete (f as { __remap?: unknown }).__remap;
    f.name = name;
    f.visibility = "internal";
    delete f.functionSelector;
    delete f.baseFunctions;
    f.overrides = null;
    if ("virtual" in f) f.virtual = false;
    if ("isConstructor" in f) f.isConstructor = false;
    if ("kind" in f && f.kind !== "function") f.kind = "function";
    if (Array.isArray(f.modifiers) && f.modifiers.length > 0) return `分ける基底の関数に modifier がある（内部の不整合）`;
    noComments(f);
    return { f, remap };
  };
  const declStmtOf = (stmts: SolNode[], declId: number): { s: SolNode; d: SolNode } | null => {
    for (const s of stmts) {
      if (s.nodeType !== "VariableDeclarationStatement") continue;
      const d = nodesOf(s, "declarations").find((x) => x.id === declId);
      if (d) return { s, d };
    }
    return null;
  };

  const p1 = prep(e.effects);
  if (typeof p1 === "string") return p1;
  const eff = p1.f;
  const effBody = child(eff, "body");
  const effRet = child(eff, "returnParameters");
  if (!effBody || !effRet || !Array.isArray(effRet.parameters)) return `分ける基底の関数の本体・戻り値の並びが無い（内部の不整合）`;
  const movedIn = (remap: Map<number, number>) => new Set((e.moved ?? []).map((id) => remap.get(id) ?? -1));
  const effMoved = movedIn(p1.remap);
  const effStmts = nodesOf(effBody, "statements").slice(0, e.cut).filter((s) => !effMoved.has(s.id));
  if (effMoved.size !== (e.moved ?? []).length || nodesOf(effBody, "statements").slice(0, e.cut).filter((s) => effMoved.has(s.id)).length !== effMoved.size) {
    return `送金の部分へ移す文が、書き込みの部分の直接の文に無い（内部の不整合）`;
  }
  const rets: SolNode[] = [];
  for (const p of e.pass) {
    const hit = declStmtOf(effStmts, p1.remap.get(p.decl) ?? -1);
    if (!hit) return `渡す局所変数（CeiMend の内部の番号 ${p.decl}）の宣言が、書き込みの部分の直接の文に無い（内部の不整合）`;
    const { s, d } = hit;
    if (nodesOf(s, "declarations").length !== 1) return `渡す局所変数の宣言が組の宣言（内部の不整合）`;
    d.scope = eff.id;
    rets.push(d);
    const init = child(s, "initialValue");
    const i = effStmts.indexOf(s);
    if (init) {
      effStmts[i] = {
        expression: {
          id: fresh(),
          isConstant: false,
          isLValue: false,
          isPure: false,
          lValueRequested: false,
          leftHandSide: ident(String(d.name), d.id, (d.typeDescriptions ?? {}) as object, String(s.src), fresh, true),
          nodeType: "Assignment",
          operator: "=",
          rightHandSide: init,
          src: String(s.src),
          typeDescriptions: structuredClone(d.typeDescriptions ?? {}),
        },
        id: fresh(),
        nodeType: "ExpressionStatement",
        src: String(s.src),
      };
    } else effStmts.splice(i, 1);
  }
  effRet.parameters = rets;
  effBody.statements = effStmts;

  const p2 = prep(e.send);
  if (typeof p2 === "string") return p2;
  const send = p2.f;
  const sendBody = child(send, "body");
  const sendParams = child(send, "parameters");
  const sendRet = child(send, "returnParameters");
  if (!sendBody || !sendParams || !Array.isArray(sendParams.parameters) || !sendRet) return `分ける基底の関数の本体・引数の並びが無い（内部の不整合）`;
  const all2 = nodesOf(sendBody, "statements");
  const before = all2.slice(0, e.cut);
  for (const p of e.pass) {
    const hit = declStmtOf(before, p2.remap.get(p.decl) ?? -1);
    if (!hit) return `渡す局所変数（CeiMend の内部の番号 ${p.decl}）の宣言が、写しに無い（内部の不整合）`;
    hit.d.scope = send.id;
    (sendParams.parameters as unknown[]).push(hit.d);
  }
  if (!e.ret) sendRet.parameters = [];
  const sendMoved = movedIn(p2.remap);
  sendBody.statements = [...before.filter((s) => sendMoved.has(s.id)), ...all2.slice(e.cut)];
  return { effects: eff, send };
}

function applyIfSplit(root: SolNode, body: SolNode, e: IfSplitEdit, map: Map<number, number>, fresh: () => number): string | null {
  const iid = map.get(e.ifId);
  const ifs = iid === undefined ? undefined : findIn(root, iid);
  if (ifs?.nodeType !== "IfStatement" || isNode(ifs.falseBody)) return `分ける if（CeiMend の内部の番号 ${e.ifId}）が写しに無い（内部の不整合）`;
  const then = child(ifs, "trueBody");
  if (then?.nodeType !== "Block") return `分ける if の then がブロックでない（内部の不整合）`;
  const seq = findSeq(root, ifs.id);
  if (!seq) return `分ける if が文の配列の直接の子でない（内部の不整合）`;
  const ss = nodesOf(then, "statements");
  if (e.cut <= 0 || e.cut >= ss.length) return `if を分ける位置が then の外（内部の不整合）`;
  const at = String(ifs.src);
  const head = ss.slice(0, e.cut);
  const tail = ss.slice(e.cut);
  const hoisted: SolNode[] = [];
  for (const old of e.hoist) {
    const nid = map.get(old);
    const i = head.findIndex((s) => s.nodeType === "VariableDeclarationStatement" && nodesOf(s, "declarations").some((d) => d.id === nid));
    if (i < 0) return `前に出す宣言（CeiMend の内部の番号 ${old}）が if の前の部分に無い（内部の不整合）`;
    const s = head[i]!;
    const d = nodesOf(s, "declarations")[0]!;
    if (nodesOf(s, "declarations").length !== 1) return `前に出す宣言が組の宣言（内部の不整合）`;
    d.scope = body.id;
    hoisted.push({ assignments: [d.id], declarations: [d], id: fresh(), initialValue: null, nodeType: "VariableDeclarationStatement", src: String(s.src) });
    const init = child(s, "initialValue");
    if (init) {
      head[i] = {
        expression: {
          id: fresh(),
          isConstant: false,
          isLValue: false,
          isPure: false,
          lValueRequested: false,
          leftHandSide: ident(String(d.name), d.id, (d.typeDescriptions ?? {}) as object, String(s.src), fresh, true),
          nodeType: "Assignment",
          operator: "=",
          rightHandSide: init,
          src: String(s.src),
          typeDescriptions: structuredClone(d.typeDescriptions ?? {}),
        },
        id: fresh(),
        nodeType: "ExpressionStatement",
        src: String(s.src),
      };
    } else head.splice(i, 1);
  }
  const cond = varDecl(e.cond, "bool", BOOL, at, fresh, body.id);
  const condStmt: SolNode = { assignments: [cond.id], declarations: [cond], id: fresh(), initialValue: child(ifs, "condition"), nodeType: "VariableDeclarationStatement", src: at };
  const mkIf = (stmts: SolNode[], block: SolNode | null): SolNode => ({
    condition: ident(e.cond, cond.id, BOOL, at, fresh),
    falseBody: null,
    id: fresh(),
    nodeType: "IfStatement",
    src: at,
    trueBody: { ...(block ? { ...block } : {}), id: fresh(), nodeType: "Block", src: String(then.src), statements: stmts },
  });
  const if1 = mkIf(head, then);
  const if2 = mkIf(tail, null);
  seq.splice(seq.indexOf(ifs), 1, condStmt, ...hoisted, if1, if2);
  return null;
}

function findIn(root: SolNode, id: number): SolNode | undefined {
  let hit: SolNode | undefined;
  walk(root, (n) => {
    if (!hit && n.id === id) hit = n;
  });
  return hit;
}
