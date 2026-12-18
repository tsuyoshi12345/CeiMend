import type { Callee, ContractDef, DataLoc, Expr, FnDef, KeptMark, ModifierDef, ModifierUse, Stmt } from "../ir/surface.ts";
import { assign, bin, id, lit } from "../ir/surface.ts";
import type { Compiled, SourceFile } from "./solc.ts";
import type { SolNode } from "./solc_ast.ts";
import {
  atOf,
  bool,
  child,
  indexById,
  lineIndex,
  list,
  nodesOf,
  num,
  parseSrc,
  sliceSrc,
  str,
  typeString,
  walk,
} from "./solc_ast.ts";
import { keptVars, type KeptVars } from "./kept.ts";
import { viewHelperOf } from "./view_helper.ts";

export type Severity = "unsupported" | "approx" | "info";

export interface FrontErratum {
  file: string;
  contract?: string;
  fn?: string;
  astId?: number;
  line?: number;
  severity: Severity;
  what: string;
}

export type FnKind = "function" | "constructor" | "fallback" | "receive";

export interface FnMeta {
  name: string;
  astId: number;
  kind: FnKind;
  visibility: string;
  stateMutability: string;
  definedIn: string;
  file: string;
  line: number;
  modifiers: string[];
  superCopy?: true;
}

export interface FrontendContract {
  def: ContractDef;
  kind: "contract" | "library";
  astId: number;
  file: string;
  line: number;
  fns: FnMeta[];
  publicVars: string[];
  kept: KeptMark[];
}

export interface FrontendResult {
  contracts: FrontendContract[];
  errata: FrontErratum[];
  locate: (astId: number) => { file: string; line: number } | null;
}

interface Global {
  byId: Map<number, SolNode>;
  files: Map<number, SourceFile>;
  lines: Map<number, (offset: number) => number>;
  owner: Map<number, SolNode>;
  errata: FrontErratum[];
  checked: boolean;
  scoped: boolean;
  staticView: boolean;
  pre06: boolean;
  libFnName: Map<number, string>;
  ownFnName: Map<number, string>;
}

interface Ctx extends Global {
  contractName: string;
  fnName?: string;
  file: SourceFile;
  fnNameById: Map<number, string>;
  fnNameBySig: Map<string, string>;
  stateVars: Set<string>;
  lin: SolNode[];
  writtenIn: SolNode;
  picked: Set<number>;
  superCopies: Map<number, string>;
  kept: KeptVars;
}

const fileOf = (g: Global, n: SolNode): SourceFile => {
  const f = g.files.get(parseSrc(n.src).fileIndex);
  if (!f) throw new Error(`AST ノード ${n.id} のファイル（src=${n.src}）が見つからない`);
  return f;
};

const lineOf = (g: Global, n: SolNode): number => {
  const { start, fileIndex } = parseSrc(n.src);
  return g.lines.get(fileIndex)?.(start) ?? 0;
};

function note(c: Ctx, n: SolNode, severity: Severity, what: string): void {
  c.errata.push({
    file: c.file.name,
    contract: c.contractName,
    ...(c.fnName ? { fn: c.fnName } : {}),
    astId: n.id,
    line: lineOf(c, n),
    severity,
    what,
  });
}

const refNode = (g: Global, n: SolNode | null): SolNode | null => {
  if (!n) return null;
  const r = num(n, "referencedDeclaration");
  return r === null ? null : (g.byId.get(r) ?? null);
};

function fnKind(fd: SolNode): FnKind {
  const k = str(fd, "kind");
  if (k === "constructor" || bool(fd, "isConstructor")) return "constructor";
  if (k === "fallback" || k === "receive") return k;
  if (k === "" && str(fd, "name") === "") return "fallback";
  return "function";
}

const baseNameOf = (fd: SolNode): string => {
  const k = fnKind(fd);
  return k === "function" ? str(fd, "name") : k;
};

const paramsOf = (fd: SolNode): SolNode[] => {
  const pl = child(fd, "parameters");
  return pl ? nodesOf(pl, "parameters") : [];
};

const paramTypes = (fd: SolNode): string[] =>
  paramsOf(fd).map((p) => typeString(p).replace(/ (storage|memory|calldata)( (ref|pointer))?/g, ""));

export const sigOf = (fd: SolNode): string => `${baseNameOf(fd)}(${paramTypes(fd).join(",")})`;

const paramNames = (fd: SolNode): string[] => paramsOf(fd).map((p, i) => str(p, "name") || `_${i}`);

export function toSurface(compiled: Compiled): FrontendResult {
  const roots = compiled.sources.map((s) => s.ast);
  const g: Global = {
    byId: indexById(roots),
    files: new Map(compiled.sources.map((s) => [s.fileIndex, s])),
    lines: new Map(compiled.sources.map((s) => [s.fileIndex, lineIndex(s.content)])),
    owner: new Map(),
    errata: [],
    checked: compiled.solc.version[0]! > 0 || compiled.solc.version[1]! >= 8,
    scoped: compiled.solc.version[0]! > 0 || compiled.solc.version[1]! >= 5,
    staticView: compiled.solc.version[0]! > 0 || compiled.solc.version[1]! >= 5,
    pre06: compiled.solc.version[0]! === 0 && compiled.solc.version[1]! < 6,
    libFnName: new Map(),
    ownFnName: new Map(),
  };

  const contracts: SolNode[] = [];
  for (const s of compiled.sources) {
    for (const n of nodesOf(s.ast, "nodes")) {
      if (n.nodeType === "ContractDefinition") {
        contracts.push(n);
        for (const m of nodesOf(n, "nodes")) g.owner.set(m.id, n);
      } else if (n.nodeType === "FunctionDefinition") {
        g.errata.push({
          file: s.name,
          astId: n.id,
          line: lineOf(g, n),
          severity: "info",
          what: `ファイル直下の関数 ${str(n, "name")}（free function）は解析対象にしていない`,
        });
      }
    }
  }

  for (const cd of contracts) {
    if (str(cd, "contractKind") !== "library") continue;
    const { picks, nameOf } = pickFns(g, cd);
    for (const p of picks) g.libFnName.set(p.fd.id, nameOf(p));
  }
  for (const cd of contracts) {
    if (str(cd, "contractKind") !== "contract") continue;
    const { picks, nameOf } = pickFns(g, cd);
    for (const p of picks) if (p.definedIn === cd) g.ownFnName.set(p.fd.id, nameOf(p));
  }

  const out: FrontendContract[] = [];
  for (const cd of contracts) {
    const kind = str(cd, "contractKind");
    if (kind !== "contract" && kind !== "library") continue;
    out.push(convertContract(g, cd, kind));
  }

  const locate = (astId: number) => {
    const n = g.byId.get(astId);
    if (!n) return null;
    const f = g.files.get(parseSrc(n.src).fileIndex);
    return f ? { file: f.name, line: lineOf(g, n) } : null;
  };
  return { contracts: out, errata: g.errata, locate };
}

interface Pick {
  fd: SolNode;
  sig: string;
  base: string;
  definedIn: SolNode;
}

function linOf(g: Global, cd: SolNode): SolNode[] {
  const linIds = Array.isArray(cd.linearizedBaseContracts) ? (cd.linearizedBaseContracts as number[]) : [cd.id];
  return linIds.map((i) => g.byId.get(i)).filter((b): b is SolNode => b?.nodeType === "ContractDefinition");
}

function pickFns(g: Global, cd: SolNode): { picks: Pick[]; overridden: { fd: SolNode; sig: string }[]; nameOf: (p: Pick) => string } {
  const picks: Pick[] = [];
  const taken = new Set<string>();
  const overridden: { fd: SolNode; sig: string }[] = [];
  for (const b of linOf(g, cd)) {
    for (const fd of nodesOf(b, "nodes")) {
      if (fd.nodeType !== "FunctionDefinition") continue;
      if (fnKind(fd) === "constructor" && b !== cd) continue;
      if (viewHelperOf(fd)) continue;
      const sig = sigOf(fd);
      if (taken.has(sig)) {
        overridden.push({ fd, sig });
        continue;
      }
      if (!bool(fd, "implemented") || !child(fd, "body")) continue;
      taken.add(sig);
      picks.push({ fd, sig, base: baseNameOf(fd), definedIn: b });
    }
  }
  const count = new Map<string, number>();
  for (const p of picks) count.set(p.base, (count.get(p.base) ?? 0) + 1);
  const nameOf = (p: Pick) => ((count.get(p.base) ?? 0) > 1 ? `${p.base}(${paramTypes(p.fd).join(",")})` : p.base);
  return { picks, overridden, nameOf };
}

function convertContract(g: Global, cd: SolNode, kind: "contract" | "library"): FrontendContract {
  const contractName = str(cd, "name");
  const file = fileOf(g, cd);
  const lin = linOf(g, cd);
  const kept: KeptVars =
    kind === "contract" ? keptVars({ byId: g.byId, pre05: !g.scoped, pre06: g.pre06, where: (n) => ({ file: fileOf(g, n).name, line: lineOf(g, n) }) }, lin) : new Map();

  const stateVars: string[] = [];
  const publicVars: string[] = [];
  for (const b of lin) {
    for (const v of nodesOf(b, "nodes")) {
      if (v.nodeType !== "VariableDeclaration" || !bool(v, "stateVariable")) continue;
      if (bool(v, "constant") || ["constant", "immutable"].includes(str(v, "mutability"))) continue;
      if (str(v, "visibility") === "public" && !publicVars.includes(str(v, "name"))) publicVars.push(str(v, "name"));
      if (!stateVars.includes(str(v, "name"))) stateVars.push(str(v, "name"));
    }
  }

  const { picks, overridden, nameOf } = pickFns(g, cd);

  const fnNameById = new Map<number, string>();
  const fnNameBySig = new Map<string, string>();
  for (const p of picks) {
    fnNameById.set(p.fd.id, nameOf(p));
    fnNameBySig.set(p.sig, nameOf(p));
  }
  for (const o of overridden) {
    const nm = fnNameBySig.get(o.sig);
    if (nm) fnNameById.set(o.fd.id, nm);
  }

  const base: Ctx = {
    ...g,
    contractName,
    file,
    fnNameById,
    fnNameBySig,
    stateVars: new Set(stateVars),
    lin,
    writtenIn: cd,
    picked: new Set(picks.map((p) => p.fd.id)),
    superCopies: new Map(),
    kept,
  };

  const modifiers: ModifierDef[] = [];
  const modNames = new Set<string>();
  for (const b of lin) {
    for (const md of nodesOf(b, "nodes")) {
      if (md.nodeType !== "ModifierDefinition" || modNames.has(str(md, "name")) || !child(md, "body")) continue;
      modNames.add(str(md, "name"));
      const c: Ctx = { ...base, fnName: `modifier ${str(md, "name")}`, file: fileOf(g, md), writtenIn: b };
      modifiers.push({ name: str(md, "name"), params: paramNames(md), body: stmts(c, child(md, "body")) });
      checkShadow(c, md);
    }
  }

  const functions: FnDef[] = [];
  const fns: FnMeta[] = [];
  for (const p of picks) {
    const c: Ctx = { ...base, fnName: nameOf(p), file: fileOf(g, p.fd), writtenIn: p.definedIn };
    const uses = modifierUses(c, p.fd);
    functions.push({
      name: nameOf(p),
      params: paramNames(p.fd),
      paramLoc: paramLocOf(p.fd),
      body: stmts(c, child(p.fd, "body")),
      ...(uses.length > 0 ? { modifiers: uses } : {}),
    });
    fns.push({
      name: nameOf(p),
      astId: p.fd.id,
      kind: fnKind(p.fd),
      visibility: str(p.fd, "visibility"),
      stateMutability: str(p.fd, "stateMutability") || (bool(p.fd, "constant") ? "view" : bool(p.fd, "payable") ? "payable" : "nonpayable"),
      definedIn: str(p.definedIn, "name"),
      file: c.file.name,
      line: lineOf(g, p.fd),
      modifiers: uses.map((u) => u.name),
    });
    checkShadow(c, p.fd);
  }

  const own = picks.find((p) => fnKind(p.fd) === "constructor" && p.definedIn === cd);
  const creation = kind === "contract" ? creationOf(g, base, cd, lin, own && { fd: own.fd, name: nameOf(own) }) : [];

  const copied = new Set<number>();
  for (let todo = [...base.superCopies]; todo.length > 0; todo = [...base.superCopies].filter(([id]) => !copied.has(id))) {
    for (const [fid, name] of todo) {
      copied.add(fid);
      const fd = g.byId.get(fid)!;
      const ow = g.owner.get(fid)!;
      const c: Ctx = { ...base, fnName: name, file: fileOf(g, fd), writtenIn: ow };
      const uses = modifierUses(c, fd);
      functions.push({ name, params: paramNames(fd), paramLoc: paramLocOf(fd), body: stmts(c, child(fd, "body")), ...(uses.length > 0 ? { modifiers: uses } : {}) });
      fns.push({
        name,
        astId: fid,
        kind: fnKind(fd),
        visibility: "internal",
        stateMutability: str(fd, "stateMutability") || (bool(fd, "constant") ? "view" : bool(fd, "payable") ? "payable" : "nonpayable"),
        definedIn: str(ow, "name"),
        file: c.file.name,
        line: lineOf(g, fd),
        modifiers: uses.map((u) => u.name),
        superCopy: true,
      });
      checkShadow(c, fd);
    }
  }

  return {
    def: { name: contractName, file: file.name, stateVars, functions, modifiers, ...(creation.length > 0 ? { creation } : {}) },
    kind,
    astId: cd.id,
    file: file.name,
    line: lineOf(g, cd),
    fns,
    publicVars,
    kept: [...kept.values()],
  };
}

function creationOf(
  g: Global,
  base: Ctx,
  cd: SolNode,
  lin: SolNode[],
  ownCtor: { fd: SolNode; name: string } | undefined,
): FnDef[] {
  const refOf = (n: SolNode | null) => (n ? num(n, "referencedDeclaration") : null);
  const baseArgs = new Map<number, { args: SolNode[]; at: SolNode }>();
  for (const b of lin) {
    for (const spec of nodesOf(b, "baseContracts")) {
      const r = refOf(child(spec, "baseName"));
      if (r !== null && Array.isArray(spec.arguments)) baseArgs.set(r, { args: nodesOf(spec, "arguments"), at: b });
    }
    for (const fd of nodesOf(b, "nodes")) {
      if (fd.nodeType !== "FunctionDefinition" || fnKind(fd) !== "constructor") continue;
      for (const inv of nodesOf(fd, "modifiers")) {
        const ref = refNode(g, child(inv, "modifierName"));
        if (ref?.nodeType === "ContractDefinition") baseArgs.set(ref.id, { args: nodesOf(inv, "arguments"), at: b });
      }
    }
  }

  const params = ownCtor ? paramNames(ownCtor.fd) : [];
  const body: Stmt[] = [];
  const ctors: FnDef[] = [];
  const c: Ctx = { ...base, fnName: "<create>", writtenIn: cd };
  for (const b of [...lin].reverse()) {
    for (const v of nodesOf(b, "nodes")) {
      if (v.nodeType !== "VariableDeclaration" || !bool(v, "stateVariable") || bool(v, "constant") || str(v, "mutability") === "constant") continue;
      const init = child(v, "value");
      if (!init) continue;
      const cv: Ctx = { ...c, file: fileOf(g, v), writtenIn: b };
      body.push({ id: `n${v.id}`, at: atOf(v), k: "expr", e: assign(id(str(v, "name")), expr(cv, init)) });
    }
    const fd = nodesOf(b, "nodes").find((x) => x.nodeType === "FunctionDefinition" && fnKind(x) === "constructor");
    if (!fd || !child(fd, "body")) continue;
    if (b === cd) {
      if (ownCtor) body.push({ id: `c${fd.id}`, at: atOf(fd), k: "expr", e: { k: "call", callee: { k: "internal", name: ownCtor.name }, args: params.map(id) } });
      continue;
    }
    const name = `<ctor ${str(b, "name")}>`;
    const cb: Ctx = { ...base, fnName: name, file: fileOf(g, fd), writtenIn: b };
    const uses = modifierUses(cb, fd);
    ctors.push({ name, params: paramNames(fd), paramLoc: paramLocOf(fd), body: stmts(cb, child(fd, "body")), ...(uses.length > 0 ? { modifiers: uses } : {}) });
    const ba = baseArgs.get(b.id);
    const args = ba ? ba.args.map((a) => expr({ ...c, writtenIn: ba.at }, a)) : [];
    const argLoc = ba ? ba.args.map(dataLocOf) : [];
    body.push({ id: `c${fd.id}`, at: atOf(fd), k: "expr", e: { k: "call", callee: { k: "internal", name }, args, argLoc } });
  }
  return [{ name: "<create>", params, body }, ...ctors];
}

function modifierUses(c: Ctx, fd: SolNode): ModifierUse[] {
  const uses: ModifierUse[] = [];
  for (const inv of nodesOf(fd, "modifiers")) {
    const mn = child(inv, "modifierName");
    if (!mn || refNode(c, mn)?.nodeType === "ContractDefinition") continue;
    uses.push({ name: str(mn, "name"), args: nodesOf(inv, "arguments").map((a) => expr(c, a)) });
  }
  return uses;
}

export const paramLocOf = (fd: SolNode): DataLoc[] =>
  paramsOf(fd).map((p) => {
    const ts = typeString(p);
    const sl = str(p, "storageLocation");
    if (isStorageDecl(p)) return "storage";
    if (sl === "memory" || /\bmemory\b/.test(ts)) return "memory";
    if (sl === "calldata" || /\bcalldata\b/.test(ts)) return "calldata";
    if (sl === "default" && isRefType(ts)) return str(fd, "visibility") === "external" ? "calldata" : "memory";
    return "value";
  });

const isRefType = (ts: string): boolean => ts.startsWith("struct ") || ts === "bytes" || ts === "string" || /\]$/.test(ts);

export const dataLocOf = (n: SolNode): DataLoc => {
  const ts = typeString(n);
  if (/\bmemory\b/.test(ts)) return "memory";
  if (/\bcalldata\b/.test(ts)) return "calldata";
  if (/\bstorage\b/.test(ts)) return "storage";
  return "value";
};

function isStorageDecl(d: SolNode): boolean {
  const ts = typeString(d);
  return str(d, "storageLocation") === "storage" || /\bstorage\b/.test(ts) || ts.startsWith("mapping(");
}

const isLocalDecl = (d: SolNode | null): boolean => d?.nodeType === "VariableDeclaration" && !bool(d, "stateVariable") && !isStorageDecl(d);

function checkShadow(c: Ctx, def: SolNode): void {
  const seen = new Set<string>();
  walk(def, (n) => {
    if (n.nodeType !== "VariableDeclaration" || bool(n, "stateVariable")) return;
    const name = str(n, "name");
    if (!c.stateVars.has(name) || seen.has(name) || !isStorageDecl(n)) return;
    seen.add(name);
    note(c, n, "approx", `ローカル変数 ${name} が同名の状態変数を隠している（段 R はこの名前への書き込みを storage とみなす）`);
  });
}

function stmts(c: Ctx, n: SolNode | null): Stmt[] {
  if (!n) return [];
  if (n.nodeType === "Block") return nodesOf(n, "statements").map((s) => stmt(c, s));
  if (n.nodeType === "UncheckedBlock") return nodesOf(n, "statements").map((s) => stmt({ ...c, checked: false }, s));
  return [stmt(c, n)];
}

function builtinName(c: Ctx, callee: SolNode | null): string | null {
  if (!callee || callee.nodeType !== "Identifier") return null;
  return refNode(c, callee) ? null : str(callee, "name");
}

function stmt(c: Ctx, n: SolNode): Stmt {
  const base = { id: `n${n.id}`, at: atOf(n) };
  switch (n.nodeType) {
    case "Block":
      return { ...base, k: "block", body: nodesOf(n, "statements").map((s) => stmt(c, s)) };
    case "UncheckedBlock":
      return { ...base, k: "block", body: nodesOf(n, "statements").map((s) => stmt({ ...c, checked: false }, s)) };

    case "ExpressionStatement": {
      const e = child(n, "expression");
      if (!e) return { ...base, k: "expr", e: lit("") };
      if (e.nodeType === "FunctionCall") {
        const callee = child(e, "expression");
        const b = builtinName(c, callee);
        if (b === "require" || b === "assert") {
          const [cond] = nodesOf(e, "arguments");
          return { ...base, k: "require", kind: b, e: cond ? expr(c, cond) : lit(true) };
        }
        if (b === "revert") return { ...base, k: "revert" };
        if (callee?.nodeType === "Identifier" && refNode(c, callee)?.nodeType === "EventDefinition") {
          return { ...base, k: "emit", name: str(callee, "name"), args: nodesOf(e, "arguments").map((a) => expr(c, a)) };
        }
      }
      return { ...base, k: "expr", e: expr(c, e) };
    }

    case "VariableDeclarationStatement": {
      const raw = list(n, "declarations");
      const decls = raw.filter((d): d is SolNode => d !== null);
      const init = child(n, "initialValue");
      const d = decls[0];
      const slot = raw.length > 1 && d ? raw.indexOf(d) : undefined;
      if (!d) return { ...base, k: "expr", e: init ? expr(c, init) : lit("") };
      if (decls.length > 1) {
        note(c, n, "approx", `複数の宣言（${decls.map((x) => str(x, "name")).join(", ")}）を先頭の ${str(d, "name")} に代表させた`);
      }
      const loc = str(d, "storageLocation");
      const ptr =
        loc === "storage" ||
        /storage pointer/.test(typeString(d)) ||
        (loc !== "memory" && child(d, "typeName") === null && /storage (ref|pointer)$/.test(typeString(init)));
      return {
        ...base,
        k: "let",
        x: str(d, "name") || "_",
        ...(init ? { e: expr(c, init) } : {}),
        ...(ptr ? { ptr: true } : {}),
        ...(slot !== undefined ? { slot } : {}),
        ...(!init && !ptr && c.scoped ? { scoped: true } : {}),
      };
    }

    case "IfStatement":
      return {
        ...base,
        k: "if",
        e: expr(c, child(n, "condition")!),
        thn: stmts(c, child(n, "trueBody")),
        els: stmts(c, child(n, "falseBody")),
      };

    case "WhileStatement":
      return { ...base, k: "while", e: expr(c, child(n, "condition")!), body: stmts(c, child(n, "body")) };

    case "DoWhileStatement":
      return { ...base, k: "doWhile", e: expr(c, child(n, "condition")!), body: stmts(c, child(n, "body")) };

    case "ForStatement": {
      const init = child(n, "initializationExpression");
      const cond = child(n, "condition");
      const upd = child(n, "loopExpression");
      return {
        ...base,
        k: "for",
        ...(init ? { init: stmt(c, init) } : {}),
        ...(cond ? { e: expr(c, cond) } : {}),
        ...(upd ? { update: stmt(c, upd) } : {}),
        body: stmts(c, child(n, "body")),
      };
    }

    case "Break":
      return { ...base, k: "break" };
    case "Continue":
      return { ...base, k: "continue" };

    case "Return": {
      const e = child(n, "expression");
      return { ...base, k: "return", ...(e ? { e: expr(c, e) } : {}) };
    }

    case "Throw":
    case "RevertStatement":
      return { ...base, k: "revert" };

    case "EmitStatement": {
      const call = child(n, "eventCall")!;
      return {
        ...base,
        k: "emit",
        name: calleeText(child(call, "expression")),
        args: nodesOf(call, "arguments").map((a) => expr(c, a)),
      };
    }

    case "TryStatement": {
      const [ok, ...catches] = nodesOf(n, "clauses");
      return {
        ...base,
        k: "try",
        e: expr(c, child(n, "externalCall")!),
        ok: ok ? stmts(c, child(ok, "block")) : [],
        catches: catches.map((cl) => {
          const pl = child(cl, "parameters");
          const param = pl ? nodesOf(pl, "parameters")[0] : undefined;
          return { ...(param ? { param: str(param, "name") } : {}), body: stmts(c, child(cl, "block")) };
        }),
      };
    }

    case "InlineAssembly":
      return { ...base, k: "asm", code: sliceSrc(c.file.content, n).replace(/^assembly\s*/, "").replace(/\s+/g, " ") };

    case "PlaceholderStatement":
      return { ...base, k: "placeholder" };

    default:
      note(c, n, "unsupported", `文 ${n.nodeType} は対応表に無い（プレースホルダの式文に置き換えた）`);
      return { ...base, k: "expr", e: lit(`<${n.nodeType}>`) };
  }
}

function calleeText(n: SolNode | null): string {
  if (!n) return "?";
  if (n.nodeType === "Identifier") return str(n, "name");
  if (n.nodeType === "MemberAccess") return `${calleeText(child(n, "expression"))}.${str(n, "memberName")}`;
  return n.nodeType;
}

const UNARY = new Set(["++", "--", "delete", "!", "-", "~"]);

const isIntType = (ts: string) => /^u?int\d*$/.test(ts);
const nonZeroLit = (n: SolNode | null) => {
  if (!n || n.nodeType !== "Literal" || str(n, "kind") !== "number") return false;
  const v = typeof n.value === "string" ? n.value : "";
  return /^(0x[0-9a-fA-F_]+|[0-9_]+(\.[0-9_]+)?(e[0-9]+)?)$/.test(v) && !/^(0x)?[0_.]+(e[0-9]+)?$/.test(v);
};
export function indexMayRevert(ts: string, idx: SolNode | null): boolean {
  if (ts.startsWith("mapping(") || ts.startsWith("type(")) return false;
  const arr = /\[(\d*)\]( (storage|memory|calldata)( ref| pointer| slice)?)?$/.exec(ts);
  const bytes = /^bytes(\d*)( |$)/.exec(ts);
  if (!arr && !bytes) return false;
  const len = arr ? arr[1] : bytes![1];
  const k = idx?.nodeType === "Literal" && typeof idx.value === "string" && /^\d+$/.test(idx.value) ? Number(idx.value) : null;
  return !(len && k !== null && k < Number(len));
}
function arithChk(c: Ctx, op: string, ts: string, rhs: SolNode | null): boolean {
  if (!isIntType(ts)) return false;
  if (op === "/" || op === "%") return !nonZeroLit(rhs);
  return c.checked && (op === "+" || op === "-" || op === "*" || op === "**");
}
const chk = (on: boolean) => (on ? { chk: true as const } : {});

function expr(c: Ctx, n: SolNode): Expr {
  switch (n.nodeType) {
    case "Literal": {
      const kind = str(n, "kind");
      const v = typeof n.value === "string" ? n.value : str(n, "hexValue");
      const sub = str(n, "subdenomination");
      if (kind === "bool") return lit(v === "true");
      if (kind === "number" && !sub && /^\d+$/.test(v) && Number.isSafeInteger(Number(v))) return lit(Number(v));
      return lit(sub ? `${v} ${sub}` : v);
    }

    case "Identifier": {
      const name = str(n, "name");
      if (c.stateVars.has(name) && isLocalDecl(refNode(c, n))) return { k: "id", x: name, loc: true };
      return id(name);
    }

    case "IndexAccess": {
      const i = child(n, "indexExpression");
      const b = child(n, "baseExpression")!;
      return { k: "index", base: expr(c, b), idx: i ? expr(c, i) : lit("*"), ...chk(indexMayRevert(typeString(b), i)) };
    }

    case "IndexRangeAccess": {
      const s = child(n, "startExpression");
      const e = child(n, "endExpression");
      return {
        k: "index",
        base: expr(c, child(n, "baseExpression")!),
        idx: bin(":", s ? expr(c, s) : lit(0), e ? expr(c, e) : lit("end")),
        chk: true,
      };
    }

    case "MemberAccess": {
      const b = child(n, "expression")!;
      const f = str(n, "memberName");
      const bal = f === "balance" && /^(address( payable)?|contract .*)$/.test(typeString(b));
      return { k: "member", base: expr(c, b), f, ...(bal ? { bal: true as const } : {}) };
    }

    case "BinaryOperation": {
      const op = str(n, "operator");
      const r = child(n, "rightExpression")!;
      return { ...bin(op, expr(c, child(n, "leftExpression")!), expr(c, r)), ...chk(arithChk(c, op, typeString(n), r)) };
    }

    case "UnaryOperation": {
      const op = str(n, "operator");
      const sub = expr(c, child(n, "subExpression")!);
      if (op === "+") return sub;
      if (!UNARY.has(op)) {
        note(c, n, "unsupported", `単項演算子 ${op} は対応表に無い`);
        return sub;
      }
      const ts = typeString(n);
      const on = c.checked && isIntType(ts) && (op === "++" || op === "--" || (op === "-" && ts.startsWith("int")));
      return { k: "un", op: op as "++", sub, prefix: bool(n, "prefix"), ...chk(on) };
    }

    case "Conditional":
      return {
        k: "cond",
        c: expr(c, child(n, "condition")!),
        t: expr(c, child(n, "trueExpression")!),
        f: expr(c, child(n, "falseExpression")!),
      };

    case "Assignment": {
      const lhs = child(n, "leftHandSide")!;
      if (lhs.nodeType === "TupleExpression" && list(lhs, "components").filter(Boolean).length > 1) {
        note(c, n, "approx", "タプルへの代入。左辺の書き込みはアクセスパスに解決できない");
      }
      const op = str(n, "operator");
      const rhs = child(n, "rightHandSide")!;
      const on = op !== "=" && arithChk(c, op.slice(0, -1), typeString(n), rhs);
      const comps = lhs.nodeType === "TupleExpression" ? list(lhs, "components") : [];
      const one = comps.filter(Boolean);
      const slot = comps.length > 1 && one.length === 1 ? comps.indexOf(one[0]!) : undefined;
      return { ...assign(expr(c, lhs), expr(c, rhs), op), ...chk(on), ...(slot !== undefined ? { slot } : {}) };
    }

    case "TupleExpression": {
      const comps = list(n, "components").filter((x): x is SolNode => x !== null);
      if (comps.length === 1 && !bool(n, "isInlineArray")) return expr(c, comps[0]!);
      if (comps.length === 0) return lit("()");
      const es = comps.map((x) => expr(c, x));
      let acc = es[es.length - 1]!;
      for (let i = es.length - 2; i >= 0; i--) acc = bin(",", es[i]!, acc);
      return acc;
    }

    case "ElementaryTypeNameExpression": {
      const tn = n.typeName;
      return id(typeof tn === "string" ? tn : str(child(n, "typeName") ?? n, "name") || "type");
    }

    case "FunctionCall":
      return callExpr(c, n);

    case "FunctionCallOptions":
      return expr(c, child(n, "expression")!);

    case "NewExpression":
      return id(`new ${typeString(child(n, "typeName"))}`);

    default:
      note(c, n, "unsupported", `式 ${n.nodeType} は対応表に無い（プレースホルダのリテラルに置き換えた）`);
      return lit(`<${n.nodeType}>`);
  }
}

const LOW = new Set(["call", "delegatecall", "callcode", "send", "transfer"]);
const GLOBALS = new Set(["abi", "msg", "block", "tx", "string", "bytes"]);

export function superTargetIn(lin: SolNode[], writtenIn: SolNode, ref: SolNode | null): SolNode | null {
  if (ref?.nodeType !== "FunctionDefinition") return null;
  const i = lin.findIndex((b) => b.id === writtenIn.id);
  if (i < 0) return null;
  const sig = sigOf(ref);
  for (const b of lin.slice(i + 1)) {
    const fd = nodesOf(b, "nodes").find((x) => x.nodeType === "FunctionDefinition" && sigOf(x) === sig && bool(x, "implemented") && child(x, "body"));
    if (fd) return fd;
  }
  return null;
}

function superTarget(c: Ctx, ref: SolNode | null): SolNode | null {
  return superTargetIn(c.lin, c.writtenIn, ref);
}

function superCopyName(c: Ctx, fd: SolNode): string {
  const ow = c.owner.get(fd.id);
  const name = `<super ${ow ? str(ow, "name") : "?"}.${c.ownFnName.get(fd.id) ?? str(fd, "name")}>`;
  return [...c.superCopies.values()].includes(name) ? `${name.slice(0, -1)}#${fd.id}>` : name;
}

function callExpr(c: Ctx, n: SolNode): Expr {
  const kind = str(n, "kind");
  const argNodes = nodesOf(n, "arguments");
  if (kind === "typeConversion" || bool(n, "type_conversion")) {
    return argNodes[0] ? expr(c, argNodes[0]) : lit("");
  }

  let calleeN = child(n, "expression")!;
  let valueN: SolNode | null = null;
  for (;;) {
    if (calleeN.nodeType === "FunctionCallOptions") {
      const names = Array.isArray(calleeN.names) ? (calleeN.names as string[]) : [];
      const opts = nodesOf(calleeN, "options");
      const vi = names.indexOf("value");
      if (vi >= 0 && opts[vi]) valueN = opts[vi]!;
      calleeN = child(calleeN, "expression")!;
      continue;
    }
    const inner = calleeN.nodeType === "FunctionCall" ? child(calleeN, "expression") : null;
    if (inner?.nodeType === "MemberAccess") {
      const m = str(inner, "memberName");
      if ((m === "value" || m === "gas") && typeString(child(inner, "expression")).startsWith("function")) {
        if (m === "value") valueN = nodesOf(calleeN, "arguments")[0] ?? valueN;
        calleeN = child(inner, "expression")!;
        continue;
      }
    }
    break;
  }

  const args = () => argNodes.map((a) => expr(c, a));
  const value = () => (valueN ? { value: expr(c, valueN) } : {});
  const call = (callee: Callee, as: Expr[] = args(), al: DataLoc[] = argNodes.map(dataLocOf)): Expr =>
    callee.k === "internal" ? { k: "call", callee, args: as, ...value(), argLoc: al } : { k: "call", callee, args: as, ...value() };

  if (kind === "structConstructorCall" || bool(n, "isStructConstructorCall")) {
    return call({ k: "builtin", name: `struct ${calleeText(calleeN)}` });
  }

  if (calleeN.nodeType === "NewExpression") {
    const tn = child(calleeN, "typeName");
    if (tn && /^contract /.test(typeString(tn))) {
      const pn = child(tn, "pathNode");
      const r = num(tn, "referencedDeclaration") ?? (pn ? num(pn, "referencedDeclaration") : null);
      return call({ k: "new", name: typeString(tn).replace(/^contract /, ""), ...(r !== null ? { id: r } : {}) });
    }
    return call({ k: "builtin", name: "new[]" });
  }

  if (calleeN.nodeType === "MemberAccess") {
    const m = str(calleeN, "memberName");
    const baseN = child(calleeN, "expression")!;
    const bt = typeString(baseN);
    const recv = () => expr(c, baseN);
    const ref = refNode(c, calleeN);
    const refOwner = ref?.nodeType === "FunctionDefinition" ? (c.owner.get(ref.id) ?? null) : null;

    if (/^address( payable)?$/.test(bt)) {
      if (LOW.has(m)) return call({ k: "low", recv: recv(), name: m as "call" });
      if (m === "staticcall") return call({ k: "builtin", name: "staticcall", recv: recv() });
    }
    if (bt.startsWith("type(library ") || (refOwner && str(refOwner, "contractKind") === "library")) {
      const lib = refOwner ? str(refOwner, "name") : bt.replace(/^type\(library (.*)\)$/, "$1");
      const as = bt.startsWith("type(") ? args() : [recv(), ...args()];
      const al = bt.startsWith("type(") ? argNodes.map(dataLocOf) : [dataLocOf(baseN), ...argNodes.map(dataLocOf)];
      const own = ref && refOwner === c.owner.get(ref.id) && refOwner && str(refOwner, "name") === c.contractName ? c.fnNameById.get(ref.id) : undefined;
      if (own && ["internal", "private"].includes(str(ref!, "visibility"))) return call({ k: "internal", name: own }, as, al);
      return call({ k: "internal", name: `${lib}.${(ref && c.libFnName.get(ref.id)) ?? m}` }, as, al);
    }
    if (baseN.nodeType === "Identifier" && str(baseN, "name") === "super") {
      const t = superTarget(c, ref);
      if (!t) {
        note(c, n, "approx", `super.${m}() の呼び先が線形化に見つからない（未解決の内部呼び出し）`);
        return call({ k: "internal", name: `super.${m}` });
      }
      if (c.picked.has(t.id)) return call({ k: "internal", name: c.fnNameById.get(t.id)! });
      let name = c.superCopies.get(t.id);
      if (name === undefined) {
        name = superCopyName(c, t);
        c.superCopies.set(t.id, name);
      }
      return call({ k: "internal", name });
    }
    if ((m === "push" || m === "pop") && (bt.includes("[]") || bt.startsWith("bytes"))) {
      return call({ k: "builtin", name: m, recv: recv() });
    }
    if ((baseN.nodeType === "Identifier" && GLOBALS.has(str(baseN, "name"))) || baseN.nodeType === "ElementaryTypeNameExpression") {
      return call({ k: "builtin", name: `${calleeText(baseN) === "ElementaryTypeNameExpression" ? typeString(baseN).replace(/^type\((.*)\)$/, "$1") : calleeText(baseN)}.${m}` });
    }
    if (bt.startsWith("type(contract ") && ref?.nodeType === "FunctionDefinition") {
      if (!c.picked.has(ref.id) && bool(ref, "implemented") && child(ref, "body")) {
        let name = c.superCopies.get(ref.id);
        if (name === undefined) {
          name = superCopyName(c, ref);
          c.superCopies.set(ref.id, name);
        }
        return call({ k: "internal", name });
      }
      return call({ k: "internal", name: c.fnNameById.get(ref.id) ?? `${bt.replace(/^type\(contract (.*)\)$/, "$1")}.${m}` });
    }
    if (bt.startsWith("contract ")) {
      const selfCall = baseN.nodeType === "Identifier" && str(baseN, "name") === "this";
      const staticCall = c.staticView && !selfCall && /\) (view|pure) external/.test(typeString(calleeN));
      const kr = baseN.nodeType === "Identifier" ? num(baseN, "referencedDeclaration") : null;
      const km = kr !== null ? c.kept.get(kr) : undefined;
      const kept = km ? { ...km, view: /\) (view|pure) external/.test(typeString(calleeN)), at: { file: fileOf(c, calleeN).name, line: lineOf(c, calleeN) } } : undefined;
      return call({ k: "external", recv: recv(), name: m, ...(staticCall ? { staticCall: true as const } : {}), ...(kept ? { kept } : {}) });
    }

    note(c, n, "approx", `呼び出し先を分類できない（${bt || baseN.nodeType}.${m}）。保守的に外部呼び出しとした`);
    return call({ k: "external", recv: recv(), name: m });
  }

  if (calleeN.nodeType === "Identifier") {
    const name = str(calleeN, "name");
    const ref = refNode(c, calleeN);
    if (!ref) {
      if (name === "selfdestruct" || name === "suicide") return call({ k: "builtin", name: "selfdestruct" });
      return call({ k: "builtin", name });
    }
    switch (ref.nodeType) {
      case "FunctionDefinition": {
        const vh = viewHelperOf(ref);
        if (vh && argNodes.length === vh.params.length + 1) {
          return call({ k: "external", recv: expr(c, argNodes[0]!), name: vh.fn, staticCall: true }, argNodes.slice(1).map((a) => expr(c, a)));
        }
        const resolved = c.fnNameById.get(ref.id) ?? c.fnNameBySig.get(sigOf(ref));
        if (!resolved && !c.owner.has(ref.id)) {
          note(c, n, "approx", `ファイル直下の関数 ${name} の呼び出し（未解決の内部呼び出し）`);
        }
        return call({ k: "internal", name: resolved ?? name });
      }
      case "EventDefinition":
        return call({ k: "builtin", name: `emit ${name}` });
      case "ErrorDefinition":
        return call({ k: "builtin", name: `error ${name}` });
      case "ContractDefinition":
        return argNodes[0] ? expr(c, argNodes[0]) : lit("");
      default:
        note(c, n, "approx", `関数型の値 ${name}（${ref.nodeType}）の呼び出し。保守的に外部呼び出しとした`);
        return call({ k: "external", recv: id(name), name: "<fn>" });
    }
  }

  note(c, n, "approx", `呼び出し先 ${calleeN.nodeType} を分類できない。保守的に外部呼び出しとした`);
  return call({ k: "external", recv: expr(c, calleeN), name: "<dynamic>" });
}
