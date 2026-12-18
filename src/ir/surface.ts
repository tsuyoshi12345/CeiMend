export type DataLoc = "storage" | "memory" | "calldata" | "value";

export interface KeptMark {
  v: string;
  ids: number[];
  names: string[];
  view: boolean;
  at?: { file: string; line: number };
  news: { file: string; line: number; init: boolean; contract: string }[];
}

export type Callee =
  | { k: "low"; recv: Expr; name: "call" | "delegatecall" | "callcode" | "send" | "transfer" }
  | { k: "external"; recv: Expr; name: string; staticCall?: true; kept?: KeptMark }
  | { k: "internal"; name: string }
  | { k: "builtin"; name: string; recv?: Expr }
  | { k: "new"; name: string; id?: number };

export type Expr =
  | { k: "lit"; v: number | string | boolean }
  | { k: "id"; x: string; loc?: true }
  | { k: "index"; base: Expr; idx: Expr; chk?: true }
  | { k: "member"; base: Expr; f: string; bal?: true }
  | { k: "bin"; op: string; l: Expr; r: Expr; chk?: true }
  | { k: "un"; op: "++" | "--" | "delete" | "!" | "-" | "~"; sub: Expr; prefix?: boolean; chk?: true }
  | { k: "cond"; c: Expr; t: Expr; f: Expr }
  | { k: "assign"; op: string; lhs: Expr; rhs: Expr; chk?: true; slot?: number }
  | { k: "call"; callee: Callee; args: Expr[]; value?: Expr; argLoc?: DataLoc[] };

export interface At {
  astId?: number;
  start?: number;
  len?: number;
}

export type Stmt = { id: string; at?: At } & (
  | { k: "let"; x: string; e?: Expr; ptr?: boolean; slot?: number; scoped?: boolean }
  | { k: "expr"; e: Expr }
  | { k: "require"; e: Expr; kind?: "require" | "assert" }
  | { k: "revert" }
  | { k: "if"; e: Expr; thn: Stmt[]; els: Stmt[] }
  | { k: "while"; e: Expr; body: Stmt[] }
  | { k: "for"; init?: Stmt; e?: Expr; update?: Stmt; body: Stmt[] }
  | { k: "doWhile"; e: Expr; body: Stmt[] }
  | { k: "break" }
  | { k: "continue" }
  | { k: "return"; e?: Expr }
  | { k: "try"; e: Expr; ok: Stmt[]; catches: { param?: string; body: Stmt[] }[] }
  | { k: "emit"; name: string; args: Expr[] }
  | { k: "asm"; code: string }
  | { k: "placeholder" }
  | { k: "block"; body: Stmt[] }
);

export interface ModifierUse {
  name: string;
  args: Expr[];
}

export interface FnDef {
  name: string;
  params: string[];
  paramLoc?: DataLoc[];
  body: Stmt[];
  modifiers?: ModifierUse[];
}

export interface ModifierDef {
  name: string;
  params: string[];
  body: Stmt[];
}

export interface ContractDef {
  name: string;
  stateVars: string[];
  functions: FnDef[];
  modifiers?: ModifierDef[];
  file?: string;
  creation?: FnDef[];
}

export function flattenStmts(stmts: Stmt[]): Stmt[] {
  return stmts.flatMap((s) => [s, ...flattenStmts(childrenOf(s))]);
}

export function childrenOf(s: Stmt): Stmt[] {
  switch (s.k) {
    case "if":
      return [...s.thn, ...s.els];
    case "while":
    case "doWhile":
      return s.body;
    case "for":
      return [...(s.init ? [s.init] : []), ...s.body, ...(s.update ? [s.update] : [])];
    case "try":
      return [...s.ok, ...s.catches.flatMap((c) => c.body)];
    case "block":
      return s.body;
    default:
      return [];
  }
}

export function subExprs(e: Expr): Expr[] {
  switch (e.k) {
    case "lit":
    case "id":
      return [e];
    case "index":
      return [e, ...subExprs(e.base), ...subExprs(e.idx)];
    case "member":
      return [e, ...subExprs(e.base)];
    case "bin":
      return [e, ...subExprs(e.l), ...subExprs(e.r)];
    case "un":
      return [e, ...subExprs(e.sub)];
    case "cond":
      return [e, ...subExprs(e.c), ...subExprs(e.t), ...subExprs(e.f)];
    case "assign":
      return [e, ...subExprs(e.lhs), ...subExprs(e.rhs)];
    case "call":
      return [
        e,
        ...(e.callee.k === "low" || e.callee.k === "external"
          ? subExprs(e.callee.recv)
          : e.callee.k === "builtin" && e.callee.recv
            ? subExprs(e.callee.recv)
            : []),
        ...e.args.flatMap(subExprs),
        ...(e.value ? subExprs(e.value) : []),
      ];
  }
}

export function showExpr(e: Expr): string {
  switch (e.k) {
    case "lit":
      return typeof e.v === "string" ? `"${e.v}"` : String(e.v);
    case "id":
      return e.x;
    case "index":
      return `${showExpr(e.base)}[${showExpr(e.idx)}]`;
    case "member":
      return `${showExpr(e.base)}.${e.f}`;
    case "bin":
      return `${showExpr(e.l)} ${e.op} ${showExpr(e.r)}`;
    case "un":
      return e.op === "delete"
        ? `delete ${showExpr(e.sub)}`
        : e.prefix
          ? `${e.op}${showExpr(e.sub)}`
          : `${showExpr(e.sub)}${e.op}`;
    case "cond":
      return `${showExpr(e.c)} ? ${showExpr(e.t)} : ${showExpr(e.f)}`;
    case "assign":
      return `${showExpr(e.lhs)} ${e.op} ${showExpr(e.rhs)}`;
    case "call": {
      const c = e.callee;
      const recv =
        c.k === "low" || c.k === "external"
          ? `${showExpr(c.recv)}.${c.name}`
          : c.k === "builtin"
            ? (c.recv ? `${showExpr(c.recv)}.${c.name}` : c.name)
            : c.k === "new"
              ? `new ${c.name}`
              : c.name;
      const val = e.value ? `{value: ${showExpr(e.value)}}` : "";
      return `${recv}${val}(${e.args.map(showExpr).join(", ")})`;
    }
  }
}

export function showStmt(s: Stmt): string {
  switch (s.k) {
    case "let":
      return `${s.x}${s.e ? ` = ${showExpr(s.e)}` : ""}`;
    case "expr":
      return showExpr(s.e);
    case "require":
      return `${s.kind ?? "require"}(${showExpr(s.e)})`;
    case "revert":
      return "revert()";
    case "if":
      return `if (${showExpr(s.e)})`;
    case "while":
      return `while (${showExpr(s.e)})`;
    case "for":
      return `for (…; ${s.e ? showExpr(s.e) : ""}; …)`;
    case "doWhile":
      return `do … while (${showExpr(s.e)})`;
    case "break":
      return "break";
    case "continue":
      return "continue";
    case "return":
      return `return${s.e ? ` ${showExpr(s.e)}` : ""}`;
    case "try":
      return `try ${showExpr(s.e)}`;
    case "emit":
      return `emit ${s.name}(${s.args.map(showExpr).join(", ")})`;
    case "asm":
      return `assembly { ${s.code} }`;
    case "placeholder":
      return "_";
    case "block":
      return "{ … }";
  }
}

export const id = (x: string): Expr => ({ k: "id", x });
export const lit = (v: number | string | boolean): Expr => ({ k: "lit", v });
export const idx = (base: Expr, i: Expr): Expr => ({ k: "index", base, idx: i });
export const mem = (base: Expr, f: string): Expr => ({ k: "member", base, f });
export const bin = (op: string, l: Expr, r: Expr): Expr => ({ k: "bin", op, l, r });
export const not = (sub: Expr): Expr => ({ k: "un", op: "!", sub, prefix: true });
export const assign = (lhs: Expr, rhs: Expr, op = "="): Expr => ({ k: "assign", op, lhs, rhs });
export const lowCall = (
  recv: Expr,
  name: "call" | "delegatecall" | "callcode" | "send" | "transfer",
  args: Expr[] = [],
  value?: Expr,
): Expr => ({ k: "call", callee: { k: "low", recv, name }, args, value });
export const extCall = (recv: Expr, name: string, args: Expr[] = []): Expr => ({
  k: "call",
  callee: { k: "external", recv, name },
  args,
});
export const intCall = (name: string, args: Expr[] = []): Expr => ({
  k: "call",
  callee: { k: "internal", name },
  args,
});
