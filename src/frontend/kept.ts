import type { KeptMark } from "../ir/surface.ts";
import { bool, child, isNode, nodesOf, num, str, type SolNode } from "./solc_ast.ts";

export interface KeptEnv {
  byId: Map<number, SolNode>;
  pre05: boolean;
  pre06: boolean;
  where: (n: SolNode) => { file: string; line: number };
}

export type KeptVars = Map<number, KeptMark>;

const isCtor = (fd: SolNode | null, cd: SolNode): boolean =>
  !!fd && (str(fd, "kind") === "constructor" || bool(fd, "isConstructor") || (str(fd, "kind") === "" && str(fd, "name") !== "" && str(fd, "name") === str(cd, "name")));

function unwrap(n: SolNode | null): SolNode | null {
  let e = n;
  while (e && e.nodeType === "FunctionCall" && (str(e, "kind") === "typeConversion" || bool(e, "type_conversion"))) e = nodesOf(e, "arguments")[0] ?? null;
  return e;
}

function newTarget(n: SolNode | null): number | null {
  const e = unwrap(n);
  const ne = e?.nodeType === "FunctionCall" ? child(e, "expression") : null;
  if (ne?.nodeType !== "NewExpression") return null;
  const tn = child(ne, "typeName");
  const pn = tn ? child(tn, "pathNode") : null;
  return (tn && num(tn, "referencedDeclaration")) ?? (pn ? num(pn, "referencedDeclaration") : null);
}

function lhsIds(n: SolNode | null): SolNode[] {
  if (!n) return [];
  if (n.nodeType === "Identifier") return [n];
  if (n.nodeType === "TupleExpression") return nodesOf(n, "components").flatMap((x) => lhsIds(x));
  return [];
}

interface Scope {
  cd: SolNode;
  fd: SolNode | null;
  init: SolNode | null;
  md: SolNode | null;
}

function each(n: unknown, sc: Scope, f: (n: SolNode, sc: Scope) => void): void {
  if (Array.isArray(n)) {
    for (const x of n) each(x, sc, f);
    return;
  }
  if (!isNode(n)) return;
  let s = sc;
  if (n.nodeType === "FunctionDefinition") s = { ...sc, fd: n, init: null, md: null };
  else if (n.nodeType === "ModifierDefinition") s = { ...sc, fd: null, init: null, md: n };
  else if (n.nodeType === "VariableDeclaration" && bool(n, "stateVariable")) s = { ...sc, fd: null, init: n, md: null };
  f(n, s);
  for (const [k, v] of Object.entries(n)) {
    if (k === "typeDescriptions" || k === "src" || k === "id") continue;
    if (typeof v === "object" && v !== null) each(v, s, f);
  }
}

export function keptVars(env: KeptEnv, lin: SolNode[]): KeptVars {
  const out: KeptVars = new Map();
  const vars = new Map<number, SolNode>();
  for (const b of lin) {
    for (const v of nodesOf(b, "nodes")) {
      if (v.nodeType !== "VariableDeclaration" || !bool(v, "stateVariable")) continue;
      if (bool(v, "constant") || ["constant", "immutable"].includes(str(v, "mutability"))) continue;
      const ts = String((v.typeDescriptions as { typeString?: string } | undefined)?.typeString ?? "");
      if (ts.startsWith("contract ")) vars.set(v.id, v);
    }
  }
  if (vars.size === 0) return out;

  const scope = new Map<number, SolNode>(lin.map((b) => [b.id, b]));
  for (let changed = true; changed; ) {
    changed = false;
    for (const b of [...scope.values()]) {
      each(nodesOf(b, "nodes"), { cd: b, fd: null, init: null, md: null }, (n) => {
        const r = num(n, "referencedDeclaration");
        const d = r === null ? undefined : env.byId.get(r);
        const owner = d && d.nodeType !== "ContractDefinition" ? ownerOf(env, d) : d;
        if (owner?.nodeType === "ContractDefinition" && str(owner, "contractKind") === "library" && !scope.has(owner.id)) {
          scope.set(owner.id, owner);
          changed = true;
        }
      });
    }
  }

  let anywhere = false;
  const writes = new Map<number, { ok: boolean; target: number | null; at: SolNode; init: boolean }[]>();
  const lenWrite = (e: SolNode | null) => {
    if (!e || e.nodeType !== "MemberAccess" || str(e, "memberName") !== "length") return false;
    const base = child(e, "expression");
    const ts = String((base?.typeDescriptions as { typeString?: string } | undefined)?.typeString ?? "");
    return /\[\d*\] storage/.test(ts);
  };
  for (const b of scope.values()) {
    each(nodesOf(b, "nodes"), { cd: b, fd: null, init: null, md: null }, (n, sc) => {
      if (n.nodeType === "InlineAssembly") anywhere = true;
      if (n.nodeType === "MemberAccess" && ["delegatecall", "callcode"].includes(str(n, "memberName"))) anywhere = true;
      if (env.pre05 && n.nodeType === "VariableDeclarationStatement" && !child(n, "initialValue")) {
        for (const d of nodesOf(n, "declarations")) {
          const ts = String((d.typeDescriptions as { typeString?: string } | undefined)?.typeString ?? "");
          if (["storage", "default"].includes(str(d, "storageLocation")) && /^(struct |mapping\(|.*\[\d*\]( storage.*)?$)/.test(ts)) anywhere = true;
        }
      }
      if (env.pre06) {
        if (n.nodeType === "Assignment" && lenWrite(child(n, "leftHandSide"))) anywhere = true;
        if (n.nodeType === "UnaryOperation" && ["++", "--"].includes(str(n, "operator")) && lenWrite(child(n, "subExpression"))) anywhere = true;
      }
      let ids: SolNode[] = [];
      let rhs: SolNode | null = null;
      if (n.nodeType === "Assignment") {
        ids = lhsIds(child(n, "leftHandSide"));
        if (str(n, "operator") === "=" && child(n, "leftHandSide")?.nodeType === "Identifier") rhs = child(n, "rightHandSide");
      } else if (n.nodeType === "UnaryOperation" && str(n, "operator") === "delete") ids = lhsIds(child(n, "subExpression"));
      for (const id of ids) {
        const r = num(id, "referencedDeclaration");
        if (r === null || !vars.has(r)) continue;
        const target = rhs ? newTarget(rhs) : null;
        const ok = target !== null && sc.md === null && sc.init === null && isCtor(sc.fd, sc.cd);
        writes.set(r, [...(writes.get(r) ?? []), { ok, target, at: n, init: false }]);
      }
      if (n.nodeType === "VariableDeclaration" && vars.has(n.id) && child(n, "value")) {
        const target = newTarget(child(n, "value"));
        writes.set(n.id, [...(writes.get(n.id) ?? []), { ok: target !== null, target, at: n, init: true }]);
      }
    });
  }
  if (anywhere) return out;

  for (const [id, v] of vars) {
    const ws = writes.get(id) ?? [];
    if (ws.length === 0 || !ws.every((w) => w.ok)) continue;
    const ids = [...new Set(ws.map((w) => w.target!))];
    const names = ids.map((i) => str(env.byId.get(i) ?? ({} as SolNode), "name"));
    if (names.some((x) => x === "")) continue;
    const nameOf = (i: number) => str(env.byId.get(i)!, "name");
    out.set(id, { v: str(v, "name"), ids, names, view: false, news: ws.map((w) => ({ ...env.where(w.at), init: w.init, contract: nameOf(w.target!) })) });
  }
  return out;
}

function ownerOf(env: KeptEnv, d: SolNode): SolNode | undefined {
  const s = num(d, "scope");
  let o = s === null ? undefined : env.byId.get(s);
  for (let i = 0; o && o.nodeType !== "ContractDefinition" && i < 8; i++) {
    const s2 = num(o, "scope");
    o = s2 === null ? undefined : env.byId.get(s2);
  }
  return o?.nodeType === "ContractDefinition" ? o : undefined;
}
