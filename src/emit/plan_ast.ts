import type { SolNode } from "../frontend/solc_ast.ts";
import { isNode, nextId, walk } from "../frontend/solc_ast.ts";
import { findSeq } from "./reorder_ast.ts";

export interface SaveSlot {
  name: string;
  type: string;
  exprId: number;
  reads: number[];
  memParam?: number;
}

export interface T2Snap {
  name: string;
  type: string;
  lhs: number;
}

export interface T3Save {
  name: string;
  cond: number;
}

export interface T3Guard {
  cond: number;
  neg: boolean;
}

export interface T3Decl {
  stmt: number;
  decl: number;
  name: string;
}


export type PlanHoist = { kind: "move"; stmt: number } | { kind: "dup"; guard: T3Guard[]; decls: T3Decl[]; stmt: number };

export interface PlanSite {
  atId: number;
  late?: boolean;
  saves: SaveSlot[];
  conds: T3Save[];
  snaps: T2Snap[];
  hoists: PlanHoist[];
}

export interface PlanRestore {
  ifId: number;
  failIdx: number;
  items: { name: string; lhs: number }[];
}

export interface PlanEdit {
  file: string;
  contract: string;
  fnName: string;
  sites: PlanSite[];
  restores: PlanRestore[];
}

const BOOL = { typeIdentifier: "t_bool", typeString: "bool" };

export function applyPlanSaves(ast: Map<string, SolNode>, e: PlanEdit, opts: { pathNode: boolean }, late = false): string | null {
  for (const s of e.sites) {
    if (s.saves.length === 0 || !!s.late !== late) continue;
    const why = applySaveAt(ast, { file: e.file, atId: s.atId, saves: s.saves }, opts);
    if (why) return why;
  }
  return null;
}

export function applyPlanRest(ast: Map<string, SolNode>, e: PlanEdit): string | null {
  const root = ast.get(e.file);
  if (!root) return `ソースユニット ${e.file} が無い`;
  const byId = new Map<number, SolNode>();
  const parent = new Map<number, SolNode>();
  let next = nextId(ast.values());
  walk(root, (n, p) => {
    byId.set(n.id, n);
    if (p) parent.set(n.id, p);
  });
  const fresh = (n: SolNode, rename: Map<number, { id: number; name: string }> = new Map()): SolNode => {
    const c = structuredClone(n);
    walk(c, (m) => {
      if (typeof m.id === "number") m.id = next++;
      const to = m.nodeType === "Identifier" ? rename.get(m.referencedDeclaration as number) : undefined;
      if (to) {
        m.referencedDeclaration = to.id;
        m.name = to.name;
      }
    });
    return c;
  };
  const ident = (name: string, decl: number, src: string, td: unknown): SolNode => ({
    argumentTypes: null,
    id: next++,
    name,
    nodeType: "Identifier",
    overloadedDeclarations: [],
    referencedDeclaration: decl,
    src,
    typeDescriptions: structuredClone(td),
  });
  const paren = (x: SolNode): SolNode => ({
    argumentTypes: null,
    components: [x],
    id: next++,
    isConstant: false,
    isInlineArray: false,
    isLValue: false,
    isPure: false,
    lValueRequested: false,
    nodeType: "TupleExpression",
    src: x.src,
    typeDescriptions: { ...BOOL },
  });
  const not = (x: SolNode): SolNode => ({
    argumentTypes: null,
    id: next++,
    isConstant: false,
    isLValue: false,
    isPure: false,
    lValueRequested: false,
    nodeType: "UnaryOperation",
    operator: "!",
    prefix: true,
    src: x.src,
    subExpression: x,
    typeDescriptions: { ...BOOL },
  });
  const and = (l: SolNode, r: SolNode): SolNode => ({
    argumentTypes: null,
    commonType: { ...BOOL },
    id: next++,
    isConstant: false,
    isLValue: false,
    isPure: false,
    lValueRequested: false,
    leftExpression: l,
    nodeType: "BinaryOperation",
    operator: "&&",
    rightExpression: r,
    src: l.src,
    typeDescriptions: { ...BOOL },
  });
  const block = (src: string, statements: SolNode[]): SolNode => ({ id: next++, nodeType: "Block", src, statements });
  const removeStmt = (s: SolNode): string | null => {
    const seq = findSeq(root, s.id);
    if (seq) {
      seq.splice(seq.findIndex((x) => isNode(x) && x.id === s.id), 1);
      return null;
    }
    const p = parent.get(s.id);
    if (!p) return `文（astId ${s.id}）の親が無い`;
    for (const [k, v] of Object.entries(p)) {
      if (v === s) {
        (p as Record<string, unknown>)[k] = block(s.src as string, []);
        return null;
      }
    }
    return `文（astId ${s.id}）を取り除けない`;
  };

  const savedConds = new Map<number, { id: number; name: string }>();
  const condReplace: { condId: number; name: string; declId: number }[] = [];
  const removes: SolNode[] = [];
  const inserts: { atId: number; add: SolNode[] }[] = [];

  for (const site of e.sites) {
    const at = byId.get(site.atId);
    if (!at || !findSeq(root, at.id)) return `差し込み先の文（astId ${site.atId}）が文の配列の直接の子でない`;
    const scope = parent.get(at.id)?.id ?? at.id;
    const add: SolNode[] = [];
    for (const cs of site.conds) {
      const cond = byId.get(cs.cond);
      if (!cond) return `条件の式（astId ${cs.cond}）が無い`;
      const declId = next++;
      const decl: SolNode = {
        constant: false,
        id: declId,
        name: cs.name,
        nodeType: "VariableDeclaration",
        scope,
        src: cond.src,
        stateVariable: false,
        storageLocation: "default",
        typeDescriptions: { ...BOOL },
        typeName: { id: next++, name: "bool", nodeType: "ElementaryTypeName", src: cond.src, typeDescriptions: { ...BOOL } },
        value: null,
        visibility: "internal",
      };
      add.push({ assignments: [declId], declarations: [decl], id: next++, initialValue: fresh(cond), nodeType: "VariableDeclarationStatement", src: cond.src });
      savedConds.set(cs.cond, { id: declId, name: cs.name });
      condReplace.push({ condId: cs.cond, name: cs.name, declId });
    }
    for (const sn of site.snaps) {
      const lhs = byId.get(sn.lhs);
      if (!lhs) return `左辺（astId ${sn.lhs}）が無い`;
      const td = structuredClone(lhs.typeDescriptions);
      const decl: SolNode = {
        constant: false,
        id: next++,
        mutability: "mutable",
        name: sn.name,
        nodeType: "VariableDeclaration",
        scope,
        src: lhs.src,
        stateVariable: false,
        storageLocation: "default",
        typeDescriptions: td,
        typeName: elementary(sn.type, next++, lhs.src as string, td),
        value: null,
        visibility: "internal",
      };
      add.push({ assignments: [decl.id], declarations: [decl], id: next++, initialValue: { ...fresh(lhs), lValueRequested: false }, nodeType: "VariableDeclarationStatement", src: lhs.src });
    }
    for (const h of site.hoists) {
      const stmt = byId.get(h.stmt);
      if (!stmt) return `E の文（astId ${h.stmt}）が無い`;
      if (h.kind === "move") {
        add.push(stmt);
        removes.push(stmt);
        continue;
      }
      let guard: SolNode | null = null;
      for (const g of h.guard) {
        const cond = byId.get(g.cond);
        if (!cond) return `見張りの条件（astId ${g.cond}）が無い`;
        const sv = savedConds.get(g.cond);
        let term = sv ? ident(sv.name, sv.id, cond.src as string, BOOL) : paren(fresh(cond));
        if (g.neg) term = not(term);
        guard = guard ? and(guard, term) : term;
      }
      if (!guard) return `E（astId ${h.stmt}）に見張りが無い`;
      const rename = new Map<number, { id: number; name: string }>();
      const body: SolNode[] = [];
      for (const x of h.decls) {
        const ds = byId.get(x.stmt);
        if (ds?.nodeType !== "VariableDeclarationStatement") return `複製する宣言（astId ${x.stmt}）が無い`;
        const cpy = fresh(ds, rename);
        const vd = (cpy.declarations as SolNode[])[0]!;
        vd.name = x.name;
        cpy.assignments = [vd.id];
        rename.set(x.decl, { id: vd.id, name: x.name });
        body.push(cpy);
      }
      body.push(fresh(stmt, rename));
      add.push({ condition: guard, falseBody: null, id: next++, nodeType: "IfStatement", src: stmt.src, trueBody: block(stmt.src as string, body) });
      removes.push(stmt);
    }
    inserts.push({ atId: site.atId, add });
  }

  for (const s of removes) {
    const p = parent.get(s.id);
    if (!p) return `E（astId ${s.id}）の親が無い`;
    let done = false;
    for (const [k, v] of Object.entries(p)) {
      if (Array.isArray(v)) {
        const j = v.indexOf(s);
        if (j >= 0) {
          v.splice(j, 1);
          done = true;
          break;
        }
      } else if (v === s) {
        (p as Record<string, unknown>)[k] = block(s.src as string, []);
        done = true;
        break;
      }
    }
    if (!done) {
      const why = removeStmt(s);
      if (why) return why;
    }
  }
  for (const ins of inserts) {
    const seq = findSeq(root, ins.atId);
    const i = seq ? seq.findIndex((x) => isNode(x) && x.id === ins.atId) : -1;
    if (!seq || i < 0) return `差し込み先の文（astId ${ins.atId}）が配列から消えた`;
    seq.splice(i, 0, ...ins.add);
  }

  for (const r of condReplace) {
    const cond = byId.get(r.condId)!;
    const ifNode = parent.get(r.condId);
    if (ifNode?.nodeType !== "IfStatement" || !isNode(ifNode.condition) || (ifNode.condition as SolNode).id !== r.condId) return `条件（astId ${r.condId}）の親が IfStatement でない`;
    ifNode.condition = ident(r.name, r.declId, cond.src as string, BOOL);
  }

  for (const rs of e.restores) {
    const ifNode = byId.get(rs.ifId);
    if (ifNode?.nodeType !== "IfStatement") return `成否の分岐（astId ${rs.ifId}）が IfStatement でない`;
    const key = rs.failIdx === 0 ? "trueBody" : "falseBody";
    let side = isNode(ifNode[key]) ? (ifNode[key] as SolNode) : null;
    if (!side) {
      side = block((ifNode.trueBody as SolNode).src as string, []);
      ifNode[key] = side;
    } else if (side.nodeType !== "Block") {
      side = block(side.src as string, [side]);
      ifNode[key] = side;
    }
    const stmts: SolNode[] = [];
    for (const it of rs.items) {
      const lhs = byId.get(it.lhs);
      if (!lhs) return `復元の左辺（astId ${it.lhs}）が無い`;
      let fnNode: SolNode | undefined = ifNode;
      while (fnNode && fnNode.nodeType !== "FunctionDefinition" && fnNode.nodeType !== "ModifierDefinition") fnNode = parent.get(fnNode.id);
      const decl = findDecl(fnNode ?? root, it.name);
      if (!decl) return `復元の名前 ${it.name} の宣言が無い`;
      const td = structuredClone(lhs.typeDescriptions);
      const assign: SolNode = {
        argumentTypes: null,
        id: next++,
        isConstant: false,
        isLValue: false,
        isPure: false,
        lValueRequested: false,
        leftHandSide: { ...fresh(lhs), lValueRequested: true },
        nodeType: "Assignment",
        operator: "=",
        rightHandSide: ident(it.name, decl.id, lhs.src as string, td),
        src: lhs.src,
        typeDescriptions: structuredClone(td),
      };
      stmts.push({ expression: assign, id: next++, nodeType: "ExpressionStatement", src: lhs.src });
    }
    (side.statements as unknown[]).unshift(...stmts);
  }
  return null;
}

function findDecl(root: SolNode, name: string): SolNode | null {
  let hit: SolNode | null = null;
  walk(root, (n) => {
    if (!hit && n.nodeType === "VariableDeclaration" && n.name === name && n.stateVariable !== true) hit = n;
  });
  return hit;
}

function applySaveAt(ast: Map<string, SolNode>, e: { file: string; atId: number; saves: SaveSlot[] }, opts: { pathNode: boolean }): string | null {
  const root = ast.get(e.file);
  if (!root) return `ソースユニット ${e.file} が無い`;
  const byId = new Map<number, SolNode>();
  const parent = new Map<number, SolNode>();
  let next = nextId(ast.values());
  walk(root, (n, p) => {
    byId.set(n.id, n);
    if (p) parent.set(n.id, p);
  });
  const g = byId.get(e.atId);
  const owner = g && parent.get(g.id);
  const seq = g && findSeq(root, g.id);
  if (!g || !owner || !seq) return `差し込み先の文（astId ${e.atId}）が文の配列の直接の子でない`;

  const fresh = (n: SolNode): SolNode => {
    const c = structuredClone(n);
    walk(c, (m) => {
      if (typeof m.id === "number") m.id = next++;
    });
    return c;
  };
  const decls: SolNode[] = [];
  const swaps: { node: SolNode; with: SolNode }[] = [];
  let allById: Map<number, SolNode> | null = null;
  const anyNode = (id: number): SolNode | undefined => {
    if (!allById) {
      allById = new Map();
      for (const u of ast.values()) walk(u, (n) => void (typeof n.id === "number" && allById!.set(n.id, n)));
    }
    return allById.get(id);
  };
  for (const s of e.saves) {
    const expr = byId.get(s.exprId);
    if (!expr) return `退避する式（astId ${s.exprId}）が無い`;
    let td = structuredClone(expr.typeDescriptions) as { typeIdentifier?: string } | undefined;
    const src = expr.src;
    let typeName: SolNode | string;
    let storageLocation = "default";
    if (s.memParam !== undefined) {
      const pd = anyNode(s.memParam);
      if (!pd) return `退避の型にする引数の宣言（astId ${s.memParam}）が無い`;
      typeName = memTypeName(pd, anyNode, () => next++);
      td = structuredClone(pd.typeDescriptions) as { typeIdentifier?: string } | undefined;
      storageLocation = "memory";
    } else typeName = typeNode(s.type, td, next++, src, opts.pathNode, () => next++);
    if (typeof typeName === "string") return typeName;
    const decl: SolNode = {
      constant: false,
      id: next++,
      mutability: "mutable",
      name: s.name,
      nodeType: "VariableDeclaration",
      scope: owner.id,
      src,
      stateVariable: false,
      storageLocation,
      typeDescriptions: td,
      typeName,
      value: null,
      visibility: "internal",
    };
    decls.push({
      assignments: [decl.id],
      declarations: [decl],
      id: next++,
      initialValue: { ...fresh(expr), lValueRequested: false },
      nodeType: "VariableDeclarationStatement",
      src,
    });
    for (const rid of s.reads) {
      const r = byId.get(rid);
      if (!r) return `差し替える読み（astId ${rid}）が無い`;
      swaps.push({
        node: r,
        with: {
          argumentTypes: r.argumentTypes ?? null,
          id: next++,
          name: s.name,
          nodeType: "Identifier",
          overloadedDeclarations: [],
          referencedDeclaration: decl.id,
          src: r.src,
          typeDescriptions: structuredClone(r.typeDescriptions),
        },
      });
    }
  }

  for (const { node, with: w } of swaps) {
    const p = parent.get(node.id);
    if (!p || !replaceChild(p, node, w)) return `読み（astId ${node.id}）を差し替えられない`;
  }
  const at = seq.findIndex((x) => isNode(x) && x.id === g.id);
  seq.splice(at, 0, ...decls);
  return null;
}

function typeNode(type: string, td: { typeIdentifier?: string } | undefined, id: number, src: string, pathNode: boolean, nextId: () => number): SolNode | string {
  if (/^(u?int\d*|bool|bytes([1-9]|[12]\d|3[0-2])|address( payable)?)$/.test(type)) return elementary(type, id, src, td);
  const ref = /\$(\d+)$/.exec(td?.typeIdentifier ?? "");
  if (!ref) return `型 ${type} の宣言（referencedDeclaration）が分からない`;
  const referencedDeclaration = Number(ref[1]);
  const base = { id, nodeType: "UserDefinedTypeName", referencedDeclaration, src, typeDescriptions: structuredClone(td) };
  return pathNode
    ? { ...base, pathNode: { id: nextId(), name: type, nodeType: "IdentifierPath", referencedDeclaration, src } }
    : { ...base, contractScope: null, name: type };
}

function memTypeName(pd: SolNode, anyNode: (id: number) => SolNode | undefined, nextId: () => number): SolNode | string {
  const tn = pd.typeName as SolNode | undefined;
  if (!tn || typeof tn !== "object") return `退避の型にする引数 ${String(pd.name)} の型名が無い`;
  const c = structuredClone(tn);
  let bad: string | null = null;
  walk(c, (m) => {
    if (typeof m.id === "number") m.id = nextId();
    if (m.nodeType === "UserDefinedTypeName" || m.nodeType === "IdentifierPath") {
      const ref = anyNode(m.referencedDeclaration as number);
      const canon = ref ? String(ref.canonicalName ?? ref.name ?? "") : "";
      if (canon === "") bad ??= `型 ${String(m.name)} の宣言（referencedDeclaration ${String(m.referencedDeclaration)}）が分からない`;
      else m.name = canon;
    }
  });
  return bad ?? c;
}

function replaceChild(p: SolNode, node: SolNode, w: SolNode): boolean {
  for (const [k, v] of Object.entries(p)) {
    if (v === node) {
      (p as Record<string, unknown>)[k] = w;
      return true;
    }
    if (Array.isArray(v)) {
      const i = v.indexOf(node);
      if (i >= 0) {
        v[i] = w;
        return true;
      }
    }
  }
  return false;
}

export function elementary(type: string, id: number, src: string, td: unknown): SolNode {
  const addr = /^address( payable)?$/.exec(type);
  return {
    id,
    name: addr ? "address" : type,
    nodeType: "ElementaryTypeName",
    src,
    ...(addr ? { stateMutability: addr[1] ? "payable" : "nonpayable" } : {}),
    typeDescriptions: structuredClone(td),
  };
}
