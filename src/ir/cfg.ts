import type { Stmt } from "./surface.ts";
import { showStmt } from "./surface.ts";
import type { Gen, IrKind, IrNode, NodeId, Src } from "./types.ts";

export interface Origin {
  stmt: Stmt;
  part: "stmt" | "cond" | "update" | "call";
}

export interface Cont {
  after: NodeId;
  brk?: NodeId;
  cont?: NodeId;
  ret: NodeId;
  rev: NodeId;
}

export interface Built {
  nodes: IrNode[];
  succ: Record<NodeId, NodeId[]>;
  entry: NodeId;
  method: NodeId;
  exit: NodeId;
  revert: NodeId;
  origin: Map<NodeId, Origin>;
  body: Stmt[];
}

interface G {
  nodes: IrNode[];
  succ: Record<NodeId, NodeId[]>;
  origin: Map<NodeId, Origin>;
  gen: Map<string, Gen>;
  file: string;
  seen: Set<NodeId>;
}

const add = (g: G, a: NodeId, b: NodeId) => {
  (g.succ[a] ??= []).push(b);
};

const srcOf = (g: G, s: Stmt): Src | null =>
  s.at === undefined
    ? null
    : {
        file: g.file,
        astId: s.at.astId ?? -1,
        start: s.at.start ?? -1,
        len: s.at.len ?? -1,
      };

function put(
  g: G,
  id: NodeId,
  kind: IrKind,
  code: string,
  origin: Origin,
  parent?: NodeId,
): NodeId {
  if (g.seen.has(id)) throw new Error(`頂点 id が重複している: ${id}`);
  g.seen.add(id);
  const gen = g.gen.get(origin.stmt.id);
  g.nodes.push({
    id,
    kind,
    code,
    roles: new Set(),
    reads: [],
    writes: [],
    src: gen === "tmp" || gen === "shortcircuit" || gen === "loop" ? null : srcOf(g, origin.stmt),
    ...(gen ? { gen } : {}),
    ...(parent ? { parent } : {}),
  });
  g.origin.set(id, origin);
  return id;
}

function kindOf(s: Stmt): IrKind {
  switch (s.k) {
    case "let":
      return s.e && s.e.k === "call" ? "CALL" : "LOCAL";
    case "expr":
      return s.e.k === "call" || (s.e.k === "assign" && s.e.rhs.k === "call") ? "CALL" : "ASSIGN";
    case "require":
      return "CHECK";
    case "revert":
    case "break":
    case "continue":
    case "return":
      return "JUMP";
    case "emit":
    case "asm":
      return "LOCAL";
    default:
      return "LOCAL";
  }
}

export function buildCfg(
  name: string,
  body: Stmt[],
  opts: { file: string; gen: Map<string, Gen>; method?: NodeId; exit?: NodeId; revert?: NodeId },
): Built {
  const method = opts.method ?? "METHOD";
  const exit = opts.exit ?? "EXIT";
  const revert = opts.revert ?? "REVERT";
  const g: G = {
    nodes: [],
    succ: {},
    origin: new Map(),
    gen: opts.gen,
    file: opts.file,
    seen: new Set(),
  };

  g.nodes.push({
    id: method,
    kind: "METHOD",
    code: name,
    roles: new Set(),
    reads: [],
    writes: [],
    src: null,
    gen: "synthetic",
  });

  const seq = (stmts: Stmt[], k: Cont, parent?: NodeId): NodeId => {
    if (stmts.length === 0) return k.after;
    const [head, ...rest] = stmts as [Stmt, ...Stmt[]];
    const n = seq(rest, k, parent);
    return one(head, { ...k, after: n }, parent);
  };

  const one = (s: Stmt, k: Cont, parent?: NodeId): NodeId => {
    const code = showStmt(s);
    switch (s.k) {
      case "require": {
        const v = put(g, s.id, "CHECK", code, { stmt: s, part: "stmt" }, parent);
        add(g, v, k.after);
        add(g, v, k.rev);
        return v;
      }
      case "revert": {
        const v = put(g, s.id, "JUMP", code, { stmt: s, part: "stmt" }, parent);
        add(g, v, k.rev);
        return v;
      }
      case "break":
      case "continue":
      case "return": {
        const v = put(g, s.id, "JUMP", code, { stmt: s, part: "stmt" }, parent);
        const to = s.k === "break" ? k.brk : s.k === "continue" ? k.cont : k.ret;
        if (to === undefined) {
          add(g, v, k.ret);
        } else {
          add(g, v, to);
        }
        return v;
      }
      case "if": {
        const v = put(g, s.id, "BRANCH", code, { stmt: s, part: "cond" }, parent);
        add(g, v, seq(s.thn, { ...k, after: k.after }, v));
        add(g, v, seq(s.els, { ...k, after: k.after }, v));
        return v;
      }
      case "while": {
        const w = put(g, s.id, "LOOP_HEAD", code, { stmt: s, part: "cond" }, parent);
        add(g, w, seq(s.body, { ...k, after: w, brk: k.after, cont: w }, w));
        add(g, w, k.after);
        return w;
      }
      case "doWhile": {
        const w = put(g, s.id, "LOOP_HEAD", code, { stmt: s, part: "cond" }, parent);
        const h = seq(s.body, { ...k, after: w, brk: k.after, cont: w }, w);
        add(g, w, h);
        add(g, w, k.after);
        return h;
      }
      case "for": {
        const w = put(g, `${s.id}$cond`, "LOOP_HEAD", code, { stmt: s, part: "cond" }, parent);
        const u = s.update
          ? put(g, s.update.id, "UPDATE", showStmt(s.update), { stmt: s.update, part: "update" }, w)
          : w;
        if (s.update) add(g, u, w);
        add(g, w, seq(s.body, { ...k, after: u, brk: k.after, cont: u }, w));
        add(g, w, k.after);
        if (!s.init) return w;
        const i = one(s.init, { ...k, after: w }, parent);
        return i;
      }
      case "try": {
        const v = put(g, s.id, "CALL", code, { stmt: s, part: "call" }, parent);
        add(g, v, seq(s.ok, { ...k, after: k.after }, v));
        for (const c of s.catches) add(g, v, seq(c.body, { ...k, after: k.after }, v));
        return v;
      }
      case "block": {
        return seq(s.body, k, parent);
      }
      default: {
        const v = put(g, s.id, kindOf(s), code, { stmt: s, part: "stmt" }, parent);
        add(g, v, k.after);
        return v;
      }
    }
  };

  const entry = seq(body, { after: exit, ret: exit, rev: revert }, method);
  add(g, method, entry);

  for (const [id, kind] of [
    [exit, "EXIT"],
    [revert, "REVERT"],
  ] as [NodeId, IrKind][]) {
    g.nodes.push({
      id,
      kind,
      code: id,
      roles: new Set(),
      reads: [],
      writes: [],
      src: null,
      gen: "synthetic",
    });
  }
  return {
    nodes: orderNodes(g.nodes, g.succ, method, [exit, revert]),
    succ: g.succ,
    entry,
    method,
    exit,
    revert,
    origin: g.origin,
    body,
  };
}

function orderNodes(
  nodes: IrNode[],
  succ: Record<NodeId, NodeId[]>,
  start: NodeId,
  last: NodeId[],
): IrNode[] {
  const byId = new Map(nodes.map((n) => [n.id, n]));
  const seen = new Set<NodeId>([...last]);
  const out: IrNode[] = [];
  const queue: NodeId[] = [start];
  seen.add(start);
  while (queue.length > 0) {
    const v = queue.shift()!;
    const n = byId.get(v);
    if (n) out.push(n);
    for (const w of succ[v] ?? []) {
      if (seen.has(w)) continue;
      seen.add(w);
      queue.push(w);
    }
  }
  for (const n of nodes) if (!seen.has(n.id)) out.push(n);
  for (const id of last) {
    const n = byId.get(id);
    if (n) out.push(n);
  }
  return out;
}
