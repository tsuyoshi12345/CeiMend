import type { Compiled } from "../frontend/solc.ts";
import type { SolNode } from "../frontend/solc_ast.ts";
import { isNode, parseSrc, walk } from "../frontend/solc_ast.ts";

export const DOC_KEY = "__ceimendDoc";
export const DANGLING_KEY = "__ceimendDangling";
export const DOC_PLAIN_KEY = "__ceimendDocPlain";
export const DANGLING_PLAIN_KEY = "__ceimendDanglingPlain";
export const ATTACHED_KEY = "__ceimendComments";

export interface Comment {
  start: number;
  end: number;
  natspec: boolean;
  trailing: boolean;
  lines: string[];
}

const SLASH = 0x2f;
const STAR = 0x2a;
const NL = 0x0a;
const isSpace = (b: number) => b === 0x20 || b === 0x09 || b === 0x0d || b === NL;

export function collectComments(buf: Buffer): Comment[] {
  const out: Comment[] = [];
  let codeOnLine = false;
  let i = 0;
  while (i < buf.length) {
    const b = buf[i]!;
    if (b === NL) {
      codeOnLine = false;
      i++;
    } else if (b === 0x22 || b === 0x27) {
      codeOnLine = true;
      i++;
      while (i < buf.length && buf[i] !== b && buf[i] !== NL) i += buf[i] === 0x5c ? 2 : 1;
      i++;
    } else if (b === SLASH && buf[i + 1] === SLASH) {
      let j = i;
      while (j < buf.length && buf[j] !== NL) j++;
      const text = buf.subarray(i, j).toString("utf8");
      const natspec = text.startsWith("///") && !text.startsWith("////");
      const body = text.replace(/^\/+/, "").trim();
      out.push({ start: i, end: j, natspec, trailing: codeOnLine, lines: body ? [body] : [] });
      i = j;
    } else if (b === SLASH && buf[i + 1] === STAR) {
      let j = i + 2;
      while (j < buf.length && !(buf[j] === STAR && buf[j + 1] === SLASH)) j++;
      j = Math.min(j + 2, buf.length);
      const text = buf.subarray(i, j).toString("utf8");
      const natspec = text.startsWith("/**") && !text.startsWith("/**/");
      const inner = text.slice(natspec ? 3 : 2, text.endsWith("*/") ? -2 : undefined);
      const lines = inner
        .split("\n")
        .map((l) => l.trim().replace(/^\*/, "").trim())
        .filter((l) => l.length > 0);
      out.push({ start: i, end: j, natspec, trailing: codeOnLine, lines });
      i = j;
    } else {
      if (!isSpace(b)) codeOnLine = true;
      i++;
    }
  }
  return out;
}

const DIRECTIVES = new Set(["PragmaDirective", "ImportDirective"]);

export function headEnd(unit: SolNode, buf: Buffer): number {
  const top = (Array.isArray(unit.nodes) ? unit.nodes : []).filter(isNode).sort((a, b) => parseSrc(a.src).start - parseSrc(b.src).start);
  const firstDecl = top.find((n) => !DIRECTIVES.has(n.nodeType));
  const limit = firstDecl ? parseSrc(firstDecl.src).start : buf.length;
  let end = 0;
  for (const n of top) {
    if (!DIRECTIVES.has(n.nodeType)) break;
    const { start, len } = parseSrc(n.src);
    end = start + len;
  }
  if (end === 0) {
    for (const c of collectComments(buf)) {
      if (c.start < limit && buf.subarray(c.start, c.end).toString("utf8").includes("SPDX-License-Identifier")) end = c.end;
    }
    if (end === 0) return 0;
  }
  const nl = buf.indexOf(NL, end);
  return nl < 0 ? buf.length : nl + 1;
}

const STATEMENTS = new Set([
  "Block",
  "UncheckedBlock",
  "VariableDeclarationStatement",
  "ExpressionStatement",
  "IfStatement",
  "ForStatement",
  "WhileStatement",
  "DoWhileStatement",
  "Return",
  "EmitStatement",
  "RevertStatement",
  "Throw",
  "Break",
  "Continue",
  "PlaceholderStatement",
  "InlineAssembly",
  "TryStatement",
]);

const DECLARATIONS = new Set([
  "ContractDefinition",
  "FunctionDefinition",
  "ModifierDefinition",
  "EventDefinition",
  "ErrorDefinition",
  "StructDefinition",
  "EnumDefinition",
]);

const CONTAINERS: Record<string, string> = {
  SourceUnit: "nodes",
  ContractDefinition: "nodes",
  StructDefinition: "members",
  Block: "statements",
  UncheckedBlock: "statements",
};
const DANGLING_OK = new Set(["ContractDefinition", "StructDefinition", "Block", "UncheckedBlock"]);

interface Span {
  node: SolNode;
  start: number;
  end: number;
}

export function attachComments(c: Compiled, ast: Map<string, SolNode>): void {
  for (const sf of c.sources) {
    const unit = ast.get(sf.name);
    if (!unit || unit[ATTACHED_KEY]) continue;
    attachUnit(unit, sf.content);
    unit[ATTACHED_KEY] = true;
  }
}

function attachUnit(unit: SolNode, buf: Buffer): void {
  const head = headEnd(unit, buf);
  const spans: Span[] = [];
  const containers: Span[] = [];
  walk(unit, (n, parent) => {
    if (typeof n.src !== "string") return;
    const { start, len } = parseSrc(n.src);
    if (start < 0) return;
    const s = { node: n, start, end: start + len };
    if (n.nodeType in CONTAINERS) containers.push(s);
    const stateVar = n.nodeType === "VariableDeclaration" && !!parent && ["ContractDefinition", "StructDefinition", "SourceUnit"].includes(parent.nodeType);
    if (STATEMENTS.has(n.nodeType) || DECLARATIONS.has(n.nodeType) || stateVar) {
      spans.push(s);
    }
  });
  const lineStart = (p: number) => buf.lastIndexOf(NL, p - 1) + 1;

  const before = new Map<SolNode, { pos: number; c: Comment; next: boolean }[]>();
  const dangling = new Map<SolNode, Comment[]>();
  const put = (s: Span, c: Comment, next: boolean) => before.set(s.node, [...(before.get(s.node) ?? []), { pos: c.start, c, next }]);

  for (const cm of collectComments(buf)) {
    if (cm.start < head || cm.lines.length === 0) continue;
    if (cm.trailing) {
      const ls = lineStart(cm.start);
      let best: Span | null = null;
      for (const s of spans) {
        if (s.end > cm.start || s.end <= ls) continue;
        if (!best || s.end > best.end || (s.end === best.end && s.end - s.start > best.end - best.start)) best = s;
      }
      if (best) {
        put(best, cm, false);
        continue;
      }
    }
    let inner: Span | null = null;
    for (const s of [...containers, ...spans]) {
      if (s.start <= cm.start && cm.end <= s.end && (!inner || s.end - s.start < inner.end - inner.start)) inner = s;
    }
    if (!inner) continue;
    const key = CONTAINERS[inner.node.nodeType];
    if (!key) {
      put(inner, cm, false);
      continue;
    }
    const items = (Array.isArray(inner.node[key]) ? (inner.node[key] as unknown[]) : []).filter(isNode);
    const next = items
      .map((n) => spans.find((s) => s.node === n))
      .filter((s): s is Span => !!s && s.start >= cm.end)
      .sort((a, b) => a.start - b.start)[0];
    if (next) {
      put(next, cm, true);
      continue;
    }
    let owner: SolNode | undefined = inner.node;
    if (inner.node.nodeType === "SourceUnit") owner = items.filter((n) => n.nodeType === "ContractDefinition").at(-1);
    if (owner && DANGLING_OK.has(owner.nodeType)) dangling.set(owner, [...(dangling.get(owner) ?? []), cm]);
  }

  for (const [node, list] of before) {
    const sorted = list.sort((a, b) => a.pos - b.pos);
    node[DOC_KEY] = sorted.flatMap(({ c }) => c.lines).join("\n");
    node[DOC_PLAIN_KEY] = sorted.flatMap(({ c, next }) => c.lines.map(() => !(c.natspec && next)));
  }
  for (const [node, list] of dangling) {
    node[DANGLING_KEY] = list.flatMap((c) => c.lines).join("\n");
    node[DANGLING_PLAIN_KEY] = list.flatMap((c) => c.lines.map(() => !c.natspec));
  }
}
