import {
  ASTKind,
  ASTNode,
  ASTNodeWriter,
  ASTPostprocessor,
  ASTReader,
  ASTWriter,
  DefaultASTWriterMapping,
  DefaultNodePostprocessorList,
  PrettyFormatter,
  SourceUnit,
  StructuredDocumentation,
  StructuredDocumentationReconstructingPostprocessor,
} from "solc-typed-ast";
import type { Compiled } from "../frontend/solc.ts";
import { showVersion } from "../frontend/solc.ts";
import type { SolNode } from "../frontend/solc_ast.ts";
import { parseSrc } from "../frontend/solc_ast.ts";
import type { ASTNodeConstructor, SrcDesc } from "solc-typed-ast";
import { ATTACHED_KEY, attachComments, DANGLING_KEY, DANGLING_PLAIN_KEY, DOC_KEY, DOC_PLAIN_KEY, headEnd } from "./comments.ts";

const INDENT = 4;

const POSTPROCESSORS = DefaultNodePostprocessorList.filter((p) => !(p instanceof StructuredDocumentationReconstructingPostprocessor));

const plainOf = new WeakMap<StructuredDocumentation, boolean[]>();

class CommentWriter extends ASTNodeWriter {
  writeInner(node: StructuredDocumentation, writer: ASTWriter): SrcDesc {
    const plain = plainOf.get(node) ?? [];
    const indent = writer.formatter.renderIndent();
    return [node.text.split("\n").map((l, i) => `${plain[i] ? "//" : "///"} ${l}`).join(`\n${indent}`)];
  }
}

const WRITERS = new Map<ASTNodeConstructor<ASTNode>, ASTNodeWriter>([...DefaultASTWriterMapping, [StructuredDocumentation, new CommentWriter()]]);

export function printSolidity(c: Compiled, ast?: Map<string, SolNode>): Map<string, string> {
  if (!ast) {
    ast = new Map(c.sources.map((s) => [s.name, structuredClone(s.ast)]));
    attachComments(c, ast);
  }
  const sources = Object.fromEntries(c.sources.map((s) => [s.name, { id: s.fileIndex, ast: ast.get(s.name) ?? s.ast }]));
  const files = new Map(c.sources.map((s) => [s.name, s.content]));

  const reader = new ASTReader(undefined, new ASTPostprocessor(POSTPROCESSORS));
  const units = reader.read({ sources }, ASTKind.Modern, files);
  const w = new ASTWriter(WRITERS, new PrettyFormatter(INDENT), showVersion(c.solc.version));
  const out = new Map<string, string>();
  for (const u of units) {
    const sf = c.sources.find((s) => s.name === u.sourceEntryKey)!;
    const head = u.raw?.[ATTACHED_KEY] ? headEnd(sf.ast, sf.content) : 0;
    if (u.raw?.[ATTACHED_KEY]) applyComments(u, reader, head);
    const body = w.write(u);
    out.set(u.sourceEntryKey, head > 0 ? `${sf.content.subarray(0, head).toString("utf8").trimEnd()}\n\n${body.trimStart()}` : body);
  }
  return out;
}

function applyComments(u: SourceUnit, reader: ASTReader, head: number): void {
  const nodes: ASTNode[] = [];
  u.walk((n) => nodes.push(n));
  const comment = (n: ASTNode, text: string, plain: unknown, dangling: boolean): StructuredDocumentation => {
    const { offset, sourceIndex } = n.sourceInfo;
    const sd = new StructuredDocumentation(reader.context.lastId + 1, `${dangling ? offset + 1 : offset}:0:${sourceIndex}`, text);
    reader.context.register(sd);
    plainOf.set(sd, Array.isArray(plain) ? plain.map((x) => x === true) : []);
    return sd;
  };
  for (const n of nodes) {
    const d = n as ASTNode & { documentation?: unknown; danglingDocumentation?: unknown };
    if ("documentation" in d && d.documentation !== undefined) d.documentation = undefined;
    const doc = n.raw?.[DOC_KEY];
    if (typeof doc === "string" && "documentation" in d) d.documentation = comment(n, doc, n.raw?.[DOC_PLAIN_KEY], false);
    const dangling = n.raw?.[DANGLING_KEY];
    if (typeof dangling === "string" && "danglingDocumentation" in d) d.danglingDocumentation = comment(n, dangling, n.raw?.[DANGLING_PLAIN_KEY], true);
  }
  if (head > 0) {
    u.license = undefined;
    for (const n of [...u.vPragmaDirectives, ...u.vImportDirectives]) {
      if (parseSrc(n.src).start < head) u.removeChild(n);
    }
  }
}
