import type { D1Report } from "./d1.ts";
import type { Cause } from "./ir/summary.ts";
import type { IrFunction } from "./ir/types.ts";
import type { FileAnalysis } from "./pipeline.ts";

export interface Related {
  fn: string;
  side: "interaction" | "effect" | "both";
}

export interface CopyRows {
  shown: Set<IrFunction>;
  related: Map<IrFunction, Related[]>;
}

function chainOf(cause: Cause | undefined): string[] {
  const out: string[] = [];
  for (let c = cause; c; c = c.via) out.push(c.fn);
  return out;
}

export function markCopies(a: FileAnalysis, d1: D1Report | undefined, errored: ReadonlySet<string> = new Set()): CopyRows {
  const shown = new Set<IrFunction>();
  const related = new Map<IrFunction, Related[]>();
  if (!d1) return { shown, related };
  for (const c of a.contracts) {
    const cn = c.front.def.name;
    const isCopy = (fn: IrFunction) => !!c.front.fns.find((m) => m.name === fn.name)?.superCopy;
    const copies = c.unit.functions.filter(isCopy);
    if (copies.length === 0) continue;
    const through: { fn: string; i: Set<string>; e: Set<string> }[] = [];
    for (const fn of c.unit.functions) {
      if (isCopy(fn)) continue;
      const r = d1.results.get(fn);
      if (!r?.violation || !r.nusmv?.viol) continue;
      const g = r.model.K.gadgets ?? {};
      through.push({
        fn: `${cn}.${fn.name}`,
        i: new Set(r.nusmv.si ? chainOf(g[r.nusmv.si]?.cause) : []),
        e: new Set(r.nusmv.sj ? chainOf(g[r.nusmv.sj]?.cause) : []),
      });
    }
    for (const x of copies) {
      const r = d1.results.get(x);
      if (errored.has(`${cn}.${x.name}`)) shown.add(x);
      if (!r) continue;
      if (r.violation) {
        shown.add(x);
        continue;
      }
      const rel = through.flatMap((t): Related[] => {
        const i = t.i.has(x.name);
        const e = t.e.has(x.name);
        return i || e ? [{ fn: t.fn, side: i && e ? "both" : i ? "interaction" : "effect" }] : [];
      });
      if (rel.length > 0) {
        shown.add(x);
        related.set(x, rel);
      }
    }
  }
  return { shown, related };
}

export function relatedText(rel: Related[]): string {
  const short = (fn: string) => `\`${fn.slice(fn.indexOf(".") + 1)}\``;
  const one = (r: Related) =>
    r.side === "interaction"
      ? `${r.fn}（この関数を通る外部呼び出しの後ろで、${short(r.fn)} が書く）`
      : r.side === "effect"
        ? `${r.fn}（${short(r.fn)} の外部呼び出しの後ろで、この関数を通って書く）`
        : `${r.fn}（外部呼び出しも、その後ろの書き込みも、この関数を通る）`;
  return `関わる違反: ${rel.map(one).join("、")}`;
}
