import type { PuzzleDoc } from "../schema/puzzleDoc";
import { validatePuzzleDoc } from "../schema/validate";

export type PuzzleExample = { readonly id: string; readonly label: string; readonly data: PuzzleDoc };

/** The intro is first. The numbered puzzles are next. */
function group(id: string): number {
  if (id === "intro") return 0;
  return id.startsWith("puzzle-") ? 1 : 2;
}

/** Makes the catalog from the example documents. The key of each document is the path of its file. */
export function puzzleCatalog(files: Readonly<Record<string, unknown>>): PuzzleExample[] {
  return Object.entries(files)
    .map(([path, source]) => {
      const id = path.replace(/^.*\//, "").replace(/\.json$/, "");
      const data = validatePuzzleDoc(source);
      return { id, label: data.title ?? id, data };
    })
    .toSorted((left, right) => group(left.id) - group(right.id) || left.id.localeCompare(right.id));
}
