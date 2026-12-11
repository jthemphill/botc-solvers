import { puzzleCatalog } from "./puzzleCatalog";

/** The catalog of the studio. Vite gives each example document of this folder. */
export const PUZZLE_EXAMPLES = puzzleCatalog(
  import.meta.glob(["./*.json", "!./*.solutions.json"], { eager: true, import: "default" }),
);
