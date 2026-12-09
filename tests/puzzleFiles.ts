import { readdirSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { puzzleCatalog } from "../src/examples/puzzleCatalog";

const FOLDER = join(import.meta.dirname, "..", "src", "examples");
const names = readdirSync(FOLDER).filter((name) => name.endsWith(".json") && !name.endsWith(".solutions.json"));

/** The catalog of the studio, read from the example folder. Bun has no `import.meta.glob`. */
export const PUZZLE_EXAMPLES = puzzleCatalog(
  Object.fromEntries(
    names.map((name): [string, unknown] => [name, JSON.parse(readFileSync(join(FOLDER, name), "utf8"))]),
  ),
);
