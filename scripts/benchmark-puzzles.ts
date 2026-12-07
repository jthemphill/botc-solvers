// Measures the build time and the solve time of each example puzzle.
// Usage: bun scripts/benchmark-puzzles.ts [--runs 3] [--filter text]
import { parseArgs } from "node:util";
import { buildFromDoc } from "../src/builders/buildFromDoc";
import { PUZZLE_EXAMPLES } from "../src/examples/puzzleCatalog";
import { loadKissat } from "../src/model/sat";
import { validatePuzzleDoc } from "../src/schema/validate";

const { values } = parseArgs({
  args: Bun.argv.slice(2),
  options: { runs: { type: "string", default: "3" }, filter: { type: "string", default: "" } },
});
const runs = Number(values.runs);
if (!Number.isInteger(runs) || runs < 1) throw new Error("Use a positive run count.");
const examples = PUZZLE_EXAMPLES.filter(({ id }) => id.includes(values.filter));
if (examples.length === 0) throw new Error("No puzzles match the filter.");
const backend = await loadKissat();

type Sample = { readonly worlds: number; readonly buildMs: number; readonly solveMs: number; readonly totalMs: number };

async function measure(id: string, data: unknown): Promise<Sample> {
  const started = performance.now();
  const game = buildFromDoc(validatePuzzleDoc(data), backend);
  const buildMs = performance.now() - started;
  const report = await game.solve();
  if (!report.complete) throw new Error(`${id}: the enumeration did not finish (${report.stopped}).`);
  return {
    worlds: report.worlds.length,
    buildMs,
    solveMs: report.metrics.solveMs,
    totalMs: performance.now() - started,
  };
}

function median(numbers: readonly number[]): number {
  return numbers.toSorted((left, right) => left - right)[Math.floor(numbers.length / 2)] ?? 0;
}

const results: ({ readonly id: string } & Sample)[] = [];
for (const { id, data } of examples) {
  const samples: Sample[] = [];
  for (let run = 0; run < runs; run += 1) samples.push(await measure(id, data));
  const time = (key: "buildMs" | "solveMs" | "totalMs"): number => median(samples.map((sample) => sample[key]));
  results.push({
    id,
    worlds: samples[0]?.worlds ?? 0,
    buildMs: time("buildMs"),
    solveMs: time("solveMs"),
    totalMs: time("totalMs"),
  });
}
const total = (key: "buildMs" | "solveMs" | "totalMs"): number => {
  let sum = 0;
  for (const result of results) sum += result[key];
  return Math.round(sum);
};
const totals = { buildMs: total("buildMs"), solveMs: total("solveMs"), totalMs: total("totalMs") };
console.log(JSON.stringify({ runs, puzzles: results.length, ...totals, results }, null, 2));
