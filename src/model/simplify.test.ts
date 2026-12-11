import { expect, test } from "bun:test";
import { simplify } from "./simplify";
import { loadKissat, type Clause } from "./sat";

/** Give each assignment of variables 1..count that makes all clauses true. */
function models(count: number, clauses: readonly Clause[]): string[] {
  const result: string[] = [];
  for (let mask = 0; mask < 1 << count; mask += 1) {
    const holds = (literal: number) => ((mask >> (Math.abs(literal) - 1)) & 1) === (literal > 0 ? 1 : 0);
    if (clauses.every((clause) => clause.some(holds)))
      result.push(Array.from({ length: count }, (_, index) => (mask >> index) & 1).join(""));
  }
  return result;
}

test("fixed and equal variables leave the problem and return in the expanded model", () => {
  const initial = { variableCount: 4, clauses: [[1, 2, 3], [-1, 4], [1, -4], [-2]] };
  const simplified = simplify(initial, [1, 2, 4]);
  expect(simplified.problem).toEqual({ variableCount: 2, clauses: [[1, 2]] });
  expect(simplified.projection).toEqual([1]);
  expect([...simplified.expand(new Set([1]))]).toEqual([1, 4]);
  expect([...simplified.expand(new Set([2]))]).toEqual([3]);
});

test("a contradiction gives an unsatisfiable problem", () => {
  for (const clauses of [
    [[1], [-1]],
    [
      [1, 2],
      [-1, -2],
      [1, -2],
      [-1, 2],
    ],
    [[1, -2], [-1, 2], [1], [-2]],
  ])
    expect(simplify({ variableCount: 2, clauses }, [1]).problem.clauses).toEqual([[]]);
});

test("a variable that is only in the projection stays free", () => {
  const { problem, projection } = simplify(
    {
      variableCount: 3,
      clauses: [
        [1, -2],
        [-1, 2],
      ],
    },
    [2, 3],
  );
  expect(problem.clauses).toEqual([]);
  expect(projection).toEqual([1, 2]);
});

test("a projection variable in no kept clause stays in the problem, and its enumeration ends", async () => {
  const backend = await loadKissat();
  // The two clauses make variable 1 the negation of variable 2. No clause stays.
  const negation = [
    [1, 2],
    [-1, -2],
  ];
  const simplified = simplify({ variableCount: 2, clauses: negation }, [1, 2]);
  const { problem, projection } = simplified;
  expect(problem).toEqual({ variableCount: 1, clauses: [] });
  for (const literal of projection) expect(Math.abs(literal)).toBeLessThanOrEqual(problem.variableCount);
  // Block each witness as the solver does. The limit of four calls stops an enumeration that does not end.
  const blocked: Clause[] = [];
  const statuses: string[] = [];
  const found: string[] = [];
  for (let call = 0; call < 4 && statuses.at(-1) !== "unsat"; call += 1) {
    // Each call needs the blocking clause from the witness of the call before it.
    // oxlint-disable-next-line no-await-in-loop
    const result = await backend.solve({ ...problem, clauses: blocked });
    statuses.push(result.status);
    if (result.status !== "sat") break;
    found.push([...simplified.expand(result.model)].join());
    const held = projection.filter((literal) => result.model.has(Math.abs(literal)) === literal > 0);
    blocked.push(held.map((literal) => -literal));
  }
  expect(statuses).toEqual(["sat", "sat", "unsat"]);
  expect(found.toSorted()).toEqual(["1", "2"]);
});

test("each small formula keeps its models", () => {
  let seed = 7;
  const random = (limit: number) => (seed = (seed * 1103515245 + 12345) % 2 ** 31) % limit;
  for (let sample = 0; sample < 300; sample += 1) {
    const count = 6;
    const clauses = Array.from({ length: 3 + random(8) }, () =>
      Array.from({ length: 1 + random(3) }, () => (1 + random(count)) * (random(2) ? 1 : -1)),
    );
    const simplified = simplify({ variableCount: count, clauses }, []);
    const { problem } = simplified;
    const expected = models(count, clauses);
    // A free variable of the initial problem can have the two values. Compare with the fixed choice of `expand`.
    const expanded = models(problem.variableCount, problem.clauses).map((model) => {
      const positive = new Set(model.split("").flatMap((bit, index) => (bit === "1" ? [index + 1] : [])));
      const all = simplified.expand(positive);
      return Array.from({ length: count }, (_, index) => (all.has(index + 1) ? 1 : 0)).join("");
    });
    for (const model of expanded) expect(expected).toContain(model);
    expect(expanded.length > 0).toBe(expected.length > 0);
    expect(new Set(expanded).size).toBe(expanded.length);
  }
});
