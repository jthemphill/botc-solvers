import { beforeAll, expect, test } from "bun:test";
import { select } from "./actions";
import { Formula, type Bool } from "./formula";
import { Game } from "./game";
import { loadKissat, validateSatWitness, type SatBackend, type SatProblem } from "./sat";

let backend: SatBackend;
beforeAll(async () => {
  backend = await loadKissat();
});

/** A formula that a test can seal. */
class TestFormula extends Formula {
  inputs(count: number): Bool[] {
    return Array.from({ length: count }, () => this.newBool());
  }

  problem(): SatProblem {
    return this.seal();
  }

  /** Returns the size of the sealed formula without the constant true: variable 1 and its unit clause. */
  size(): { variables: number; clauses: number } {
    const { variableCount, clauses } = this.seal();
    return { variables: variableCount - 1, clauses: clauses.length - 1 };
  }
}

/** A list of signed positions. Position 1 is the first variable. A negative position is a negated variable. */
const DISTINCT = [1, 2, 3, 4, 5, 6, 7];
const SIGNED_AND_REPEATED = [1, -2, 1, 3, -3, 2, 1];

function literals(variables: readonly Bool[], positions: readonly number[]): Bool[] {
  return positions.map((position) => {
    const variable = variables[Math.abs(position) - 1]!;
    return position > 0 ? variable : variable.not();
  });
}

/** Returns each assignment of `count` variables as a mask. Bit i of the mask is the value of variable i. */
function masks(count: number): number[] {
  return Array.from({ length: 1 << count }, (_, mask) => mask);
}

function bit(mask: number, index: number): boolean {
  return ((mask >> index) & 1) === 1;
}

/** Returns the number of true positions for the assignment in `mask`. */
function sum(positions: readonly number[], mask: number): number {
  return positions.filter((position) => bit(mask, Math.abs(position) - 1) === position > 0).length;
}

/** Solves the problem one time for each assignment of the variables. Returns for each mask if a model exists. */
function truthTable(problem: SatProblem, variables: readonly Bool[]): Promise<boolean[]> {
  return Promise.all(
    masks(variables.length).map(async (mask) => {
      const fixed = variables.map((variable, index) => [bit(mask, index) ? variable.id : -variable.id]);
      const current = { ...problem, clauses: [...problem.clauses, ...fixed] };
      const result = await backend.solve(current);
      if (result.status === "unknown") throw new Error(result.reason);
      if (result.status === "sat") validateSatWitness(current, result.model);
      return result.status === "sat";
    }),
  );
}

test("a new formula has the constant true only", () => {
  const formula = new TestFormula();
  expect(formula.constantBool(true).id).toBe(-formula.constantBool(false).id);
  expect(formula.problem()).toEqual({ variableCount: 1, clauses: [[1]] });
});

test("a sealed formula rejects later writes", () => {
  const formula = new TestFormula();
  const value = formula.newBool();
  formula.addTruth(value);
  formula.problem();
  expect(() => formula.addFalse(value)).toThrow("The model is finalized; build a new model to change facts or rules.");
  expect(() => formula.newBool()).toThrow("finalized");
});

test("an invalid backend witness fails at its clause", () => {
  const formula = new TestFormula();
  formula.addTruth(formula.newBool());
  expect(() => validateSatWitness(formula.problem(), new Set([1]))).toThrow("Invalid SAT witness at clause 2.");
});

test.each([false, true])(
  "shared selection requires one active target and no inactive targets (active: %p)",
  async (active) => {
    const game = new Game(["P"], { script: ["Chef"], backend });
    const targets = [...select(game, ["A", "B", "C"], game.constantBool(active), 1).values()];
    const expected = masks(3).map((mask) => sum([1, 2, 3], mask) === (active ? 1 : 0));
    expect(await truthTable(game.finalize(), targets)).toEqual(expected);
  },
);

test.each([[[]], [[1]], [[1, 2, 3, 4]], [SIGNED_AND_REPEATED]])(
  "reified counts agree with arithmetic in both directions for the positions %p",
  async (positions: readonly number[]) => {
    const counts = Array.from({ length: positions.length + 3 }, (_, index) => index - 1);
    await Promise.all(
      counts.map(async (count) => {
        const formula = new TestFormula();
        const variables = formula.inputs(4);
        const result = formula.boolSumEquals(literals(variables, positions), count);
        // Bit 4 of the mask is the asserted value of the result.
        const expected = masks(5).map((mask) => bit(mask, 4) === (sum(positions, mask) === count));
        expect(await truthTable(formula.problem(), [...variables, result])).toEqual(expected);
      }),
    );
  },
);

test("boundary counts use a single gate", () => {
  for (const count of [0, 20]) {
    const formula = new TestFormula();
    formula.boolSumEquals(formula.inputs(20), count);
    expect(formula.size()).toEqual({ variables: 21, clauses: 21 });
  }
});

test("complementary counts have the same counter size", () => {
  const [low, high] = [1, 19].map((count) => {
    const formula = new TestFormula();
    formula.boolSumEquals(formula.inputs(20), count);
    return formula.size().variables;
  });
  expect(high).toBe(low);
});

const BOUNDS = {
  addAtMost: (total: number, count: number) => total <= count,
  addAtLeast: (total: number, count: number) => total >= count,
  addExactly: (total: number, count: number) => total === count,
} as const;

test.each(Object.entries(BOUNDS) as [keyof typeof BOUNDS, (total: number, count: number) => boolean][])(
  "%s agrees with arithmetic for signed and repeated inputs, including disabled constraints",
  async (method, holds) => {
    // The counts are -1 to 8.
    const cases = [DISTINCT, SIGNED_AND_REPEATED].flatMap((positions) =>
      Array.from({ length: 10 }, (_, index) => ({ positions, count: index - 1 })),
    );
    await Promise.all(
      cases.map(async ({ positions, count }) => {
        const formula = new TestFormula();
        const variables = formula.inputs(7);
        const condition = formula.newBool();
        formula[method](literals(variables, positions), count, condition);
        // Bit 7 of the mask is the value of the condition.
        const expected = masks(8).map((mask) => !bit(mask, 7) || holds(sum(positions, mask), count));
        expect(await truthTable(formula.problem(), [...variables, condition])).toEqual(expected);
      }),
    );
  },
);

test("an all-but-one bound uses one clause and no auxiliary variables", () => {
  const formula = new TestFormula();
  const inputs = literals(formula.inputs(7), SIGNED_AND_REPEATED);
  const condition = formula.newBool();
  formula.addAtMost(inputs, inputs.length - 1, condition);
  const problem = formula.problem();
  expect(problem.variableCount).toBe(condition.id);
  expect(problem.clauses.slice(1)).toEqual([[-condition.id, ...inputs.map((input) => -input.id)]]);
});

test("an at-most-one bound on many inputs uses a logarithmic number of auxiliary variables", () => {
  const formula = new TestFormula();
  formula.addExactly(formula.inputs(20), 1);
  expect(formula.size().variables).toBe(25);
});

test("middle cardinalities have polynomial size", () => {
  const conditional = new TestFormula();
  conditional.addExactly(conditional.inputs(20), 10, conditional.newBool());
  const size = conditional.size();
  expect(size.clauses).toBeLessThan(600);
  expect(size.variables).toBeLessThan(250);

  const direct = new TestFormula();
  direct.addExactly(direct.inputs(20), 10);
  expect(direct.size().clauses).toBeLessThan(1500);
});

test("exact counts fold constant inputs and count each occurrence", async () => {
  const formula = new TestFormula();
  const yes = formula.constantBool(true);
  const a = formula.newBool();
  const guard = formula.newBool();
  formula.addExactly([yes, a, yes, yes.not()], 3, guard);
  const problem = formula.problem();
  expect(problem.variableCount).toBe(guard.id);
  expect(await truthTable(problem, [a, guard])).toEqual([true, true, false, true]);
});

test("dual gates share a variable across permutations, duplicates and constants", () => {
  const formula = new TestFormula();
  const a = formula.newBool(),
    b = formula.newBool();
  const either = formula.anyOf([a, b, a, formula.constantBool(false)]);
  const neither = formula.allOf([b.not(), a.not(), formula.constantBool(true)]);
  expect(neither).toEqual(either.not());
  expect(formula.anyOf([a, a.not()])).toEqual(formula.constantBool(true));
  expect(formula.allOf([])).toEqual(formula.constantBool(true));
  expect(formula.size()).toEqual({ variables: 3, clauses: 3 });
});
