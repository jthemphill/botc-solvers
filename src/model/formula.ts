import type { Clause, Literal, SatProblem } from "./sat";

/** A literal of the formula. A negative `id` is the negation of a variable. */
export class Bool {
  constructor(readonly id: Literal) {}

  not(): Bool {
    return new Bool(-this.id);
  }
}

/** Variable 1 is the constant true. */
const TRUE: Literal = 1;

/** A CNF formula that grows until `seal` closes it. */
export class Formula {
  private sealed = false;
  private variableCount = TRUE;
  private readonly clauses: Clause[] = [[TRUE]];
  private readonly gates = new Map<string, Bool>();

  newBool(): Bool {
    this.assertOpen();
    this.variableCount += 1;
    return new Bool(this.variableCount);
  }

  constantBool(value: boolean): Bool {
    return new Bool(value ? TRUE : -TRUE);
  }

  addTruth(value: Bool): void {
    this.addClause([value.id]);
  }

  addFalse(value: Bool): void {
    this.addClause([-value.id]);
  }

  addImplication(condition: Bool, conclusion: Bool): void {
    this.addClause([-condition.id, conclusion.id]);
  }

  equate(left: Bool, right: Bool): void {
    this.addImplication(left, right);
    this.addImplication(right, left);
  }

  /** While `when` is true, at most `count` of the values are true. */
  addAtMost(values: readonly Bool[], count: number, when?: Bool): void {
    const guard = when === undefined ? [] : [-when.id];
    for (const clause of this.atMostClauses(ids(values), count)) this.addClause([...guard, ...clause]);
  }

  /** While `when` is true, at least `count` of the values are true. */
  addAtLeast(values: readonly Bool[], count: number, when?: Bool): void {
    const guard = when === undefined ? [] : [-when.id];
    for (const clause of this.atLeastClauses(ids(values), count)) this.addClause([...guard, ...clause]);
  }

  /** While `when` is true, exactly `count` of the values are true. */
  addExactly(values: readonly Bool[], count: number, when?: Bool): void {
    this.addAtMost(values, count, when);
    this.addAtLeast(values, count, when);
  }

  /** The number of true `left` values is at most the number of true `right` values. */
  addCountAtMostCount(left: readonly Bool[], right: readonly Bool[]): void {
    // Use the equivalent bound: |left| + |complement(right)| <= right.length.
    this.addAtMost([...left, ...right.map((value) => value.not())], right.length);
  }

  /** Each occurrence of a literal counts as a separate input. */
  boolSumEquals(values: readonly Bool[], count: number): Bool {
    const literals = ids(values).toSorted((left, right) => left - right);
    if (count < 0 || count > literals.length) return this.constantBool(false);
    const bounds: Bool[] = [];
    if (count > 0) bounds.push(new Bool(this.atLeast(literals, count)));
    if (count < literals.length) bounds.push(new Bool(-this.atLeast(literals, count + 1)));
    return this.allOf(bounds);
  }

  allOf(values: readonly Bool[]): Bool {
    return this.gate("all_of", values, true, (literals, result) => {
      for (const literal of literals) this.addClause([-result, literal]);
      this.addClause([result, ...literals.map((literal) => -literal)]);
    });
  }

  anyOf(values: readonly Bool[]): Bool {
    return this.gate("any_of", values, false, (literals, result) => {
      this.addClause([-result, ...literals]);
      for (const literal of literals) this.addClause([result, -literal]);
    });
  }

  not(value: Bool): Bool {
    return value.not();
  }

  /** Close the formula. A later change throws an error. */
  protected seal(): SatProblem {
    this.sealed = true;
    return { variableCount: this.variableCount, clauses: this.clauses };
  }

  protected assertOpen(): void {
    if (this.sealed) throw new Error("The model is finalized; build a new model to change facts or rules.");
  }

  private addClause(clause: Clause): void {
    this.assertOpen();
    this.clauses.push(clause);
  }

  // Return the variable for an AND or OR gate with these inputs.
  // If an equivalent gate is available, use its variable.
  // The identity element is true for AND and false for OR.
  // Remove each input that has the value of the identity element.
  // An absorbing operand or a complementary pair gives a constant result.
  private gate(
    kind: string,
    values: readonly Bool[],
    identity: boolean,
    build: (literals: readonly Literal[], result: Literal) => void,
  ): Bool {
    const unique = new Set(ids(values));
    const absorbing = identity ? -TRUE : TRUE;
    if (unique.has(absorbing)) return this.constantBool(!identity);
    unique.delete(-absorbing);
    const literals = [...unique].toSorted((left, right) => left - right);
    if (literals.some((literal) => unique.has(-literal))) return this.constantBool(!identity);
    if (literals.length === 0) return this.constantBool(identity);
    if (literals.length === 1) return new Bool(literals[0] ?? TRUE);
    const key = `${kind} ${literals.join(" ")}`;
    let cached = this.gates.get(key);
    if (cached === undefined) {
      cached = this.newBool();
      build(literals, cached.id);
      this.gates.set(key, cached);
    }
    return cached;
  }

  private atMostClauses(literals: readonly Literal[], count: number): Clause[] {
    if (!Number.isInteger(count)) throw new Error("Cardinality must be an integer.");
    if (count < 0) return [[]];
    if (count >= literals.length) return [];
    if (count === 0) return literals.map((literal) => [-literal]);
    // At least one input must be false.
    if (count === literals.length - 1) return [literals.map((literal) => -literal)];
    if (count > 1) return [[-this.atLeast(literals, count + 1)]];
    // Use the pairwise method for an at-most-one constraint with up to six inputs.
    if (literals.length <= 6)
      return literals.flatMap((literal, index) => literals.slice(index + 1).map((other) => [-literal, -other]));
    // Give each input a different binary code. Two true inputs give two values to one bit.
    const bits = Array.from({ length: Math.ceil(Math.log2(literals.length)) }, () => this.newBool().id);
    return literals.flatMap((literal, index) =>
      bits.map((bit, position) => [-literal, (index >> position) & 1 ? bit : -bit]),
    );
  }

  private atLeastClauses(literals: readonly Literal[], count: number): Clause[] {
    // The complementary bound needs no counter for these counts.
    if (count <= 1 || count >= literals.length - 1)
      return this.atMostClauses(
        literals.map((literal) => -literal),
        literals.length - count,
      );
    return [[this.atLeast(literals, count)]];
  }

  // Give the literal that is true only if at least `count` inputs are true, where 1 <= count <= inputs.
  // Each counter cell uses the two cells for the inputs without the last input.
  // Constraints on the same inputs use the same cells.
  private atLeast(literals: readonly Literal[], count: number): Literal {
    if (count === 1) return this.anyOf(literals.map((literal) => new Bool(literal))).id;
    if (count === literals.length) return this.allOf(literals.map((literal) => new Bool(literal))).id;
    const key = `at_least ${count} ${literals.join(" ")}`;
    let cached = this.gates.get(key);
    if (cached === undefined) {
      const last = literals.at(-1) ?? TRUE;
      const without = this.atLeast(literals.slice(0, -1), count);
      const withLast = this.atLeast(literals.slice(0, -1), count - 1);
      cached = this.newBool();
      this.addClause([cached.id, -without]);
      this.addClause([cached.id, -last, -withLast]);
      this.addClause([-cached.id, without, last]);
      this.addClause([-cached.id, without, withLast]);
      this.gates.set(key, cached);
    }
    return cached.id;
  }
}

function ids(values: readonly Bool[]): Literal[] {
  return values.map((value) => value.id);
}
