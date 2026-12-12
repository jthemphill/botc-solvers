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
    if (count <= 1 || count >= values.length - 1)
      return this.addAtMost(
        values.map((value) => value.not()),
        values.length - count,
        when,
      );
    const bound = new Bool(this.atLeast(ids(values), count));
    if (when) this.addImplication(when, bound);
    else this.addTruth(bound);
  }

  /** While `when` is true, exactly `count` of the values are true. */
  addExactly(values: readonly Bool[], count: number, when?: Bool): void {
    const inputs = values.filter((value) => Math.abs(value.id) !== TRUE);
    const needed = count - values.filter((value) => value.id === TRUE).length;
    this.addAtMost(inputs, needed, when);
    this.addAtLeast(inputs, needed, when);
  }

  /** The number of true `left` values is at most the number of true `right` values. */
  addCountAtMostCount(left: readonly Bool[], right: readonly Bool[]): void {
    // Use the equivalent bound: |left| + |complement(right)| <= right.length.
    this.addAtMost([...left, ...right.map((value) => value.not())], right.length);
  }

  /** Each occurrence of a literal counts as a separate input. */
  boolSumEquals(values: readonly Bool[], count: number): Bool {
    const literals = ids(values).toSorted((left, right) => left - right);
    const lower = new Bool(this.atLeast(literals, count));
    const upper = new Bool(this.atLeast(literals, count + 1));
    return this.allOf([lower, upper.not()]);
  }

  allOf(values: readonly Bool[]): Bool {
    return this.or(values.map((value) => -value.id)).not();
  }

  anyOf(values: readonly Bool[]): Bool {
    return this.or(ids(values));
  }

  /** Use one OR gate for a set of literals and the dual AND of their negations. */
  private or(inputs: readonly Literal[]): Bool {
    const unique = new Set(inputs);
    unique.delete(-TRUE);
    if (unique.has(TRUE) || inputs.some((value) => unique.has(-value))) return this.constantBool(true);
    if (unique.size < 2) return new Bool(unique.values().next().value ?? -TRUE);
    const literals = [...unique].toSorted((a, b) => a - b);
    const key = literals.join(" ");
    const known = this.gates.get(key);
    if (known) return known;
    const result = this.newBool();
    this.addClause([-result.id, ...literals]);
    for (const literal of literals) this.addClause([result.id, -literal]);
    this.gates.set(key, result);
    return result;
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

  /** Each counter cell uses the two cells for the inputs without the last input. */
  private atLeast(literals: readonly Literal[], count: number): Literal {
    if (!Number.isInteger(count)) throw new Error("Cardinality must be an integer.");
    if (count <= 0) return TRUE;
    if (count > literals.length) return -TRUE;
    if (count === 1) return this.or(literals).id;
    if (count === literals.length) return -this.or(literals.map((value) => -value)).id;
    const key = `at_least ${count} ${literals.join(" ")}`;
    let cached = this.gates.get(key);
    if (cached === undefined) {
      const last = literals.at(-1) ?? TRUE;
      const prefix = literals.slice(0, -1);
      const without = this.atLeast(prefix, count);
      const withLast = this.atLeast(prefix, count - 1);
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
