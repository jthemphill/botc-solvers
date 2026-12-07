import type { Clause, Literal, SatProblem } from "./sat";

export type SimplifiedProblem = {
  readonly problem: SatProblem;
  /** The projection literals in the simplified problem. Fixed literals are absent. */
  readonly projection: readonly Literal[];
  /** Give the true variables of the initial problem for a model of the simplified problem. */
  readonly expand: (model: ReadonlySet<number>) => ReadonlySet<number>;
};

/** Each variable has a literal that replaces it. A root variable replaces itself. */
class Replacements {
  /** The constant true. It has the largest number. Thus it is always a root. */
  readonly constant: number;
  consistent = true;
  /** The number of replacements. */
  replaced = 0;
  private readonly replacement: Int32Array;
  /** The binary clauses. Each binary clause stays true after a replacement. */
  private readonly binary = new Set<number>();

  constructor(variableCount: number) {
    this.constant = variableCount + 1;
    this.replacement = Int32Array.from({ length: variableCount + 2 }, (_, variable) => variable);
  }

  find(literal: Literal): Literal {
    let root = literal;
    for (let next = this.next(root); next !== root; next = this.next(root)) root = next;
    if (root !== literal) this.replacement[Math.abs(literal)] = Math.sign(literal) * root;
    return root;
  }

  equate(left: Literal, right: Literal): void {
    const [a, b] = [this.find(left), this.find(right)];
    if (a === -b) this.consistent = false;
    if (Math.abs(a) === Math.abs(b)) return;
    const [from, to] = Math.abs(a) < Math.abs(b) ? [a, b] : [b, a];
    this.replacement[Math.abs(from)] = Math.sign(from) * to;
    this.replaced += 1;
  }

  /** Two binary clauses (a, -b) and (-a, b) make a equal to b. */
  isEquivalence(a: Literal, b: Literal): boolean {
    if (this.binary.has(this.key(-a, -b))) return true;
    this.binary.add(this.key(a, b));
    return false;
  }

  private next(literal: Literal): Literal {
    return Math.sign(literal) * (this.replacement[Math.abs(literal)] ?? Math.abs(literal));
  }

  private key(a: Literal, b: Literal): number {
    const base = 2 * this.constant + 1;
    return (Math.min(a, b) + this.constant) * base + Math.max(a, b) + this.constant;
  }
}

/** Returns the clause with each literal replaced. Returns `undefined` for a clause that is always true. */
function replaceLiterals(clause: Clause, roots: Replacements): Literal[] | undefined {
  const literals: Literal[] = [];
  for (const initial of clause) {
    const literal = roots.find(initial);
    if (literal === roots.constant || literals.includes(-literal)) return undefined;
    if (literal !== -roots.constant && !literals.includes(literal)) literals.push(literal);
  }
  return literals;
}

/** Returns the clauses that stay after one pass. A unit clause and an equivalence become replacements. */
function reduce(clauses: readonly Clause[], roots: Replacements): Clause[] {
  const kept: Clause[] = [];
  for (const clause of clauses) {
    const literals = replaceLiterals(clause, roots);
    if (literals === undefined) continue;
    const [first, second] = literals;
    if (first === undefined) roots.consistent = false;
    else if (second === undefined) roots.equate(first, roots.constant);
    else if (literals.length === 2 && roots.isEquivalence(first, second)) roots.equate(first, -second);
    else kept.push(literals);
  }
  return kept;
}

/**
 * Remove each variable that has a fixed value or that is equal to a different literal.
 * A unit clause fixes a variable. Two binary clauses (a, -b) and (-a, b) make a equal to b.
 */
export function simplify(problem: SatProblem, projection: readonly number[]): SimplifiedProblem {
  const count = problem.variableCount;
  const roots = new Replacements(count);
  let clauses = problem.clauses;
  // A replacement can change a clause that an earlier pass kept. Stop when a pass adds no replacement.
  for (let before = -1; roots.replaced !== before && roots.consistent;) {
    before = roots.replaced;
    clauses = reduce(clauses, roots);
  }
  if (!roots.consistent)
    return { problem: { variableCount: 0, clauses: [[]] }, projection: [], expand: () => new Set() };

  // Give consecutive numbers to the remaining variables.
  const renumbered = new Map<number, number>();
  const renumber = (literal: Literal): Literal => {
    const variable = Math.abs(literal);
    const number = renumbered.get(variable) ?? renumbered.size + 1;
    renumbered.set(variable, number);
    return Math.sign(literal) * number;
  };
  const compact = clauses.map((clause) => clause.map(renumber));
  const kept = projection.map((variable) => roots.find(variable)).filter((root) => Math.abs(root) !== roots.constant);
  const projected = [...new Set(kept.map(renumber))];
  return {
    problem: { variableCount: renumbered.size, clauses: compact },
    projection: projected,
    expand(model) {
      const expanded = new Set<number>();
      for (let variable = 1; variable <= count; variable += 1) {
        const root = roots.find(variable);
        const value = Math.abs(root) === roots.constant || model.has(renumbered.get(Math.abs(root)) ?? 0);
        if (value === root > 0) expanded.add(variable);
      }
      return expanded;
    },
  };
}
