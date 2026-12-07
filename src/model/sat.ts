export type Literal = number;
export type Clause = readonly Literal[];

export type SatProblem = {
  readonly variableCount: number;
  readonly clauses: readonly Clause[];
};

export type SatResult =
  | { readonly status: "sat"; readonly sat: true; readonly model: ReadonlySet<number> }
  | { readonly status: "unsat"; readonly sat: false }
  | { readonly status: "unknown"; readonly sat: undefined; readonly reason: string };

export type SatBackend = {
  solve(problem: SatProblem): Promise<SatResult>;
};

/** The functions of the Kissat WebAssembly module. */
type Kissat = {
  calledRun?: boolean;
  _kissat_add(solver: number, literalOrZero: number): void;
  _kissat_init(): number;
  _kissat_release(solver: number): void;
  _kissat_solve(solver: number): number;
  _kissat_value(solver: number, variable: number): number;
  ccall(name: string, returnType: null, argTypes: readonly string[], args: readonly (number | string)[]): null;
};

const SATISFIABLE = 10;
const UNSATISFIABLE = 20;

function solveWith(kissat: Kissat, problem: SatProblem): SatResult {
  const solver = kissat._kissat_init();
  try {
    kissat.ccall("kissat_set_option", null, ["number", "string", "number"], [solver, "quiet", 1]);
    for (const clause of problem.clauses) {
      for (const literal of clause) kissat._kissat_add(solver, literal);
      kissat._kissat_add(solver, 0);
    }
    const result = kissat._kissat_solve(solver);
    if (result === UNSATISFIABLE) return { status: "unsat", sat: false };
    if (result !== SATISFIABLE)
      return { status: "unknown", sat: undefined, reason: "Kissat did not complete the search." };
    const model = new Set<number>();
    for (let variable = 1; variable <= problem.variableCount; variable += 1)
      if (kissat._kissat_value(solver, variable) > 0) model.add(variable);
    return { status: "sat", sat: true, model };
  } finally {
    kissat._kissat_release(solver);
  }
}

/** Waits until the WebAssembly module completes its start. */
async function ready(kissat: Kissat): Promise<void> {
  if (kissat.calledRun === true) return;
  await new Promise((resolve) => {
    setTimeout(resolve, 1);
  });
  await ready(kissat);
}

async function startKissat(): Promise<SatBackend> {
  const module = await import("../../vendor/kissat-js/kissat-emscripten");
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- The vendor module has no types.
  const kissat = module.default as Kissat;
  await ready(kissat);
  return { solve: (problem) => Promise.resolve(solveWith(kissat, problem)) };
}

let kissat: Promise<SatBackend> | undefined;

/** Returns the Kissat backend. All callers share one WebAssembly module. */
export function loadKissat(): Promise<SatBackend> {
  kissat ??= startKissat();
  return kissat;
}

export type KissatBackend = SatBackend;
export const KissatBackend = { create: loadKissat };

/** Make sure that each clause in the supplied problem is true in the SAT witness. */
export function validateSatWitness(problem: SatProblem, model: ReadonlySet<number>): void {
  for (const variable of model)
    if (!Number.isInteger(variable) || variable < 1 || variable > problem.variableCount)
      throw new Error(`Backend returned an invalid variable: ${variable}.`);
  for (const [index, clause] of problem.clauses.entries()) {
    if (!clause.some((literal) => model.has(Math.abs(literal)) === literal > 0))
      throw new Error(`Invalid SAT witness at clause ${index + 1}.`);
  }
}
