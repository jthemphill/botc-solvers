import { validateSatWitness, type SatBackend, type SatProblem } from "./sat";
import { simplify } from "./simplify";
import { validateChoiceWitness, validateTraceWitness, type World } from "./world";

type Outcome =
  | { readonly stopped: "exhausted"; readonly status: "sat" | "unsat"; readonly complete: true }
  | { readonly stopped: "limit"; readonly status: "sat"; readonly complete: false }
  | { readonly stopped: "unknown"; readonly status: "unknown"; readonly complete: false; readonly reason: string };

export type SolveSummary = Outcome & {
  readonly projection: "initialCharacters";
  readonly metrics: {
    readonly variables: number;
    readonly clauses: number;
    readonly backendCalls: number;
    readonly finalizeMs: number;
    readonly solveMs: number;
  };
};

export type SolveReport = SolveSummary & { readonly worlds: readonly World[] };

type Search = {
  readonly initial: SatProblem;
  readonly backend: SatBackend;
  /** The solver gives one world for each assignment of these variables. */
  readonly variables: readonly number[];
  readonly decode: (model: ReadonlySet<number>) => World;
  readonly finalizeMs: number;
  readonly limit?: number;
};

/** Solve a simplified problem. Compare each expanded witness with the initial problem. */
export async function enumerateWorlds(search: Search): Promise<SolveReport> {
  const { initial, backend, decode } = search;
  const started = performance.now();
  const simplified = simplify(initial, search.variables);
  const clauses = [...simplified.problem.clauses];
  const worlds: World[] = [];
  let backendCalls = 0;
  const finish = (outcome: Outcome): SolveReport => ({
    ...outcome,
    worlds,
    projection: "initialCharacters",
    metrics: {
      variables: simplified.problem.variableCount,
      clauses: simplified.problem.clauses.length,
      backendCalls,
      finalizeMs: search.finalizeMs,
      solveMs: performance.now() - started,
    },
  });
  while (worlds.length < (search.limit ?? Infinity)) {
    backendCalls += 1;
    // Each call needs the blocking clause from the previous witness.
    // oxlint-disable-next-line no-await-in-loop
    const result = await backend.solve({ ...simplified.problem, clauses });
    if (result.status === "unknown") return finish({ ...result, stopped: "unknown", complete: false });
    if (result.status === "unsat")
      return finish({ stopped: "exhausted", status: worlds.length ? "sat" : "unsat", complete: true });
    const model = simplified.expand(result.model);
    validateSatWitness(initial, model);
    const world = decode(model);
    const errors = [...validateTraceWitness(world.trace), ...world.actions.flatMap(validateChoiceWitness)];
    if (errors.length > 0) throw new Error(errors.join("\n"));
    worlds.push(world);
    const held = simplified.projection.filter((literal) => result.model.has(Math.abs(literal)) === literal > 0);
    clauses.push(held.map((literal) => -literal));
  }
  return finish({ stopped: "limit", status: "sat", complete: false });
}
