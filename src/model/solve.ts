import { validateSatWitness, type SatBackend, type SatProblem } from "./sat";
import { simplify } from "./simplify";
import { validateChoiceWitness, validateTraceWitness, type World } from "./world";

type Stop = { readonly stopped: "exhausted" | "limit" } | { readonly stopped: "unknown"; readonly reason: string };

export type SolveReport = {
  readonly status: "sat" | "unsat" | "unknown";
  readonly complete: boolean;
  readonly stopped: Stop["stopped"];
  readonly reason?: string;
  readonly projection: "initialCharacters";
  readonly worlds: readonly World[];
  readonly metrics: {
    readonly variables: number;
    readonly clauses: number;
    readonly backendCalls: number;
    readonly finalizeMs: number;
    readonly solveMs: number;
  };
};

type Search = {
  readonly initial: SatProblem;
  readonly backend: SatBackend;
  /** The solver gives one world for each assignment of these variables. */
  readonly variables: readonly number[];
  readonly decode: (model: ReadonlySet<number>) => World;
  readonly finalizeMs: number;
  readonly limit?: number;
};

function statusOf(stop: Stop, worldCount: number): SolveReport["status"] {
  if (stop.stopped === "unknown") return "unknown";
  return worldCount > 0 ? "sat" : "unsat";
}

/** Solve a simplified problem. Compare each expanded witness with the initial problem. */
export async function enumerateWorlds(search: Search): Promise<SolveReport> {
  const { initial, backend, decode } = search;
  const started = performance.now();
  const simplified = simplify(initial, search.variables);
  const clauses = [...simplified.problem.clauses];
  const worlds: World[] = [];
  let backendCalls = 0;
  let stop: Stop = { stopped: "limit" };
  while (stop.stopped === "limit" && worlds.length < (search.limit ?? Infinity)) {
    backendCalls += 1;
    // Each call needs the blocking clause from the witness of the call before it.
    // oxlint-disable-next-line no-await-in-loop
    const result = await backend.solve({ ...simplified.problem, clauses });
    if (result.status === "sat") {
      const model = simplified.expand(result.model);
      validateSatWitness(initial, model);
      const world = decode(model);
      const errors = [...validateTraceWitness(world.trace), ...world.actions.flatMap(validateChoiceWitness)];
      if (errors.length > 0) throw new Error(errors.join("\n"));
      worlds.push(world);
      const held = simplified.projection.filter((literal) => result.model.has(Math.abs(literal)) === literal > 0);
      clauses.push(held.map((literal) => -literal));
    } else stop = result.status === "unsat" ? { stopped: "exhausted" } : { stopped: "unknown", reason: result.reason };
  }
  return {
    status: statusOf(stop, worlds.length),
    complete: stop.stopped === "exhausted",
    stopped: stop.stopped,
    reason: stop.stopped === "unknown" ? stop.reason : undefined,
    projection: "initialCharacters",
    worlds,
    metrics: {
      variables: simplified.problem.variableCount,
      clauses: simplified.problem.clauses.length,
      backendCalls,
      finalizeMs: search.finalizeMs,
      solveMs: performance.now() - started,
    },
  };
}
