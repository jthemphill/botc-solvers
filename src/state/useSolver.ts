import { useEffect, useState, type Dispatch } from "react";
import type { PuzzleDoc } from "../schema/puzzleDoc";
import { SolverClient } from "../worker/client";
import type { PuzzleAction, SolverUpdate } from "./puzzleDoc";

const SOLVE_DEBOUNCE_MS = 250;

function startWorker() {
  return new Worker(new URL("../worker/solver.worker.ts", import.meta.url), { type: "module" });
}

/** Solves the puzzle a short time after each change. The reducer ignores the result of a previous puzzle. */
export function useSolver(doc: PuzzleDoc, limit: number, dispatch: Dispatch<PuzzleAction>) {
  const [client] = useState(() => new SolverClient(startWorker));
  useEffect(() => () => client.dispose(), [client]);
  useEffect(() => {
    if (doc.players.length === 0 || doc.script.length === 0) return undefined;
    const publish = (solver: SolverUpdate) => dispatch({ type: "solve", doc, solver });
    const timer = setTimeout(() => {
      publish({ phase: "running" });
      void client.solve(doc, limit).then(
        ({ worlds, summary }) => publish({ phase: "done", worlds, summary }),
        (error: unknown) =>
          publish({ phase: "failed", message: error instanceof Error ? error.message : String(error) }),
      );
    }, SOLVE_DEBOUNCE_MS);
    return () => {
      clearTimeout(timer);
      client.cancel();
    };
  }, [client, dispatch, doc, limit]);
}
