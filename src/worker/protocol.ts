import type { SolveSummary } from "../model/solve";
import type { World } from "../model/world";
import type { PuzzleDoc } from "../schema/puzzleDoc";

export type SolveRequest = {
  readonly type: "solve";
  readonly id: number;
  readonly doc: PuzzleDoc;
  readonly limit?: number;
};

/** Structured clone preserves maps and sets. The UI reads only these fields. */
export type SerializableWorld = Pick<World, "actual" | "apparent" | "drunk" | "trace" | "actions">;
export type Solved = {
  readonly worlds: readonly SerializableWorld[];
  readonly summary: SolveSummary & { readonly buildMs: number };
};

export type SolveResponse =
  | ({ readonly type: "solved"; readonly id: number } & Solved)
  | { readonly type: "error"; readonly id: number; readonly message: string };
