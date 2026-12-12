import { buildFromDoc } from "../builders/buildFromDoc";
import { loadKissat } from "../model/sat";
import type { SolveRequest, SolveResponse } from "./protocol";

async function solve({ id, doc, limit }: SolveRequest): Promise<SolveResponse> {
  try {
    const backend = await loadKissat();
    const started = performance.now();
    const game = buildFromDoc(doc, backend);
    const buildMs = performance.now() - started;
    const { worlds, ...summary } = await game.solve({ limit });
    return {
      type: "solved",
      id,
      worlds: worlds.map(({ actual, apparent, drunk, trace, actions }) => ({
        actual,
        apparent,
        drunk,
        trace,
        actions,
      })),
      summary: { ...summary, buildMs },
    };
  } catch (error) {
    const message = error instanceof Error ? `${error.message}\n${error.stack ?? ""}` : String(error);
    return { type: "error", id, message };
  }
}

addEventListener("message", (event: MessageEvent<SolveRequest>) => {
  void solve(event.data).then(postMessage);
});
