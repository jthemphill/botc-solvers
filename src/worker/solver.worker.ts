import { buildFromDoc } from "../builders/buildFromDoc";
import { loadKissat } from "../model/sat";
import type { World } from "../model/world";
import type { SerializableWorld, SolveRequest, SolveResponse } from "./protocol";

function serializeWorld(world: World): SerializableWorld {
  return {
    actual: [...world.actual.entries()],
    trace: world.trace,
    actions: world.actions,
    apparent: [...world.apparent.entries()],
    drunk: [...world.drunk],
  };
}

async function solve({ id, doc, limit }: SolveRequest): Promise<SolveResponse> {
  try {
    const backend = await loadKissat();
    const started = performance.now();
    const game = buildFromDoc(doc, backend);
    const buildMs = performance.now() - started;
    const { worlds, ...summary } = await game.solve({ limit });
    return { type: "solved", id, worlds: worlds.map(serializeWorld), summary: { ...summary, buildMs } };
  } catch (error) {
    const message = error instanceof Error ? `${error.message}\n${error.stack ?? ""}` : String(error);
    return { type: "error", id, message };
  }
}

addEventListener("message", (event: MessageEvent<SolveRequest>) => {
  void solve(event.data).then(postMessage);
});
