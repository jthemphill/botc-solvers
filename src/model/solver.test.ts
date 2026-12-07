import { beforeAll, expect, test } from "bun:test";
import { Game } from "./game";
import { addDrunkSource } from "./health";
import { addRoleClaim } from "./info";
import { loadKissat, type SatBackend } from "./sat";

let backend: SatBackend;
beforeAll(async () => {
  backend = await loadKissat();
});
const gameWith = (solver: SatBackend): Game => new Game(["A"], { script: ["Chef", "Artist"], backend: solver });

test("unknown is not reported as unsatisfiable", async () => {
  const game = gameWith({ solve: async () => ({ status: "unknown", sat: undefined, reason: "interrupted" }) });
  expect(await game.solve()).toMatchObject({ status: "unknown", complete: false, reason: "interrupted", worlds: [] });
  const failure: unknown = await game.solveAll().catch((error: unknown) => error);
  expect(failure).toBeInstanceOf(Error);
  expect(String(failure)).toContain("interrupted");
});

test("bounded enumeration reports its projection and completion honestly", async () => {
  const game = gameWith(backend);
  expect(await game.solve({ limit: 1 })).toMatchObject({
    status: "sat",
    complete: false,
    stopped: "limit",
    projection: "initialCharacters",
  });
  const all = await game.solve();
  expect(all).toMatchObject({ status: "sat", complete: true, stopped: "exhausted", metrics: { backendCalls: 3 } });
  expect(all.worlds).toHaveLength(2);
  expect(game.finalize()).toBe(game.finalize());
  expect(() => game.fixActual("A", "Chef")).toThrow("finalized");
  expect(() => addDrunkSource(game, "A", ["night_3"], game.constantBool(true))).toThrow("finalized");
  expect(() => game.newBool()).toThrow("finalized");
});

test("a character outside the script is never in play, and a claim of it is an error", async () => {
  const game = gameWith(backend);
  expect(game.actualIs("A", "Imp")).toEqual(game.constantBool(false));
  expect(game.characterAt("A", "Imp", "night_2")).toEqual(game.constantBool(false));
  expect(() => game.actualIs("B", "Chef")).toThrow("Unknown player: B");
  expect(() => addRoleClaim(game, { player: "A", apparentRole: "Imp" })).toThrow("Unknown character: Imp");
  game.fixNotActual("A", "Imp");
  expect(await game.solveAll()).toHaveLength(2);
});
