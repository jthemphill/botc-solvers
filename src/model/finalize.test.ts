import { beforeAll, expect, test } from "bun:test";
import { hasAbilityAt, preventWakeAt, wakePreventedAt } from "./abilities";
import { Game } from "./game";
import { night } from "./timing";
import { addDrunkSource, soberAndHealthy, soberAndHealthyBeforeOwn } from "./health";
import { loadKissat, type SatBackend } from "./sat";

let backend: SatBackend;
beforeAll(async () => {
  backend = await loadKissat();
});

test.each([
  [false, false],
  [false, true],
  [true, false],
  [true, true],
])(
  "health dependencies constrain abilities introduced during finalization (ability first: %p, healthy: %p)",
  async (declareAbilityFirst, healthy) => {
    const game = new Game(["A", "B"], { script: ["Chef", "No Dashii"], backend });
    game.fixActual("A", "Chef");
    game.fixActual("B", "No Dashii");
    if (declareAbilityFirst) hasAbilityAt(game, "B", "No Dashii", night(2));
    const query = soberAndHealthyBeforeOwn(game, "A", night(2), { kind: "poison", sources: [] });
    game.addTruth(healthy ? query : query.not());
    expect((await game.solve()).status).toBe(healthy ? "unsat" : "sat");
    expect(game.finalize()).toBe(game.finalize());
  },
);

test.each([false, true])(
  "source registration order does not change health or wake queries (sources first: %p)",
  async (sourcesFirst) => {
    const game = new Game(["A"], { script: ["Chef"], backend });
    const own = game.constantBool(true);
    const addSources = (): void => {
      addDrunkSource(game, "A", [night(2)], own);
      preventWakeAt(game, "A", night(2), own);
    };
    if (sourcesFirst) addSources();
    const beforeOwn = soberAndHealthyBeforeOwn(game, "A", night(2), { kind: "drunk", sources: [own] });
    const afterOwn = soberAndHealthy(game, "A", night(2));
    const prevented = wakePreventedAt(game, "A", night(2));
    if (!sourcesFirst) addSources();
    game.addTruth(beforeOwn);
    game.addFalse(afterOwn);
    game.addTruth(prevented);
    expect((await game.solve()).status).toBe("sat");
    expect(() => preventWakeAt(game, "A", night(3), own)).toThrow("finalized");
  },
);

test("status witnesses preserve player names that contain a separator", async () => {
  const player = "A\0B";
  const game = new Game([player], { script: ["Chef"], backend });
  addDrunkSource(game, player, [night(2)], game.constantBool(true));
  const [world] = await game.solveAll();
  expect(world?.isDrunk(player, night(2))).toBe(true);
  expect(world?.isDrunk("A", night(2))).toBe(false);
});
