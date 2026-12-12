import { beforeAll, expect, test } from "bun:test";
import { hasAbilityAt } from "./abilities";
import type { CharacterName } from "./characters";
import { Game } from "./game";
import { fixPoisoned, soberAndHealthy } from "./health";
import { addInfoClaim, malfunctionCountAt } from "./info";
import { registersAsRole } from "./registration";
import { loadKissat, type SatBackend } from "./sat";
import { validateChoiceWitness, validateTraceWitness, type TraceWitness } from "./world";

let backend: SatBackend;
beforeAll(async () => {
  backend = await loadKissat();
});

/** Makes a game with one player, A. The first character of the script is the character of A at the start. */
function solo(...script: CharacterName[]): Game {
  const game = new Game(["A"], { script, backend });
  if (script[0] !== undefined) game.fixActual("A", script[0]);
  return game;
}

/** The player gains the ability of the character while the player keeps the Philosopher character. */
function philosopherGains(game: Game, role: CharacterName, timing: "night_1" | "night_2"): void {
  const active = game.constantBool(true);
  game.addAbilityEvent({ kind: "gain", player: "A", role, timing, active, source: "Philosopher" });
}

test("character transitions persist and acquired abilities do not replace characters", async () => {
  const game = solo("Philosopher", "Artist", "Chef");
  philosopherGains(game, "Artist", "night_1");
  game.addTruth(hasAbilityAt(game, "A", "Artist", "day_1"));
  game.addTruth(game.characterAt("A", "Philosopher", "day_1"));
  game.replaceCharacter("A", "Chef", "night_2");
  game.addTruth(game.characterAt("A", "Chef", "day_3"));
  game.addFalse(hasAbilityAt(game, "A", "Artist", "day_3"));
  const { trace } = (await game.solveAll())[0]!;
  expect(validateTraceWitness(trace)).toEqual([]);
  const bad: TraceWitness = { ...trace, snapshots: [{ timing: "day_3", characters: { A: "Philosopher" } }] };
  expect(validateTraceWitness(bad).length).toBeGreaterThan(0);
});

// Drunkenness or poison disables the ability.
// https://wiki.bloodontheclocktower.com/States
test.each([false, true])(
  "Spy registration varies between interactions only while healthy (poisoned: %p)",
  async (poisoned) => {
    const game = solo("Spy", "Chef");
    fixPoisoned(game, "A", poisoned, "night_2");
    game.addTruth(registersAsRole(game, "A", "Chef", "night_2"));
    game.addTruth(registersAsRole(game, "A", "Spy", "night_2"));
    expect((await game.solveAll()).length).toBe(poisoned ? 0 : 1);
  },
);

// The Mathematician counts each other player at most once.
// The count uses ability malfunctions since the previous dawn.
// https://wiki.bloodontheclocktower.com/Mathematician
test.each([1, 2])(
  "Mathematician counts distinct players across day and night, independent of report order (%p copies of the report)",
  async (copies) => {
    const game = new Game(["A"], { script: ["Chef"], backend });
    game.addTruth(malfunctionCountAt(game, "night_2", 1));
    fixPoisoned(game, "A", true, "night_2");
    for (let i = 0; i < copies; i++)
      addInfoClaim(game, { player: "A", role: "Chef", timing: "night_2", learned: game.constantBool(false) });
    game.add(["malfunction", "day_1", "A"], game.constantBool(true));
    game.addTruth(malfunctionCountAt(game, "night_2", 0, "A"));
    expect(await game.solveAll()).toHaveLength(1);
  },
);

// For each report, use the ability state at the time of the report.
test.each([false, true])(
  "a truthful reporter cannot continue using a lost ability (report after the change: %p)",
  async (reportAfterChange) => {
    const game = solo("Chef", "Artist");
    game.replaceCharacter("A", "Artist", "night_2");
    const timing = reportAfterChange ? "night_3" : "night_1";
    addInfoClaim(game, { player: "A", role: "Chef", timing, learned: game.constantBool(true) });
    expect((await game.solveAll()).length).toBe(reportAfterChange ? 0 : 1);
  },
);

test("Philosopher can duplicate an ability without duplicate starting characters", async () => {
  const game = new Game(["A", "B"], { script: ["Philosopher", "Artist"], backend });
  game.fixActual("A", "Philosopher");
  game.fixActual("B", "Artist");
  philosopherGains(game, "Artist", "night_2");
  game.addTruth(hasAbilityAt(game, "A", "Artist", "day_2"));
  game.addTruth(hasAbilityAt(game, "B", "Artist", "day_2"));
  expect(await game.solveAll()).toHaveLength(1);
  const duplicate = new Game(["A", "B"], { script: ["Philosopher", "Artist"], backend });
  duplicate.fixActual("A", "Artist");
  duplicate.fixActual("B", "Artist");
  expect(await duplicate.solveAll()).toHaveLength(0);
});

/** Returns the characters of `names` in each world. One player is good. A fact can exclude the Imp for the first name. */
async function roleProjections(seats: string[], names: string[], constrain: boolean): Promise<Set<string>> {
  const game = new Game(seats, { script: ["Chef", "Imp", "Baron"], backend });
  if (constrain) game.addFalse(game.actualIs(names[0]!, "Imp"));
  const good = seats.map((player) => game.isGood(player));
  game.addExactly(good, 1);
  return new Set((await game.solveAll()).map((world) => names.map((name) => world.actualRole(name)).join(",")));
}

test("renaming and rotating seats preserves role projections; removing a fact cannot remove worlds", async () => {
  const players = ["A", "B", "C"];
  const base = await roleProjections(players, players, true);
  const renamed = ["Nora", "night_20", "Iris"];
  expect(await roleProjections([renamed[1]!, renamed[2]!, renamed[0]!], renamed, true)).toEqual(base);
  const relaxed = await roleProjections(players, players, false);
  for (const world of base) expect(relaxed.has(world)).toBe(true);
  expect(relaxed.size).toBeGreaterThan(base.size);
});

const HISTORY_CHARACTERS = ["Chef", "Artist", "Slayer"] as const;

test.each(HISTORY_CHARACTERS.flatMap((start) => HISTORY_CHARACTERS.map((finish) => [start, finish] as const)))(
  "an independently generated history from %s to %s remains possible after hiding the initial token",
  async (start, finish) => {
    const game = new Game(["A"], { script: HISTORY_CHARACTERS, backend });
    const origin: TraceWitness = {
      initial: { A: start },
      transitions: [{ player: "A", character: finish, timing: "night_2", rule: "generated" }],
      snapshots: [{ timing: "day_3", characters: { A: finish } }],
    };
    expect(validateTraceWitness(origin)).toEqual([]);
    game.replaceCharacter("A", finish, "night_2");
    game.addTruth(game.characterAt("A", finish, "day_3"));
    expect((await game.solveAll()).some((world) => world.actualRole("A") === start)).toBe(true);
  },
);

test.each([false, true])("information reports follow the shared honesty rule (poisoned: %p)", async (poisoned) => {
  const game = new Game(["A"], { script: ["Chef"], backend });
  fixPoisoned(game, "A", poisoned, "night_1");
  addInfoClaim(game, { player: "A", role: "Chef", timing: "night_1", learned: game.constantBool(false) });
  expect(await game.solveAll()).toHaveLength(poisoned ? 1 : 0);
});

test("the independent choice checker rejects changing a rule's required count", () => {
  const action = { rule: "Shabaloth:targets", actor: "A", timing: "night_2", active: true, count: 1 } as const;
  expect(validateChoiceWitness({ ...action, candidates: ["A", "B"], selected: ["B"] })).not.toEqual([]);
});

test("the independent choice checker accepts a selection count in the range of the action", () => {
  const action = { rule: "Assassin:target", actor: "A", timing: "night_2", active: true, count: 1 } as const;
  const candidates = ["A", "B", "C"];
  expect(validateChoiceWitness({ ...action, candidates, selected: [] })).not.toEqual([]);
  expect(validateChoiceWitness({ ...action, minCount: 0, candidates, selected: [] })).toEqual([]);
  expect(validateChoiceWitness({ ...action, minCount: 0, candidates, selected: ["B"] })).toEqual([]);
  expect(validateChoiceWitness({ ...action, minCount: 0, candidates, selected: ["B", "C"] })).not.toEqual([]);
  expect(validateChoiceWitness({ ...action, minCount: 0, active: false, candidates, selected: ["B"] })).not.toEqual([]);
});

test("intrinsic Drunk state follows character replacement instead of the starting token", async () => {
  const game = solo("Chef", "Drunk");
  game.replaceCharacter("A", "Drunk", "night_2");
  game.addTruth(soberAndHealthy(game, "A", "night_1"));
  game.addFalse(soberAndHealthy(game, "A", "day_2"));
  addInfoClaim(game, { player: "A", role: "Chef", timing: "night_2", learned: game.constantBool(false) });
  game.replaceCharacter("A", "Chef", "night_3");
  game.addTruth(soberAndHealthy(game, "A", "day_3"));
  expect(await game.solveAll()).toHaveLength(1);
});

test("returning to Philosopher does not restore an ability lost with that character", async () => {
  const game = solo("Philosopher", "Chef", "Artist");
  philosopherGains(game, "Chef", "night_1");
  game.replaceCharacter("A", "Artist", "night_2");
  game.replaceCharacter("A", "Philosopher", "night_3");
  game.addFalse(hasAbilityAt(game, "A", "Chef", "day_3"));
  expect(await game.solveAll()).toHaveLength(1);
});
