import { beforeAll, expect, test } from "bun:test";
import { hasAbilityAt, isDemonAt } from "./abilities";
import type { CharacterName } from "./characters";
import { addPoisonerEffect, addRoleDrunking, poisonerTargetsAt } from "./effects";
import { Game, type Bool } from "./game";
import type { Timing } from "./timing";
import { fixPoisoned, isDroisonedAt, noDashiiPoisonedAt, roleSoberAndHealthyAt } from "./health";
import {
  addInfoClaim,
  addRoleClaim,
  fortuneTellerRedHerrings,
  malfunctionCountAt,
  setPossibleActualRoles,
  type RoleClaim,
} from "./info";
import {
  chefCount,
  registerDifferently,
  registeredEvilCount,
  registersAsCharacterType,
  registersAsEvil,
  registersAsRole,
} from "./registration";
import { loadKissat, type SatBackend } from "./sat";
import { buildPuzzleModel } from "./setup";

type Script = readonly CharacterName[];
/** Each entry gives one seat, in order, and the character that the player has at the start. */
type Seats = Readonly<Record<string, CharacterName | undefined>>;
type Verdict = "legal" | "illegal";

const TEST_CHARACTERS: Script = ["Imp", "Scarlet Woman", "Drunk", "Recluse", "Investigator", "Noble"];
const REGISTRATION_CHARACTERS: Script = ["Imp", "Spy", "Poisoner", "Drunk", "Recluse", "Chef", "Librarian"];

let backend: SatBackend;
beforeAll(async () => {
  backend = await loadKissat();
});

/** Makes a game and fixes the characters of the seats. The default script has the characters of the seats. */
function play(seats: Seats, script?: Script): Game {
  const fixed = Object.entries(seats).flatMap(([player, role]) =>
    role === undefined ? [] : [[player, role] as const],
  );
  const game = new Game(Object.keys(seats), { script: script ?? [...new Set(fixed.map(([, role]) => role))], backend });
  for (const [player, role] of fixed) game.fixActual(player, role);
  return game;
}

/** A game with a fixed character for each player has one world if it is legal. */
async function expectWorld(game: Game, verdict: Verdict = "legal"): Promise<void> {
  expect(await game.solveAll()).toHaveLength(verdict === "legal" ? 1 : 0);
}

/** The player claims the character and gives one report from its ability. */
function report(game: Game, player: string, role: CharacterName, timing: Timing, learned: Bool): void {
  addRoleClaim(game, { player, apparentRole: role });
  addInfoClaim(game, { player, role, timing, learned });
}

/** Is true when the nearest Minion is `distance` steps from the Demon. This is the report of a Clockmaker. */
function clockmakerDistance(game: Game, distance: number): Bool {
  const count = game.players.length;
  const minions = (demon: number, matches: (steps: number) => boolean): Bool[] =>
    game.players
      .filter((_, seat) => matches(Math.min((seat - demon + count) % count, (demon - seat + count) % count)))
      .map((player) => game.hasCharacterType(player, "minion"));
  return game.anyOf(
    game.players.map((demon, seat) =>
      game.allOf([
        game.hasCharacterType(demon, "demon"),
        game.anyOf(minions(seat, (steps) => steps === distance)),
        ...minions(seat, (steps) => steps < distance).map((minion) => minion.not()),
      ]),
    ),
  );
}

/** Is true when a Savant gets these two statements. An active Vortox makes the two statements false. */
function savantStatements(game: Game, timing: Timing, statements: readonly Bool[]): Bool {
  const exactlyOne = game.boolSumEquals(statements, 1);
  if (!game.has("Vortox")) return exactlyOne;
  const vortox = roleSoberAndHealthyAt(game, "Vortox", timing);
  return game.anyOf([game.allOf([vortox.not(), exactlyOne]), game.allOf([vortox, game.anyOf(statements)])]);
}

/** Is true when a Fortune Teller gets a "yes" for the two players. */
function fortuneTellerYes(game: Game, fortuneTeller: string, pair: readonly string[], timing: Timing): Bool {
  const herrings = fortuneTellerRedHerrings(game, fortuneTeller);
  return game.anyOf(
    pair.flatMap((player) => [registersAsCharacterType(game, player, "demon", timing), herrings.get(player)!]),
  );
}

test("left neighbor is the next seated player", () => {
  const game = new Game(["A", "B", "C", "D"], { script: TEST_CHARACTERS, backend });
  expect(game.neighbors("A")).toEqual(["B", "D"]);
  expect(game.neighbors("C")).toEqual(["D", "B"]);
});

test.each<[string, Verdict, Seats, Script | undefined, Omit<RoleClaim, "player">]>([
  [
    "a Drunk that sees a Townsfolk token",
    "legal",
    { A: "Drunk", B: "Imp" },
    TEST_CHARACTERS,
    { apparentRole: "Investigator" },
  ],
  [
    "a Drunk that sees an Outsider token",
    "illegal",
    { A: "Drunk", B: "Imp" },
    TEST_CHARACTERS,
    { apparentRole: "Recluse" },
  ],
  ["a Goon behind a Townsfolk claim", "legal", { A: "Goon", B: "Imp", C: "Chef" }, undefined, { apparentRole: "Chef" }],
  [
    "a good player that claims an evil character",
    "legal",
    { A: "Recluse", B: "Imp" },
    undefined,
    { apparentRole: "Imp", alignment: "good" },
  ],
  [
    "a Marionette that sees a Townsfolk in play",
    "illegal",
    { A: undefined, B: "Chef", C: "Imp" },
    ["Imp", "Marionette", "Chef"],
    { apparentRole: "Chef", possibleActualRoles: ["Marionette"] },
  ],
  [
    "a Hermit that sees a Townsfolk token, with the Drunk on the script",
    "legal",
    { A: "Hermit", B: "Imp", C: "Chef" },
    ["Imp", "Drunk", "Hermit", "Investigator", "Chef"],
    { apparentRole: "Investigator" },
  ],
  [
    "a Hermit that sees a Townsfolk token, without the Drunk on the script",
    "illegal",
    { A: "Hermit", B: "Imp", C: "Chef" },
    ["Imp", "Hermit", "Investigator", "Chef"],
    { apparentRole: "Investigator" },
  ],
  [
    "an evil player that claims a different evil character",
    "legal",
    { A: "Scarlet Woman", B: "Imp", C: "Chef" },
    undefined,
    { apparentRole: "Imp" },
  ],
  [
    "an evil player that claims its evil character",
    "illegal",
    { A: "Imp", B: "Scarlet Woman", C: "Chef" },
    undefined,
    { apparentRole: "Imp" },
  ],
])("role claim of %s is %s", async (_name, verdict, seats, script, claim) => {
  const game = play(seats, script);
  addRoleClaim(game, { player: "A", ...claim });
  await expectWorld(game, verdict);
});

test.each<[CharacterName, Verdict]>([
  ["Lunar Prodigy", "legal"],
  ["Solar Prodigy", "illegal"],
])("a Prodigy token permits the two Prodigy characters and %s uses its alignment rule: %s", async (actual, verdict) => {
  const script: Script = ["Solar Prodigy", "Lunar Prodigy", "Drunk", "Imp", "Scarlet Woman", "Chef"];
  const game = play({ A: actual, B: "Chef", C: "Imp", D: "Scarlet Woman" }, script);
  setPossibleActualRoles(game, "A", ["Solar Prodigy", "Lunar Prodigy", "Imp", "Scarlet Woman", "Drunk"]);
  const same = registerDifferently(game, "B", "C", "night_1").not();
  const different = registerDifferently(game, "B", "C", "night_1");
  addInfoClaim(game, { player: "A", role: "Solar Prodigy", timing: "night_1", learned: same });
  addInfoClaim(game, { player: "A", role: "Lunar Prodigy", timing: "night_1", learned: different });
  await expectWorld(game, verdict);
});

test("actual Drunk is an info malfunction source", async () => {
  const drunk = play({ A: "Drunk", B: "Imp", C: "Chef" }, ["Imp", "Drunk", "Empath", "Chef", "Mathematician"]);
  report(drunk, "A", "Empath", "night_1", registeredEvilCount(drunk, drunk.neighbors("A"), 0, "night_1"));
  drunk.addTruth(malfunctionCountAt(drunk, "night_1", 1));
  await expectWorld(drunk, "legal");

  const sober = play({ A: "Empath", B: "Imp", C: "Drunk" });
  report(sober, "A", "Empath", "night_1", registeredEvilCount(sober, sober.neighbors("A"), 0, "night_1"));
  await expectWorld(sober, "illegal");
});

test.each<[string, string, number]>([
  ["poisoned true information does not count as a Mathematician malfunction", "C", 0],
  ["poisoned false information counts as one Mathematician malfunction", "D", 1],
])("%s", async (_name, witch, count) => {
  const game = play({ A: "No Dashii", B: "Seamstress", C: "Witch", D: "Chef" });
  addInfoClaim(game, { player: "B", role: "Seamstress", timing: "night_1", learned: game.actualIs(witch, "Witch") });
  game.addTruth(malfunctionCountAt(game, "night_1", count));
  await expectWorld(game);
});

test("poisoning is scoped and truthful claims use matching timing", async () => {
  const game = play({ A: "Poisoner", B: "Imp", C: "Investigator" });
  addPoisonerEffect(game, "day_1");
  addPoisonerEffect(game, "day_2");
  fixPoisoned(game, "B", true, "day_1");
  fixPoisoned(game, "C", true, "day_2");
  // The Poisoner chooses the two players that the puzzle shows as poisoned.
  game.addTruth(poisonerTargetsAt(game, "night_1").get("B")!);
  game.addTruth(poisonerTargetsAt(game, "night_2").get("C")!);
  const [world, ...more] = await game.solveAll();
  expect(more).toEqual([]);
  expect(world?.isPoisoned("B", "day_1")).toBe(true);
  expect(world?.isPoisoned("B", "day_2")).toBe(false);
  expect(world?.isPoisoned("C", "day_2")).toBe(true);

  const claim = play({ A: "Investigator", B: "Imp", C: "Poisoner" });
  fixPoisoned(claim, "A", true, "day_1");
  fixPoisoned(claim, "A", false, "day_2");
  const learned = claim.actualIs("B", "Investigator");
  addInfoClaim(claim, { player: "A", role: "Investigator", timing: "day_2", learned });
  await expectWorld(claim, "illegal");
});

test("active Poisoner worlds are deduplicated by actual roles", async () => {
  const game = play({ A: "Poisoner", B: "Imp", C: "Investigator" });
  addPoisonerEffect(game, "day_1");
  const found = await game.solveAll();
  expect(found).toHaveLength(1);
  expect(found[0]?.poisonedByTiming.get("day_1")?.size).toBe(1);
});

test.each([0, 1, 2, 3, 4])("Xaan poisons Townsfolk on X = %p", async (outsiderCount) => {
  const outsiders = (["Klutz", "Recluse", "Sweetheart", "Saint"] as const).slice(0, outsiderCount);
  const players = ["Chef", "Imp", "Xaan", ...outsiders.map((_, index) => `Outsider ${index + 1}`)];
  const script: Script = ["Chef", "Imp", "Xaan", ...outsiders];
  const game = buildPuzzleModel({ players, script, setup: "none" }, backend);
  for (const [index, player] of players.entries()) game.fixActual(player, script[index]!);
  const found = await game.solveAll();
  expect(found).toHaveLength(1);
  for (let night = 0; night <= 4; night += 1)
    expect(found[0]?.isPoisoned("Chef", `night_${night}`)).toBe(night > 0 && night === outsiderCount);
});

test("registration remains separate from actual worlds", async () => {
  const spy = play({ A: "Spy", B: "Imp" }, REGISTRATION_CHARACTERS);
  spy.addTruth(registersAsRole(spy, "A", "Drunk", "night_1"));
  spy.addFalse(spy.roleInPlay("Drunk"));
  expect((await spy.solveAll())[0]?.holder("Spy")).toBe("A");

  const recluse = play({ A: "Recluse", B: "Chef", C: "Librarian" }, REGISTRATION_CHARACTERS);
  recluse.addTruth(recluse.anyOf(["A", "B"].map((player) => registersAsRole(recluse, player, "Imp", "night_1"))));
  recluse.addFalse(recluse.roleInPlay("Imp"));
  expect((await recluse.solveAll())[0]?.holder("Recluse")).toBe("A");

  const dedup = play({ A: "Spy", B: "Imp" }, REGISTRATION_CHARACTERS);
  dedup.addTruth(dedup.anyOf((["Drunk", "Chef"] as const).map((role) => registersAsRole(dedup, "A", role, "night_1"))));
  expect(await dedup.solveAll()).toHaveLength(1);
});

// Each row gives a world and an observation that the world permits.
test.each<[string, Seats, Script | undefined, (game: Game) => Bool[]]>([
  [
    "actual Hermit is droisoned when Drunk is on script and can register as evil when Recluse is on the script",
    { A: "Hermit", B: "Imp", C: "Chef" },
    ["Imp", "Recluse", "Drunk", "Hermit", "Chef"],
    (game) => [isDroisonedAt(game, "A", "night_1"), registersAsEvil(game, "A", "night_1")],
  ],
  [
    "Noble count uses evil registration",
    { Noble: "Noble", Recluse: "Recluse", Spy: "Spy", Demon: "Imp" },
    undefined,
    (game) => [registeredEvilCount(game, ["Recluse", "Spy", "Demon"], 1, "night_1")],
  ],
  [
    "Juggler count uses role registration",
    { Juggler: "Juggler", Spy: "Spy", Demon: "Imp" },
    ["Imp", "Spy", "Juggler", "Drunk"],
    (game) => {
      const guesses = [
        registersAsRole(game, "Spy", "Drunk", "night_1"),
        registersAsRole(game, "Demon", "Imp", "night_1"),
      ];
      return [game.boolSumEquals(guesses, 2)];
    },
  ],
  [
    "Seamstress alignment uses registration",
    { Seamstress: "Seamstress", Spy: "Spy", Chef: "Chef", Demon: "Imp" },
    undefined,
    (game) => [registerDifferently(game, "Spy", "Chef", "night_1").not()],
  ],
  [
    "Chef count can register Recluse per adjacent pair",
    { Adam: "Imp", Fraser: "Recluse", Sarah: "Poisoner", Olivia: "Librarian", You: "Chef", Aoife: "Spy", Tim: "Drunk" },
    undefined,
    (game) => [chefCount(game, 1, "night_1")],
  ],
  [
    "Legion can register as a Minion role",
    { A: "Investigator", B: "Legion", C: "Legion" },
    ["Legion", "Spy", "Investigator"],
    (game) => [game.anyOf(["B", "C"].map((player) => registersAsRole(game, player, "Spy", "night_1")))],
  ],
  [
    "Chef and Empath counts agree with the seats",
    { A: "Imp", B: "Scarlet Woman", C: "Chef", D: "Empath" },
    undefined,
    (game) => [chefCount(game, 1, "night_1"), registeredEvilCount(game, game.neighbors("D"), 1, "night_1")],
  ],
  [
    "No Dashii poisoning wraps around the seating order",
    { A: "Chef", B: "Empath", C: "Investigator", D: "No Dashii" },
    undefined,
    (game) => [noDashiiPoisonedAt(game, "A", "night_1")],
  ],
])("%s", async (_name, seats, script, observe) => {
  const game = play(seats, script);
  for (const observation of observe(game)) game.addTruth(observation);
  await expectWorld(game);
});

test.each<[CharacterName, string, string, Verdict]>([
  ["Chef", "B", "C", "legal"],
  ["Empath", "C", "B", "illegal"],
])(
  "sober and healthy checks include No Dashii adjacency: false %s information",
  async (role, player, other, verdict) => {
    const game = play({ A: "No Dashii", B: "Chef", C: "Empath", D: "Investigator" });
    addInfoClaim(game, { player, role, timing: "night_1", learned: game.actualIs(other, "No Dashii") });
    await expectWorld(game, verdict);
  },
);

test("timing role state can add and remove roles", async () => {
  const game = play({ A: "Chef", B: "Imp", C: "Scarlet Woman" });
  game.addTruth(hasAbilityAt(game, "B", "Imp", "night_1"));
  game.addAbilityEvent({
    kind: "remove",
    player: "B",
    role: "Imp",
    timing: "night_2",
    active: game.constantBool(true),
  });
  game.replaceCharacter("C", "Imp", "night_2");
  game.addTruth(isDemonAt(game, "C", "night_2"));
  game.addFalse(isDemonAt(game, "B", "night_2"));
  await expectWorld(game);
});

test("an information report uses the poison of its own night", async () => {
  const first = play({ A: "Chef", B: "Imp", C: "Poisoner" });
  fixPoisoned(first, "A", true, "night_1");
  report(first, "A", "Chef", "night_1", chefCount(first, 0, "night_1"));
  await expectWorld(first);

  const nightly = play({ A: "Fortune Teller", B: "Imp", C: "Poisoner" });
  fixPoisoned(nightly, "A", true, "night_2");
  report(nightly, "A", "Fortune Teller", "night_1", fortuneTellerYes(nightly, "A", ["B", "C"], "night_1"));
  report(nightly, "A", "Fortune Teller", "night_2", fortuneTellerYes(nightly, "A", ["B", "C"], "night_2").not());
  await expectWorld(nightly);
});

test("Fortune Teller checks share a single red herring", async () => {
  const game = play({ FT: "Fortune Teller", Red: "Chef", Demon: "Imp", Other: "Investigator" });
  report(game, "FT", "Fortune Teller", "night_1", fortuneTellerYes(game, "FT", ["Red", "Other"], "night_1"));
  report(game, "FT", "Fortune Teller", "night_2", fortuneTellerYes(game, "FT", ["FT", "Other"], "night_2").not());
  await expectWorld(game);
});

test("a sober Savant gets exactly one true statement", async () => {
  const game = new Game(["A", "B", "C"], { script: ["Imp", "Drunk", "Savant"], uniqueCharacters: false, backend });
  const statements = [game.actualIs("B", "Imp"), game.actualIs("C", "Imp")];
  report(game, "A", "Savant", "day_1", savantStatements(game, "day_1", statements));
  game.fixActual("A", "Savant");
  game.fixActual("B", "Imp");
  game.fixActual("C", "Imp");
  await expectWorld(game, "illegal");
});

const VORTOX_TOWN: Seats = {
  Clockmaker: "Clockmaker",
  Demon: "Vortox",
  Minion: "Witch",
  Artist: "Artist",
  "Snake Charmer": "Snake Charmer",
};
const VORTOX_SAVANT: Seats = { Savant: "Savant", Demon: "Vortox", Minion: "Witch" };
const clockmaker = (game: Game, distance: number): void =>
  report(game, "Clockmaker", "Clockmaker", "night_1", clockmakerDistance(game, distance));
const snakeCharmer = (game: Game, demon: boolean): void => {
  const isDemon = game.hasCharacterType("Demon", "demon");
  report(game, "Snake Charmer", "Snake Charmer", "night_1", demon ? isDemon : isDemon.not());
};
const savant = (game: Game, statements: readonly Bool[]): void =>
  report(game, "Savant", "Savant", "day_1", savantStatements(game, "day_1", statements));

test.each<[string, Verdict, Seats, (game: Game) => unknown]>([
  [
    "a false Clockmaker report and a true Snake Charmer report",
    "legal",
    VORTOX_TOWN,
    (game) => [clockmaker(game, 2), snakeCharmer(game, true)],
  ],
  ["a true Clockmaker report", "illegal", VORTOX_TOWN, (game) => clockmaker(game, 1)],
  [
    "a true report of a drunk Clockmaker",
    "illegal",
    VORTOX_TOWN,
    (game) => [addRoleDrunking(game, "Clockmaker", ["night_1"]), clockmaker(game, 1)],
  ],
  ["a false Snake Charmer report", "illegal", VORTOX_TOWN, (game) => snakeCharmer(game, false)],
  [
    "two false Savant statements",
    "legal",
    VORTOX_SAVANT,
    (game) => savant(game, [game.actualIs("Minion", "Vortox"), game.actualIs("Savant", "Witch")]),
  ],
  [
    "one true Savant statement",
    "illegal",
    VORTOX_SAVANT,
    (game) => savant(game, [game.actualIs("Demon", "Vortox"), game.actualIs("Savant", "Witch")]),
  ],
  [
    "two true Savant statements",
    "illegal",
    VORTOX_SAVANT,
    (game) => savant(game, [game.actualIs("Demon", "Vortox"), game.isEvil("Demon")]),
  ],
])("Vortox falsifies Townsfolk information except Snake Charmer: %s is %s", async (_name, verdict, seats, claims) => {
  const game = play(seats);
  claims(game);
  await expectWorld(game, verdict);
});

test.each<[number, Verdict]>([
  [3, "legal"],
  [4, "illegal"],
])("%p Village Idiots under default uniqueness are %s", async (copies, verdict) => {
  const game = new Game(["A", "B", "C", "D"], { script: ["Imp", "Village Idiot", "Chef", "Empath"], backend });
  for (const [index, player] of game.players.entries())
    game.fixActual(player, index < copies ? "Village Idiot" : "Imp");
  await expectWorld(game, verdict);
});
