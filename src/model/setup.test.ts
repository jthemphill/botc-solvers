import { beforeAll, describe, expect, test } from "bun:test";
import { CHARACTERS, type CharacterName } from "./characters";
import type { Game, World } from "./game";
import { loadKissat, type SatBackend } from "./sat";
import { buildPuzzleModel, standardSetupCounts, type StandardSetupCounts } from "./setup";

type Table = { readonly players: number; readonly script: readonly CharacterName[] };
/** The facts of one puzzle: the characters of players, a character out of play, and the Outsider count. */
type Given = {
  readonly fixed?: Readonly<Record<string, CharacterName>>;
  readonly absent?: CharacterName;
  readonly outsiders?: number;
};

const table = (players: number, ...script: CharacterName[]): Table => ({ players, script });
const T4 = ["Chef", "Empath", "Investigator", "Librarian"] as const;
const T5 = [...T4, "Slayer"] as const;
const T6 = [...T5, "Washerwoman"] as const;
const OUTSIDERS = ["Drunk", "Recluse", "Saint"] as const;
const PLAIN = table(7, "Imp", "Scarlet Woman", "Drunk", "Recluse", ...T5);
const BARON = table(7, "Imp", "Baron", "Scarlet Woman", ...OUTSIDERS, ...T6);
const FANG_GU = table(8, "Fang Gu", "Vortox", "Witch", "Mutant", "Klutz", ...T6);
const VIGORMORTIS = table(8, "Vigormortis", "Vortox", "Witch", "Mutant", "Klutz", ...T6);
const GODFATHER = table(8, "Imp", "Godfather", "Poisoner", "Goon", "Drunk", "Professor", "Fool", ...T6);
const KAZALI = table(8, "Kazali", "Poisoner", ...OUTSIDERS, "Goon", ...T6);
const BALLOONIST = table(8, "Imp", "Scarlet Woman", ...OUTSIDERS, "Balloonist", ...T5);
const BARON_BALLOONIST = table(8, "Imp", "Baron", "Scarlet Woman", ...OUTSIDERS, "Butler", "Balloonist", ...T4);
const TYPHON = table(8, "Imp", "Lord of Typhon", "Poisoner", "Spy", ...OUTSIDERS, "Butler", ...T5);
const TYPHON_10 = table(10, "Lord of Typhon", "Poisoner", "Spy", "Baron", ...OUTSIDERS, ...T4);
const XAAN = table(8, "Leviathan", "Xaan", ...OUTSIDERS, ...T4);
const MARIONETTE = table(7, "Imp", "Marionette", ...OUTSIDERS, ...T5);

function counts(townsfolk: number, outsider: number, minion = 1, demon = 1): StandardSetupCounts {
  return { townsfolk, outsider, minion, demon };
}

function typeCounts(world: World | undefined): StandardSetupCounts {
  const roles = [...(world?.actual.values() ?? [])];
  const count = (type: keyof StandardSetupCounts): number =>
    roles.filter((role) => CHARACTERS[role].type === type).length;
  return counts(count("townsfolk"), count("outsider"), count("minion"), count("demon"));
}

describe("standard setup lowering", () => {
  let backend: SatBackend;

  beforeAll(async () => {
    backend = await loadKissat();
  });

  /** Makes a game with the standard setup. The players have the names A, B, C, and so on. */
  function build({ players, script }: Table, given: Given = {}): Game {
    const names = Array.from({ length: players }, (_, index) => String.fromCodePoint(65 + index));
    const game = buildPuzzleModel({ players: names, script }, backend);
    for (const [player, role] of Object.entries(given.fixed ?? {})) game.fixActual(player, role);
    if (given.absent !== undefined) game.addFalse(game.roleInPlay(given.absent));
    const outsiders = game.players.map((player) => game.hasCharacterType(player, "outsider"));
    if (given.outsiders !== undefined) game.addTruth(game.boolSumEquals(outsiders, given.outsiders));
    return game;
  }

  test("exposes the standard player count table", () => {
    expect(standardSetupCounts(5)).toEqual(counts(3, 0));
    expect(standardSetupCounts(15)).toEqual(counts(9, 2, 3));
  });

  test("rejects unsupported standard setup player counts", () => {
    expect(() => build(table(4, "Imp", "Scarlet Woman", "Chef", "Empath"))).toThrow(
      "Standard setup is only defined for 5-15 players",
    );
  });

  test.each<[string, Table, Given, StandardSetupCounts]>([
    ["no setup modifier", PLAIN, {}, counts(5, 0)],
    ["a Baron in play", BARON, { fixed: { A: "Baron" } }, counts(3, 2)],
    ["a Baron out of play", BARON, { absent: "Baron" }, counts(5, 0)],
    ["a Fang Gu in play", FANG_GU, { fixed: { A: "Fang Gu" } }, counts(4, 2)],
    ["a Fang Gu out of play", FANG_GU, { absent: "Fang Gu" }, counts(5, 1)],
    ["a Vigormortis in play", VIGORMORTIS, { fixed: { A: "Vigormortis" } }, counts(6, 0)],
    ["a Vigormortis out of play", VIGORMORTIS, { absent: "Vigormortis" }, counts(5, 1)],
    ["a Godfather that removes an Outsider", GODFATHER, { fixed: { A: "Godfather" }, outsiders: 0 }, counts(6, 0)],
    ["a Godfather that adds an Outsider", GODFATHER, { fixed: { A: "Godfather" }, outsiders: 2 }, counts(4, 2)],
    ["a Godfather out of play", GODFATHER, { absent: "Godfather" }, counts(5, 1)],
    ["a Kazali with 0 Outsiders", KAZALI, { fixed: { A: "Kazali" }, outsiders: 0 }, counts(6, 0)],
    ["a Kazali with 1 Outsider", KAZALI, { fixed: { A: "Kazali" }, outsiders: 1 }, counts(5, 1)],
    ["a Kazali with 2 Outsiders", KAZALI, { fixed: { A: "Kazali" }, outsiders: 2 }, counts(4, 2)],
    ["a Kazali with 3 Outsiders", KAZALI, { fixed: { A: "Kazali" }, outsiders: 3 }, counts(3, 3)],
    ["a Kazali with 4 Outsiders", KAZALI, { fixed: { A: "Kazali" }, outsiders: 4 }, counts(2, 4)],
    ["a Balloonist that adds an Outsider", BALLOONIST, { fixed: { A: "Balloonist" }, outsiders: 2 }, counts(4, 2)],
    ["a Balloonist that adds no Outsider", BALLOONIST, { fixed: { A: "Balloonist" }, outsiders: 1 }, counts(5, 1)],
    ["a Balloonist out of play", BALLOONIST, { absent: "Balloonist" }, counts(5, 1)],
    [
      "a Baron and a Balloonist",
      BARON_BALLOONIST,
      { fixed: { A: "Baron", B: "Balloonist" }, outsiders: 4 },
      counts(2, 4),
    ],
    ["a Lord of Typhon with 2 Outsiders", TYPHON, { fixed: { A: "Lord of Typhon" }, outsiders: 2 }, counts(3, 2, 2)],
    ["a Xaan with X = 3", XAAN, { fixed: { A: "Xaan" }, outsiders: 3 }, counts(3, 3)],
  ])("%s gives the character type counts of its setup", async (_name, script, given, expected) => {
    expect(typeCounts((await build(script, given).solveAll({ limit: 1 }))[0])).toEqual(expected);
  });

  // Ten seats start with no Outsiders. The Baron adds two. The Godfather must add or remove one.
  test.each([
    ["Imp", [1, 3]],
    ["Fang Gu", [2, 4]],
    ["Vigormortis", [0, 2]],
  ] as const)("the Baron and Godfather combine their changes with %s", async (demon, allowed: readonly number[]) => {
    const script = table(10, demon, "Godfather", "Baron", ...OUTSIDERS, "Butler", ...T6, "Knight");
    const fixed = { A: demon, B: "Godfather", C: "Baron" } as const;
    await Promise.all(
      [0, 1, 2, 3, 4].map(async (outsiders) => {
        const worlds = await build(script, { fixed, outsiders }).solveAll({ limit: 1 });
        expect(worlds).toHaveLength(allowed.includes(outsiders) ? 1 : 0);
      }),
    );
  });

  test.each<[string, "legal" | "illegal", Table, NonNullable<Given["fixed"]>]>([
    ["a Lord of Typhon between two Minions", "legal", TYPHON, { A: "Lord of Typhon", B: "Poisoner", H: "Spy" }],
    ["a Lord of Typhon apart from two Minions", "illegal", TYPHON, { A: "Lord of Typhon", C: "Poisoner", D: "Spy" }],
    [
      "a broken line of three Minions",
      "illegal",
      TYPHON_10,
      { A: "Lord of Typhon", C: "Poisoner", E: "Spy", G: "Baron" },
    ],
    ["a Marionette next to the Demon", "legal", MARIONETTE, { A: "Marionette", B: "Imp" }],
    ["a Marionette apart from the Demon", "illegal", MARIONETTE, { A: "Marionette", C: "Imp" }],
  ])("%s is %s", async (_name, verdict, script, fixed) => {
    expect(await build(script, { fixed }).solveAll({ limit: 1 })).toHaveLength(verdict === "legal" ? 1 : 0);
  });
});
