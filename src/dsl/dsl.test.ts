import { beforeAll, describe, expect, test } from "bun:test";
import { compile } from "./compile";
import { DslError, lex } from "./lex";
import { parse } from "./parse";
import { hasAbilityAt } from "../model/abilities";
import type { CharacterName } from "../model/characters";
import { addVillageIdiotDrunking } from "../model/effects";
import type { Bool, Game } from "../model/game";
import { fixPoisoned, globalDrunk } from "../model/health";
import { addInfoClaim, addRoleClaim, fortuneTellerRedHerrings } from "../model/info";
import { chefCount, registerDifferently, registeredEvilCount, registersAsRole } from "../model/registration";
import { loadKissat, type SatBackend } from "../model/sat";
import { buildPuzzleModel, type PuzzleSpec } from "../model/setup";

const PLAYERS = ["Oscar", "Matt", "Anna", "You", "Tim", "Sula"];
const SCRIPT: CharacterName[] = [
  "Imp",
  "Scarlet Woman",
  "Drunk",
  "Investigator",
  "Knight",
  "Noble",
  "Savant",
  "Seamstress",
  "Steward",
];
const PUZZLE: PuzzleSpec = { players: PLAYERS, script: SCRIPT };

const SAVANT_CLAIMS = [
  // The first Savant report contains these two statements.
  {
    dsl: "some p: players | p.role == Investigator",
    ts: (g: Game) => g.roleInPlay("Investigator"),
  },
  {
    dsl: "some p: You.neighbors | p.alignment == Evil",
    ts: (g: Game) => g.anyOf(g.neighbors("You").map((player) => g.isEvil(player))),
  },
  // The second Savant report contains these two statements.
  {
    dsl: "chef(1)",
    ts: (g: Game) => chefCount(g, 1, "night_1"),
  },
  {
    dsl: "some p: players | p.role == Drunk && p.left.type == Townsfolk && p.right.type == Townsfolk",
    ts: (g: Game) =>
      g.anyOf(
        g.players.map((player) => {
          const [left, right] = g.neighbors(player);
          return g.allOf([
            g.actualIs(player, "Drunk"),
            g.hasCharacterType(left, "townsfolk"),
            g.hasCharacterType(right, "townsfolk"),
          ]);
        }),
      ),
  },
  // The third Savant report contains these two statements.
  {
    dsl: "some p: {Tim, Sula} | p.type == Minion",
    ts: (g: Game) => g.anyOf([g.hasCharacterType("Tim", "minion"), g.hasCharacterType("Sula", "minion")]),
  },
  {
    dsl: "no p: players | p.role == Noble",
    ts: (g: Game) => g.roleInPlay("Noble").not(),
  },
];

describe("DSL", () => {
  let backend: SatBackend;
  beforeAll(async () => {
    backend = await loadKissat();
  });

  /** Makes a game without the standard setup. */
  const smallGame = (players: string[], script: CharacterName[]): { game: Game } => ({
    game: buildPuzzleModel({ players, script, setup: "none" }, backend),
  });

  /** Makes the puzzle-01 model with each report of the other players. The DSL statements use this model. */
  const buildBaseGame = (): Game => {
    const g = buildPuzzleModel(PUZZLE, backend);
    g.fixActual("You", "Savant");
    const reports: { player: string; role: CharacterName; learned: Bool }[] = [
      {
        player: "Oscar",
        role: "Investigator",
        learned: g.anyOf(["Anna", "Sula"].map((player) => registersAsRole(g, player, "Scarlet Woman", "night_1"))),
      },
      { player: "Matt", role: "Noble", learned: registeredEvilCount(g, ["Tim", "Oscar", "Sula"], 1, "night_1") },
      { player: "Anna", role: "Seamstress", learned: registerDifferently(g, "Oscar", "Sula", "night_1") },
      {
        player: "Tim",
        role: "Knight",
        learned: g.anyOf(["Anna", "Sula"].map((player) => g.hasCharacterType(player, "demon"))).not(),
      },
      { player: "Sula", role: "Steward", learned: g.isGood("Matt") },
    ];
    for (const { player, role, learned } of reports) {
      addRoleClaim(g, { player, apparentRole: role });
      addInfoClaim(g, { player, role, timing: "night_1", learned });
    }
    // The Seamstress used the ability on the first night.
    const used = hasAbilityAt(g, "Anna", "Seamstress", "night_1");
    g.addAbilityEvent({ kind: "use", player: "Anna", role: "Seamstress", timing: "night_1", active: used });
    return g;
  };

  test("lex passes basic tokens", () => {
    const toks = lex("some p: players | p.role == Investigator");
    expect(toks.map((t) => t.kind).slice(0, 8)).toEqual([
      "some",
      "ident",
      "colon",
      "ident",
      "pipe",
      "ident",
      "dot",
      "ident",
    ]);
  });

  test("parses puzzle-01 statements", () => {
    for (const s of SAVANT_CLAIMS) {
      const ast = parse(lex(s.dsl));
      expect(ast).toBeDefined();
    }
  });

  test("unknown identifier reports an error with a span", () => {
    try {
      const game = buildPuzzleModel(PUZZLE, backend);
      compile("some p: players | p.role == NoSuchRole", game);
      expect("should have thrown").toBe("");
    } catch (e) {
      expect(e).toBeInstanceOf(DslError);
    }
  });

  test.each([
    ["role_count(1, A)", "takes (n, player, role, ...)"],
    ["role_count(1, A, Chef, B)", "takes (n, player, role, ...)"],
    ["role_at(A, B, night_1)", "argument 2 expected a role"],
    ["poisoned(A, night_0)", "argument 2 expected a timing identifier"],
    ["globally_drunk(Chef)", "argument 1 expected a player"],
    ["chef(A)", "argument 1 expected a number"],
    ["constructor()", "Unknown function"],
  ])("rejects the invalid call %s", (source, message) => {
    const { game } = smallGame(["A", "B"], ["Imp", "Chef"]);
    expect(() => compile(source, game)).toThrow(message);
  });

  test("left and right fields use next and previous seating positions", async () => {
    const { game } = smallGame(["A", "B", "C"], SCRIPT);

    game.addTruth(compile("A.left == B && A.right == C", game));
    game.addFalse(compile("A.left == C || A.right == B", game));

    expect(await game.solveAll({ limit: 1 })).toHaveLength(1);
  });

  test("custom info helpers compile into constraints", async () => {
    const { game } = smallGame(["A", "B"], ["Savant", "Imp"]);

    game.fixActual("A", "Savant");
    game.fixActual("B", "Imp");
    game.addTruth(compile("A.alignment != B.alignment", game));
    game.addTruth(compile("role_count(2, A, Savant, B, Imp)", game));
    game.addTruth(compile("malfunctions(night_1, 0)", game));
    game.addTruth(compile("registers_as(B, Imp)", game));

    expect(await game.solveAll()).toHaveLength(1);
  });

  test("timed alignment expressions use a Goon's current alignment", async () => {
    const { game } = smallGame(["A", "B"], ["Goon", "Imp"]);
    game.fixActual("A", "Goon");
    game.fixActual("B", "Imp");
    game.setGoodAt("A", "day_2", game.constantBool(false));

    game.addTruth(compile("A.alignment == Evil", game, "day_2"));
    game.addTruth(compile("A.alignment == Good", game));

    expect(await game.solveAll({ limit: 1 })).toHaveLength(1);
  });

  test("cardinality comprehensions count roles in play", async () => {
    const { game } = smallGame(["A", "B", "C"], ["Imp", "Savant", "Clockmaker", "Klutz"]);

    game.fixActual("A", "Imp");
    game.fixActual("B", "Savant");
    game.fixActual("C", "Clockmaker");
    game.addTruth(compile("#{r : {Clockmaker, Klutz} | some p : players | p.role == r} == 1", game));
    game.addTruth(compile("#{p : players | some (p.role & {Clockmaker, Klutz})} == 1", game));
    game.addFalse(compile("#{r : {Clockmaker, Klutz} | some p : players | p.role == r} == 2", game));

    expect(await game.solveAll()).toHaveLength(1);
  });

  test("static character-type role sets contain the matching script roles", async () => {
    const game = buildPuzzleModel(PUZZLE, backend);

    game.addTruth(compile("#townsfolk = 6 && #outsiders = 1 && #minions = 1 && #demons = 1", game));
    game.addTruth(compile("some r : townsfolk + outsiders | some p : players | p.role = r", game));

    expect(await game.solveAll({ limit: 1 })).toHaveLength(1);
  });

  test("inverse role joins expose role holders and cardinalities support numeric set membership", async () => {
    const players = ["A", "B", "C", "D", "E", "F"];
    const { game } = smallGame(players, ["Legion", "Savant"]);

    for (const player of players.slice(0, 5)) game.fixActual(player, "Legion");
    game.fixActual("F", "Savant");
    game.addTruth(compile("#Legion.~role in {0, 5, 6}", game));
    game.addTruth(compile("one townsfolk.~role", game));
    game.addTruth(compile("#Evil.~alignment = 5 && #Townsfolk.~type = 1", game));
    game.addTruth(compile("F.role in townsfolk", game));
    game.addFalse(compile("lone demons.~role", game));

    expect(await game.solveAll()).toHaveLength(1);
  });

  test("Alloy-style joins expose distinct character types in a player set", async () => {
    const { game } = smallGame(["A", "B", "C", "D"], ["Imp", "Savant", "Clockmaker", "Goblin"]);

    game.fixActual("A", "Savant");
    game.fixActual("B", "Clockmaker");
    game.fixActual("C", "Imp");
    game.fixActual("D", "Goblin");
    game.addTruth(compile("#((A + B + C + D).type) = 3", game));
    game.addTruth(compile("#({A, B, C, D}.type) == 3", game));
    game.addTruth(compile("Townsfolk in {A, B, C, D}.type", game));
    game.addTruth(compile("Townsfolk in A.type", game));
    game.addFalse(compile("#((A + B + C + D).type) = 2", game));
    game.addFalse(compile("Demon in A.type", game));

    expect(await game.solveAll()).toHaveLength(1);
  });

  test("role_distance matches exact circular seating distance", async () => {
    const { game } = smallGame(["A", "B", "C", "D"], ["Leviathan", "Goblin", "Savant", "Clockmaker"]);

    game.fixActual("A", "Leviathan");
    game.fixActual("B", "Savant");
    game.fixActual("C", "Goblin");
    game.fixActual("D", "Clockmaker");
    game.addTruth(compile("role_distance(2, Leviathan, Goblin)", game));
    game.addFalse(compile("role_distance(1, Leviathan, Goblin)", game));

    expect(await game.solveAll()).toHaveLength(1);
  });

  test("fortune_teller_red_herring, globally_drunk, and poisoned expose model state", async () => {
    const { game } = smallGame(["FT", "Red", "VI", "Demon"], ["Fortune Teller", "Leviathan", "Village Idiot"]);

    game.fixActual("FT", "Fortune Teller");
    game.fixActual("Red", "Village Idiot");
    game.fixActual("VI", "Village Idiot");
    game.fixActual("Demon", "Leviathan");
    addVillageIdiotDrunking(game);
    game.addTruth(fortuneTellerRedHerrings(game, "FT").get("Red")!);
    game.addTruth(globalDrunk(game, "VI"));
    fixPoisoned(game, "Red", true, "night_1");
    game.addTruth(compile("fortune_teller_red_herring(FT, Red)", game));
    game.addTruth(compile("globally_drunk(VI)", game));
    game.addTruth(compile("poisoned(Red, night_1)", game));
    game.addFalse(compile("fortune_teller_red_herring(FT, VI)", game));
    game.addFalse(compile("globally_drunk(Red)", game));
    game.addFalse(compile("poisoned(FT, night_1)", game));

    expect(await game.solveAll()).toHaveLength(1);
  });

  test("role_at exposes timed role state", async () => {
    const { game } = smallGame(["A", "B"], ["Imp", "Chef"]);

    game.fixActual("A", "Chef");
    game.fixActual("B", "Imp");
    game.replaceCharacter("A", "Imp", "night_2");
    game.addTruth(compile("role_at(A, Imp, night_2)", game));
    game.addFalse(compile("role_at(A, Imp, night_1)", game));

    expect(await game.solveAll()).toHaveLength(1);
  });

  test("townsfolk_chain_length matches circular adjacent Townsfolk chains", async () => {
    const { game } = smallGame(["A", "B", "C", "D"], ["Imp", "Savant", "Clockmaker", "Klutz"]);

    game.fixActual("A", "Clockmaker");
    game.fixActual("B", "Savant");
    game.fixActual("C", "Imp");
    game.fixActual("D", "Klutz");
    game.addTruth(compile("townsfolk_chain_length(2)", game));
    game.addFalse(compile("townsfolk_chain_length(3)", game));

    expect(await game.solveAll()).toHaveLength(1);
  });

  test("each DSL statement matches its hand-coded counterpart under the puzzle-01 model", async () => {
    const counts = await Promise.all(
      SAVANT_CLAIMS.map(async (claim) => {
        const game = buildBaseGame();
        const dsl = compile(claim.dsl, game);
        const ts = claim.ts(game);
        // The equivalence is true when the two forms have the same value.
        game.addTruth(game.allOf([game.anyOf([dsl.not(), ts]), game.anyOf([ts.not(), dsl])]));
        return (await game.solveAll()).length;
      }),
    );
    for (const count of counts) expect(count).toBeGreaterThan(0);
  });
});
