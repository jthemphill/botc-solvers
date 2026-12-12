import type { CharacterName, CharacterType } from "./characters";
import { Game, type Bool } from "./game";
import { addXaanPoisoning } from "./effects";
import type { SatBackend } from "./sat";

export type StandardSetupCounts = Readonly<Record<CharacterType, number>>;

/** The standard count of each character type for 5 to 15 players: Townsfolk, Outsider, Minion, Demon. */
const STANDARD_ROWS: readonly (readonly [number, number, number, number])[] = [
  [3, 0, 1, 1],
  [3, 1, 1, 1],
  [5, 0, 1, 1],
  [5, 1, 1, 1],
  [5, 2, 1, 1],
  [7, 0, 2, 1],
  [7, 1, 2, 1],
  [7, 2, 2, 1],
  [9, 0, 3, 1],
  [9, 1, 3, 1],
  [9, 2, 3, 1],
];
export const STANDARD_SETUP_COUNTS: ReadonlyMap<number, StandardSetupCounts> = new Map(
  STANDARD_ROWS.map(([townsfolk, outsider, minion, demon], index) => [
    index + 5,
    { townsfolk, outsider, minion, demon },
  ]),
);

export type PuzzleSpec = {
  readonly players: readonly string[];
  readonly script: readonly CharacterName[];
  readonly uniqueCharacters?: boolean;
  readonly setup?: "standard" | "none" | "atheist";
};

export function buildPuzzleModel(spec: PuzzleSpec, backend: SatBackend): Game {
  const game = new Game(spec.players, { script: spec.script, uniqueCharacters: spec.uniqueCharacters, backend });
  if ((spec.setup ?? "standard") === "standard") applyStandardSetup(game);
  addXaanPoisoning(game);
  return game;
}

export function standardSetupCounts(playerCount: number): StandardSetupCounts {
  const counts = STANDARD_SETUP_COUNTS.get(playerCount);
  if (counts === undefined)
    throw new Error(`Standard setup is only defined for 5-15 players, received ${playerCount}.`);
  return counts;
}

function playersOfType(game: Game, type: CharacterType): Bool[] {
  return game.players.map((player) => game.hasCharacterType(player, type));
}

function applyStandardSetup(game: Game): void {
  const base = standardSetupCounts(game.players.length);
  for (const player of game.players)
    game.addImplication(
      game.actualIs(player, "Marionette"),
      game.anyOf(game.neighbors(player).map((neighbor) => game.hasCharacterType(neighbor, "demon"))),
    );
  const typhon = game.roleInPlay("Lord of Typhon");
  const flexible = game.anyOf([game.roleInPlay("Kazali"), game.roleInPlay("Xaan")]);
  game.addExactly(playersOfType(game, "demon"), base.demon);
  const minions = playersOfType(game, "minion");
  game.addExactly(minions, base.minion, game.anyOf([typhon.not(), flexible]));
  if (game.has("Lord of Typhon")) {
    game.addExactly(minions, base.minion + 1, typhon);
    enforceLordOfTyphonLine(game, base.minion + 1);
  }
  // All other players are Townsfolk. Only the ordinary setup fixes the Outsider count.
  constrainOutsiders(game, base.outsider, game.anyOf([typhon, flexible]).not());
}

/** Count the Baron twice. The Godfather adds or removes one Outsider. The Balloonist can add one. */
function constrainOutsiders(game: Game, base: number, ordinary: Bool): void {
  const baron = game.roleInPlay("Baron");
  const godfather = game.roleInPlay("Godfather");
  const godfatherAdds = game.newBool();
  const more = [
    baron,
    baron,
    game.roleInPlay("Fang Gu"),
    game.allOf([godfather, godfatherAdds]),
    game.allOf([game.roleInPlay("Balloonist"), game.newBool()]),
  ];
  const fewer = [game.roleInPlay("Vigormortis"), game.allOf([godfather, godfatherAdds.not()])];
  // Outsiders + removals + unused additions = base + all possible additions.
  const terms = [...playersOfType(game, "outsider"), ...fewer, ...more.map((value) => value.not())];
  game.addExactly(terms, base + more.length, ordinary);
}

/** The Minions sit in one line with the Lord of Typhon. At least one Minion sits on each side. */
function enforceLordOfTyphonLine(game: Game, minionCount: number): void {
  const count = game.players.length;
  for (const [index, player] of game.players.entries()) {
    const lines = Array.from({ length: minionCount - 1 }, (_, left) => {
      const offsets = Array.from({ length: minionCount }, (_ignored, seat) => seat - left - 1).map((offset) =>
        offset >= 0 ? offset + 1 : offset,
      );
      return game.allOf(
        offsets.map((offset) => game.hasCharacterType(game.players[(index + offset + count) % count] ?? "", "minion")),
      );
    });
    game.addImplication(game.actualIs(player, "Lord of Typhon"), game.anyOf(lines));
  }
}
