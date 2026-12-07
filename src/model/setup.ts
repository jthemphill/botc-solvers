import type { CharacterName, CharacterType } from "./characters";
import { Game, type Bool } from "./game";
import { addXaanPoisoning } from "./effects";
import type { SatBackend } from "./sat";

const TYPES = ["townsfolk", "outsider", "minion", "demon"] as const;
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

/**
 * A character that changes the Outsider count. Each entry of `shifts` is one permitted change.
 * The Townsfolk count changes by the opposite number.
 */
type SetupModifier = { readonly role: CharacterName; readonly shifts: readonly number[]; readonly optional?: true };
const MODIFIERS: readonly SetupModifier[] = [
  { role: "Baron", shifts: [2] },
  { role: "Fang Gu", shifts: [1] },
  { role: "Vigormortis", shifts: [-1] },
  { role: "Godfather", shifts: [-1, 1] },
  // The Balloonist can add an Outsider.
  { role: "Balloonist", shifts: [1], optional: true },
];

export type PuzzleSpec = {
  readonly players: readonly string[];
  readonly script: readonly CharacterName[];
  readonly uniqueCharacters?: boolean;
  readonly setup?: "standard" | false;
};

export function buildPuzzleModel(spec: PuzzleSpec, backend: SatBackend): Game {
  const game = new Game(spec.players, { script: spec.script, uniqueCharacters: spec.uniqueCharacters, backend });
  if (spec.setup !== false) applyStandardSetup(game);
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

export function applyStandardSetup(game: Game): void {
  const base = standardSetupCounts(game.players.length);
  for (const player of game.players)
    game.addImplication(
      game.actualIs(player, "Marionette"),
      game.anyOf(game.neighbors(player).map((neighbor) => game.hasCharacterType(neighbor, "demon"))),
    );
  // These characters replace the standard counts with their own setup.
  const kazali = game.roleInPlay("Kazali");
  const xaan = game.roleInPlay("Xaan");
  const lordOfTyphon = game.roleInPlay("Lord of Typhon");
  const ordinary = game.allOf([kazali.not(), xaan.not(), lordOfTyphon.not()]);
  applyModifierBranches(game, base, ordinary);
  // The Kazali and the Xaan select the Outsider count.
  for (const condition of [kazali, xaan]) {
    game.addExactly(playersOfType(game, "demon"), base.demon, condition);
    game.addExactly(playersOfType(game, "minion"), base.minion, condition);
  }
  game.addExactly(playersOfType(game, "demon"), 1, lordOfTyphon);
  game.addExactly(playersOfType(game, "minion"), base.minion + 1, lordOfTyphon);
  enforceLordOfTyphonLine(game, base.minion + 1);
}

/** For each set of active modifiers, the character counts agree with one permitted total change. */
function applyModifierBranches(game: Game, base: StandardSetupCounts, ordinary: Bool): void {
  const modifiers = MODIFIERS.filter((modifier) => game.has(modifier.role));
  const active = modifiers.map((modifier) => modifierActive(game, modifier));
  for (let mask = 0; mask < 1 << modifiers.length; mask += 1) {
    const isActive = (index: number): boolean => (mask & (1 << index)) !== 0;
    const condition = game.allOf([
      ordinary,
      ...active.map((variable, index) => (isActive(index) ? variable : variable.not())),
    ]);
    let shifts = [0];
    for (const modifier of modifiers.filter((_, index) => isActive(index)))
      shifts = [...new Set(shifts.flatMap((shift) => modifier.shifts.map((change) => shift + change)))];
    const options = shifts
      .map((shift) => ({
        townsfolk: base.townsfolk - shift,
        outsider: base.outsider + shift,
        minion: base.minion,
        demon: base.demon,
      }))
      .filter((counts) => TYPES.every((type) => counts[type] >= 0 && counts[type] <= game.players.length));
    const [only] = options;
    if (only !== undefined && options.length === 1)
      for (const type of TYPES) game.addExactly(playersOfType(game, type), only[type], condition);
    else game.addImplication(condition, game.anyOf(options.map((counts) => countsMatch(game, counts))));
  }
}

function modifierActive(game: Game, modifier: SetupModifier): Bool {
  const inPlay = game.roleInPlay(modifier.role);
  if (modifier.optional !== true) return inPlay;
  const active = game.newBool();
  game.addImplication(active, inPlay);
  return active;
}

function countsMatch(game: Game, counts: StandardSetupCounts): Bool {
  return game.allOf(TYPES.map((type) => game.boolSumEquals(playersOfType(game, type), counts[type])));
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
