import { CHARACTERS, type Alignment, type CharacterName, type CharacterType } from "./characters";
import type { Bool, Game } from "./game";
import type { Timing } from "./timing";
import { drunk, globalDrunk, noDashiiPoisonedAt, poisoned, soberAndHealthy } from "./health";

type Flexibility = {
  /** The Storyteller selects if the character registers as each of these types. */
  readonly types: readonly CharacterType[];
  /** The character can register as each character of these types. */
  readonly roleTypes: readonly CharacterType[];
};

// Spy, Recluse, and Legion ability texts (wiki oldid=2360, 1854, 2805).
const SPY: Flexibility = { types: ["minion", "outsider", "townsfolk"], roleTypes: ["outsider", "townsfolk"] };
const RECLUSE: Flexibility = { types: ["demon", "minion", "outsider"], roleTypes: ["demon", "minion"] };
const LEGION: Flexibility = { types: ["minion"], roleTypes: ["minion"] };

/** Returns how the character can register as a different character. The Hermit has the Recluse ability. */
function flexibility(game: Game, role: CharacterName): Flexibility | undefined {
  if (role === "Spy") return SPY;
  if (role === "Legion") return LEGION;
  return (role === "Recluse" || role === "Hermit") && game.has("Recluse") ? RECLUSE : undefined;
}

/**
 * Returns a free variable for one observation of the player.
 * The variable is equal to `actual` unless the player has one of the flexible characters with a working ability.
 */
function registration(game: Game, player: string, timing: Timing, actual: Bool, flexible: CharacterName[]): Bool {
  // The Hermit keeps its other Outsider abilities while it has the Drunk ability.
  // External drunkenness or poison disables these abilities (Hermit oldid=2805).
  const hermitWorks = game.has("Drunk")
    ? game.allOf([
        game.characterAt(player, "Hermit", timing),
        poisoned(game, player, timing).not(),
        drunk(game, player, timing).not(),
        globalDrunk(game, player).not(),
        noDashiiPoisonedAt(game, player, timing).not(),
      ])
    : game.constantBool(false);
  const fixed = game
    .allOf([
      game.anyOf(flexible.map((role) => game.characterAt(player, role, timing))),
      game.anyOf([soberAndHealthy(game, player, timing), hermitWorks]),
    ])
    .not();
  const result = game.newBool();
  game.addImplication(game.allOf([fixed, actual]), result);
  game.addImplication(game.allOf([fixed, actual.not()]), result.not());
  return result;
}

export function registersAsAlignment(game: Game, player: string, alignment: Alignment, timing: Timing): Bool {
  const good = game.isGoodAt(player, timing);
  return registration(
    game,
    player,
    timing,
    alignment === "good" ? good : good.not(),
    game.script.filter((role) => role === "Spy" || flexibility(game, role) === RECLUSE),
  );
}

export function registersAsEvil(game: Game, player: string, timing: Timing): Bool {
  return registersAsAlignment(game, player, "evil", timing);
}

export function registersAsCharacterType(game: Game, player: string, type: CharacterType, timing: Timing): Bool {
  return registration(
    game,
    player,
    timing,
    game.hasCharacterType(player, type, timing),
    game.script.filter((role) => flexibility(game, role)?.types.includes(type) === true),
  );
}

export function registersAsRole(game: Game, player: string, observed: CharacterName, timing: Timing): Bool {
  const canRegister = (actual: CharacterName): boolean => {
    const flexible = flexibility(game, actual);
    return flexible !== undefined && (observed === actual || flexible.roleTypes.includes(CHARACTERS[observed].type));
  };
  return registration(
    game,
    player,
    timing,
    game.characterAt(player, observed, timing),
    game.script.filter(canRegister),
  );
}

/** Is true when the two players register with different alignments. */
export function registerDifferently(game: Game, left: string, right: string, timing: Timing): Bool {
  return game.boolSumEquals([registersAsEvil(game, left, timing), registersAsEvil(game, right, timing)], 1);
}

/** Is true when exactly `count` of the players register as evil. */
export function registeredEvilCount(game: Game, players: readonly string[], count: number, timing: Timing): Bool {
  return game.boolSumEquals(
    players.map((player) => registersAsEvil(game, player, timing)),
    count,
  );
}

/** Is true when exactly `count` pairs of neighbors register as evil. */
export function chefCount(game: Game, count: number, timing: Timing): Bool {
  return game.boolSumEquals(
    game.players.map((player) =>
      game.allOf([registersAsEvil(game, player, timing), registersAsEvil(game, game.neighbors(player)[0], timing)]),
    ),
    count,
  );
}
