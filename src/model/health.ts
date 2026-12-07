import type { CharacterName } from "./characters";
import type { Bool, Game } from "./game";
import type { Timing } from "./timing";
import { hasAbilityAt } from "./abilities";

/** The player is poisoned at this time while `source` is true. An active poison source must permit the poison. */
export function addPoisonSource(game: Game, player: string, timing: Timing, source: Bool): void {
  game.add(["poison", timing, player], source);
  limitPoisonAt(game, timing);
}

/** One more player can be poisoned at this time while `active` is true. */
export function addActivePoisonSource(game: Game, timing: Timing, active: Bool): void {
  game.add(["poisonActive", timing], active);
  limitPoisonAt(game, timing);
}

/** The player is poisoned at this time while `source` is true. The limit of poisoned players does not apply. */
export function addPoisonOverride(game: Game, player: string, timing: Timing, source: Bool): void {
  game.add(["poisonOverride", timing, player], source);
}

/** The player is drunk at each of these times while `source` is true. */
export function addDrunkSource(game: Game, player: string, timings: readonly Timing[], source: Bool): void {
  for (const timing of timings) game.add(["drunk", timing, player], source);
}

/** The player is drunk for the full game while `source` is true. */
export function addGlobalDrunkSource(game: Game, player: string, source: Bool): void {
  game.add(["globalDrunk", player], source);
}

/** The number of players that the sources poison is at most the number of active sources. */
function limitPoisonAt(game: Game, timing: Timing): void {
  game.atFinalize(["poisonLimit", timing], () =>
    game.addCountAtMostCount(
      game.players.map((player) => game.anyOf(game.sources(["poison", timing, player]))),
      game.sources(["poisonActive", timing]),
    ),
  );
}

function poisonSources(game: Game, player: string, timing: Timing): readonly Bool[] {
  return [...game.sources(["poison", timing, player]), ...game.sources(["poisonOverride", timing, player])];
}

export function poisoned(game: Game, player: string, timing: Timing): Bool {
  game.healthTimings.add(timing);
  return game.defer(["poisoned", timing, player], () => game.anyOf(poisonSources(game, player, timing)));
}

export function drunk(game: Game, player: string, timing: Timing): Bool {
  game.healthTimings.add(timing);
  return game.defer(["isDrunk", timing, player], () => game.anyOf(game.sources(["drunk", timing, player])));
}

/** Fixes the poison of a player at one time. A test uses this function to set a state directly. */
export function fixPoisoned(game: Game, player: string, value: boolean, timing: Timing): void {
  if (value) addPoisonOverride(game, player, timing, game.constantBool(true));
  else game.addFalse(poisoned(game, player, timing));
}

export function globalDrunk(game: Game, player: string): Bool {
  return game.defer(["isGlobalDrunk", player], () => game.anyOf(game.sources(["globalDrunk", player])));
}

/** The Drunk has no ability. The Hermit has the Drunk ability while the script has the Drunk. */
export function drunkCharacters(game: Game): CharacterName[] {
  return game.has("Drunk") ? ["Drunk", "Hermit"] : [];
}

/** Is true when the player is drunk or poisoned at this time. The No Dashii poison is not included. */
export function isDroisonedAt(game: Game, player: string, timing: Timing): Bool {
  return game.anyOf([
    poisoned(game, player, timing),
    drunk(game, player, timing),
    globalDrunk(game, player),
    ...drunkCharacters(game).map((role) => game.characterAt(player, role, timing)),
  ]);
}

export function soberAndHealthy(game: Game, player: string, timing: Timing): Bool {
  return game.anyOf([isDroisonedAt(game, player, timing), noDashiiPoisonedAt(game, player, timing)]).not();
}

/** Is true when the player is sober and healthy immediately before the character changes of this time. */
export function soberAndHealthyBeforeCharacterChange(game: Game, player: string, timing: Timing): Bool {
  return game
    .anyOf([
      poisoned(game, player, timing),
      drunk(game, player, timing),
      globalDrunk(game, player),
      noDashiiPoisonedAt(game, player, timing, true),
      ...drunkCharacters(game).map((role) => game.characterBefore(player, role, timing)),
    ])
    .not();
}

/**
 * Is true when the player is sober and healthy before the player's own ability applies.
 * The result ignores the `own` sources of the given kind.
 */
export function soberAndHealthyBeforeOwn(
  game: Game,
  player: string,
  timing: Timing,
  own: { readonly kind: "poison" | "drunk"; readonly sources: readonly Bool[] },
): Bool {
  const excluded = new Set(own.sources.map((source) => Math.abs(source.id)));
  const others = (kind: "poison" | "drunk", sources: readonly Bool[]): readonly Bool[] =>
    kind === own.kind ? sources.filter((source) => !excluded.has(Math.abs(source.id))) : sources;
  return game.defer(["healthyBeforeOwn", timing, player, own.kind, ...[...excluded].map(String)], () =>
    game
      .anyOf([
        ...others("poison", poisonSources(game, player, timing)),
        ...others("drunk", game.sources(["drunk", timing, player])),
        globalDrunk(game, player),
        noDashiiPoisonedAt(game, player, timing),
        ...drunkCharacters(game).map((role) => game.actualIs(player, role)),
      ])
      .not(),
  );
}

/** Is true when a player with the ability of the character is sober and healthy at this time. */
export function roleSoberAndHealthyAt(game: Game, role: CharacterName, timing: Timing): Bool {
  return game.anyOf(
    game.players.map((player) =>
      game.allOf([hasAbilityAt(game, player, role, timing), soberAndHealthy(game, player, timing)]),
    ),
  );
}

/** Is true when a No Dashii poisons the player: the player is the nearest Townsfolk on one side of the No Dashii. */
export function noDashiiPoisonedAt(game: Game, player: string, timing: Timing, beforeCharacterChange = false): Bool {
  if (!game.has("No Dashii")) return game.constantBool(false);
  const townsfolk = (seat: string): Bool =>
    beforeCharacterChange
      ? game.anyOf(game.rolesOfType("townsfolk").map((role) => game.characterBefore(seat, role, timing)))
      : game.hasCharacterType(seat, "townsfolk", timing);
  const count = game.players.length;
  const target = game.players.indexOf(player);
  return game.anyOf(
    game.players.flatMap((demon, index) =>
      [1, -1].map((direction) => {
        const distance = (direction * (target - index) + count) % count;
        if (distance === 0) return game.constantBool(false);
        const between = Array.from(
          { length: distance - 1 },
          (_, offset) => game.players[(index + direction * (offset + 1) + count) % count] ?? "",
        );
        return game.allOf([
          beforeCharacterChange
            ? game.characterBefore(demon, "No Dashii", timing)
            : hasAbilityAt(game, demon, "No Dashii", timing),
          townsfolk(player),
          ...between.map((seat) => townsfolk(seat).not()),
        ]);
      }),
    ),
  );
}
