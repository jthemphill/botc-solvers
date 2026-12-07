import { hasAbilityAt } from "../model/abilities";
import { soberAndHealthy } from "../model/health";
import { type TimelineFacts } from "./timeline";
import { type BuildClaim } from "./philosopher";
import type { CharacterName, CharacterType } from "../model/characters";
import { type Bool, type Game, type Timing } from "../model/game";
import type { PuzzleDoc, TimelineEventDoc } from "../schema/puzzleDoc";

export type BuildDoc = {
  readonly claims: readonly BuildClaim[];
  readonly facts: TimelineFacts;
} & PuzzleDoc;

export type PukkaContext = {
  readonly poisonedBeforeResolutionByTiming: ReadonlyMap<Timing, ReadonlyMap<string, Bool>>;
  readonly resolvesByTiming: ReadonlyMap<Timing, Bool>;
};

export function emptyPukkaContext(): PukkaContext {
  return { poisonedBeforeResolutionByTiming: new Map(), resolvesByTiming: new Map() };
}

export type GodfatherChoice = {
  readonly actor: string;
  readonly timing: Timing;
  readonly active: Bool;
  readonly targets: ReadonlyMap<string, Bool>;
};

export type GodfatherContext = {
  readonly choices: readonly GodfatherChoice[];
};

export type ShabalothChoice = {
  readonly actor: string;
  readonly timing: Timing;
  readonly targets: ReadonlyMap<string, Bool>;
};

export type ShabalothContext = {
  readonly choices: readonly ShabalothChoice[];
};

export type NightDeathTimingContext = {
  readonly beforeInfoDeathsByTiming: ReadonlyMap<Timing, ReadonlyMap<string, Bool>>;
  readonly demonKillAssignmentsByEventPlayer: ReadonlyMap<string, Bool>;
  /** The kills of each Demon character on each night. The key is the night and the character. */
  readonly demonKillsByNightRole: ReadonlyMap<
    string,
    { readonly most: ReadonlyMap<string, number>; readonly victims: ReadonlyMap<string, readonly Bool[]> }
  >;
};

export function emptyNightDeathTimingContext(): NightDeathTimingContext {
  return {
    beforeInfoDeathsByTiming: new Map(),
    demonKillAssignmentsByEventPlayer: new Map(),
    demonKillsByNightRole: new Map(),
  };
}

export function timelineEventPlayerKey(eventIndex: number, player: string): string {
  return `${eventIndex}\u0000${player}`;
}

/** Is true when a living player has the ability at this time. */
export function roleAliveAt(game: Game, doc: BuildDoc, role: CharacterName, timing: Timing): Bool {
  return game.anyOf(doc.facts.livingAt(timing).map((player) => hasAbilityAt(game, player, role, timing)));
}

/** Is true when a living player has the ability at this time and is sober and healthy. */
export function healthyRoleAliveAt(game: Game, doc: BuildDoc, role: CharacterName, timing: Timing): Bool {
  return game.anyOf(
    doc.facts
      .livingAt(timing)
      .map((player) => game.allOf([hasAbilityAt(game, player, role, timing), soberAndHealthy(game, player, timing)])),
  );
}

/** Is true when the player has a character of this type before the event. */
export function characterTypeBeforeEvent(
  game: Game,
  doc: BuildDoc,
  player: string,
  characterType: CharacterType,
  event: TimelineEventDoc,
): Bool {
  return game.anyOf(game.rolesOfType(characterType).map((role) => roleAtBeforeEvent(game, doc, player, role, event)));
}

/** Is true when the player has the ability in the phase before the event. The first phase uses the initial character. */
export function roleAtBeforeEvent(
  game: Game,
  doc: BuildDoc,
  player: string,
  role: CharacterName,
  event: TimelineEventDoc,
): Bool {
  const previousTiming = doc.facts.previousTiming(event.timing);
  return previousTiming === undefined ? game.actualIs(player, role) : hasAbilityAt(game, player, role, previousTiming);
}
