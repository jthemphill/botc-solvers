import { hasAbilityAt } from "../model/abilities";
import { soberAndHealthy } from "../model/health";
import { TimelineFacts } from "./timeline";
import { type BuildClaim } from "./philosopher";
import { CHARACTERS, type CharacterName, type CharacterType } from "../model/characters";
import { type Bool, type Game, type Timing } from "../model/game";
import { type PuzzleDoc } from "../schema/puzzleDoc";

export interface BuildDoc extends PuzzleDoc {
  readonly claims: readonly BuildClaim[];
  readonly facts: TimelineFacts;
}

export interface PukkaContext {
  readonly poisonedBeforeResolutionByTiming: ReadonlyMap<Timing, ReadonlyMap<string, Bool>>;
  readonly resolvesByTiming: ReadonlyMap<Timing, Bool>;
}

export function emptyPukkaContext(): PukkaContext {
  return { poisonedBeforeResolutionByTiming: new Map(), resolvesByTiming: new Map() };
}

export interface GodfatherChoice {
  readonly actor: string;
  readonly timing: Timing;
  readonly active: Bool;
  readonly targets: ReadonlyMap<string, Bool>;
}

export interface GodfatherContext {
  readonly choices: readonly GodfatherChoice[];
}

export interface ShabalothChoice {
  readonly actor: string;
  readonly timing: Timing;
  readonly targets: ReadonlyMap<string, Bool>;
}

export interface ShabalothContext {
  readonly choices: readonly ShabalothChoice[];
}

export interface NightDeathTimingContext {
  readonly beforeInfoDeathsByTiming: ReadonlyMap<Timing, ReadonlyMap<string, Bool>>;
  readonly demonKillAssignmentsByEventPlayer: ReadonlyMap<string, Bool>;
  /** The kills of each Demon character on each night. The key is the night and the character. */
  readonly demonKillsByNightRole: ReadonlyMap<
    string,
    { readonly most: ReadonlyMap<string, number>; readonly victims: ReadonlyMap<string, readonly Bool[]> }
  >;
}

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

export function roleAliveAt(game: Game, doc: BuildDoc, role: CharacterName, timing: Timing): Bool {
  const roleRef = role;
  const deadPlayers = doc.facts.deadBefore(timing);
  const candidates = doc.players.filter((player) => !deadPlayers.has(player));
  return game.anyOf(candidates.map((player) => hasAbilityAt(game, player, roleRef, timing)));
}

export function healthyRoleAliveAt(game: Game, doc: BuildDoc, role: CharacterName, timing: Timing): Bool {
  const roleRef = role;
  const deadPlayers = doc.facts.deadBefore(timing);
  const candidates = doc.players.filter((player) => !deadPlayers.has(player));
  return game.anyOf(
    candidates.map((player) =>
      game.allOf([hasAbilityAt(game, player, roleRef, timing), soberAndHealthy(game, player, timing)]),
    ),
  );
}

export function isMinionBeforeEvent(
  game: Game,
  doc: BuildDoc,
  player: string,
  event: NonNullable<PuzzleDoc["timeline"]>[number],
): Bool {
  return characterTypeBeforeEvent(game, doc, player, "minion", event);
}

export function characterTypeBeforeEvent(
  game: Game,
  doc: BuildDoc,
  player: string,
  characterType: CharacterType,
  event: NonNullable<PuzzleDoc["timeline"]>[number],
): Bool {
  const roles = doc.script.filter((role) => CHARACTERS[role].type === characterType);
  return game.anyOf(roles.map((role) => roleAtBeforeEvent(game, doc, player, role, event)));
}

export function roleAtBeforeEvent(
  game: Game,
  doc: BuildDoc,
  player: string,
  role: CharacterName,
  event: NonNullable<PuzzleDoc["timeline"]>[number],
): Bool {
  const previousTiming = doc.facts.previousTiming(event.timing as Timing);
  return previousTiming === undefined ? game.actualIs(player, role) : hasAbilityAt(game, player, role, previousTiming);
}

export function playersInDocOrder(doc: BuildDoc, players: ReadonlySet<string>): readonly string[] {
  return doc.players.filter((player) => players.has(player));
}
