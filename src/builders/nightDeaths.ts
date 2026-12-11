import type { CharacterName } from "../model/characters";
import type { Bool, Game } from "../model/game";
import { addMapValue } from "../model/keys";
import { night, previousNight, type Timing } from "../model/timing";
import type { TimelineEventDoc } from "../schema/puzzleDoc";

/** The use of a Demon ability as a cause of death. */
export type DemonKillSpec = {
  /** Two reports of one night give the same name to the same cause. */
  readonly name: string;
  /** The Demon characters that can use the cause. */
  readonly roles: readonly CharacterName[];
  /** The number of players that the Demon chooses while the cause is available. */
  readonly targets?: number;
};

/** A cause of death in one night. */
export type DeathSource = {
  /** Is true when the cause can kill a player in this night. */
  readonly available: Bool;
  /** The position in the night order. A cause with a smaller number kills first. */
  readonly order: number;
  /** The players that the cause can kill. The default is each player. */
  readonly players?: readonly string[];
  /** The largest number of kills. The default is 1. */
  readonly most?: number;
  /** An available cause kills a player unless it is optional. */
  readonly optional?: boolean;
  readonly demon?: DemonKillSpec;
  /** The death occurs after the characters get their information. */
  readonly afterInfo?: boolean;
  /** This player must be alive when the cause kills. */
  readonly actor?: string;
  readonly ignoresProtection?: boolean;
  /** The cause kills only when a Demon kills this player. */
  readonly afterDemonKillOf?: string;
  readonly onKill?: (victim: string, kill: Bool) => void;
};

/** Is true when the cause kills the player of the night death report. */
export type Kill = {
  readonly event: TimelineEventDoc;
  readonly player: string;
  readonly source: DeathSource;
  readonly value: Bool;
};

/** The results of the night death rules. */
export type NightDeaths = {
  readonly kills: readonly Kill[];
  /** One entry for each reported player that a Demon can kill. */
  readonly demonKills: readonly { readonly event: TimelineEventDoc; readonly player: string; readonly kill: Bool }[];
};

/** Returns the players that can die in this night before the characters get their information. */
export function deathsBeforeInfo(game: Game, deaths: NightDeaths, timing: Timing): Map<string, Bool> {
  const values = new Map<string, Bool[]>();
  for (const { event, player, source, value } of deaths.kills)
    if (event.timing === timing && source.afterInfo !== true) addMapValue(values, player, value);
  return new Map([...values].map(([player, kills]) => [player, game.anyOf(kills)]));
}

/** The kills of one night death report, and the causes that the rules constrain. */
export type Night = {
  readonly players: readonly string[];
  /** The players that are dead at the start of the night. */
  readonly dead: ReadonlySet<string>;
  readonly kills: readonly Kill[];
  readonly sources: readonly DeathSource[];
  /** A Demon does not choose a dead player or a player that dies earlier in the night. */
  readonly noKillSinking: boolean;
};

/** Is true when a cause with an earlier position in the night order kills the player. */
function diesEarlier(game: Game, { kills }: Night, player: string, source: DeathSource): Bool {
  const earlier = kills.filter((kill) => kill.player === player && kill.source.order < source.order);
  return game.anyOf(earlier.map((kill) => kill.value));
}

/** Limits the kills of each cause. Returns the value that is true when the cause can kill. */
export function constrainSources(game: Game, current: Night): Map<DeathSource, Bool> {
  const available = new Map<DeathSource, Bool>();
  for (const source of current.sources) {
    const kills = current.kills.filter((kill) => kill.source === source).map((kill) => kill.value);
    const { actor } = source;
    const actorAlive =
      actor === undefined
        ? []
        : [game.constantBool(!current.dead.has(actor)), diesEarlier(game, current, actor, source).not()];
    const canKill = game.allOf([source.available, ...actorAlive]);
    available.set(source, canKill);
    game.addAtMost(kills, source.most ?? 1);
    for (const kill of kills) game.addImplication(kill, canKill);
    if (source.optional !== true) game.addImplication(canKill, game.anyOf(kills));
  }
  return available;
}

/**
 * The Demon chooses the number of players of its cause. A chosen player dies or survives the choice.
 * Returns the players that can survive the choice of each Demon cause.
 */
export function constrainTargets(
  game: Game,
  current: Night,
  available: ReadonlyMap<DeathSource, Bool>,
  protectedAt: (player: string) => Bool,
): Map<DeathSource, Bool[]> {
  const survivors = new Map<DeathSource, Bool[]>();
  for (const source of current.sources) {
    if (source.demon === undefined) continue;
    const kills = current.kills.filter((kill) => kill.source === source);
    const survive = current.players.map((player) => {
      const wasDead = current.dead.has(player);
      const earlier = diesEarlier(game, current, player, source);
      const survives = game.anyOf([game.constantBool(wasDead), earlier, protectedAt(player)]);
      const chosen = current.noKillSinking ? [game.constantBool(!wasDead), earlier.not()] : [];
      const killed = game.anyOf(kills.filter((kill) => kill.player === player).map((kill) => kill.value));
      return game.allOf([survives, ...chosen, killed.not()]);
    });
    survivors.set(source, survive);
    if (source.demon.targets !== undefined)
      game.addAtLeast([...kills.map((kill) => kill.value), ...survive], source.demon.targets, available.get(source));
  }
  return survivors;
}

/** Is true when the Po chose no player in the night before. A charged Po chooses three players. */
export function poChargedAt(game: Game, chose: ReadonlyMap<Timing, Bool>, timing: Timing): Bool {
  const before = previousNight(timing);
  if (before === undefined || before === night(1)) return game.constantBool(false);
  return (chose.get(before) ?? game.constantBool(false)).not();
}

type ResolvedNight = Night & {
  readonly available: ReadonlyMap<DeathSource, Bool>;
  readonly survivors: ReadonlyMap<DeathSource, readonly Bool[]>;
};

/** Returns the value that is true when the Po chose a player in this night. */
export function poChoice(game: Game, current: ResolvedNight, charged: Bool, canChoose: Bool): Bool {
  const sources = current.sources.filter((source) => source.demon?.roles.includes("Po") === true);
  const availableOf = (causes: readonly DeathSource[]): Bool =>
    game.anyOf(causes.flatMap((source) => current.available.get(source) ?? []));
  const killed = game.anyOf(current.kills.filter((kill) => sources.includes(kill.source)).map((kill) => kill.value));
  const chose = game.newBool();
  game.addImplication(chose, availableOf(sources));
  game.addImplication(killed, chose);
  game.addImplication(availableOf(sources.filter((source) => source.demon?.targets === 3)), chose);
  const survivors = sources.flatMap((source) => current.survivors.get(source) ?? []);
  game.addImplication(game.allOf([chose, killed.not()]), game.anyOf(survivors));
  // An Exorcist preserves the last choice instead of charging the Po.
  // https://wiki.bloodontheclocktower.com/index.php?title=Po&oldid=3104
  return game.anyOf([game.allOf([canChoose, chose]), game.allOf([canChoose.not(), charged.not()])]);
}
