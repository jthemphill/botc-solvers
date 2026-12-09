import type { CharacterName } from "../model/characters";
import type { Bool, Game } from "../model/game";
import { soberAndHealthy } from "../model/health";
import type { Timing } from "../model/timing";
import type { TimelineEventDoc } from "../schema/puzzleDoc";
import type { LifeOption } from "./claimContext";
import { applyGrandmotherSurvival, nightDeathSources, type SourceContext } from "./deathSources";
import { demonKillProtectionAt, exorcistBlocks } from "./demonKill";
import { applyDemonDeath } from "./demonPath";
import type { BuildDoc } from "./doc";
import {
  constrainSources,
  constrainTargets,
  deathsBeforeInfo,
  poChargedAt,
  poChoice,
  type DeathSource,
  type Kill,
  type NightDeaths,
} from "./nightDeaths";
import { deathProtectionAt } from "./protection";

/** Exactly one cause kills the player. Returns one kill for each cause that can kill the player. */
function killsOf(
  game: Game,
  doc: BuildDoc,
  event: TimelineEventDoc,
  player: string,
  sources: readonly DeathSource[],
): Kill[] {
  const causes = sources.filter((source) => source.players?.includes(player) ?? true);
  const kills = causes.map((source) => ({ event, player, source, value: game.newBool() }));
  for (const { source, value } of kills) {
    if (source.ignoresProtection !== true)
      game.addImplication(value, deathProtectionAt(game, doc, player, event.timing).not());
    source.onKill?.(player, value);
    const killers: readonly CharacterName[] = source.demon?.roles ?? [];
    applyDemonDeath(game, doc, event, { player, value, killers });
  }
  game.addExactly(
    kills.map((kill) => kill.value),
    1,
  );
  return kills;
}

/** Applies the causes of death to each night death report. Returns the kills. */
export function applyNightDeathSourceConstraints(game: Game, doc: BuildDoc, context: SourceContext): NightDeaths {
  const all: Kill[] = [];
  const demonKills: NightDeaths["demonKills"][number][] = [];
  const poChose = new Map<Timing, Bool>();
  for (const event of (doc.timeline ?? []).filter((candidate) => candidate.type === "nightDeath")) {
    const { timing, players } = event;
    const poCharged = poChargedAt(game, poChose, timing);
    const sources = nightDeathSources(game, doc, event, { ...context, poCharged });
    const kills = players.flatMap((player) => killsOf(game, doc, event, player, sources));
    const demonKillOf = (player: string): Bool[] =>
      kills.filter((kill) => kill.player === player && kill.source.demon !== undefined).map((kill) => kill.value);
    for (const { source, value } of kills)
      if (source.afterDemonKillOf !== undefined)
        game.addImplication(value, game.anyOf(demonKillOf(source.afterDemonKillOf)));
    for (const player of players)
      if (demonKillOf(player).length > 0) demonKills.push({ event, player, kill: game.anyOf(demonKillOf(player)) });
    applyGrandmotherSurvival(game, doc, event, (player) => game.anyOf(demonKillOf(player)));
    // Without a death, each cause is unavailable or optional. With a death, the rules constrain the causes in use.
    const inUse =
      players.length === 0 ? sources : sources.filter((source) => kills.some((kill) => kill.source === source));
    const night = {
      players: doc.players,
      dead: doc.facts.deadBefore(timing),
      kills,
      sources: inUse,
      noKillSinking: doc.noKillSinking ?? false,
    };
    const available = constrainSources(game, night);
    const survivors = constrainTargets(game, night, available, (player) =>
      demonKillProtectionAt(game, doc, player, timing),
    );
    const exorcised = exorcistBlocks(game, doc, timing, (player) => soberAndHealthy(game, player, timing));
    poChose.set(timing, poChoice(game, { ...night, available, survivors }, poCharged, game.anyOf(exorcised).not()));
    all.push(...kills);
  }
  return { kills: all, demonKills };
}

type Option = { readonly dead: ReadonlySet<string>; readonly conditions: readonly Bool[] };

/** Returns each set of dead players that is possible when the characters get their information in this night. */
export function infoLifeOptions(game: Game, doc: BuildDoc, timing: Timing, deaths: NightDeaths): readonly LifeOption[] {
  const dead = doc.facts.deadBefore(timing);
  let options: Option[] = [{ dead, conditions: [] }];
  for (const [player, dies] of deathsBeforeInfo(game, deaths, timing)) {
    if (dead.has(player)) continue;
    options = options.flatMap((option) => [
      { dead: option.dead, conditions: [...option.conditions, dies.not()] },
      { dead: new Set([...option.dead, player]), conditions: [...option.conditions, dies] },
    ]);
  }
  return options.map((option) => ({ dead: option.dead, activeIf: game.allOf(option.conditions) }));
}
