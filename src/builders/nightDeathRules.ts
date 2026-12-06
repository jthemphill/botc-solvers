import { soberAndHealthy } from "../model/health";
import { DeathAssignments, type AssignedDeath } from "./nightDeaths";
import { PoChoices } from "./po";
import { addMapValue } from "../model/keys";
import { GoonRule } from "./goon";
import { type Bool, type Game, type Timing } from "../model/game";
import { type TimelineEventDoc } from "../schema/puzzleDoc";
import { type CompileCtx } from "../dsl/compile";
import { type LifeOption } from "./claims";
import {
  type BuildDoc,
  type GodfatherContext,
  type NightDeathTimingContext,
  type PukkaContext,
  type ShabalothContext,
  roleAtBeforeEvent,
  timelineEventPlayerKey,
} from "./doc";
import { deathProtectionAt } from "./protection";
import {
  applyFangGuJump,
  applyImpStarpass,
  applyScarletWomanCatch,
  livingScarletWomanCanCatchDemonDeath,
} from "./demonPath";
import { applyRequiredGrandmotherDeaths, nightDeathSources } from "./deathSources";
import { demonKillProtectionAt, exorcistDemonKillBlockers } from "./demonKill";

export function applyNightDeathSourceConstraints(
  game: Game,
  doc: BuildDoc,
  ctx: CompileCtx,
  pukkaContext: PukkaContext,
  godfatherContext: GodfatherContext,
  goon: GoonRule,
  shabalothContext: ShabalothContext,
): NightDeathTimingContext {
  const beforeInfoAssignments = new Map<Timing, Map<string, Bool[]>>();
  const demonKillAssignments = new Map<string, Bool[]>();
  const demonKillsByNightRole = new Map<string, { most: Map<string, number>; victims: Map<string, Bool[]> }>();
  const po = new PoChoices(game);
  for (const [eventIndex, event] of (doc.timeline ?? []).entries()) {
    if (event.type !== "nightDeath") continue;
    const timing = event.timing as Timing;
    const sources = nightDeathSources(
      game,
      doc,
      event,
      ctx,
      po.chargedAt(timing),
      pukkaContext,
      godfatherContext,
      goon,
      shabalothContext,
    );
    const resolution = new DeathAssignments(
      game,
      doc.players,
      doc.facts.deadBefore(timing),
      doc.noKillSinking ?? false,
    );
    if (event.players.length === 0) for (const source of sources) resolution.bySource.set(source, []);
    for (const player of event.players) {
      const eligible = sources.filter((source) => source.players === undefined || source.players.includes(player));
      game.addExactly(
        eligible.map((source) => {
          const value = resolution.assign(player, source);
          applyDeathConsequences(game, doc, event, { player, source, value });
          return value;
        }),
        1,
      );
    }
    for (const death of resolution.deaths) {
      const { player, source, value } = death;
      if (source.requiresDemonKillOf !== undefined)
        game.addImplication(value, game.anyOf(resolution.demonKills.get(source.requiresDemonKillOf) ?? []));
      if (source.kind !== undefined)
        addMapValue(demonKillAssignments, timelineEventPlayerKey(eventIndex, player), value);
      for (const role of source.roles ?? []) {
        const key = `${timing}\u0000${role}`;
        let kills = demonKillsByNightRole.get(key);
        if (kills === undefined) demonKillsByNightRole.set(key, (kills = { most: new Map(), victims: new Map() }));
        kills.most.set(source.id, source.maxAssignments ?? 1);
        addMapValue(kills.victims, player, value);
      }
      if (source.deathTiming === "beforeInfo") {
        let players = beforeInfoAssignments.get(timing);
        if (players === undefined) beforeInfoAssignments.set(timing, (players = new Map()));
        addMapValue(players, player, value);
      }
    }
    applyRequiredGrandmotherDeaths(game, doc, event, resolution.demonKills);
    resolution.constrainSources();
    resolution.constrainTargets((player) => demonKillProtectionAt(game, doc, player, timing));
    po.record(
      timing,
      resolution,
      game.not(
        game.anyOf(
          exorcistDemonKillBlockers(game, doc, timing, (player, healthTiming) =>
            soberAndHealthy(game, player, healthTiming),
          ),
        ),
      ),
    );
  }
  return {
    beforeInfoDeathsByTiming: new Map(
      [...beforeInfoAssignments].map(([timing, players]) => [timing, unionAssignments(game, players)]),
    ),
    demonKillAssignmentsByEventPlayer: unionAssignments(game, demonKillAssignments),
    demonKillsByNightRole,
  };
}

export function unionAssignments<K>(game: Game, assignments: ReadonlyMap<K, readonly Bool[]>): ReadonlyMap<K, Bool> {
  return new Map([...assignments].map(([key, values]) => [key, values.length === 1 ? values[0]! : game.anyOf(values)]));
}

export function applyDeathConsequences(
  game: Game,
  doc: BuildDoc,
  event: TimelineEventDoc,
  { player, source, value: assignment }: AssignedDeath,
): void {
  const timing = event.timing as Timing;
  const roleTimings = doc.facts.timings;
  if (source.bypassesProtection !== true) {
    game.addImplication(assignment, game.not(deathProtectionAt(game, doc, player, timing)));
  }
  source.constrainAssignment?.(player, assignment);
  const succession = source.succession ?? [];
  if (succession.includes("Imp")) applyImpStarpass(game, doc, event, player, assignment, roleTimings);
  if (succession.includes("Fang Gu")) applyFangGuJump(game, doc, event, player, assignment, roleTimings);
  for (const role of ["Imp", "Fang Gu"] as const) {
    if (succession.includes(role) || !doc.script.includes(role)) continue;
    game.addImplication(
      game.allOf([assignment, roleAtBeforeEvent(game, doc, player, role, event)]),
      livingScarletWomanCanCatchDemonDeath(game, doc, event),
    );
  }
  applyScarletWomanCatch(game, doc, event, player, assignment, roleTimings, { excludedRoles: succession });
}

export function infoLifeOptions(
  game: Game,
  doc: BuildDoc,
  timing: Timing,
  nightDeathTiming: NightDeathTimingContext,
): readonly LifeOption[] {
  const deadPlayers = doc.facts.deadBefore(timing);
  const sameNightDeaths = [...(nightDeathTiming.beforeInfoDeathsByTiming.get(timing)?.entries() ?? [])].filter(
    ([player]) => !deadPlayers.has(player),
  );
  return Array.from({ length: 1 << sameNightDeaths.length }, (_, mask) => {
    const dead = new Set(deadPlayers);
    const conditions = sameNightDeaths.map(([player, beforeInfo], index) => {
      if ((mask & (1 << index)) === 0) return game.not(beforeInfo);
      dead.add(player);
      return beforeInfo;
    });
    return { dead, activeIf: game.allOf(conditions) };
  });
}
