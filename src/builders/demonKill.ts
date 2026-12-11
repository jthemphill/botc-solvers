import { hasAbilityAt, isDemonAt } from "../model/abilities";
import type { CharacterName } from "../model/characters";
import type { Bool, Game } from "../model/game";
import { soberAndHealthy } from "../model/health";
import { nightActionOrder } from "../model/nightOrder";
import { day, followingNight, phaseOf, type Timing } from "../model/timing";
import { isTimelineDeathEvent, type TimelineEventDoc } from "../schema/puzzleDoc";
import { fangGuJumpedBefore, livingDemonBefore } from "./demonPath";
import { characterTypeBeforeEvent, type BuildDoc, type ShabalothChoice } from "./doc";
import type { DeathSource, DemonKillSpec } from "./nightDeaths";
import { deathProtectionAt, healthyHolder } from "./protection";

type Healthy = (player: string) => Bool;

/** A living Princess that nominated the executed player stops the Demon in the next night. */
function princessBlocks(game: Game, doc: BuildDoc, timing: Timing, healthy: Healthy): Bool[] {
  return doc.claims.flatMap((claim) => {
    if (claim.type !== "Princess" || doc.facts.deadBefore(timing).has(claim.name)) return [];
    const executed = (claim.nominations ?? []).some(
      (nomination) =>
        nomination.timing !== undefined &&
        followingNight(nomination.timing) === timing &&
        doc.facts.executions(nomination.timing).has(nomination.player),
    );
    return executed ? [game.allOf([hasAbilityAt(game, claim.name, "Princess", timing), healthy(claim.name)])] : [];
  });
}

/** A living Exorcist that chooses the Demon stops the Demon in that night. */
export function exorcistBlocks(game: Game, doc: BuildDoc, timing: Timing, healthy: Healthy): Bool[] {
  return doc.claims.flatMap((claim) => {
    if (claim.type !== "Exorcist" || doc.facts.deadBefore(timing).has(claim.name)) return [];
    return (claim.choices ?? [])
      .filter((choice) => choice.timing === timing)
      .map((choice) =>
        game.allOf([
          hasAbilityAt(game, claim.name, "Exorcist", timing),
          healthy(claim.name),
          isDemonAt(game, choice.player, timing),
        ]),
      );
  });
}

/** Is true when a sober and healthy Princess or Exorcist stops the Demon in this night. */
export function demonKillBlockedAt(
  game: Game,
  doc: BuildDoc,
  timing: Timing,
  healthy: Healthy = (player) => soberAndHealthy(game, player, timing),
): Bool {
  return game.anyOf([...princessBlocks(game, doc, timing, healthy), ...exorcistBlocks(game, doc, timing, healthy)]);
}

/** Is true when no player died on the day before this night. A Zombuul kills only then. */
export function nobodyDiedDuringPreviousDay(game: Game, doc: BuildDoc, timing: Timing): Bool {
  const { phase, round } = phaseOf(timing);
  if (phase !== "night" || round === 1) return game.constantBool(false);
  const died = (doc.timeline ?? []).some(
    (event) => event.timing === day(round - 1) && isTimelineDeathEvent(event) && event.players.length > 0,
  );
  return game.constantBool(!died);
}

/** A Demon kill does not kill a sober and healthy Soldier. */
export function constrainDemonKillVictim(game: Game, victim: string, timing: Timing, kill: Bool): void {
  game.addImplication(kill, healthyHolder(game, victim, "Soldier", timing).not());
}

/** Is true when the player survives the choice of a Demon. A Demon that a Pit-Hag makes lets each player survive. */
export function demonKillProtectionAt(game: Game, doc: BuildDoc, player: string, timing: Timing): Bool {
  return game.anyOf([
    deathProtectionAt(game, doc, player, timing),
    healthyHolder(game, player, "Soldier", timing),
    ...game.sources(["pitHagDemon", timing]),
  ]);
}

/**
 * A Fang Gu that chooses an Outsider dies, and the Outsider becomes the Fang Gu. This occurs one time.
 * Is true when the Demon kill of this player is legal with a Fang Gu in the script.
 */
function fangGuCanKill(game: Game, doc: BuildDoc, event: TimelineEventDoc, victim: string): Bool {
  const otherDemons = game.rolesOfType("demon").filter((role) => role !== "Fang Gu");
  return game.anyOf([
    characterTypeBeforeEvent(game, doc, victim, "outsider", event).not(),
    fangGuJumpedBefore(game, doc, event),
    livingDemonBefore(game, doc, event, otherDemons, () => game.constantBool(true)),
  ]);
}

/** These Demons do not use the kill that most Demons use. */
const OWN_KILL: ReadonlySet<CharacterName> = new Set(["Leviathan", "Po", "Pukka", "Shabaloth", "Zombuul"]);

type DemonKill = DemonKillSpec & {
  readonly most: number;
  readonly active?: Bool;
  /** Returns the value that is true when the Demon can act. The default is a living sober and healthy Demon. */
  readonly acts?: () => Bool;
};

type DemonContext = { readonly poCharged: Bool; readonly shabaloth: readonly ShabalothChoice[] };

/** Returns the kill of each Demon character in the script. */
function demonKills(game: Game, doc: BuildDoc, timing: Timing, poCharged: Bool): DemonKill[] {
  const demons = game.rolesOfType("demon");
  const only = (demon: CharacterName): CharacterName[] => demons.filter((role) => role === demon);
  // A Zombuul that died one time is alive, and the players think that it is dead.
  const zombuul = (): Bool =>
    game.anyOf(
      game.players.map((player) =>
        game.allOf([game.actualIs(player, "Zombuul"), soberAndHealthy(game, player, timing)]),
      ),
    );
  const noDeath = nobodyDiedDuringPreviousDay(game, doc, timing);
  const kills: readonly DemonKill[] = [
    { name: "demon_kill", roles: demons.filter((role) => !OWN_KILL.has(role)), most: 1, targets: 1 },
    { name: "shabaloth_kill", roles: only("Shabaloth"), most: 2, targets: 2 },
    { name: "zombuul_kill", roles: only("Zombuul"), most: 1, targets: 1, active: noDeath, acts: zombuul },
    { name: "po_regular_kill", roles: only("Po"), most: 1, active: poCharged.not() },
    { name: "po_charged_kill", roles: only("Po"), most: 3, targets: 3, active: poCharged },
  ];
  return kills.filter((kill) => kill.roles.length > 0);
}

/** Returns the Demon kills of the night of the event. Each Demon chooses players or chooses no player. */
export function demonKillSources(
  game: Game,
  doc: BuildDoc,
  event: TimelineEventDoc,
  context: DemonContext,
): DeathSource[] {
  const { timing } = event;
  const healthy = (player: string): Bool => soberAndHealthy(game, player, timing);
  const unblocked = demonKillBlockedAt(game, doc, timing).not();
  return demonKills(game, doc, timing, context.poCharged).map(({ name, roles, targets, most, active, acts }) => ({
    available: game.allOf([
      acts?.() ?? livingDemonBefore(game, doc, event, roles, healthy),
      unblocked,
      active ?? game.constantBool(true),
    ]),
    order: nightActionOrder("Po"),
    most,
    optional: true,
    demon: { name, roles, targets },
    onKill: (victim: string, kill: Bool): void => {
      if (roles.includes("Fang Gu")) game.addImplication(kill, fangGuCanKill(game, doc, event, victim));
      if (roles.includes("Shabaloth")) {
        const chosen = context.shabaloth.flatMap((choice) =>
          choice.timing === timing ? (choice.targets.get(victim) ?? []) : [],
        );
        game.addImplication(kill, game.anyOf(chosen));
      }
      constrainDemonKillVictim(game, victim, timing, kill);
    },
  }));
}
