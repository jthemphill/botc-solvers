import { hasAbilityAt, registerConditionalWake } from "../model/abilities";
import { soberAndHealthy } from "../model/health";
import { previousDayForNight, previousNight } from "../model/timing";
import { choose, constrainSelection } from "../model/actions";
import { CHARACTERS, type CharacterName } from "../model/characters";
import { type Bool, type Game, type Timing } from "../model/game";
import { isTimelineDeathEvent } from "../schema/puzzleDoc";
import {
  type BuildDoc,
  type GodfatherChoice,
  type GodfatherContext,
  type NightDeathTimingContext,
  type ShabalothChoice,
  type ShabalothContext,
} from "./doc";
import { deathProtectionAt, innkeeperProtectionAt } from "./protection";
import { demonKillBlockedAt, nobodyDiedDuringPreviousDay } from "./demonKill";

export function applyGodfatherChoices(game: Game, doc: BuildDoc): GodfatherContext {
  if (!doc.script.includes("Godfather")) return { choices: [] };
  const choices: GodfatherChoice[] = [];
  for (const timing of doc.facts.nights) {
    const previousDay = previousDayForNight(timing);
    if (previousDay === undefined) continue;
    const outsiderDied = outsiderDiedDuring(game, doc, previousDay);
    const publicDeaths = doc.facts.nightDeaths(timing);
    const living = doc.facts.livingAt(timing);
    for (const actor of living) {
      const choiceActive = game.allOf([hasAbilityAt(game, actor, "Godfather", timing), outsiderDied]);
      const active = game.allOf([choiceActive, soberAndHealthy(game, actor, timing)]);
      const declaredTarget = doc.claims
        .flatMap((claim) => (claim.type === "Godfather" && claim.name === actor ? (claim.choices ?? []) : []))
        .find((choice) => choice.timing === timing)?.player;
      const targets = new Map<string, Bool>();
      const selection = choose(
        game,
        { rule: "Godfather:targets", actor, timing, active: choiceActive, count: 1, ability: "Godfather" },
        living,
      );
      for (const [target, selected] of selection.choices) {
        const effectiveTarget = game.allOf([active, selected]);
        targets.set(target, effectiveTarget);
        if (declaredTarget !== undefined) {
          if (target === declaredTarget) game.addImplication(choiceActive, selected);
          else game.addFalse(selected);
        }
        if (!publicDeaths.has(target)) {
          game.addImplication(
            effectiveTarget,
            game.anyOf([
              deathProtectionAt(game, doc, target, timing),
              innkeeperProtectionAt(game, doc, target, timing),
            ]),
          );
        }
      }
      if (declaredTarget !== undefined && !living.includes(declaredTarget)) game.addFalse(choiceActive);
      choices.push({ actor, timing, active, targets });
    }
  }
  return { choices };
}

export function outsiderDiedDuring(game: Game, doc: BuildDoc, timing: Timing): Bool {
  return game.anyOf(
    (doc.timeline ?? []).flatMap((event) =>
      event.timing === timing && isTimelineDeathEvent(event)
        ? event.players.map((player) => game.hasCharacterType(player, "outsider"))
        : [],
    ),
  );
}

export function registerDevilsAdvocateTargets(game: Game, doc: BuildDoc): void {
  if (!doc.script.includes("Devil's Advocate")) return;
  const choicesByActorTiming = new Map<string, Map<string, Bool>>();
  for (const timing of doc.facts.nights) {
    const living = doc.facts.livingAt(timing);
    for (const actor of living) {
      const active = hasAbilityAt(game, actor, "Devil's Advocate", timing);
      const declaredTarget = doc.claims
        .flatMap((claim) => (claim.type === "Devil's Advocate" && claim.name === actor ? (claim.choices ?? []) : []))
        .find((choice) => choice.timing === timing)?.player;
      const targets = new Map<string, Bool>();
      for (const target of living) {
        const selected = game.newBool();
        targets.set(target, selected);
        game.addImplication(selected, active);
        if (declaredTarget !== undefined) {
          if (target === declaredTarget) game.addImplication(active, selected);
          else game.addFalse(selected);
        }
      }
      game.addExactly([...targets.values()], 1, active);
      game.addExactly([...targets.values()], 0, active.not());
      game.registerChoiceAction({
        rule: "Devil's Advocate:target",
        actor,
        timing,
        active,
        count: 1,
        choices: targets,
        ability: "Devil's Advocate",
      });
      choicesByActorTiming.set(`${actor}\u0000${timing}`, targets);
    }
  }
  for (const timing of doc.facts.nights) {
    const priorTiming = previousNight(timing);
    if (priorTiming === undefined) continue;
    for (const actor of doc.players) {
      const current = choicesByActorTiming.get(`${actor}\u0000${timing}`);
      const prior = choicesByActorTiming.get(`${actor}\u0000${priorTiming}`);
      if (current === undefined || prior === undefined) continue;
      for (const target of doc.players) {
        const currentTarget = current.get(target);
        const priorTarget = prior.get(target);
        if (currentTarget !== undefined && priorTarget !== undefined)
          game.addImplication(currentTarget, game.not(priorTarget));
      }
    }
  }
}

export function registerShabalothChoices(game: Game, doc: BuildDoc): ShabalothContext {
  if (!doc.script.includes("Shabaloth")) return { choices: [] };
  const choices: ShabalothChoice[] = [];
  for (const timing of doc.facts.nights) {
    for (const actor of doc.facts.livingAt(timing)) {
      const targets = new Map<string, Bool>();
      for (const target of doc.players) {
        const selected = game.newBool();
        targets.set(target, selected);
        game.addImplication(selected, hasAbilityAt(game, actor, "Shabaloth", timing));
      }
      choices.push({ actor, timing, targets });
    }
  }
  return { choices };
}

export function applyShabalothChoiceConstraints(game: Game, doc: BuildDoc, context: ShabalothContext): void {
  for (const choice of context.choices) {
    const wakes = game.constantBool(choice.timing !== "night_1");
    const shouldChoose = game.allOf([
      hasAbilityAt(game, choice.actor, "Shabaloth", choice.timing),
      wakes,
      game.not(demonKillBlockedAt(game, doc, choice.timing)),
    ]);
    game.registerChoiceAction({
      rule: "Shabaloth:targets",
      actor: choice.actor,
      timing: choice.timing,
      count: 2,
      active: shouldChoose,
      choices: choice.targets,
      ability: "Shabaloth",
    });
    constrainSelection(game, [...choice.targets.values()], 2, shouldChoose);

    const effective = game.allOf([shouldChoose, soberAndHealthy(game, choice.actor, choice.timing)]);
    const publicDeaths = doc.facts.nightDeaths(choice.timing);
    const completeReport = doc.facts.reportedPlayers("nightDeath", choice.timing) !== undefined;
    for (const [target, selected] of choice.targets) {
      if (!completeReport || publicDeaths.has(target) || !doc.facts.livingAt(choice.timing).includes(target)) continue;
      game.addImplication(
        game.allOf([effective, selected]),
        game.anyOf([
          deathProtectionAt(game, doc, target, choice.timing),
          innkeeperProtectionAt(game, doc, target, choice.timing),
          game.anyOf(game.sources(["pitHagDemon", choice.timing])),
        ]),
      );
    }
  }
}

export function applyConditionalWakeSources(game: Game, doc: BuildDoc): void {
  if (!doc.script.includes("Godfather")) return;
  for (const timing of doc.facts.timings) {
    const previousDay = previousDayForNight(timing);
    if (previousDay === undefined) continue;
    const outsiderDied = outsiderDiedDuring(game, doc, previousDay);
    for (const player of doc.players) {
      registerConditionalWake(
        game,
        player,
        "Godfather",
        timing,
        game.allOf([hasAbilityAt(game, player, "Godfather", timing), outsiderDied]),
      );
    }
  }
}

/** Registers the choice action of each living player that can hold the role. */
export function registerRoleChoices(
  game: Game,
  doc: BuildDoc,
  role: CharacterName,
  timing: Timing,
  targets: ReadonlyMap<string, Bool>,
  chooses: Bool = game.roleInPlay(role),
): void {
  for (const actor of doc.facts.livingAt(timing)) {
    const active = game.allOf([hasAbilityAt(game, actor, role, timing), chooses]);
    game.registerChoiceAction({
      rule: `${role}:target`,
      actor,
      timing,
      active,
      count: 1,
      choices: new Map([...targets].map(([target, selected]) => [target, game.allOf([active, selected])])),
      ability: role,
    });
  }
}

/** These Demons have their own choice actions or make no night choice. */
export const DEMONS_WITH_OWN_CHOICE = new Set(["Pukka", "Shabaloth", "Leviathan"]);

/**
 * Registers the night choice of each Demon. A Demon kill is a choice of the victim.
 * A drunk or poisoned Demon chooses a player and kills nobody. That choice is made only for a reader.
 */
export function registerDemonChoices(
  game: Game,
  doc: BuildDoc,
  nightDeathTiming: NightDeathTimingContext,
  withUnknownChoices: boolean,
): void {
  const demons = doc.script.filter((role) => CHARACTERS[role].type === "demon" && !DEMONS_WITH_OWN_CHOICE.has(role));
  for (const role of demons)
    for (const timing of doc.facts.nights) {
      if (timing === "night_1") continue;
      const previous = doc.facts.previousTiming(timing);
      const kills = nightDeathTiming.demonKillsByNightRole.get(`${timing}\u0000${role}`);
      if (kills === undefined && !withUnknownChoices) continue;
      for (const actor of doc.facts.livingAt(timing)) {
        const heldBefore =
          previous === undefined ? game.actualIs(actor, role) : hasAbilityAt(game, actor, role, previous);
        const holds = hasAbilityAt(game, actor, role, timing);
        const choices = new Map<string, Bool>();
        for (const [victim, values] of kills?.victims ?? [])
          choices.set(victim, game.allOf([game.anyOf(values), heldBefore]));
        if (withUnknownChoices) {
          const wakes = game.allOf([
            game.not(demonKillBlockedAt(game, doc, timing)),
            ...(role === "Zombuul" ? [nobodyDiedDuringPreviousDay(game, doc, timing)] : []),
          ]);
          const impaired = game.allOf([holds, wakes, game.not(soberAndHealthy(game, actor, timing))]);
          const targets = doc.players
            .filter((player) => player !== actor)
            .map((player) => [player, game.newBool()] as const);
          for (const [, chosen] of targets) game.addImplication(chosen, impaired);
          game.addAtMost(
            targets.map(([, chosen]) => chosen),
            1,
            game.constantBool(true),
          );
          for (const [player, chosen] of targets)
            choices.set(player, game.anyOf([choices.get(player) ?? game.constantBool(false), chosen]));
        }
        game.registerChoiceAction({
          rule: `${role}:targets`,
          actor,
          timing,
          active: game.anyOf([heldBefore, holds]),
          count: Math.max(
            1,
            [...(kills?.most.values() ?? [])].reduce((sum, most) => sum + most, 0),
          ),
          minCount: 0,
          choices,
          ability: role,
        });
      }
    }
}
