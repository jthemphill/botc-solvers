import { hasAbilityAt } from "../model/abilities";
import { soberAndHealthy } from "../model/health";
import { registersAsAlignment, registersAsEvil } from "../model/registration";
import { healthTimingForDayAbility, previousNight, timingOrder } from "../model/timing";
import { CHARACTERS } from "../model/characters";
import { type Bool, type Game, type Timing } from "../model/game";
import { isTimelineDeathEvent, type PuzzleDoc } from "../schema/puzzleDoc";
import {
  type BuildDoc,
  type NightDeathTimingContext,
  healthyRoleAliveAt,
  roleAtBeforeEvent,
  timelineEventPlayerKey,
} from "./doc";
import { deathProtectionAt, executionSurvivalAt, registerFoolExecutionProtection } from "./protection";
import { livingScarletWomanCanCatchDemonDeath } from "./demonPath";

export function applyTimelineConstraints(game: Game, doc: BuildDoc): void {
  const timelineEvents = doc.timeline ?? [];
  if (timelineEvents.length === 0) return;

  const demonRoles = doc.script.filter((role) => CHARACTERS[role].type === "demon");
  for (const event of timelineEvents) {
    if (event.type === "survivedExecution") {
      for (const player of event.players) {
        const timing = event.timing as Timing;
        const foolProtection = registerFoolExecutionProtection(game, doc, player, timing);
        game.addTruth(executionSurvivalAt(game, doc, player, timing, foolProtection));
      }
      continue;
    }
    if (event.type === "resurrection") continue;

    if (isTimelineDeathEvent(event) && event.type !== "nightDeath") {
      for (const player of event.players) {
        game.addFalse(deathProtectionAt(game, doc, player, event.timing as Timing));
      }
    }

    if (event.type === "doomsayerDeath" && event.caller !== undefined) {
      for (const player of event.players) {
        game.addTruth(doomsayerSameRegisteredAlignment(game, event.caller, player));
      }
    }
    if (event.type === "witchCurse" && event.caller !== undefined && doc.script.includes("Witch")) {
      game.addTruth(witchCurseSourceAvailable(game, doc, event));
    }
    if (event.type === "nominationDeath" && event.caller !== undefined && doc.script.includes("Golem")) {
      const timing = event.timing as Timing;
      const activeHealthyGolem = game.allOf([
        hasAbilityAt(game, event.caller, "Golem", timing),
        soberAndHealthy(game, event.caller, healthTimingForDayAbility(timing)),
      ]);
      game.addTruth(activeHealthyGolem);
    }
    if (event.type === "tinkerDeath") {
      for (const player of event.players) {
        game.addTruth(
          game.allOf([
            hasAbilityAt(game, player, "Tinker", event.timing as Timing),
            soberAndHealthy(game, player, healthTimingForDayAbility(event.timing as Timing)),
          ]),
        );
      }
      continue;
    }
    if (event.type === "nightDeath") continue;
    if (event.type === "witchCurse" || event.type === "slayerShot") {
      for (const player of event.players) {
        for (const demonRole of demonRoles) {
          const demonRoleName = demonRole;
          if (demonRoleName === "Legion") continue;
          if (demonRoleName === "Zombuul") continue;
          game.addImplication(game.actualIs(player, demonRole), livingScarletWomanCanCatchDemonDeath(game, doc, event));
        }
      }
      continue;
    }
    if (event.type === "doomsayerDeath") continue;
    if (event.type === "execution") {
      if (doc.script.includes("Saint")) {
        for (const player of event.players) game.fixNotActual(player, "Saint");
      }
      if (doc.script.includes("Hermit")) {
        for (const player of event.players) game.fixNotActual(player, "Hermit");
      }
    }
    if (event.type === "nominationDeath" && doc.script.includes("Riot")) continue;
    for (const player of event.players) {
      for (const demonRole of demonRoles) {
        if (event.type === "execution" && demonRole === "Legion") continue;
        if (
          event.type === "execution" &&
          doc.script.includes("Mastermind") &&
          doc.setup !== "none" &&
          doc.setup !== "atheist"
        )
          continue;
        if (demonRole === "Zombuul") continue;
        game.addFalse(roleAtBeforeEvent(game, doc, player, demonRole, event));
      }
    }
  }
}

export function applyResurrectionConstraints(
  game: Game,
  doc: BuildDoc,
  nightDeathTiming: NightDeathTimingContext,
): void {
  const professorActions = declaredProfessorActions(game, doc);
  for (const event of doc.timeline ?? []) {
    if (event.type !== "resurrection") continue;
    const timing = event.timing as Timing;
    const priorNight = previousNight(timing);
    for (const player of event.players) {
      const wasDead = doc.facts.deadBefore(timing).has(player);
      if (!wasDead) {
        game.addFalse(game.constantBool(true));
        continue;
      }

      const professorSources = professorActions
        .filter((action) => action.timing === timing && action.target === player)
        .map((action) => {
          const source = game.allOf([
            action.active,
            soberAndHealthy(game, action.claimant, timing),
            game.hasCharacterType(player, "townsfolk"),
          ]);
          return source;
        });

      const priorNightDeath = (doc.timeline ?? []).findIndex(
        (candidate) =>
          candidate.type === "nightDeath" && candidate.timing === priorNight && candidate.players.includes(player),
      );
      const priorDemonKill =
        priorNightDeath === -1
          ? undefined
          : nightDeathTiming.demonKillAssignmentsByEventPlayer.get(timelineEventPlayerKey(priorNightDeath, player));
      const wasDeadWhenChosen =
        priorNight !== undefined && doc.facts.deadBefore(priorNight).has(player)
          ? game.constantBool(true)
          : game.constantBool(false);
      const shabalothSource =
        doc.script.includes("Shabaloth") && priorNight !== undefined
          ? game.allOf([
              healthyRoleAliveAt(game, doc, "Shabaloth", timing),
              game.anyOf([...(priorDemonKill === undefined ? [] : [priorDemonKill]), wasDeadWhenChosen]),
            ])
          : game.constantBool(false);

      game.addTruth(game.anyOf([...professorSources, shabalothSource]));
    }
  }
  game.addAtMost(
    professorActions.map((action) => action.active),
    1,
    game.constantBool(true),
  );
}

export interface DeclaredProfessorAction {
  readonly claimant: string;
  readonly target: string;
  readonly timing: Timing;
  readonly active: Bool;
}

export function declaredProfessorActions(game: Game, doc: BuildDoc): DeclaredProfessorAction[] {
  return doc.claims.flatMap((claim) => {
    if (claim.type !== "Professor" || claim.target === undefined || claim.target === "") return [];
    const timing = (claim.timing ?? "night_2") as Timing;
    const active = hasAbilityAt(game, claim.name, "Professor", timing);
    const validTiming = /^night_([2-9]|[1-9]\d+)$/.test(timing);
    const claimantAlive = doc.facts.livingAt(timing).includes(claim.name);
    const targetDead = doc.facts.deadBefore(timing).has(claim.target);
    game.addImplication(active, game.constantBool(validTiming && claimantAlive && targetDead));
    game.addAbilityEvent({ kind: "use", player: claim.name, role: "Professor", timing: timing, active: active });
    return [{ claimant: claim.name, target: claim.target, timing, active }];
  });
}

export function applyRiotTransformations(game: Game, doc: BuildDoc): void {
  if (!doc.script.includes("Riot")) return;
  const minionRoles = doc.script.filter((role) => CHARACTERS[role].type === "minion");
  if (minionRoles.length === 0) return;

  const affectedTimings = doc.facts.timings.filter((timing) => timingOrder(timing) >= timingOrder("day_3"));
  for (const timing of affectedTimings) {
    for (const player of doc.players) {
      const startsAsMinion = game.anyOf(minionRoles.map((role) => game.actualIs(player, role)));
      game.replaceCharacter(player, "Riot", timing, startsAsMinion);
      for (const minionRole of minionRoles) {
        game.addAbilityEvent({
          kind: "remove",
          player: player,
          role: minionRole,
          timing: timing,
          active: game.actualIs(player, minionRole),
        });
      }
    }
  }
}

export function doomsayerSameRegisteredAlignment(game: Game, caller: string, deadPlayer: string): Bool {
  return game.anyOf([
    game.allOf([
      registersAsAlignment(game, caller, "good", "night_1"),
      registersAsAlignment(game, deadPlayer, "good", "night_1"),
    ]),
    game.allOf([registersAsEvil(game, caller, "night_1"), registersAsEvil(game, deadPlayer, "night_1")]),
  ]);
}

export function witchCurseSourceAvailable(
  game: Game,
  doc: BuildDoc,
  event: NonNullable<PuzzleDoc["timeline"]>[number],
): Bool {
  const timing = event.timing as Timing;
  if (event.sourceActedBeforeDeath === true) {
    return game.constantBool(true);
  }
  const abilityTiming = healthTimingForDayAbility(timing);
  return game.anyOf(
    doc.facts
      .livingAt(event.timing as Timing)
      .map((player) =>
        game.allOf([
          hasAbilityAt(game, player, "Witch", abilityTiming),
          roleAtBeforeEvent(game, doc, player, "Witch", event),
          soberAndHealthy(game, player, abilityTiming),
        ]),
      ),
  );
}
