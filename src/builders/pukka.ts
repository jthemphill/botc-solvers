import { hasAbilityAt } from "../model/abilities";
import { addPoisonState, addRolePoisonChoice } from "../model/effects";
import { soberAndHealthy, soberAndHealthyBeforeOwn } from "../model/health";
import { type Bool, type Game, type Timing } from "../model/game";
import { type BuildDoc, type PukkaContext, emptyPukkaContext } from "./doc";
import { deathProtectionAt, innkeeperProtectionAt } from "./protection";
import { demonKillBlockedAt } from "./demonKill";
import { registerRoleChoices } from "./choices";

export function applyPukkaPoisonChoices(game: Game, doc: BuildDoc): PukkaContext {
  if (!doc.script.includes("Pukka")) return emptyPukkaContext();
  const choicesByTiming = new Map<
    Timing,
    {
      readonly active: Bool;
      readonly choiceActive: Bool;
      readonly healthyRoleInPlay: Bool;
      readonly activeTargetsAtChoiceTiming: ReadonlyMap<string, Bool>;
      readonly targets: ReadonlyMap<string, Bool>;
    }
  >();
  const resolvesByTiming = new Map<Timing, Bool>();
  for (const timing of doc.facts.nights) {
    const match = /^night_(\d+)$/.exec(timing);
    if (match === null) continue;
    const unblocked = game.newBool();
    const livingPukka = game.anyOf(
      doc.facts.livingAt(timing).map((player) => hasAbilityAt(game, player, "Pukka", timing)),
    );
    const choice = addRolePoisonChoice(game, "Pukka", timing, [timing], game.allOf([livingPukka, unblocked]));
    const blocked = demonKillBlockedAt(game, doc, timing, (player, healthTiming) => {
      if (healthTiming !== timing) return soberAndHealthy(game, player, healthTiming);
      const currentPukkaPoison = choice.activeTargetsAtChoiceTiming.get(player);
      return soberAndHealthyBeforeOwn(game, player, timing, {
        kind: "poison",
        sources: currentPukkaPoison === undefined ? [] : [currentPukkaPoison],
      });
    });
    const notBlocked = game.not(blocked);
    game.equate(unblocked, notBlocked);
    registerRoleChoices(game, doc, { role: "Pukka", timing, targets: choice.targets, chooses: choice.choiceActive });
    choicesByTiming.set(timing, choice);
    resolvesByTiming.set(timing, game.allOf([livingPukka, choice.healthyRoleInPlay]));
  }

  const poisonedBeforeResolutionByTiming = new Map<Timing, Map<string, Bool>>();
  const poisonSeeds: Array<{ readonly originIndex: number; readonly targets: ReadonlyMap<string, Bool> }> = [];
  const nightTimings = [...choicesByTiming.keys()];
  for (const [timingIndex, timing] of nightTimings.entries()) {
    const choice = choicesByTiming.get(timing);
    const resolves = resolvesByTiming.get(timing);
    if (choice === undefined || resolves === undefined) continue;
    const match = /^night_(\d+)$/.exec(timing);
    if (match === null) continue;
    const dayTiming = `day_${match[1]}` as Timing;
    const livingAtNight = new Set(doc.facts.livingAt(timing));
    const livingAfterNight = new Set(doc.facts.livingAt(dayTiming));
    const oldPoison = new Map<string, Bool>();

    for (const player of livingAtNight) {
      const carriedTargets = poisonSeeds.flatMap((seed): Bool[] => {
        const seededTarget = seed.targets.get(player);
        if (seededTarget === undefined) return [];
        const survivedResolutions = nightTimings
          .slice(seed.originIndex + 1, timingIndex)
          .map((interveningTiming) => game.not(resolvesByTiming.get(interveningTiming) as Bool));
        return [game.allOf([seededTarget, ...survivedResolutions])];
      });
      if (carriedTargets.length > 0) {
        oldPoison.set(player, carriedTargets.length === 1 ? (carriedTargets[0] as Bool) : game.anyOf(carriedTargets));
      }
    }

    if (oldPoison.size > 0) {
      addPoisonState(game, timing, oldPoison);
      poisonedBeforeResolutionByTiming.set(timing, oldPoison);
    }

    const newPoison = new Map<string, Bool>();
    const poisonAfterResolution = new Map<string, Bool>();
    for (const player of livingAfterNight) {
      const selected = choice.targets.get(player);
      if (selected === undefined) continue;
      const oldTargetResolves = game.allOf([resolves, oldPoison.get(player) ?? game.constantBool(false)]);
      const newlyPoisoned = game.allOf([choice.active, selected, game.not(oldTargetResolves)]);
      newPoison.set(player, newlyPoisoned);
      const oldPoisonPersists = game.allOf([oldPoison.get(player) ?? game.constantBool(false), game.not(resolves)]);
      poisonAfterResolution.set(player, game.anyOf([newlyPoisoned, oldPoisonPersists]));
    }
    addPoisonState(game, dayTiming, poisonAfterResolution);
    poisonSeeds.push({ originIndex: timingIndex, targets: newPoison });
  }

  for (const [timing, poisonedPlayers] of poisonedBeforeResolutionByTiming) {
    const resolves = resolvesByTiming.get(timing);
    if (resolves === undefined) continue;
    const publicDeaths = doc.facts.nightDeaths(timing);
    const livingPlayers = new Set(doc.facts.livingAt(timing));
    for (const [player, poisoned] of poisonedPlayers) {
      if (!livingPlayers.has(player) || publicDeaths.has(player)) continue;
      const shouldDie = game.allOf([resolves, poisoned]);
      const soldierProtected = doc.script.includes("Soldier")
        ? game.allOf([hasAbilityAt(game, player, "Soldier", timing), soberAndHealthy(game, player, timing)])
        : game.constantBool(false);
      game.addImplication(
        shouldDie,
        game.anyOf([
          deathProtectionAt(game, doc, player, timing),
          innkeeperProtectionAt(game, doc, player, timing),
          soldierProtected,
        ]),
      );
    }
  }
  return { poisonedBeforeResolutionByTiming, resolvesByTiming };
}
