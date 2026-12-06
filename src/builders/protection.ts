import { abilityUsedBefore, hasAbilityAt, playerChosenAt } from "../model/abilities";
import { soberAndHealthy } from "../model/health";
import { healthTimingForDayAbility } from "../model/timing";
import { type Bool, type Game, type Timing } from "../model/game";
import { type BuildDoc } from "./doc";

export function deathProtectionAt(game: Game, doc: BuildDoc, player: string, timing: Timing): Bool {
  return game.anyOf([
    teaLadyProtectsAt(game, doc, player, timing),
    foolProtectsAt(game, doc, player, timing),
    sailorProtectsAt(game, doc, player, timing),
    ...(doc.script.includes("Innkeeper") ? [innkeeperProtectionAt(game, doc, player, timing)] : []),
  ]);
}

export function executionSurvivalAt(
  game: Game,
  doc: BuildDoc,
  player: string,
  timing: Timing,
  foolProtection: Bool = foolProtectsAt(game, doc, player, timing),
): Bool {
  return game.anyOf([
    teaLadyProtectsAt(game, doc, player, timing),
    foolProtection,
    sailorProtectsAt(game, doc, player, timing),
    pacifistProtectsExecutionAt(game, doc, player, timing),
    devilsAdvocateProtectsExecutionAt(game, doc, player, timing),
  ]);
}

export function registerFoolExecutionProtection(game: Game, doc: BuildDoc, player: string, timing: Timing): Bool {
  if (!doc.script.includes("Fool")) return game.constantBool(false);
  const used = game.newBool();
  game.addImplication(used, foolProtectsAt(game, doc, player, timing));
  game.addImplication(
    used,
    game.not(
      game.anyOf([
        teaLadyProtectsAt(game, doc, player, timing),
        sailorProtectsAt(game, doc, player, timing),
        devilsAdvocateProtectsExecutionAt(game, doc, player, timing),
      ]),
    ),
  );
  game.addAbilityEvent({ kind: "use", player: player, role: "Fool", timing: timing, active: used });
  return used;
}

export function sailorProtectsAt(game: Game, doc: BuildDoc, player: string, timing: Timing): Bool {
  if (!doc.script.includes("Sailor")) return game.constantBool(false);
  return game.allOf([
    hasAbilityAt(game, player, "Sailor", timing),
    soberAndHealthy(game, player, healthTimingForDayAbility(timing)),
  ]);
}

export function foolProtectsAt(game: Game, doc: BuildDoc, player: string, timing: Timing): Bool {
  if (!doc.script.includes("Fool")) return game.constantBool(false);
  return game.allOf([
    hasAbilityAt(game, player, "Fool", timing),
    soberAndHealthy(game, player, healthTimingForDayAbility(timing)),
    game.not(abilityUsedBefore(game, player, "Fool", timing)),
  ]);
}

export function pacifistProtectsExecutionAt(game: Game, doc: BuildDoc, player: string, timing: Timing): Bool {
  if (!doc.script.includes("Pacifist")) return game.constantBool(false);
  const healthTiming = healthTimingForDayAbility(timing);
  return game.anyOf(
    doc.facts
      .livingAt(timing)
      .map((candidate) =>
        game.allOf([
          hasAbilityAt(game, candidate, "Pacifist", timing),
          soberAndHealthy(game, candidate, healthTiming),
          game.isGoodAt(player, timing),
        ]),
      ),
  );
}

export function teaLadyProtectsAt(game: Game, doc: BuildDoc, player: string, timing: Timing): Bool {
  if (!doc.script.includes("Tea Lady")) {
    return game.constantBool(false);
  }
  const healthTiming = healthTimingForDayAbility(timing);
  const protectors = doc.facts.livingAt(timing).flatMap((candidate): Bool[] => {
    if (candidate === player) return [];
    const [left, right] = doc.facts.neighbors(candidate, doc.facts.deadBefore(timing));
    if (left !== player && right !== player) return [];
    const goodNeighbors =
      left === right
        ? game.isGoodAt(left, timing)
        : game.allOf([game.isGoodAt(left, timing), game.isGoodAt(right, timing)]);
    return [
      game.allOf([
        hasAbilityAt(game, candidate, "Tea Lady", timing),
        soberAndHealthy(game, candidate, healthTiming),
        goodNeighbors,
      ]),
    ];
  });
  return game.anyOf(protectors);
}

export function devilsAdvocateProtectsExecutionAt(game: Game, doc: BuildDoc, player: string, timing: Timing): Bool {
  if (!doc.script.includes("Devil's Advocate")) {
    return game.constantBool(false);
  }
  const abilityTiming = healthTimingForDayAbility(timing);
  const protectors = doc.facts
    .livingAt(abilityTiming)
    .map((candidate) =>
      game.allOf([
        hasAbilityAt(game, candidate, "Devil's Advocate", abilityTiming),
        soberAndHealthy(game, candidate, abilityTiming),
        playerChosenAt(game, { actor: candidate, ability: "Devil's Advocate", timing: abilityTiming }, player),
      ]),
    );
  return game.anyOf(protectors);
}

export function innkeeperProtectionAt(game: Game, doc: BuildDoc, player: string, timing: Timing): Bool {
  if (!doc.script.includes("Innkeeper")) return game.constantBool(false);
  const deadPlayers = doc.facts.deadBefore(timing);
  const protectors = doc.claims.flatMap((claim) => {
    if (claim.type !== "Innkeeper" || deadPlayers.has(claim.name)) return [];
    return (claim.choices ?? []).flatMap((choice): Bool[] => {
      if (
        choice.timing !== timing ||
        choice.players.length !== 2 ||
        new Set(choice.players).size !== 2 ||
        choice.players.includes(claim.name) ||
        !choice.players.includes(player)
      )
        return [];
      return [
        game.allOf([hasAbilityAt(game, claim.name, "Innkeeper", timing), soberAndHealthy(game, claim.name, timing)]),
      ];
    });
  });
  return game.anyOf(protectors);
}
