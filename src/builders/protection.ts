import { abilityUsedBefore, hasAbilityAt, playerChosenAt } from "../model/abilities";
import type { CharacterName } from "../model/characters";
import type { Bool, Game } from "../model/game";
import { soberAndHealthy } from "../model/health";
import { healthTimingForDayAbility, type Timing } from "../model/timing";
import type { BuildDoc } from "./doc";

/** Is true when the player has the ability and is sober and healthy. A day ability uses the health of its night. */
export function healthyHolder(game: Game, player: string, role: CharacterName, timing: Timing): Bool {
  if (!game.has(role)) return game.constantBool(false);
  return game.allOf([
    hasAbilityAt(game, player, role, timing),
    soberAndHealthy(game, player, healthTimingForDayAbility(timing)),
  ]);
}

function foolProtectsAt(game: Game, player: string, timing: Timing): Bool {
  if (!game.has("Fool")) return game.constantBool(false);
  return game.allOf([
    healthyHolder(game, player, "Fool", timing),
    abilityUsedBefore(game, player, "Fool", timing).not(),
  ]);
}

/** A healthy Tea Lady with two good living neighbors protects them. */
function teaLadyProtectsAt(game: Game, doc: BuildDoc, player: string, timing: Timing): Bool {
  if (!game.has("Tea Lady")) return game.constantBool(false);
  const dead = doc.facts.deadBefore(timing);
  return game.anyOf(
    doc.facts.livingAt(timing).flatMap((teaLady) => {
      const neighbors: readonly string[] = teaLady === player ? [] : doc.facts.neighbors(teaLady, dead);
      if (!neighbors.includes(player)) return [];
      const good = neighbors.map((neighbor) => game.isGoodAt(neighbor, timing));
      return [game.allOf([healthyHolder(game, teaLady, "Tea Lady", timing), ...good])];
    }),
  );
}

/** A healthy Pacifist can save a good player from an execution. */
function pacifistProtectsAt(game: Game, doc: BuildDoc, player: string, timing: Timing): Bool {
  if (!game.has("Pacifist")) return game.constantBool(false);
  const good = game.isGoodAt(player, timing);
  return game.anyOf(
    doc.facts.livingAt(timing).map((pacifist) => game.allOf([healthyHolder(game, pacifist, "Pacifist", timing), good])),
  );
}

/** The player that a healthy Devil's Advocate chose in the night survives an execution on the next day. */
function devilsAdvocateProtectsAt(game: Game, doc: BuildDoc, player: string, timing: Timing): Bool {
  if (!game.has("Devil's Advocate")) return game.constantBool(false);
  const night = healthTimingForDayAbility(timing);
  return game.anyOf(
    doc.facts
      .livingAt(night)
      .map((actor) =>
        game.allOf([
          healthyHolder(game, actor, "Devil's Advocate", night),
          playerChosenAt(game, { actor, ability: "Devil's Advocate", timing: night }, player),
        ]),
      ),
  );
}

/** A healthy living Innkeeper protects the two players of a reported choice. */
export function innkeeperProtectionAt(game: Game, doc: BuildDoc, player: string, timing: Timing): Bool {
  if (!game.has("Innkeeper")) return game.constantBool(false);
  const dead = doc.facts.deadBefore(timing);
  return game.anyOf(
    doc.claims.flatMap((claim) => {
      if (claim.type !== "Innkeeper" || dead.has(claim.name)) return [];
      const protects = (claim.choices ?? []).some(
        ({ timing: chosenAt, players }) =>
          chosenAt === timing &&
          players.length === 2 &&
          new Set(players).size === 2 &&
          !players.includes(claim.name) &&
          players.includes(player),
      );
      if (!protects) return [];
      return [
        game.allOf([hasAbilityAt(game, claim.name, "Innkeeper", timing), soberAndHealthy(game, claim.name, timing)]),
      ];
    }),
  );
}

/** Is true when an ability prevents the death of the player at night. */
export function deathProtectionAt(game: Game, doc: BuildDoc, player: string, timing: Timing): Bool {
  return game.anyOf([
    teaLadyProtectsAt(game, doc, player, timing),
    foolProtectsAt(game, player, timing),
    healthyHolder(game, player, "Sailor", timing),
    innkeeperProtectionAt(game, doc, player, timing),
  ]);
}

/** Is true when an ability lets the player survive an execution. */
export function executionSurvivalAt(
  game: Game,
  doc: BuildDoc,
  player: string,
  timing: Timing,
  foolProtection: Bool = foolProtectsAt(game, player, timing),
): Bool {
  return game.anyOf([
    teaLadyProtectsAt(game, doc, player, timing),
    foolProtection,
    healthyHolder(game, player, "Sailor", timing),
    pacifistProtectsAt(game, doc, player, timing),
    devilsAdvocateProtectsAt(game, doc, player, timing),
  ]);
}

/** The Fool uses its one protection only when no other ability saves the Fool from the execution. */
export function registerFoolExecutionProtection(game: Game, doc: BuildDoc, player: string, timing: Timing): Bool {
  if (!game.has("Fool")) return game.constantBool(false);
  const used = game.newBool();
  game.addImplication(used, foolProtectsAt(game, player, timing));
  const others = [
    teaLadyProtectsAt(game, doc, player, timing),
    healthyHolder(game, player, "Sailor", timing),
    devilsAdvocateProtectsAt(game, doc, player, timing),
  ];
  game.addImplication(used, game.anyOf(others).not());
  game.addAbilityEvent({ kind: "use", player, role: "Fool", timing, active: used });
  return used;
}
