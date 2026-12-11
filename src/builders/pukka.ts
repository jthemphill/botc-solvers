import { addPoisonState, addRolePoisonChoice, type RolePoisonChoice } from "../model/effects";
import type { Bool, Game } from "../model/game";
import { soberAndHealthyBeforeOwn } from "../model/health";
import { addMapValue } from "../model/keys";
import { day, night, phaseOf, type Timing } from "../model/timing";
import { registerRoleChoices } from "./choices";
import { demonKillBlockedAt } from "./demonKill";
import { roleAliveAt, type BuildDoc, type PukkaKills } from "./doc";
import { deathProtectionAt, healthyHolder } from "./protection";

type PukkaNight = {
  readonly timing: Timing;
  readonly choice: RolePoisonChoice;
  /** Is true when a living sober and healthy Pukka chooses. Then the player that it poisoned before dies. */
  readonly resolves: Bool;
};

/** Makes the Pukka choice of one night. An Exorcist or a Princess can stop the choice. */
function pukkaNight(game: Game, doc: BuildDoc, timing: Timing): PukkaNight {
  const unblocked = game.newBool();
  const living = roleAliveAt(game, doc, "Pukka", timing);
  const choice = addRolePoisonChoice(game, "Pukka", timing, [timing], game.allOf([living, unblocked]));
  // The Pukka poison of this night does not stop the character that stops the Pukka.
  const blocked = demonKillBlockedAt(game, doc, timing, (player) =>
    soberAndHealthyBeforeOwn(game, player, timing, {
      kind: "poison",
      sources: [choice.activeTargetsAtChoiceTiming.get(player) ?? []].flat(),
    }),
  );
  game.equate(unblocked, blocked.not());
  registerRoleChoices(game, doc, { role: "Pukka", timing, targets: choice.targets, chooses: choice.choiceActive });
  return { timing, choice, resolves: game.allOf([living, choice.healthyRoleInPlay]) };
}

/** Returns the players that the choices of the earlier nights poison at the start of this night. */
function carriedPoison(
  game: Game,
  doc: BuildDoc,
  nights: readonly PukkaNight[],
  poisons: readonly ReadonlyMap<string, Bool>[],
): Map<string, Bool> {
  const carried = new Map<string, Bool[]>();
  for (const [origin, poison] of poisons.entries()) {
    // The poison continues while the Pukka does not choose again.
    const kept = nights.slice(origin + 1, poisons.length).map((between) => between.resolves.not());
    for (const [player, poisoned] of poison) addMapValue(carried, player, game.allOf([poisoned, ...kept]));
  }
  const living = doc.facts.livingAt(nights[poisons.length]?.timing ?? night(1));
  return new Map(
    living.flatMap((player) => (carried.has(player) ? [[player, game.anyOf(carried.get(player) ?? [])]] : [])),
  );
}

/** A player that the Pukka kills and that is not in the death report has protection. */
function protectSurvivors(game: Game, doc: BuildDoc, kills: PukkaKills): void {
  for (const [timing, players] of kills)
    for (const [player, dies] of players) {
      const saved = [deathProtectionAt(game, doc, player, timing), healthyHolder(game, player, "Soldier", timing)];
      if (!doc.facts.nightDeaths(timing).has(player)) game.addImplication(dies, game.anyOf(saved));
    }
}

/**
 * The Pukka chooses a player each night. The player is poisoned.
 * The player that the Pukka poisoned before dies and then becomes healthy.
 * Returns the Pukka kills of each night.
 */
export function applyPukkaPoisonChoices(game: Game, doc: BuildDoc): PukkaKills {
  const kills = new Map<Timing, Map<string, Bool>>();
  if (!game.has("Pukka")) return kills;
  const never = game.constantBool(false);
  const nights = doc.facts.nights.map((timing) => pukkaNight(game, doc, timing));
  /** The players that the choice of each earlier night poisons. */
  const poisons: ReadonlyMap<string, Bool>[] = [];
  for (const { timing, choice, resolves } of nights) {
    const old = carriedPoison(game, doc, nights, poisons);
    const dying = new Map([...old].map(([player, poisoned]) => [player, game.allOf([resolves, poisoned])]));
    if (old.size > 0) addPoisonState(game, timing, old);
    if (old.size > 0) kills.set(timing, dying);
    const fresh = new Map<string, Bool>();
    const after = new Map<string, Bool>();
    const dayTiming = day(phaseOf(timing).round);
    for (const player of doc.facts.livingAt(dayTiming)) {
      const dies = dying.get(player) ?? never;
      const poisoned = game.allOf([choice.active, choice.targets.get(player) ?? never, dies.not()]);
      fresh.set(player, poisoned);
      after.set(player, game.anyOf([poisoned, game.allOf([old.get(player) ?? never, resolves.not()])]));
    }
    addPoisonState(game, dayTiming, after);
    poisons.push(fresh);
  }
  protectSurvivors(game, doc, kills);
  return kills;
}
