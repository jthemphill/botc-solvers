import { choose } from "../model/actions";
import type { Bool, Game } from "../model/game";
import { soberAndHealthy, soberAndHealthyBeforeCharacterChange } from "../model/health";
import { previousDayForNight, type Timing } from "../model/timing";
import { isTimelineDeathEvent } from "../schema/puzzleDoc";
import type { BuildDoc } from "./doc";

/** Returns one value for each death that a swap at this night can follow. The value is true for a healthy Barber. */
function barberDeaths(game: Game, doc: BuildDoc, timing: Timing): ReadonlyMap<string, Bool> {
  const triggers = new Map<string, Bool>();
  const deaths = (doc.timeline ?? []).filter(
    (event) => isTimelineDeathEvent(event) && (event.timing === timing || event.timing === previousDayForNight(timing)),
  );
  for (const event of deaths)
    for (const player of event.players) {
      const key = JSON.stringify([event.timing, player]);
      if (triggers.has(key)) continue;
      const atNight = event.timing === timing;
      const barber = atNight
        ? game.characterBefore(player, "Barber", timing)
        : game.characterAt(player, "Barber", event.timing);
      const healthy = atNight
        ? soberAndHealthyBeforeCharacterChange(game, player, timing)
        : soberAndHealthy(game, player, event.timing);
      triggers.set(key, game.allOf([barber, healthy]));
    }
  return triggers;
}

/** The player gets the character that the other player had before the swap. */
function takeCharacter(game: Game, player: string, other: string, timing: Timing, active: Bool): void {
  for (const character of game.script) {
    const had = game.characterBefore(other, character, timing);
    game.changes.push({ player, character, timing, active: game.allOf([active, had]), rule: "Barber" });
  }
}

/** The Demon can swap the characters of two players. It can choose itself. It cannot choose a different Demon. */
function offerSwap(game: Game, demon: string, timing: Timing, offered: Bool): void {
  const demonBefore = (player: string): Bool =>
    game.anyOf(game.rolesOfType("demon").map((role) => game.characterBefore(player, role, timing)));
  game.addImplication(offered, demonBefore(demon));
  const swapping = game.newBool();
  game.addImplication(swapping, offered);
  const { choices } = choose(
    game,
    { rule: "Barber:players", actor: demon, timing, active: swapping, count: 2, ability: "Barber" },
    game.players,
  );
  for (const [player, selected] of choices) {
    if (player !== demon) game.addImplication(selected, demonBefore(player).not());
    for (const [other, otherSelected] of choices)
      if (player !== other) takeCharacter(game, player, other, timing, game.allOf([selected, otherSelected]));
  }
}

/** The death of a healthy Barber lets the Demon swap two characters in the same night or in the next night. */
export function applyBarberSwaps(game: Game, doc: BuildDoc): void {
  if (!game.has("Barber") || doc.setup === "atheist") return;
  for (const timing of doc.facts.nights) {
    const deadTonight = doc.facts.nightDeaths(timing);
    const demons = doc.facts.livingAt(timing).filter((player) => !deadTonight.has(player));
    for (const [death, active] of barberDeaths(game, doc, timing)) {
      const offer = choose(game, { rule: "Barber:demon", actor: death, timing, active, count: 1 }, demons);
      for (const [demon, offered] of offer.choices) offerSwap(game, demon, timing, offered);
    }
  }
}
