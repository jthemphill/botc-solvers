import { soberAndHealthy, soberAndHealthyBeforeCharacterChange } from "../model/health";
import { choose } from "../model/actions";
import type { Bool, Game, Timing } from "../model/game";
import { previousDayForNight } from "../model/timing";
import { isTimelineDeathEvent, type PuzzleDoc } from "../schema/puzzleDoc";
import { type TimelineFacts } from "./timeline";

export function applyBarberSwaps(game: Game, doc: PuzzleDoc, facts: TimelineFacts): void {
  if (!doc.script.includes("Barber") || doc.setup === "atheist") return;
  for (const timing of facts.nights) {
    const deaths = (doc.timeline ?? []).filter(
      (event) =>
        isTimelineDeathEvent(event) && (event.timing === timing || event.timing === previousDayForNight(timing)),
    );
    const triggers = new Map<string, Bool>();
    for (const event of deaths) {
      const diedAtNight = event.timing === timing;
      for (const player of event.players) {
        const key = JSON.stringify([event.timing, player]);
        if (triggers.has(key)) continue;
        const role = diedAtNight
          ? game.characterBefore(player, "Barber", timing)
          : game.characterAt(player, "Barber", event.timing);
        const healthy = diedAtNight
          ? soberAndHealthyBeforeCharacterChange(game, player, timing)
          : soberAndHealthy(game, player, event.timing);
        triggers.set(key, game.allOf([role, healthy]));
      }
    }
    for (const [key, trigger] of triggers) {
      const actors = facts.livingAt(timing).filter((player) => !facts.nightDeaths(timing).has(player));
      const offer = choose(game, { rule: "Barber:demon", actor: key, timing, active: trigger, count: 1 }, actors);
      for (const [actor, selectedActor] of offer.choices) {
        const demonBefore = game.anyOf(
          game.rolesOfType("demon").map((role) => game.characterBefore(actor, role, timing)),
        );
        game.addImplication(selectedActor, demonBefore);
        const swapping = game.newBool();
        game.addImplication(swapping, selectedActor);
        const targets = choose(
          game,
          { rule: "Barber:players", actor, timing, active: swapping, count: 2, ability: "Barber" },
          doc.players,
        );
        for (const [player, selected] of targets.choices) {
          if (player === actor) continue;
          for (const role of game.rolesOfType("demon"))
            game.addImplication(selected, game.characterBefore(player, role, timing).not());
        }
        for (const [player, selected] of targets.choices) {
          for (const [other, otherSelected] of targets.choices) {
            if (player === other) continue;
            for (const character of doc.script) {
              const active = game.allOf([selected, otherSelected, game.characterBefore(other, character, timing)]);
              game.changes.push({ player, character, timing, active, rule: "Barber" });
            }
          }
        }
      }
    }
  }
}
