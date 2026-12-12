import type { Game } from "../model/game";
import { registersAsCharacterType } from "../model/registration";
import { phaseOf, timingOrder, type Timing } from "../model/timing";
import type { BuildDoc } from "./doc";
import { deathProtectionAt, healthyHolder } from "./protection";

type Nomination = { actor: string; target: string; timing: Timing; results: Set<boolean> };

/** Each nomination has one registration, even if several reports describe it. */
function nominations(doc: BuildDoc): Nomination[] {
  const events = new Map<string, Nomination>();
  function add(actor: string, target: string, timing: Timing, killed?: boolean) {
    const key = JSON.stringify([actor, target, timing]);
    const event = events.get(key) ?? { actor, target, timing, results: new Set<boolean>() };
    if (killed !== undefined) event.results.add(killed);
    events.set(key, event);
  }
  for (const claim of doc.claims)
    if (claim.type === "Golem" && claim.target) add(claim.name, claim.target, claim.timing ?? "day_1", claim.killed);
  for (const event of doc.timeline ?? [])
    if (event.type === "nominationDeath" && event.caller !== undefined)
      for (const target of event.players) add(event.caller, target, event.timing, true);
  return [...events.values()].toSorted((a, b) => timingOrder(a.timing) - timingOrder(b.timing));
}

/** A working Golem can nominate once. A nominee that registers as a Demon survives (Golem oldid=2912). */
export function applyGolemNominations(game: Game, doc: BuildDoc): void {
  if (!game.has("Golem") || doc.setup === "atheist") return;
  const last = new Map<string, Timing>();
  for (const { actor, target, timing, results } of nominations(doc)) {
    const living = doc.facts.livingAt(timing);
    const legal = phaseOf(timing).phase === "day" && living.includes(actor) && last.get(actor) !== timing;
    game.addTruth(game.constantBool(legal));
    const active = healthyHolder(game, actor, "Golem", timing);
    if (last.has(actor)) game.addFalse(active);
    last.set(actor, timing);
    if (!results.size) continue;
    const attack = game.allOf([
      active,
      game.constantBool(living.includes(target)),
      registersAsCharacterType(game, target, "demon", timing).not(),
    ]);
    const killed = game.allOf([attack, deathProtectionAt(game, doc, target, timing, attack).not()]);
    for (const result of results) game.addTruth(result ? killed : killed.not());
  }
}
