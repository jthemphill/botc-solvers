import { hasAbilityAt } from "../model/abilities";
import { select } from "../model/actions";
import { CHARACTERS, type CharacterName, type NightChoice } from "../model/characters";
import type { Bool, Game } from "../model/game";
import { addMapValue } from "../model/keys";
import { nightActionOrder } from "../model/nightOrder";
import { isTiming, night, phaseOf, type Timing } from "../model/timing";
import type { Claim } from "../schema/puzzleDoc";
import { claimRole } from "./claimContext";
import type { BuildDoc } from "./doc";

const PLAYER_FIELDS = new Set(["player", "players", "left", "right", "among", "target"]);
const LIST_FIELDS = new Set(["checks", "choices", "guesses"]);

/** Returns the players that the fields of a claim or of a list entry name. */
function playersIn(entry: object): string[] {
  return Object.entries(entry)
    .flatMap(([field, value]: [string, unknown]) => (PLAYER_FIELDS.has(field) ? [value].flat() : []))
    .filter((value) => typeof value === "string");
}

/**
 * Returns the players that a claim names for each night. The key is the claimant, the character, and the night.
 * A claim names players in its own fields and in its lists of checks, choices, and guesses.
 */
function reportedChoices(claims: readonly Claim[]): ReadonlyMap<string, ReadonlySet<string>> {
  const reports = new Map<string, Set<string>>();
  const add = (claim: Claim, timing: unknown, players: readonly string[]): void => {
    if (typeof timing !== "string" || !isTiming(timing) || phaseOf(timing).phase !== "night") return;
    const key = JSON.stringify([claim.name, claimRole(claim.type), timing]);
    const known = reports.get(key) ?? new Set<string>();
    for (const player of players) known.add(player);
    if (known.size > 0) reports.set(key, known);
  };
  for (const claim of claims) {
    add(claim, claim.timing, playersIn(claim));
    for (const [field, list] of Object.entries(claim)) {
      if (!LIST_FIELDS.has(field) || !Array.isArray(list)) continue;
      list.forEach((entry: { readonly timing?: unknown }, index) => {
        add(claim, entry.timing ?? night(index + 1), playersIn(entry));
      });
    }
  }
  return reports;
}

type ChoiceContext = {
  readonly game: Game;
  readonly doc: BuildDoc;
  readonly reports: ReadonlyMap<string, ReadonlySet<string>>;
  readonly diesBeforeInformation: (player: string, timing: Timing) => Bool;
};

/** Is true when the night order lets the actor use the character at this time. */
function scheduled(ctx: ChoiceContext, role: CharacterName, rule: NightChoice, actor: string, timing: Timing): Bool {
  const { game, doc } = ctx;
  if (rule.nights === "whenKilledAtNight") return game.constantBool(doc.facts.nightDeaths(timing).has(actor));
  // A Demon kill occurs before the actions of the characters that follow the Moonchild in the night order.
  const actsAfterKills = nightActionOrder(role, timing) > nightActionOrder("Moonchild", timing);
  return actsAfterKills ? ctx.diesBeforeInformation(actor, timing).not() : game.constantBool(true);
}

/** Registers the choice of one actor on one night. Returns the value that is true when the actor uses the ability. */
function registerChoice(
  ctx: ChoiceContext,
  role: CharacterName,
  rule: NightChoice,
  actor: string,
  timing: Timing,
): Bool {
  const { game } = ctx;
  const canAct = game.allOf([hasAbilityAt(game, actor, role, timing), scheduled(ctx, role, rule, actor, timing)]);
  const reported = ctx.reports.get(JSON.stringify([actor, role, timing]));
  // A character with one use selects its night. A reported choice is a use.
  const acts = rule.once === true && reported === undefined ? game.newBool() : canAct;
  if (acts !== canAct) game.addImplication(acts, canAct);
  const choices =
    reported === undefined
      ? select(game, game.players, acts, rule.count)
      : new Map([...reported].map((player) => [player, acts]));
  const count = reported === undefined ? rule.count : choices.size;
  game.registerChoiceAction({ rule: `${role}:players`, actor, timing, active: acts, count, choices, ability: role });
  return acts;
}

/**
 * Makes a choice action for each character that has a night choice rule.
 * A reported choice fixes the targets of its night. A night without a report has an unknown choice.
 * Characters with other choice variables register their own choice actions.
 */
export function generateNightChoices(
  game: Game,
  doc: BuildDoc,
  diesBeforeInformation: (player: string, timing: Timing) => Bool,
): void {
  const ctx: ChoiceContext = { game, doc, reports: reportedChoices(doc.claims), diesBeforeInformation };
  for (const role of game.script) {
    const rule = CHARACTERS[role].choice;
    if (rule === undefined) continue;
    const uses = new Map<string, Bool[]>();
    const nights = doc.facts.nights.filter((timing) => rule.nights !== "exceptFirst" || timing !== "night_1");
    for (const timing of nights)
      for (const actor of doc.facts.livingAt(timing))
        addMapValue(uses, actor, registerChoice(ctx, role, rule, actor, timing));
    if (rule.once === true) for (const actorUses of uses.values()) game.addAtMost(actorUses, 1);
  }
}
