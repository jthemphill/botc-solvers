import { hasAbilityAt, registerConditionalWake } from "../model/abilities";
import { choose, constrainSelection, select } from "../model/actions";
import type { CharacterName } from "../model/characters";
import type { Bool, Game } from "../model/game";
import { soberAndHealthy } from "../model/health";
import { night, previousDayForNight, type Timing } from "../model/timing";
import { isTimelineDeathEvent } from "../schema/puzzleDoc";
import { demonKillBlockedAt, nobodyDiedDuringPreviousDay } from "./demonKill";
import type { BuildDoc, GodfatherChoice, ShabalothChoice } from "./doc";
import type { Kill, NightDeaths } from "./nightDeaths";
import { deathProtectionAt } from "./protection";

/** Returns the player that a claim of the actor reports as its choice on this night. */
function declaredTarget(
  doc: BuildDoc,
  type: "Godfather" | "Devil's Advocate",
  actor: string,
  timing: Timing,
): string | undefined {
  return doc.claims
    .flatMap((claim) => (claim.type === type && claim.name === actor ? (claim.choices ?? []) : []))
    .find((choice) => choice.timing === timing)?.player;
}

/** A reported choice gives the selection of an active actor. */
function fixSelection(
  game: Game,
  targets: ReadonlyMap<string, Bool>,
  declared: string | undefined,
  active: Bool,
): void {
  if (declared === undefined) return;
  for (const [target, selected] of targets) {
    if (target === declared) game.addImplication(active, selected);
    else game.addFalse(selected);
  }
}

/** Is true when an Outsider died in this phase. */
function outsiderDiedDuring(game: Game, doc: BuildDoc, timing: Timing): Bool {
  return game.anyOf(
    (doc.timeline ?? [])
      .filter((event) => event.timing === timing && isTimelineDeathEvent(event))
      .flatMap((event) => event.players.map((player) => game.hasCharacterType(player, "outsider"))),
  );
}

/** The Godfather chooses one living player in the night after the death of an Outsider. */
function godfatherChoice(
  game: Game,
  doc: BuildDoc,
  actor: string,
  timing: Timing,
  outsiderDied: Bool,
): GodfatherChoice {
  const living = doc.facts.livingAt(timing);
  const chooses = game.allOf([hasAbilityAt(game, actor, "Godfather", timing), outsiderDied]);
  const active = game.allOf([chooses, soberAndHealthy(game, actor, timing)]);
  const declared = declaredTarget(doc, "Godfather", actor, timing);
  const selection = choose(
    game,
    { rule: "Godfather:targets", actor, timing, active: chooses, count: 1, ability: "Godfather" },
    living,
  );
  fixSelection(game, selection.choices, declared, chooses);
  if (declared !== undefined && !living.includes(declared)) game.addFalse(chooses);
  const targets = new Map<string, Bool>();
  for (const [target, selected] of selection.choices) {
    const kills = game.allOf([active, selected]);
    targets.set(target, kills);
    // A chosen player that is not in the death report has protection.
    if (!doc.facts.nightDeaths(timing).has(target))
      game.addImplication(kills, deathProtectionAt(game, doc, target, timing));
  }
  return { actor, timing, active, targets };
}

export function applyGodfatherChoices(game: Game, doc: BuildDoc): GodfatherChoice[] {
  if (!game.has("Godfather")) return [];
  return doc.facts.nights.flatMap((timing) => {
    const previousDay = previousDayForNight(timing);
    if (previousDay === undefined) return [];
    const outsiderDied = outsiderDiedDuring(game, doc, previousDay);
    return doc.facts.livingAt(timing).map((actor) => godfatherChoice(game, doc, actor, timing, outsiderDied));
  });
}

/** The Godfather wakes in the night after the death of an Outsider. */
export function applyConditionalWakeSources(game: Game, doc: BuildDoc): void {
  if (!game.has("Godfather")) return;
  for (const timing of doc.facts.timings) {
    const previousDay = previousDayForNight(timing);
    if (previousDay === undefined) continue;
    const outsiderDied = outsiderDiedDuring(game, doc, previousDay);
    for (const player of doc.players) {
      const wakes = game.allOf([hasAbilityAt(game, player, "Godfather", timing), outsiderDied]);
      registerConditionalWake(game, player, "Godfather", timing, wakes);
    }
  }
}

type Selections = ReadonlyMap<string, ReadonlyMap<string, Bool>>;

/** The Devil's Advocate chooses one living player each night. It cannot choose the same player two nights in a row. */
export function registerDevilsAdvocateTargets(game: Game, doc: BuildDoc): void {
  if (!game.has("Devil's Advocate")) return;
  const role = "Devil's Advocate";
  const selectAt = (timing: Timing, prior: Selections): Selections =>
    new Map(
      doc.facts.livingAt(timing).map((actor) => {
        const active = hasAbilityAt(game, actor, role, timing);
        const choices = select(game, doc.facts.livingAt(timing), active, 1);
        fixSelection(game, choices, declaredTarget(doc, role, actor, timing), active);
        game.registerChoiceAction({ rule: `${role}:target`, actor, timing, active, count: 1, choices, ability: role });
        for (const [target, before] of prior.get(actor) ?? [])
          game.addImplication(choices.get(target) ?? game.constantBool(false), before.not());
        return [actor, choices];
      }),
    );
  let prior: Selections = new Map();
  for (const timing of doc.facts.nights) prior = selectAt(timing, prior);
}

/** Makes the target variables of each living player that can be the Shabaloth. */
export function registerShabalothChoices(game: Game, doc: BuildDoc): ShabalothChoice[] {
  if (!game.has("Shabaloth")) return [];
  return doc.facts.nights.flatMap((timing) =>
    doc.facts.livingAt(timing).map((actor): ShabalothChoice => {
      const targets = new Map(doc.players.map((target) => [target, game.newBool()]));
      const holds = hasAbilityAt(game, actor, "Shabaloth", timing);
      for (const selected of targets.values()) game.addImplication(selected, holds);
      return { actor, timing, targets };
    }),
  );
}

/** The Shabaloth chooses two players each night except the first. A chosen living player dies or has protection. */
export function applyShabalothChoiceConstraints(game: Game, doc: BuildDoc, choices: readonly ShabalothChoice[]): void {
  for (const { actor, timing, targets } of choices) {
    const chooses = game.allOf([
      hasAbilityAt(game, actor, "Shabaloth", timing),
      game.constantBool(timing !== night(1)),
      demonKillBlockedAt(game, doc, timing).not(),
    ]);
    const action = { rule: "Shabaloth:targets", actor, timing, count: 2, active: chooses, choices: targets };
    game.registerChoiceAction({ ...action, ability: "Shabaloth" });
    constrainSelection(game, [...targets.values()], 2, chooses);
    const effective = game.allOf([chooses, soberAndHealthy(game, actor, timing)]);
    // Without a death report, the deaths of the night are unknown.
    if (doc.facts.reportedPlayers("nightDeath", timing) === undefined) continue;
    const survivors = doc.facts.livingAt(timing).filter((player) => !doc.facts.nightDeaths(timing).has(player));
    for (const target of survivors) {
      const saved = [deathProtectionAt(game, doc, target, timing), ...game.sources(["pitHagDemon", timing])];
      game.addImplication(game.allOf([effective, targets.get(target) ?? game.constantBool(false)]), game.anyOf(saved));
    }
  }
}

type RoleChoice = {
  readonly role: CharacterName;
  readonly timing: Timing;
  readonly targets: ReadonlyMap<string, Bool>;
  /** Is true when the character makes a choice. The default is true while the character is in play. */
  readonly chooses?: Bool;
};

/** Registers the choice action of each living player that can hold the role. */
export function registerRoleChoices(game: Game, doc: BuildDoc, { role, timing, targets, chooses }: RoleChoice): void {
  for (const actor of doc.facts.livingAt(timing)) {
    const active = game.allOf([hasAbilityAt(game, actor, role, timing), chooses ?? game.roleInPlay(role)]);
    const choices = new Map([...targets].map(([target, selected]) => [target, game.allOf([active, selected])]));
    game.registerChoiceAction({ rule: `${role}:target`, actor, timing, active, count: 1, choices, ability: role });
  }
}

/** These Demons have their own choice actions or make no night choice. */
const DEMONS_WITH_OWN_CHOICE = new Set(["Pukka", "Shabaloth", "Leviathan"]);

/** A drunk or poisoned Demon chooses a player and kills nobody. That choice is made only for a reader. */
function impairedDemonChoices(
  game: Game,
  doc: BuildDoc,
  role: CharacterName,
  actor: string,
  timing: Timing,
): Map<string, Bool> {
  const wakes = [
    demonKillBlockedAt(game, doc, timing).not(),
    ...(role === "Zombuul" ? [nobodyDiedDuringPreviousDay(game, doc, timing)] : []),
  ];
  const impaired = game.allOf([
    hasAbilityAt(game, actor, role, timing),
    ...wakes,
    soberAndHealthy(game, actor, timing).not(),
  ]);
  const targets = new Map(doc.players.filter((player) => player !== actor).map((player) => [player, game.newBool()]));
  for (const chosen of targets.values()) game.addImplication(chosen, impaired);
  game.addAtMost([...targets.values()], 1);
  return targets;
}

type DemonChoice = { readonly role: CharacterName; readonly timing: Timing; readonly kills: readonly Kill[] };

/** Registers the choice of one player that can be the Demon. A Demon kill is a choice of the victim. */
function registerDemonChoice(
  game: Game,
  doc: BuildDoc,
  { role, timing, kills }: DemonChoice,
  actor: string,
): Map<string, Bool> {
  const previous = doc.facts.previousTiming(timing);
  const heldBefore = previous === undefined ? game.actualIs(actor, role) : hasAbilityAt(game, actor, role, previous);
  const choices = new Map<string, Bool>();
  for (const victim of new Set(kills.map((kill) => kill.player))) {
    const killed = kills.filter((kill) => kill.player === victim).map((kill) => kill.value);
    choices.set(victim, game.allOf([game.anyOf(killed), heldBefore]));
  }
  // Two reports of one night give the same name to the same kill.
  const limits = new Map(kills.map(({ source }) => [source.demon?.name, source.most ?? 1]));
  let most = 0;
  for (const limit of limits.values()) most += limit;
  const active = game.anyOf([heldBefore, hasAbilityAt(game, actor, role, timing)]);
  const action = { rule: `${role}:targets`, actor, timing, active, count: Math.max(1, most), minCount: 0, choices };
  game.registerChoiceAction({ ...action, ability: role });
  return choices;
}

/**
 * Registers the night choice of each Demon.
 * The Goon is the only rule that reads unknown choices. Without a Goon, the builder does not make them.
 */
export function registerDemonChoices(
  game: Game,
  doc: BuildDoc,
  deaths: NightDeaths,
  withUnknownChoices: boolean,
): void {
  const never = game.constantBool(false);
  const register = (choice: DemonChoice): void => {
    for (const actor of doc.facts.livingAt(choice.timing)) {
      const choices = registerDemonChoice(game, doc, choice, actor);
      const unknown = withUnknownChoices ? impairedDemonChoices(game, doc, choice.role, actor, choice.timing) : [];
      for (const [player, chosen] of unknown) choices.set(player, game.anyOf([choices.get(player) ?? never, chosen]));
    }
  };
  for (const role of game.rolesOfType("demon").filter((demon) => !DEMONS_WITH_OWN_CHOICE.has(demon)))
    for (const timing of doc.facts.nights.filter((later) => later !== night(1))) {
      const kills = deaths.kills.filter(
        ({ event, source }) => event.timing === timing && source.demon?.roles.includes(role) === true,
      );
      if (kills.length > 0 || withUnknownChoices) register({ role, timing, kills });
    }
}
