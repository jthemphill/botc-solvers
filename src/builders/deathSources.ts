import { abilityUsedBefore, hasAbilityAt } from "../model/abilities";
import type { Bool, Game } from "../model/game";
import { soberAndHealthy, soberAndHealthyBeforeOwn } from "../model/health";
import { nightActionOrder } from "../model/nightOrder";
import { registersAsRole } from "../model/registration";
import { followingNight, night, type Timing } from "../model/timing";
import { compile } from "../dsl/compile";
import { isTimelineDeathEvent, type TimelineEventDoc } from "../schema/puzzleDoc";
import { working } from "./claimContext";
import { constrainDemonKillVictim, demonKillSources } from "./demonKill";
import type { BuildDoc, GodfatherChoice, PukkaKills, ShabalothChoice } from "./doc";
import type { GoonRule } from "./goon";
import type { DeathSource } from "./nightDeaths";
import { deathProtectionAt, healthyHolder } from "./protection";

export type SourceContext = {
  readonly pukka: PukkaKills;
  readonly godfather: readonly GodfatherChoice[];
  readonly shabaloth: readonly ShabalothChoice[];
  readonly goon: GoonRule;
};

/** A Demon that a Pit-Hag makes lets the Storyteller choose the deaths of the night. */
function pitHag(game: Game, timing: Timing): DeathSource[] {
  const available = game.anyOf(game.sources(["pitHagDemon", timing]));
  return [{ available, order: Infinity, most: game.players.length, optional: true }];
}

/** The player that the Pukka poisoned before dies when the Pukka chooses again. */
function pukka(game: Game, timing: Timing, kills: PukkaKills): DeathSource[] {
  return [...(kills.get(timing) ?? [])].map(([player, available]) => ({
    available,
    order: nightActionOrder("Pukka"),
    players: [player],
    demon: { name: `pukka_kills_${player}`, roles: [] },
    onKill: (victim: string, kill: Bool): void => {
      constrainDemonKillVictim(game, victim, timing, kill);
    },
  }));
}

/** A living player with a claim can be the Assassin. The Assassin kills one time. Protection does not stop the kill. */
function assassin(game: Game, doc: BuildDoc, timing: Timing, goon: GoonRule): DeathSource[] {
  if (!game.has("Assassin")) return [];
  const actors = doc.facts.livingAt(timing).filter((actor) => doc.claims.some((claim) => claim.name === actor));
  return actors.map((actor) => {
    const [target] = doc.claims.flatMap((claim) =>
      claim.type === "Assassin" && claim.name === actor && claim.timing === timing ? (claim.target ?? []) : [],
    );
    // An Assassin that chooses the Goon first is drunk.
    const sober = soberAndHealthyBeforeOwn(game, actor, timing, {
      kind: "drunk",
      sources: goon.inPlay ? [goon.firstChoiceBy(actor, timing)] : [],
    });
    const available = game.allOf([
      hasAbilityAt(game, actor, "Assassin", timing),
      sober,
      abilityUsedBefore(game, actor, "Assassin", timing).not(),
    ]);
    if (target !== undefined && !doc.facts.nightDeaths(timing).has(target)) game.addFalse(available);
    // The Assassin can keep the ability for a later night. Thus the action can select no player.
    const victims = new Map<string, Bool>();
    const action = { rule: "Assassin:target", actor, timing, active: available, count: 1, minCount: 0 };
    game.registerChoiceAction({ ...action, choices: victims, ability: "Assassin" });
    return {
      available,
      order: nightActionOrder("Assassin"),
      players: target === undefined ? undefined : [target],
      optional: target === undefined,
      ignoresProtection: true,
      onKill: (victim: string, kill: Bool): void => {
        // The claim rule records the use of a claimed kill.
        if (target === undefined)
          game.addAbilityEvent({ kind: "use", player: actor, role: "Assassin", timing, active: kill });
        victims.set(victim, kill);
      },
    };
  });
}

function godfather(timing: Timing, choices: readonly GodfatherChoice[]): DeathSource[] {
  return choices
    .filter((choice) => choice.timing === timing)
    .flatMap((choice) =>
      [...choice.targets].map(([target, available]) => ({
        available,
        order: nightActionOrder("Godfather"),
        players: [target],
        optional: true,
      })),
    );
}

type GrandmotherClaim = Extract<BuildDoc["claims"][number], { readonly type: "Grandmother" }>;

function grandmothers(doc: BuildDoc): (GrandmotherClaim & { readonly grandchild: string })[] {
  return doc.claims.flatMap((claim) =>
    claim.type === "Grandmother" && claim.grandchild !== undefined ? [{ ...claim, grandchild: claim.grandchild }] : [],
  );
}

/** A sober and healthy Grandmother dies when the Demon kills the grandchild. */
function grandmother(game: Game, doc: BuildDoc, event: TimelineEventDoc): DeathSource[] {
  return grandmothers(doc)
    .filter((claim) => event.players.includes(claim.grandchild) && event.players.includes(claim.name))
    .map((claim) => ({
      available: working(game, claim, event.timing),
      order: nightActionOrder("Godfather") + 1,
      players: [claim.name],
      afterDemonKillOf: claim.grandchild,
    }));
}

/** A Grandmother that is not in the death report did not lose the grandchild to the Demon. */
export function applyGrandmotherSurvival(
  game: Game,
  doc: BuildDoc,
  event: TimelineEventDoc,
  demonKillOf: (player: string) => Bool,
): void {
  for (const claim of grandmothers(doc))
    if (!event.players.includes(claim.name))
      game.addFalse(game.allOf([working(game, claim, event.timing), demonKillOf(claim.grandchild)]));
}

/** A true statement of a sober and healthy Gossip kills a player in the next night. */
function gossip(game: Game, doc: BuildDoc, timing: Timing): DeathSource[] {
  return doc.claims.flatMap((claim) => {
    if (claim.type !== "Gossip") return [];
    return (claim.statements ?? []).flatMap((statement) => {
      if (statement.timing === undefined || followingNight(statement.timing) !== timing) return [];
      const available = game.allOf([
        hasAbilityAt(game, claim.name, "Gossip", statement.timing),
        working(game, claim, timing),
        compile(statement.expression, game, statement.timing),
      ]);
      return [{ available, order: nightActionOrder("Gossip"), actor: claim.name }];
    });
  });
}

/** A sober and healthy Tinker can die at any time. */
function tinker(game: Game, timing: Timing): DeathSource[] {
  const onKill = (victim: string, kill: Bool): void => {
    game.addImplication(kill, healthyHolder(game, victim, "Tinker", timing));
  };
  return [{ available: game.roleInPlay("Tinker"), order: nightActionOrder("Tinker"), optional: true, onKill }];
}

/** A dead Moonchild chooses a player. A good chosen player dies in the next night. */
function moonchild(game: Game, doc: BuildDoc, timing: Timing): DeathSource[] {
  return doc.claims.flatMap((claim) => {
    if (claim.type !== "Moonchild" || claim.chosen === undefined || claim.timing === undefined) return [];
    const { name, chosen, timing: chosenAt } = claim;
    const died =
      doc.facts.deadBefore(chosenAt).has(name) ||
      (doc.timeline ?? []).some(
        (event) => event.timing === chosenAt && isTimelineDeathEvent(event) && event.players.includes(name),
      );
    if (followingNight(chosenAt) !== timing || !died || !doc.facts.livingAt(chosenAt).includes(chosen)) return [];
    const available = game.allOf([
      game.actualIs(name, "Moonchild"),
      soberAndHealthy(game, name, timing),
      game.isGoodAt(chosen, chosenAt),
    ]);
    if (doc.facts.nightDeaths(timing).has(chosen))
      return [{ available, order: nightActionOrder("Moonchild"), players: [chosen] }];
    // A chosen player that is not in the death report has protection.
    game.addImplication(available, deathProtectionAt(game, doc, chosen, timing));
    return [];
  });
}

/** A sober and healthy Acrobat dies when the chosen player is drunk or poisoned. */
function acrobat(game: Game, doc: BuildDoc, timing: Timing): DeathSource[] {
  return doc.claims.flatMap((claim) => {
    if (claim.type !== "Acrobat") return [];
    return (claim.choices ?? [])
      .filter((choice) => choice.died && choice.timing === timing)
      .map((choice) => ({
        available: game.allOf([working(game, claim, timing), soberAndHealthy(game, choice.player, timing).not()]),
        order: nightActionOrder("Gossip") + 1,
        players: [claim.name],
        afterInfo: true,
      }));
  });
}

/** A sober and healthy Gambler dies when the guess is wrong. */
function gambler(game: Game, doc: BuildDoc, timing: Timing): DeathSource[] {
  return doc.claims.flatMap((claim) => {
    if (claim.type !== "Gambler") return [];
    return (claim.guesses ?? [])
      .filter((guess) => guess.timing === timing)
      .map((guess) => ({
        available: game.allOf([
          working(game, claim, timing),
          registersAsRole(game, guess.player, guess.role, night(1)).not(),
        ]),
        order: nightActionOrder("Gambler"),
        players: [claim.name],
        afterInfo: true,
      }));
  });
}

/** Returns each cause of death in the night of the event. */
export function nightDeathSources(
  game: Game,
  doc: BuildDoc,
  event: TimelineEventDoc,
  context: SourceContext & { readonly poCharged: Bool },
): DeathSource[] {
  const { timing } = event;
  return [
    ...pitHag(game, timing),
    ...demonKillSources(game, doc, event, context),
    ...pukka(game, timing, context.pukka),
    ...assassin(game, doc, timing, context.goon),
    ...godfather(timing, context.godfather),
    ...grandmother(game, doc, event),
    ...gossip(game, doc, timing),
    ...tinker(game, timing),
    ...moonchild(game, doc, timing),
    ...acrobat(game, doc, timing),
    ...gambler(game, doc, timing),
  ];
}
