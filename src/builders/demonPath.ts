import { hasAbilityAt } from "../model/abilities";
import type { CharacterName, CharacterType } from "../model/characters";
import type { Bool, Game } from "../model/game";
import { soberAndHealthy } from "../model/health";
import { day, healthTimingForDayAbility, night, phaseOf, timingOrder } from "../model/timing";
import { isTimelineDeathEvent, type TimelineEventDoc } from "../schema/puzzleDoc";
import { characterTypeBeforeEvent, roleAtBeforeEvent, type BuildDoc } from "./doc";
import { deathEventOrder } from "./timeline";

/** Returns the players that are alive after the deaths of the event. */
function livingAfter(doc: BuildDoc, event: TimelineEventDoc): readonly string[] {
  return doc.facts.livingAt(event.timing).filter((player) => !event.players.includes(player));
}

/** Is true when a living Scarlet Woman becomes the Demon. Five or more players must be alive. */
export function scarletWomanCatches(game: Game, doc: BuildDoc, event: TimelineEventDoc): Bool {
  if (doc.facts.livingAt(event.timing).length < 5) return game.constantBool(false);
  const candidates = livingAfter(doc, event);
  return game.anyOf(candidates.map((player) => roleAtBeforeEvent(game, doc, player, "Scarlet Woman", event)));
}

/** Is true when the death of a Zombuul at the event is a real death. A sober and healthy Zombuul dies one time first. */
function zombuulDies(game: Game, doc: BuildDoc, player: string, event: TimelineEventDoc): Bool {
  const diedBefore = (doc.timeline ?? []).some(
    (earlier) =>
      isTimelineDeathEvent(earlier) &&
      earlier.players.includes(player) &&
      deathEventOrder(earlier) < deathEventOrder(event),
  );
  if (diedBefore) return game.constantBool(true);
  return soberAndHealthy(game, player, healthTimingForDayAbility(event.timing)).not();
}

/**
 * A sober and healthy Mastermind gives one more day after the execution of the Demon.
 * Returns one value for each execution that can be the start of that day.
 */
function mastermindExtraDays(game: Game, doc: BuildDoc): Bool[] {
  if (!game.has("Mastermind")) return [];
  const last = timingOrder(doc.facts.timings.at(-1) ?? night(1));
  return (doc.timeline ?? []).flatMap((event) => {
    const { phase, round } = phaseOf(event.timing);
    const laterExecution = (doc.timeline ?? []).some(
      (later) =>
        (later.type === "execution" || later.type === "survivedExecution") &&
        deathEventOrder(later) > deathEventOrder(event),
    );
    const inRange = timingOrder(event.timing) <= last && last <= timingOrder(day(round + 1));
    if (event.type !== "execution" || phase !== "day" || !inRange || laterExecution) return [];
    const demonDies = event.players.flatMap((player) =>
      game.rolesOfType("demon").map((role) => {
        const dies = role === "Zombuul" ? [zombuulDies(game, doc, player, event)] : [];
        return game.allOf([roleAtBeforeEvent(game, doc, player, role, event), ...dies]);
      }),
    );
    const mastermind = livingAfter(doc, event).map((player) =>
      game.allOf([
        roleAtBeforeEvent(game, doc, player, "Mastermind", event),
        soberAndHealthy(game, player, healthTimingForDayAbility(event.timing)),
      ]),
    );
    const catches = scarletWomanCatches(game, doc, event);
    return [game.allOf([game.anyOf(demonDies), catches.not(), game.anyOf(mastermind)])];
  });
}

/** Returns one value for each dead player that can be a Zombuul with one death. That Zombuul is alive. */
function zombuulsThatLookDead(game: Game, doc: BuildDoc, dead: readonly string[]): Bool[] {
  if (!game.has("Zombuul")) return [];
  return dead.flatMap((player) => {
    const deaths = (doc.timeline ?? []).filter(
      (event) => isTimelineDeathEvent(event) && event.players.includes(player),
    );
    const [death] = deaths;
    if (death === undefined || deaths.length !== 1) return [];
    return [
      game.allOf([
        roleAtBeforeEvent(game, doc, player, "Zombuul", death),
        soberAndHealthy(game, player, healthTimingForDayAbility(death.timing)),
      ]),
    ];
  });
}

/** The game continues. Thus a Demon is alive at the last phase, or a character can continue the game. */
export function applyFinalDemonPathConstraint(game: Game, doc: BuildDoc): void {
  const demons = game.rolesOfType("demon");
  if (doc.setup === "atheist" || (doc.timeline ?? []).length === 0 || demons.length === 0) return;
  const living = doc.facts.finalLiving;
  const dead = game.players.filter((player) => !living.includes(player));
  const last = doc.facts.timings.at(-1);
  const some = (players: readonly string[], holds: (player: string) => Bool): Bool => game.anyOf(players.map(holds));
  game.addTruth(
    game.anyOf([
      ...demons.map((role) => some(living, (player) => hasAbilityAt(game, player, role, last))),
      ...zombuulsThatLookDead(game, doc, dead),
      // A living Scarlet Woman can be the Demon after a dead Demon.
      game.allOf([
        some(dead, (player) => game.hasCharacterType(player, "demon")),
        some(living, (player) => game.actualIs(player, "Scarlet Woman")),
      ]),
      // A living Outsider can be the Fang Gu after a dead Fang Gu.
      game.allOf([
        some(dead, (player) => game.actualIs(player, "Fang Gu")),
        some(living, (player) => game.hasCharacterType(player, "outsider")),
      ]),
      ...mastermindExtraDays(game, doc),
    ]),
  );
}

type Pass = {
  readonly from: string;
  readonly role: CharacterName;
  /** Is true when the character passes to a different player. */
  readonly passes: Bool;
  readonly eligible: (candidate: string) => Bool;
};

/** One eligible living player gets the character of the dead player from the time of the event. */
function passCharacter(
  game: Game,
  doc: BuildDoc,
  event: TimelineEventDoc,
  { from, role, passes, eligible }: Pass,
): void {
  const successors = livingAfter(doc, event).map((player) => {
    const value = game.newBool();
    game.addImplication(value, passes);
    game.addImplication(value, eligible(player));
    return { player, value };
  });
  game.addExactly(
    successors.map(({ value }) => value),
    1,
    passes,
  );
  for (const timing of doc.facts.timings.filter((later) => timingOrder(later) >= timingOrder(event.timing))) {
    game.addAbilityEvent({ kind: "remove", player: from, role, timing, active: passes });
    for (const { player, value } of successors) game.replaceCharacter(player, role, timing, value);
  }
}

/** A Demon that dies from its own kill passes its character to a living player of this type. */
const HEIRS = { Imp: "minion", "Fang Gu": "outsider" } as const satisfies Partial<Record<CharacterName, CharacterType>>;

/** These Demons do not pass to a Scarlet Woman. */
const NOT_CAUGHT: readonly CharacterName[] = ["Zombuul", "Legion", "Riot"];

type Death = {
  readonly player: string;
  /** Is true when the cause kills the player. */
  readonly value: Bool;
  /** The Demon characters that use the cause. */
  readonly killers: readonly CharacterName[];
};

/**
 * Applies the death of a player that can be the Demon. The game continues. Thus a living player becomes the Demon.
 * An Imp or a Fang Gu that dies from its own kill passes its character. A Scarlet Woman catches a different death.
 */
export function applyDemonDeath(game: Game, doc: BuildDoc, event: TimelineEventDoc, death: Death): void {
  const { player, value, killers } = death;
  const was = (role: CharacterName): Bool => game.allOf([value, roleAtBeforeEvent(game, doc, player, role, event)]);
  const catches = scarletWomanCatches(game, doc, event);
  const own: readonly CharacterName[] = (["Imp", "Fang Gu"] as const).filter((role) => killers.includes(role));
  for (const role of ["Imp", "Fang Gu"] as const) {
    const heir = (candidate: string): Bool => characterTypeBeforeEvent(game, doc, candidate, HEIRS[role], event);
    if (own.includes(role)) passCharacter(game, doc, event, { from: player, role, passes: was(role), eligible: heir });
    else game.addImplication(was(role), catches);
  }
  if (!game.has("Scarlet Woman") || doc.facts.livingAt(event.timing).length < 5) return;
  const scarletWoman = (candidate: string): Bool => roleAtBeforeEvent(game, doc, candidate, "Scarlet Woman", event);
  for (const role of game.rolesOfType("demon").filter((demon) => ![...NOT_CAUGHT, ...own].includes(demon)))
    passCharacter(game, doc, event, {
      from: player,
      role,
      passes: game.allOf([was(role), catches]),
      eligible: scarletWoman,
    });
}

/**
 * Is true when a living Demon with one of the characters can act before the event.
 * A Minion can be the Imp after a dead Imp. A Scarlet Woman can be the Demon after a dead Demon.
 */
export function livingDemonBefore(
  game: Game,
  doc: BuildDoc,
  event: TimelineEventDoc,
  demons: readonly CharacterName[],
  eligible: (player: string) => Bool,
): Bool {
  const living = doc.facts.livingAt(event.timing);
  const dead = game.players.filter((player) => !living.includes(player));
  const livingWith = (holds: (player: string) => Bool): Bool =>
    game.anyOf(living.map((player) => game.allOf([holds(player), eligible(player)])));
  const deadWith = (roles: readonly CharacterName[]): Bool =>
    game.anyOf(dead.flatMap((player) => roles.map((role) => game.actualIs(player, role))));
  return game.anyOf([
    ...demons.map((role) => livingWith((player) => roleAtBeforeEvent(game, doc, player, role, event))),
    game.allOf([
      deadWith(demons.filter((role) => role === "Imp")),
      livingWith((player) => characterTypeBeforeEvent(game, doc, player, "minion", event)),
    ]),
    game.allOf([
      deadWith(demons.filter((role) => role !== "Imp")),
      livingWith((player) => roleAtBeforeEvent(game, doc, player, "Scarlet Woman", event)),
    ]),
  ]);
}

/** Is true when a Fang Gu died in a night before the event. That Fang Gu passed its character to an Outsider. */
export function fangGuJumpedBefore(game: Game, doc: BuildDoc, event: TimelineEventDoc): Bool {
  const earlier = (doc.timeline ?? []).filter(
    (death) => death.type === "nightDeath" && deathEventOrder(death) < deathEventOrder(event),
  );
  return game.anyOf(
    earlier.flatMap((death) => death.players.map((player) => roleAtBeforeEvent(game, doc, player, "Fang Gu", death))),
  );
}
