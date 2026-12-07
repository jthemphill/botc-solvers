import { hasAbilityAt } from "../model/abilities";
import type { CharacterName } from "../model/characters";
import type { Bool, Game } from "../model/game";
import { soberAndHealthy } from "../model/health";
import { registersAsAlignment, registersAsEvil } from "../model/registration";
import {
  day,
  healthTimingForDayAbility,
  night,
  phaseOf,
  previousNight,
  timingOrder,
  type Timing,
} from "../model/timing";
import type { TimelineEventDoc, TimelineEventType } from "../schema/puzzleDoc";
import { livingScarletWomanCanCatchDemonDeath } from "./demonPath";
import {
  healthyRoleAliveAt,
  roleAtBeforeEvent,
  timelineEventPlayerKey,
  type BuildDoc,
  type NightDeathTimingContext,
} from "./doc";
import { deathProtectionAt, executionSurvivalAt, healthyHolder, registerFoolExecutionProtection } from "./protection";

type EventRule = (game: Game, doc: BuildDoc, event: TimelineEventDoc) => void;

/** A player that survives an execution has protection. */
const survivesExecution: EventRule = (game, doc, { players, timing }) => {
  for (const player of players) {
    const fool = registerFoolExecutionProtection(game, doc, player, timing);
    game.addTruth(executionSurvivalAt(game, doc, player, timing, fool));
  }
};

/** A player that dies in the day has no protection from death. */
const noProtection: EventRule = (game, doc, { players, timing }) => {
  for (const player of players) game.addFalse(deathProtectionAt(game, doc, player, timing));
};

/** The Doomsayer caller and the dead player register with the same alignment. */
const doomsayerCall: EventRule = (game, _doc, { caller, players }) => {
  if (caller === undefined) return;
  for (const player of players)
    game.addTruth(
      game.anyOf([
        game.allOf([
          registersAsAlignment(game, caller, "good", night(1)),
          registersAsAlignment(game, player, "good", night(1)),
        ]),
        game.allOf([registersAsEvil(game, caller, night(1)), registersAsEvil(game, player, night(1))]),
      ]),
    );
};

/** A living Witch that was sober and healthy in the night cursed the caller. */
const witchCurse: EventRule = (game, doc, event) => {
  if (event.caller === undefined || !game.has("Witch") || event.sourceActedBeforeDeath === true) return;
  const cursedAt = healthTimingForDayAbility(event.timing);
  const witches = doc.facts
    .livingAt(event.timing)
    .map((player) =>
      game.allOf([
        hasAbilityAt(game, player, "Witch", cursedAt),
        roleAtBeforeEvent(game, doc, player, "Witch", event),
        soberAndHealthy(game, player, cursedAt),
      ]),
    );
  game.addTruth(game.anyOf(witches));
};

/** The nomination of a sober and healthy Golem kills the player. */
const golemNomination: EventRule = (game, _doc, { caller, timing }) => {
  if (caller !== undefined && game.has("Golem")) game.addTruth(healthyHolder(game, caller, "Golem", timing));
};

/** A sober and healthy Tinker can die at any time. */
const tinkerDeath: EventRule = (game, _doc, { players, timing }) => {
  for (const player of players) game.addTruth(healthyHolder(game, player, "Tinker", timing));
};

/** The game continues. Thus a Scarlet Woman becomes the Demon when this death kills the Demon. */
const scarletWomanCatchesDemon: EventRule = (game, doc, event) => {
  const catches = livingScarletWomanCanCatchDemonDeath(game, doc, event);
  for (const player of event.players)
    for (const demon of demonsThatEndTheGame(game, "Legion"))
      game.addImplication(game.actualIs(player, demon), catches);
};

/** The game continues after the execution. Thus the player is not the Saint, the Hermit, or the Demon. */
const execution: EventRule = (game, doc, event) => {
  for (const role of ["Saint", "Hermit"] as const) for (const player of event.players) game.fixNotActual(player, role);
  // A Mastermind can continue the game after the Demon dies.
  const mastermind = game.has("Mastermind") && doc.setup !== "none" && doc.setup !== "atheist";
  if (!mastermind) notDemonBefore(game, doc, event, "Legion");
};

/** The game continues after the death. A Riot nomination can kill a Riot. */
const nominationDeath: EventRule = (game, doc, event) => {
  if (!game.has("Riot")) notDemonBefore(game, doc, event);
};

/** Returns the Demons whose death ends the game. A dead Zombuul can stay in play. */
function demonsThatEndTheGame(game: Game, ...excluded: readonly CharacterName[]): CharacterName[] {
  return game.rolesOfType("demon").filter((demon) => demon !== "Zombuul" && !excluded.includes(demon));
}

function notDemonBefore(
  game: Game,
  doc: BuildDoc,
  event: TimelineEventDoc,
  ...excluded: readonly CharacterName[]
): void {
  for (const player of event.players)
    for (const demon of demonsThatEndTheGame(game, ...excluded))
      game.addFalse(roleAtBeforeEvent(game, doc, player, demon, event));
}

/** The rules of each event type. The night death sources have the rules of a death in the night. */
const EVENT_RULES: Readonly<Record<TimelineEventType, readonly EventRule[]>> = {
  survivedExecution: [survivesExecution],
  resurrection: [],
  nightDeath: [],
  nominationDeath: [noProtection, golemNomination, nominationDeath],
  witchCurse: [noProtection, witchCurse, scarletWomanCatchesDemon],
  slayerShot: [noProtection, scarletWomanCatchesDemon],
  execution: [noProtection, execution],
  tinkerDeath: [noProtection, tinkerDeath],
  doomsayerDeath: [noProtection, doomsayerCall],
};

export function applyTimelineConstraints(game: Game, doc: BuildDoc): void {
  for (const event of doc.timeline ?? []) for (const rule of EVENT_RULES[event.type]) rule(game, doc, event);
}

type ProfessorAction = {
  readonly claimant: string;
  readonly target: string;
  readonly timing: Timing;
  readonly active: Bool;
};

/** A Professor claim with a target is one use of the ability. The living Professor chooses a dead player. */
function professorActions(game: Game, doc: BuildDoc): ProfessorAction[] {
  return doc.claims.flatMap((claim) => {
    if (claim.type !== "Professor" || claim.target === undefined || claim.target === "") return [];
    const timing = claim.timing ?? night(2);
    const active = hasAbilityAt(game, claim.name, "Professor", timing);
    const legal =
      phaseOf(timing).phase === "night" &&
      timing !== night(1) &&
      doc.facts.livingAt(timing).includes(claim.name) &&
      doc.facts.deadBefore(timing).has(claim.target);
    if (!legal) game.addFalse(active);
    game.addAbilityEvent({ kind: "use", player: claim.name, role: "Professor", timing, active });
    return [{ claimant: claim.name, target: claim.target, timing, active }];
  });
}

/**
 * Is true when a sober and healthy Shabaloth can return the player.
 * The Shabaloth chose the player in the night before: the player died from the choice or was dead.
 */
function shabalothReturns(
  game: Game,
  doc: BuildDoc,
  deaths: NightDeathTimingContext,
  { timing, player }: { readonly timing: Timing; readonly player: string },
): Bool {
  const chosenAt = previousNight(timing);
  if (!game.has("Shabaloth") || chosenAt === undefined) return game.constantBool(false);
  const death = (doc.timeline ?? []).findIndex(
    (event) => event.type === "nightDeath" && event.timing === chosenAt && event.players.includes(player),
  );
  const killed = deaths.demonKillAssignmentsByEventPlayer.get(timelineEventPlayerKey(death, player));
  const wasDead = game.constantBool(doc.facts.deadBefore(chosenAt).has(player));
  return game.allOf([
    healthyRoleAliveAt(game, doc, "Shabaloth", timing),
    game.anyOf([...(killed === undefined ? [] : [killed]), wasDead]),
  ]);
}

/** A dead player returns to life by a sober and healthy Professor or by a Shabaloth. One Professor acts. */
export function applyResurrectionConstraints(game: Game, doc: BuildDoc, deaths: NightDeathTimingContext): void {
  const professors = professorActions(game, doc);
  const resurrections = (doc.timeline ?? []).filter((event) => event.type === "resurrection");
  for (const { timing, players } of resurrections)
    for (const player of players) {
      const byProfessor = professors
        .filter((action) => action.timing === timing && action.target === player)
        .map((action) =>
          game.allOf([
            action.active,
            soberAndHealthy(game, action.claimant, timing),
            game.hasCharacterType(player, "townsfolk"),
          ]),
        );
      const sources = [...byProfessor, shabalothReturns(game, doc, deaths, { timing, player })];
      game.addTruth(doc.facts.deadBefore(timing).has(player) ? game.anyOf(sources) : game.constantBool(false));
    }
  game.addAtMost(
    professors.map((action) => action.active),
    1,
  );
}

/** From day 3, each player that started as a Minion is a Riot. */
export function applyRiotTransformations(game: Game, doc: BuildDoc): void {
  const minions = game.rolesOfType("minion");
  if (!game.has("Riot") || minions.length === 0) return;
  for (const timing of doc.facts.timings.filter((candidate) => timingOrder(candidate) >= timingOrder(day(3))))
    for (const player of game.players) {
      game.replaceCharacter(player, "Riot", timing, game.hasCharacterType(player, "minion"));
      for (const role of minions)
        game.addAbilityEvent({ kind: "remove", player, role, timing, active: game.actualIs(player, role) });
    }
}
