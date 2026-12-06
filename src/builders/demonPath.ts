import { hasAbilityAt } from "../model/abilities";
import { soberAndHealthy } from "../model/health";
import { deathEventOrder } from "./timeline";
import { healthTimingForDayAbility, timingOrder } from "../model/timing";
import { CHARACTERS, type CharacterName } from "../model/characters";
import { type Bool, type Game, type Timing } from "../model/game";
import { isTimelineDeathEvent, type PuzzleDoc } from "../schema/puzzleDoc";
import { type BuildDoc, characterTypeBeforeEvent, isMinionBeforeEvent, roleAtBeforeEvent } from "./doc";

export function livingScarletWomanCanCatchDemonDeath(
  game: Game,
  doc: BuildDoc,
  event: NonNullable<PuzzleDoc["timeline"]>[number],
): Bool {
  if (!doc.script.includes("Scarlet Woman")) return game.constantBool(false);
  if (doc.facts.livingAt(event.timing as Timing).length < 5) return game.constantBool(false);
  const candidates = livingPlayersAfterDeathEvent(doc, event);
  return game.anyOf(candidates.map((player) => roleAtBeforeEvent(game, doc, player, "Scarlet Woman", event)));
}

export function livingPlayersAfterDeathEvent(
  doc: BuildDoc,
  event: NonNullable<PuzzleDoc["timeline"]>[number],
): readonly string[] {
  const deadPlayers = doc.facts.deadBefore(event.timing as Timing);
  const dyingPlayers = new Set(event.players);
  return doc.players.filter((player) => !deadPlayers.has(player) && !dyingPlayers.has(player));
}

export function applyFinalDemonPathConstraint(game: Game, doc: BuildDoc): void {
  if (doc.setup === "atheist" || (doc.timeline?.length ?? 0) === 0) return;

  const demonRoles = doc.script.filter((role) => CHARACTERS[role].type === "demon");
  if (demonRoles.length === 0) return;

  const finalLivingPlayers = doc.facts.finalLiving;
  const finalDeadPlayers = doc.players.filter((player) => !finalLivingPlayers.includes(player));
  const finalTiming = doc.facts.timings.at(-1);
  const finalLivingStartingDemon = finalLivingPlayers.flatMap((player) =>
    demonRoles.map((role) =>
      finalTiming === undefined ? game.actualIs(player, role) : hasAbilityAt(game, player, role, finalTiming),
    ),
  );
  const possibleSuccessions: Bool[] = [];

  if (doc.script.includes("Zombuul")) {
    const apparentlyDeadOnce = finalDeadPlayers.flatMap((player): Bool[] => {
      const deaths = (doc.timeline ?? []).filter(
        (event) => isTimelineDeathEvent(event) && event.players.includes(player),
      );
      if (deaths.length !== 1) return [];
      const death = deaths[0] as NonNullable<PuzzleDoc["timeline"]>[number];
      return [
        game.allOf([
          roleAtBeforeEvent(game, doc, player, "Zombuul", death),
          soberAndHealthy(game, player, healthTimingForDayAbility(death.timing as Timing)),
        ]),
      ];
    });
    possibleSuccessions.push(game.anyOf(apparentlyDeadOnce));
  }

  if (doc.script.includes("Scarlet Woman")) {
    const deadDemons = finalDeadPlayers.flatMap((player) => demonRoles.map((role) => game.actualIs(player, role)));
    possibleSuccessions.push(
      game.allOf([
        game.anyOf(deadDemons),
        game.anyOf(finalLivingPlayers.map((player) => game.actualIs(player, "Scarlet Woman"))),
      ]),
    );
  }
  if (doc.script.includes("Fang Gu")) {
    possibleSuccessions.push(
      game.allOf([
        game.anyOf(finalDeadPlayers.map((player) => game.actualIs(player, "Fang Gu"))),
        game.anyOf(finalLivingPlayers.map((player) => game.hasCharacterType(player, "outsider"))),
      ]),
    );
  }
  if (doc.script.includes("Mastermind")) {
    possibleSuccessions.push(...mastermindExtraDayPaths(game, doc, demonRoles, finalTiming));
  }

  game.addTruth(game.anyOf([...finalLivingStartingDemon, ...possibleSuccessions]));
}

export function zombuulDiesForRealAt(
  game: Game,
  doc: BuildDoc,
  player: string,
  event: NonNullable<PuzzleDoc["timeline"]>[number],
): Bool {
  const diedBefore = (doc.timeline ?? []).some(
    (candidate) =>
      isTimelineDeathEvent(candidate) &&
      candidate.players.includes(player) &&
      deathEventOrder(candidate) < deathEventOrder(event),
  );
  if (diedBefore) return game.constantBool(true);
  return game.not(soberAndHealthy(game, player, healthTimingForDayAbility(event.timing as Timing)));
}

export function mastermindExtraDayPaths(
  game: Game,
  doc: BuildDoc,
  demonRoles: readonly CharacterName[],
  finalTiming: Timing | undefined,
): readonly Bool[] {
  if (finalTiming === undefined) return [];
  const finalOrder = timingOrder(finalTiming);
  return (doc.timeline ?? []).flatMap((event): Bool[] => {
    if (event.type !== "execution") return [];
    const timing = event.timing as Timing;
    const match = /^day_(\d+)$/.exec(timing);
    if (match === null) return [];
    const extraDay = `day_${Number(match[1]) + 1}` as Timing;
    if (finalOrder < timingOrder(timing) || finalOrder > timingOrder(extraDay)) return [];
    const laterExecution = (doc.timeline ?? []).some(
      (candidate) =>
        (candidate.type === "execution" || candidate.type === "survivedExecution") &&
        deathEventOrder(candidate) > deathEventOrder(event),
    );
    if (laterExecution) return [];

    const demonDies = game.anyOf(
      event.players.flatMap((player) =>
        demonRoles.map((role) => {
          const actualDemon = roleAtBeforeEvent(game, doc, player, role, event);
          if (role !== "Zombuul") return actualDemon;
          return game.allOf([actualDemon, zombuulDiesForRealAt(game, doc, player, event)]);
        }),
      ),
    );
    const noScarletWomanCatches = game.not(livingScarletWomanCanCatchDemonDeath(game, doc, event));
    const activeMastermind = game.anyOf(
      livingPlayersAfterDeathEvent(doc, event).map((player) =>
        game.allOf([
          roleAtBeforeEvent(game, doc, player, "Mastermind", event),
          soberAndHealthy(game, player, healthTimingForDayAbility(timing)),
        ]),
      ),
    );
    return [game.allOf([demonDies, noScarletWomanCatches, activeMastermind])];
  });
}

export function applyImpStarpass(
  game: Game,
  doc: BuildDoc,
  event: NonNullable<PuzzleDoc["timeline"]>[number],
  deadPlayer: string,
  assignment: Bool,
  roleTimings: readonly Timing[],
): void {
  if (!doc.script.includes("Imp")) return;
  const timing = event.timing as Timing;
  const starpass = game.allOf([assignment, roleAtBeforeEvent(game, doc, deadPlayer, "Imp", event)]);
  const candidates = livingPlayersAfterDeathEvent(doc, event);
  const successors = candidates.map((candidate) => {
    const successor = game.newBool();
    game.addImplication(successor, starpass);
    game.addImplication(successor, isMinionBeforeEvent(game, doc, candidate, event));
    return { player: candidate, value: successor };
  });

  game.addExactly(
    successors.map(({ value }) => value),
    1,
    starpass,
  );
  game.addExactly(
    successors.map(({ value }) => value),
    0,
    starpass.not(),
  );

  const futureTimings = roleTimings.filter((futureTiming) => timingOrder(futureTiming) >= timingOrder(timing));
  for (const futureTiming of futureTimings) {
    game.addAbilityEvent({ kind: "remove", player: deadPlayer, role: "Imp", timing: futureTiming, active: starpass });
    for (const { player, value } of successors) {
      game.replaceCharacter(player, "Imp", futureTiming, value);
    }
  }
}

export function applyFangGuJump(
  game: Game,
  doc: BuildDoc,
  event: NonNullable<PuzzleDoc["timeline"]>[number],
  deadPlayer: string,
  assignment: Bool,
  roleTimings: readonly Timing[],
): void {
  if (!doc.script.includes("Fang Gu")) return;
  const timing = event.timing as Timing;
  const jump = game.allOf([assignment, roleAtBeforeEvent(game, doc, deadPlayer, "Fang Gu", event)]);
  const candidates = livingPlayersAfterDeathEvent(doc, event);
  const successors = candidates.map((candidate) => {
    const successor = game.newBool();
    game.addImplication(successor, jump);
    game.addImplication(successor, characterTypeBeforeEvent(game, doc, candidate, "outsider", event));
    return { player: candidate, value: successor };
  });

  game.addExactly(
    successors.map(({ value }) => value),
    1,
    jump,
  );
  game.addExactly(
    successors.map(({ value }) => value),
    0,
    jump.not(),
  );

  const futureTimings = roleTimings.filter((futureTiming) => timingOrder(futureTiming) >= timingOrder(timing));
  for (const futureTiming of futureTimings) {
    game.addAbilityEvent({ kind: "remove", player: deadPlayer, role: "Fang Gu", timing: futureTiming, active: jump });
    for (const { player, value } of successors) {
      game.replaceCharacter(player, "Fang Gu", futureTiming, value);
    }
  }
}

export function applyScarletWomanCatch(
  game: Game,
  doc: BuildDoc,
  event: NonNullable<PuzzleDoc["timeline"]>[number],
  deadPlayer: string,
  assignment: Bool,
  roleTimings: readonly Timing[],
  options: { readonly excludedRoles?: readonly string[] } = {},
): void {
  if (!doc.script.includes("Scarlet Woman")) return;
  if (doc.facts.livingAt(event.timing as Timing).length < 5) return;
  const timing = event.timing as Timing;
  const demonRoles = doc.script.filter((role) => {
    if (CHARACTERS[role].type !== "demon") return false;
    const name = role;
    return name !== "Zombuul" && name !== "Legion" && name !== "Riot" && !options.excludedRoles?.includes(name);
  });
  if (demonRoles.length === 0) return;

  for (const demonRole of demonRoles) {
    const caught = game.allOf([
      assignment,
      roleAtBeforeEvent(game, doc, deadPlayer, demonRole, event),
      livingScarletWomanCanCatchDemonDeath(game, doc, event),
    ]);
    const candidates = livingPlayersAfterDeathEvent(doc, event);
    const successors = candidates.map((candidate) => {
      const successor = game.newBool();
      game.addImplication(successor, caught);
      game.addImplication(successor, roleAtBeforeEvent(game, doc, candidate, "Scarlet Woman", event));
      return { player: candidate, value: successor };
    });

    game.addExactly(
      successors.map(({ value }) => value),
      1,
      caught,
    );
    game.addExactly(
      successors.map(({ value }) => value),
      0,
      caught.not(),
    );

    const futureTimings = roleTimings.filter((futureTiming) => timingOrder(futureTiming) >= timingOrder(timing));
    for (const futureTiming of futureTimings) {
      game.addAbilityEvent({
        kind: "remove",
        player: deadPlayer,
        role: demonRole,
        timing: futureTiming,
        active: caught,
      });
      for (const { player, value } of successors) {
        game.replaceCharacter(player, demonRole, futureTiming, value);
      }
    }
  }
}

export function livingDemonPathBeforeDeathEvent(
  game: Game,
  doc: BuildDoc,
  event: NonNullable<PuzzleDoc["timeline"]>[number],
  allowedRoles: ReadonlySet<string>,
  eligible: (player: string) => Bool,
): Bool {
  const livingPlayers = doc.facts.livingAt(event.timing as Timing);
  const livingPlayerSet = new Set(livingPlayers);
  const deadPlayers = doc.players.filter((player) => !livingPlayerSet.has(player));
  const demonRoles = doc.script.filter((role) => CHARACTERS[role].type === "demon" && allowedRoles.has(role));
  const healthyLivingDemons = livingPlayers.flatMap((player) =>
    demonRoles.map((role) => game.allOf([roleAtBeforeEvent(game, doc, player, role, event), eligible(player)])),
  );
  const healthySuccessions: Bool[] = [];

  if (demonRoles.some((role) => role === "Imp")) {
    healthySuccessions.push(
      game.allOf([
        game.anyOf(deadPlayers.map((player) => game.actualIs(player, "Imp"))),
        game.anyOf(
          livingPlayers.map((player) => game.allOf([isMinionBeforeEvent(game, doc, player, event), eligible(player)])),
        ),
      ]),
    );
  }

  if (doc.script.includes("Scarlet Woman")) {
    const deadNonImpDemons = deadPlayers.flatMap((player) =>
      demonRoles.filter((role) => role !== "Imp").map((role) => game.actualIs(player, role)),
    );
    healthySuccessions.push(
      game.allOf([
        game.anyOf(deadNonImpDemons),
        game.anyOf(
          livingPlayers.map((player) =>
            game.allOf([roleAtBeforeEvent(game, doc, player, "Scarlet Woman", event), eligible(player)]),
          ),
        ),
      ]),
    );
  }

  return game.anyOf([...healthyLivingDemons, ...healthySuccessions]);
}

export function fangGuJumpedBeforeDeathEvent(
  game: Game,
  doc: BuildDoc,
  event: NonNullable<PuzzleDoc["timeline"]>[number],
): Bool {
  const priorDeaths =
    doc.timeline?.filter(
      (priorEvent) => priorEvent.type === "nightDeath" && deathEventOrder(priorEvent) < deathEventOrder(event),
    ) ?? [];
  return game.anyOf(
    priorDeaths.flatMap((priorEvent) =>
      priorEvent.players.map((player) => roleAtBeforeEvent(game, doc, player, "Fang Gu", priorEvent)),
    ),
  );
}
