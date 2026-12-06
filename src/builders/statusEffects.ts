import { hasAbilityAt } from "../model/abilities";
import {
  addLleechHostChoice,
  addLleechHostPoisoning,
  addPersistentDrunking,
  addPersistentPoisonSource,
  addPoisonerEffect,
  addPuzzlemasterDrunking,
  addRoleDrunking,
  addVillageIdiotDrunking,
  addWidowEffect,
  lleechHost,
  poisonerTargetsAt,
  setRoleActiveAt,
} from "../model/effects";
import { addDrunkSource, soberAndHealthy } from "../model/health";
import { deathEventOrder } from "./timeline";
import { GoonRule } from "./goon";
import { healthTimingForDayAbility, timingOrder } from "../model/timing";
import { CHARACTERS, type CharacterName } from "../model/characters";
import { type Bool, type Game, type Timing } from "../model/game";
import { isTimelineDeathEvent, type PuzzleDoc } from "../schema/puzzleDoc";
import {
  type BuildDoc,
  type NightDeathTimingContext,
  characterTypeBeforeEvent,
  isMinionBeforeEvent,
  roleAliveAt,
  roleAtBeforeEvent,
  timelineEventPlayerKey,
} from "./doc";
import { registerRoleChoices } from "./choices";

export function applyMinstrelSources(game: Game, doc: BuildDoc): void {
  if (!doc.script.includes("Minstrel")) return;
  for (const event of doc.timeline ?? []) {
    if (event.type !== "execution") continue;
    const timing = event.timing as Timing;
    const match = /^day_(\d+)$/.exec(timing);
    if (match === null) continue;
    const round = Number(match[1]);
    const executedMinion = game.anyOf(
      event.players.map((player) => characterTypeBeforeEvent(game, doc, player, "minion", event)),
    );
    for (const minstrel of doc.facts.livingAt(event.timing as Timing)) {
      const active = game.allOf([
        executedMinion,
        roleAtBeforeEvent(game, doc, minstrel, "Minstrel", event),
        soberAndHealthy(game, minstrel, healthTimingForDayAbility(timing)),
      ]);
      const affectedTimings: Timing[] = [timing, `night_${round + 1}` as Timing, `day_${round + 1}` as Timing];
      for (const player of doc.players) {
        if (player !== minstrel) addDrunkSource(game, player, affectedTimings, active);
      }
    }
  }
}

export function applySailorChoiceLegality(game: Game, doc: BuildDoc): void {
  if (!doc.script.includes("Sailor")) return;
  for (const claim of doc.claims) {
    if (claim.type !== "Sailor") continue;
    for (const choice of claim.choices ?? []) {
      const timing = choice.timing as Timing | undefined;
      const legal =
        timing !== undefined &&
        /^night_\d+$/.test(timing) &&
        doc.facts.livingAt(timing).includes(claim.name) &&
        doc.facts.livingAt(timing).includes(choice.player);
      if (timing === undefined) continue;
      game.addImplication(hasAbilityAt(game, claim.name, "Sailor", timing), game.constantBool(legal));
    }
  }
}

export function applyPhilosopherDrunking(game: Game, doc: BuildDoc): void {
  const philosopherClaims = doc.claims.filter(
    (claim): claim is Extract<PuzzleDoc["claims"][number], { readonly type: "Philosopher" }> =>
      claim.type === "Philosopher" && claim.role !== undefined && claim.timing !== undefined,
  );
  const timings = doc.facts.timings;
  for (const claim of philosopherClaims) {
    const { role, timing: choiceTiming } = claim;
    if (role === undefined || choiceTiming === undefined) continue;
    const affectedTimings = timings.filter((timing) => timingOrder(timing) >= timingOrder(choiceTiming));
    if (affectedTimings.length === 0) continue;
    const choiceActive = game.allOf([
      game.actualIs(claim.name, "Philosopher"),
      soberAndHealthy(game, claim.name, choiceTiming),
    ]);

    for (const timing of affectedTimings) {
      const philosopherAlive = game.anyOf(
        doc.players
          .filter((player) => !doc.facts.deadBefore(timing).has(player))
          .map((player) => game.actualIs(player, "Philosopher")),
      );
      addRoleDrunking(game, role, [timing], {
        activeIf: game.allOf([choiceActive, philosopherAlive]),
        excludedPlayers: [claim.name],
      });
    }
  }
}

export function applyPoisonerSources(
  game: Game,
  doc: BuildDoc,
  nightDeathTiming: NightDeathTimingContext,
  goon: GoonRule,
): void {
  if (!doc.script.includes("Poisoner")) return;
  for (const night of doc.facts.nights)
    registerRoleChoices(game, doc, "Poisoner", night, poisonerTargetsAt(game, night));
  const timings = new Set([
    ...game.healthTimings,
    ...doc.facts.nights.flatMap((timing) => [timing, timing.replace("night_", "day_")]),
  ]);
  for (const timing of timings) {
    const poisonerCanAct = roleCanUseAbilityAt(game, doc, "Poisoner", timing as Timing, nightDeathTiming);
    const poisonerDiesBeforeInfo = roleDiesBeforeInfoAt(game, "Poisoner", timing as Timing, nightDeathTiming);
    // A Poisoner that chooses the Goon first is drunk until dusk. A drunk Poisoner does not poison.
    const night = timing.replace("day_", "night_") as Timing;
    const poisonerDrunkByGoon = /^night_\d+$/.test(night)
      ? goon.firstChoiceByRole("Poisoner", night)
      : game.constantBool(false);
    addPoisonerEffect(
      game,
      timing as Timing,
      game.allOf([poisonerCanAct, game.not(poisonerDiesBeforeInfo), game.not(poisonerDrunkByGoon)]),
    );
  }
}

export function applyVigormortisPoisonSources(
  game: Game,
  doc: BuildDoc,
  nightDeathTiming: NightDeathTimingContext,
): void {
  if (!doc.script.includes("Vigormortis")) return;
  if (!(doc.timeline ?? []).some((event) => event.sourceActedBeforeDeath === true)) return;
  for (const [eventIndex, event] of (doc.timeline ?? []).entries()) {
    if (event.type !== "nightDeath") continue;
    for (const deadPlayer of event.players) {
      const demonKill = nightDeathTiming.demonKillAssignmentsByEventPlayer.get(
        timelineEventPlayerKey(eventIndex, deadPlayer),
      );
      if (demonKill === undefined) continue;
      const active = game.allOf([
        demonKill,
        isMinionBeforeEvent(game, doc, deadPlayer, event),
        livingVigormortisPathBeforeDeathEvent(game, doc, event),
      ]);
      const timings = [...game.healthTimings]
        .filter((timing): timing is Timing => /^(night|day)_\d+$/.test(timing))
        .filter((timing) => timingOrder(timing) > timingOrder(event.timing as Timing));
      addPersistentPoisonSource(game, timings, game.neighbors(deadPlayer), active);
    }
  }
}

export function roleCanUseAbilityAt(
  game: Game,
  doc: BuildDoc,
  role: CharacterName,
  timing: Timing,
  nightDeathTiming: NightDeathTimingContext,
): Bool {
  const roleRef = role;
  const activeSources = [roleAliveAt(game, doc, roleRef, timing)];
  if (CHARACTERS[roleRef].type === "minion") {
    activeSources.push(vigormortisKilledMinionRoleBeforeTiming(game, doc, roleRef, timing, nightDeathTiming));
  }
  return game.anyOf(activeSources);
}

export function vigormortisKilledMinionRoleBeforeTiming(
  game: Game,
  doc: BuildDoc,
  role: CharacterName,
  timing: Timing,
  nightDeathTiming: NightDeathTimingContext,
): Bool {
  if (!doc.script.includes("Vigormortis")) {
    return game.constantBool(false);
  }
  const phaseOrder = timingOrder(timing);
  const options = (doc.timeline ?? []).flatMap((event, eventIndex): Bool[] => {
    if (event.type !== "nightDeath" || deathEventOrder(event) >= phaseOrder) return [];
    return event.players.flatMap((player): Bool[] => {
      const demonKill = nightDeathTiming.demonKillAssignmentsByEventPlayer.get(
        timelineEventPlayerKey(eventIndex, player),
      );
      if (demonKill === undefined) return [];
      return [
        game.allOf([
          demonKill,
          roleAtBeforeEvent(game, doc, player, role, event),
          livingVigormortisPathBeforeDeathEvent(game, doc, event),
        ]),
      ];
    });
  });
  return game.anyOf(options);
}

export function livingVigormortisPathBeforeDeathEvent(
  game: Game,
  doc: BuildDoc,
  event: NonNullable<PuzzleDoc["timeline"]>[number],
): Bool {
  if (!doc.script.includes("Vigormortis")) {
    return game.constantBool(false);
  }
  return game.anyOf(
    doc.facts
      .livingAt(event.timing as Timing)
      .map((player) => roleAtBeforeEvent(game, doc, player, "Vigormortis", event)),
  );
}

export function roleDiesBeforeInfoAt(
  game: Game,
  role: CharacterName,
  timing: Timing,
  nightDeathTiming: NightDeathTimingContext,
): Bool {
  const beforeInfoDeaths = nightDeathTiming.beforeInfoDeathsByTiming.get(timing);
  if (beforeInfoDeaths === undefined) return game.constantBool(false);
  return game.anyOf(
    [...beforeInfoDeaths.entries()].map(([player, diesBeforeInfo]) =>
      game.allOf([diesBeforeInfo, hasAbilityAt(game, player, role, timing)]),
    ),
  );
}

export function applyWidowSources(game: Game, doc: BuildDoc, goon: GoonRule): void {
  if (!doc.script.includes("Widow")) return;
  const timings = [...game.healthTimings];
  // A Widow that chooses the Goon first is drunk. A drunk Widow does not poison.
  const widowDrunkByGoon = goon.firstChoiceByRole("Widow", "night_1");
  const targets = addWidowEffect(game, timings, roleAliveAt(game, doc, "Widow", "night_1"), game.not(widowDrunkByGoon));
  registerRoleChoices(game, doc, "Widow", "night_1", targets);
}

export function applyXaanActivity(game: Game, doc: BuildDoc, nightDeathTiming: NightDeathTimingContext): void {
  if (!doc.script.includes("Xaan")) return;
  for (let count = 1; count <= doc.players.length; count += 1) {
    const timing = `night_${count}` as Timing;
    // The Xaan poison stops when the Xaan dies. A Demon kill occurs before later information that night.
    const xaanDiesBeforeInfo = roleDiesBeforeInfoAt(game, "Xaan", timing, nightDeathTiming);
    setRoleActiveAt(
      game,
      "Xaan",
      timing,
      game.allOf([roleAliveAt(game, doc, "Xaan", timing), game.not(xaanDiesBeforeInfo)]),
    );
  }
}

export function applyPuzzlemasterSources(game: Game, doc: BuildDoc): void {
  if (!doc.script.includes("Puzzlemaster")) return;
  for (const claim of doc.claims) {
    if (claim.type !== "Puzzlemaster") continue;
    addPuzzlemasterDrunking(game, [claim.name], game.actualIs(claim.name, "Puzzlemaster"));
  }
}

export function applyLleechHostChoice(game: Game, doc: BuildDoc): void {
  if (!doc.script.includes("Lleech")) return;
  addLleechHostChoice(game);
  const finalLivingPlayers = new Set(doc.facts.finalLiving);
  for (const player of doc.players) {
    if (!finalLivingPlayers.has(player)) {
      game.addFalse(lleechHost(game, player));
    }
  }
}

export function applyLleechHostPoisoning(game: Game, doc: BuildDoc): void {
  if (!doc.script.includes("Lleech")) return;
  const timings = [...game.healthTimings];
  addLleechHostPoisoning(game, timings);
}

export function applySweetheartSources(game: Game, doc: BuildDoc): void {
  if (!doc.script.includes("Sweetheart")) return;

  const activeByTiming = doc.facts.timings.flatMap((timing) => {
    const possiblePriorSweetheartDeaths = (doc.timeline ?? [])
      .filter((event) => isTimelineDeathEvent(event) && deathEventOrder(event) < timingOrder(timing))
      .flatMap((event) => event.players.map((player) => roleAtBeforeEvent(game, doc, player, "Sweetheart", event)));
    if (possiblePriorSweetheartDeaths.length === 0) return [];
    return [
      {
        timing,
        activeIf: game.anyOf(possiblePriorSweetheartDeaths),
      },
    ];
  });
  if (activeByTiming.length === 0) return;

  addPersistentDrunking(
    game,
    activeByTiming.map((entry) => entry.timing),
    { activeByTiming: new Map(activeByTiming.map(({ timing, activeIf }) => [timing, activeIf])) },
  );
}

export function applyVillageIdiotSources(game: Game, doc: BuildDoc): void {
  if (!doc.script.includes("Village Idiot")) return;
  addVillageIdiotDrunking(game);
}
