import { hasAbilityAt } from "../model/abilities";
import type { CharacterName } from "../model/characters";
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
import type { Bool, Game } from "../model/game";
import { addDrunkSource, soberAndHealthy } from "../model/health";
import { day, healthTimingForDayAbility, night, phaseOf, timingOrder, type Timing } from "../model/timing";
import { isTimelineDeathEvent, type TimelineEventDoc } from "../schema/puzzleDoc";
import { registerRoleChoices } from "./choices";
import {
  characterTypeBeforeEvent,
  roleAliveAt,
  roleAtBeforeEvent,
  timelineEventPlayerKey,
  type BuildDoc,
  type NightDeathTimingContext,
} from "./doc";
import type { GoonRule } from "./goon";
import { deathEventOrder } from "./timeline";

/** The execution of a Minion makes each player except a healthy Minstrel drunk until dusk of the next day. */
export function applyMinstrelSources(game: Game, doc: BuildDoc): void {
  if (!game.has("Minstrel")) return;
  for (const event of doc.timeline ?? []) {
    const { phase, round } = phaseOf(event.timing);
    if (event.type !== "execution" || phase !== "day") continue;
    const timings = [event.timing, night(round + 1), day(round + 1)];
    const executedMinion = game.anyOf(
      event.players.map((player) => characterTypeBeforeEvent(game, doc, player, "minion", event)),
    );
    for (const minstrel of doc.facts.livingAt(event.timing)) {
      const active = game.allOf([
        executedMinion,
        roleAtBeforeEvent(game, doc, minstrel, "Minstrel", event),
        soberAndHealthy(game, minstrel, healthTimingForDayAbility(event.timing)),
      ]);
      for (const player of doc.players.filter((other) => other !== minstrel))
        addDrunkSource(game, player, timings, active);
    }
  }
}

/** A Sailor chooses at night. The Sailor and the chosen player are alive. */
export function applySailorChoiceLegality(game: Game, doc: BuildDoc): void {
  if (!game.has("Sailor")) return;
  for (const claim of doc.claims) {
    if (claim.type !== "Sailor") continue;
    for (const { timing, player } of claim.choices ?? []) {
      if (timing === undefined) continue;
      const living = doc.facts.livingAt(timing);
      const legal = phaseOf(timing).phase === "night" && living.includes(claim.name) && living.includes(player);
      game.addImplication(hasAbilityAt(game, claim.name, "Sailor", timing), game.constantBool(legal));
    }
  }
}

/** The character that a healthy Philosopher chose is drunk while the Philosopher is alive. */
export function applyPhilosopherDrunking(game: Game, doc: BuildDoc): void {
  for (const claim of doc.claims) {
    if (claim.type !== "Philosopher" || claim.role === undefined || claim.timing === undefined) continue;
    const { name, role, timing: chosenAt } = claim;
    const chose = game.allOf([game.actualIs(name, "Philosopher"), soberAndHealthy(game, name, chosenAt)]);
    for (const timing of doc.facts.timings.filter((later) => timingOrder(later) >= timingOrder(chosenAt))) {
      const alive = game.anyOf(doc.facts.livingAt(timing).map((player) => game.actualIs(player, "Philosopher")));
      addRoleDrunking(game, role, [timing], { activeIf: game.allOf([chose, alive]), excludedPlayers: [name] });
    }
  }
}

type DemonKill = { readonly event: TimelineEventDoc; readonly player: string; readonly demonKill: Bool };

/** Returns each player of a night death report with the value that is true when the Demon killed the player. */
function demonKills(doc: BuildDoc, deaths: NightDeathTimingContext): DemonKill[] {
  return (doc.timeline ?? []).flatMap((event, index) =>
    event.players.flatMap((player) => {
      const demonKill = deaths.demonKillAssignmentsByEventPlayer.get(timelineEventPlayerKey(index, player));
      return event.type === "nightDeath" && demonKill !== undefined ? [{ event, player, demonKill }] : [];
    }),
  );
}

function livingVigormortisBefore(game: Game, doc: BuildDoc, event: TimelineEventDoc): Bool {
  return game.anyOf(
    doc.facts.livingAt(event.timing).map((player) => roleAtBeforeEvent(game, doc, player, "Vigormortis", event)),
  );
}

/** Is true when a Vigormortis killed a player with this Minion character before this time. The Minion keeps its ability. */
function keptAfterVigormortisKill(
  game: Game,
  doc: BuildDoc,
  role: CharacterName,
  timing: Timing,
  deaths: NightDeathTimingContext,
): Bool {
  if (!game.has("Vigormortis")) return game.constantBool(false);
  return game.anyOf(
    demonKills(doc, deaths)
      .filter(({ event }) => deathEventOrder(event) < timingOrder(timing))
      .map(({ event, player, demonKill }) =>
        game.allOf([
          demonKill,
          roleAtBeforeEvent(game, doc, player, role, event),
          livingVigormortisBefore(game, doc, event),
        ]),
      ),
  );
}

/** Is true when a player with the ability dies in this night before the characters get their information. */
function roleDiesBeforeInfoAt(game: Game, role: CharacterName, timing: Timing, deaths: NightDeathTimingContext): Bool {
  const dying = deaths.beforeInfoDeathsByTiming.get(timing) ?? new Map<string, Bool>();
  return game.anyOf([...dying].map(([player, dies]) => game.allOf([dies, hasAbilityAt(game, player, role, timing)])));
}

export function applyPoisonerSources(game: Game, doc: BuildDoc, deaths: NightDeathTimingContext, goon: GoonRule): void {
  if (!game.has("Poisoner")) return;
  const { nights } = doc.facts;
  for (const timing of nights)
    registerRoleChoices(game, doc, { role: "Poisoner", timing, targets: poisonerTargetsAt(game, timing) });
  const rounds = nights.flatMap((timing) => [timing, day(phaseOf(timing).round)]);
  for (const timing of new Set([...game.healthTimings, ...rounds])) {
    const canAct = game.anyOf([
      roleAliveAt(game, doc, "Poisoner", timing),
      keptAfterVigormortisKill(game, doc, "Poisoner", timing, deaths),
    ]);
    // A Poisoner that chooses the Goon first is drunk until dusk. A drunk Poisoner does not poison.
    const drunkByGoon = goon.firstChoiceByRole("Poisoner", night(phaseOf(timing).round));
    const diesFirst = roleDiesBeforeInfoAt(game, "Poisoner", timing, deaths);
    addPoisonerEffect(game, timing, game.allOf([canAct, diesFirst.not(), drunkByGoon.not()]));
  }
}

/** A Minion that a Vigormortis kills poisons one Townsfolk neighbor. The puzzle gives the order of the actions. */
export function applyVigormortisPoisonSources(game: Game, doc: BuildDoc, deaths: NightDeathTimingContext): void {
  if (!game.has("Vigormortis")) return;
  if (!(doc.timeline ?? []).some((event) => event.sourceActedBeforeDeath === true)) return;
  for (const { event, player, demonKill } of demonKills(doc, deaths)) {
    const active = game.allOf([
      demonKill,
      characterTypeBeforeEvent(game, doc, player, "minion", event),
      livingVigormortisBefore(game, doc, event),
    ]);
    const later = [...game.healthTimings].filter((timing) => timingOrder(timing) > timingOrder(event.timing));
    addPersistentPoisonSource(game, later, game.neighbors(player), active);
  }
}

export function applyWidowSources(game: Game, doc: BuildDoc, goon: GoonRule): void {
  if (!game.has("Widow")) return;
  // A Widow that chooses the Goon first is drunk. A drunk Widow does not poison.
  const sober = goon.firstChoiceByRole("Widow", night(1)).not();
  const targets = addWidowEffect(game, [...game.healthTimings], roleAliveAt(game, doc, "Widow", night(1)), sober);
  registerRoleChoices(game, doc, { role: "Widow", timing: night(1), targets });
}

/** The Xaan poison stops when the Xaan dies. A Demon kill occurs before later information in the same night. */
export function applyXaanActivity(game: Game, doc: BuildDoc, deaths: NightDeathTimingContext): void {
  if (!game.has("Xaan")) return;
  for (const timing of doc.players.map((_, index) => night(index + 1))) {
    const diesFirst = roleDiesBeforeInfoAt(game, "Xaan", timing, deaths);
    setRoleActiveAt(game, "Xaan", timing, game.allOf([roleAliveAt(game, doc, "Xaan", timing), diesFirst.not()]));
  }
}

export function applyPuzzlemasterSources(game: Game, doc: BuildDoc): void {
  if (!game.has("Puzzlemaster")) return;
  for (const { type, name } of doc.claims)
    if (type === "Puzzlemaster") addPuzzlemasterDrunking(game, [name], game.actualIs(name, "Puzzlemaster"));
}

/** The Lleech host is alive at the last phase, because the game continues. */
export function applyLleechHostChoice(game: Game, doc: BuildDoc): void {
  if (!game.has("Lleech")) return;
  addLleechHostChoice(game);
  for (const player of doc.players)
    if (!doc.facts.finalLiving.includes(player)) game.addFalse(lleechHost(game, player));
}

export function applyLleechHostPoisoning(game: Game): void {
  if (game.has("Lleech")) addLleechHostPoisoning(game, [...game.healthTimings]);
}

/** The death of a Sweetheart makes one player drunk from that time. */
export function applySweetheartSources(game: Game, doc: BuildDoc): void {
  if (!game.has("Sweetheart")) return;
  const deaths = (doc.timeline ?? []).filter(isTimelineDeathEvent);
  const active = new Map<Timing, Bool>();
  for (const timing of doc.facts.timings) {
    const died = deaths
      .filter((event) => deathEventOrder(event) < timingOrder(timing))
      .flatMap((event) => event.players.map((player) => roleAtBeforeEvent(game, doc, player, "Sweetheart", event)));
    if (died.length > 0) active.set(timing, game.anyOf(died));
  }
  if (active.size > 0) addPersistentDrunking(game, [...active.keys()], { activeByTiming: active });
}

export function applyVillageIdiotSources(game: Game): void {
  if (game.has("Village Idiot")) addVillageIdiotDrunking(game);
}
