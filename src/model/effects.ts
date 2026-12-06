import { CHARACTERS, type CharacterName } from "./characters";
import type { Bool, Game } from "./game";
import type { Timing } from "./timing";
import { constrainSelection, select } from "./actions";
import { hasAbilityAt } from "./abilities";
import {
  addActivePoisonSource,
  addDrunkSource,
  addGlobalDrunkSource,
  addPoisonOverride,
  addPoisonSource,
  soberAndHealthyBeforeOwn,
} from "./health";

function activeRole(game: Game, role: CharacterName, activeIf?: Bool): Bool {
  return game.allOf([game.roleInPlay(role), ...(activeIf === undefined ? [] : [activeIf])]);
}

/** One selected player is drunk at each of these times. `activeByTiming` replaces `activeIf` at its times. */
export function addPersistentDrunking(
  game: Game,
  timings: readonly Timing[],
  options: {
    readonly activeIf?: Bool;
    readonly activeByTiming?: ReadonlyMap<Timing, Bool>;
    readonly excludedPlayers?: readonly string[];
  },
): void {
  if (timings.length === 0) return;
  const byTiming = options.activeByTiming ?? new Map<Timing, Bool>();
  const active = options.activeIf ?? (byTiming.size === 0 ? game.constantBool(true) : game.anyOf([...byTiming.values()]));
  const candidates = game.players.filter((player) => options.excludedPlayers?.includes(player) !== true);
  const targets = select(game, candidates, active, 1);
  for (const timing of timings)
    for (const [player, target] of targets)
      addDrunkSource(game, player, [timing], game.allOf([byTiming.get(timing) ?? active, target]));
}

/** The Puzzlemaster makes one selected player drunk for the full game. */
export function addPuzzlemasterDrunking(game: Game, excludedPlayers: readonly string[], activeIf: Bool): void {
  const candidates = game.players.filter((player) => !excludedPlayers.includes(player));
  for (const [player, target] of select(game, candidates, activeIf, 1)) {
    addGlobalDrunkSource(game, player, target);
    game.add(["puzzlemasterDrunk", player], target);
  }
}

export function puzzlemasterDrunk(game: Game, player: string): Bool {
  return game.anyOf(game.sources(["puzzlemasterDrunk", player]));
}

/** While two or more Village Idiots are in play, one of them is drunk. */
export function addVillageIdiotDrunking(game: Game): void {
  const idiots = game.players.map((player) => game.actualIs(player, "Village Idiot"));
  const twoOrMore = game.anyOf([game.boolSumEquals(idiots, 0), game.boolSumEquals(idiots, 1)]).not();
  for (const [player, selected] of select(game, game.players, twoOrMore, 1)) {
    addGlobalDrunkSource(game, player, selected);
    game.addImplication(selected, game.actualIs(player, "Village Idiot"));
  }
}

/** The Lleech selects one other player as the host. */
export function addLleechHostChoice(game: Game): void {
  for (const [player, target] of select(game, game.players, game.roleInPlay("Lleech"), 1)) {
    game.addImplication(target, game.actualIs(player, "Lleech").not());
    game.add(["lleechHost", player], target);
  }
}

export function lleechHost(game: Game, player: string): Bool {
  return game.anyOf(game.sources(["lleechHost", player]));
}

/** The host of the Lleech is poisoned at each of these times. */
export function addLleechHostPoisoning(game: Game, timings: readonly Timing[]): void {
  for (const timing of timings) {
    addActivePoisonSource(game, timing, game.roleInPlay("Lleech"));
    for (const player of game.players)
      for (const target of game.sources(["lleechHost", player])) addPoisonSource(game, player, timing, target);
  }
}

/** Each player with the ability of the character is drunk at each of these times while `activeIf` is true. */
export function addRoleDrunking(
  game: Game,
  role: CharacterName,
  timings: readonly Timing[],
  options: { readonly activeIf?: Bool; readonly excludedPlayers?: readonly string[] } = {},
): void {
  const active = activeRole(game, role, options.activeIf);
  for (const timing of timings)
    for (const player of game.players) {
      if (options.excludedPlayers?.includes(player) === true) continue;
      addDrunkSource(game, player, [timing], game.allOf([active, hasAbilityAt(game, player, role, timing)]));
    }
}

/** Returns the Poisoner choice for one night. The choice exists while a Poisoner is in play. */
export function poisonerTargetsAt(game: Game, night: Timing): ReadonlyMap<string, Bool> {
  return game.selection(["poisonerTargets", night], () => select(game, game.players, game.roleInPlay("Poisoner"), 1));
}

/** The player that the Poisoner chose for the night is poisoned at this time while `activeIf` is true. */
export function addPoisonerEffect(game: Game, timing: Timing, activeIf?: Bool): void {
  const active = activeRole(game, "Poisoner", activeIf);
  const round = timing.split("_")[1] ?? "1";
  addActivePoisonSource(game, timing, active);
  for (const [player, target] of poisonerTargetsAt(game, `night_${Number(round)}`))
    addPoisonSource(game, player, timing, game.allOf([target, active]));
}

/** One selected Townsfolk candidate is poisoned at each of these times while `activeIf` is true. */
export function addPersistentPoisonSource(
  game: Game,
  timings: readonly Timing[],
  candidates: readonly string[],
  activeIf: Bool,
): void {
  for (const [player, target] of select(game, candidates, activeIf, 1)) {
    game.addImplication(target, game.hasCharacterType(player, "townsfolk"));
    for (const timing of timings) addPoisonSource(game, player, timing, target);
  }
  for (const timing of timings) {
    game.healthTimings.add(timing);
    addActivePoisonSource(game, timing, activeIf);
  }
}

/**
 * Adds the Widow choice and its poison. Returns the choice of each player.
 * The Widow chooses while `chooses` is true. The poison applies while `effective` is also true.
 */
export function addWidowEffect(
  game: Game,
  timings: readonly Timing[],
  chooses: Bool,
  effective: Bool,
): ReadonlyMap<string, Bool> {
  const targets = select(game, game.players, activeRole(game, "Widow", chooses), 1);
  const poisons = activeRole(game, "Widow", game.allOf([chooses, effective]));
  for (const timing of timings) addPoisonState(game, timing, targets, poisons);
  return targets;
}

/** Each target is poisoned at this time while the target value and `active` are true. */
export function addPoisonState(
  game: Game,
  timing: Timing,
  targets: ReadonlyMap<string, Bool>,
  active = game.anyOf([...targets.values()]),
): void {
  game.healthTimings.add(timing);
  addActivePoisonSource(game, timing, active);
  for (const [player, target] of targets) addPoisonSource(game, player, timing, game.allOf([target, active]));
}

export type RolePoisonChoice = {
  /** Is true when the poison applies. */
  readonly active: Bool;
  /** Is true when the character chooses a player. */
  readonly choiceActive: Bool;
  /** Is true when a player with the ability was sober and healthy before the poison of this choice. */
  readonly healthyRoleInPlay: Bool;
  readonly activeTargetsAtChoiceTiming: ReadonlyMap<string, Bool>;
  readonly targets: ReadonlyMap<string, Bool>;
};

/** A character chooses one player at `timing`. The poison applies at each of the affected times. */
export function addRolePoisonChoice(
  game: Game,
  role: CharacterName,
  timing: Timing,
  affectedTimings: readonly Timing[],
  activeIf: Bool,
): RolePoisonChoice {
  const active = game.newBool();
  const choiceActive = game.newBool();
  const targets = select(game, game.players, choiceActive, 1);
  const activeTargetsAtChoiceTiming = new Map<string, Bool>();
  for (const affected of affectedTimings) {
    addActivePoisonSource(game, affected, active);
    for (const [player, target] of targets) {
      const activeTarget = game.allOf([active, target]);
      if (affected === timing) activeTargetsAtChoiceTiming.set(player, activeTarget);
      addPoisonSource(game, player, affected, activeTarget);
    }
  }
  const holders = game.players.map((player) => hasAbilityAt(game, player, role, timing));
  const healthyRoleInPlay = game.anyOf(
    game.players.map((player, index) => {
      const own = activeTargetsAtChoiceTiming.get(player);
      const sources = own === undefined ? [] : [own];
      return game.allOf([
        holders[index] ?? game.constantBool(false),
        soberAndHealthyBeforeOwn(game, player, timing, { kind: "poison", sources }),
      ]);
    }),
  );
  game.equate(choiceActive, game.allOf([game.anyOf(holders), activeIf]));
  game.equate(active, game.allOf([healthyRoleInPlay, choiceActive]));
  return { active, choiceActive, healthyRoleInPlay, activeTargetsAtChoiceTiming, targets };
}

/** Replaces the condition under which the character is active at this time. The default is that it is in play. */
export function setRoleActiveAt(game: Game, role: CharacterName, timing: Timing, activeIf: Bool): void {
  game.add(["roleActive", timing, role], activeIf);
}

/**
 * On night X, the Xaan poisons all Townsfolk until dusk. X is the Outsider count (Xaan oldid=3082).
 * The poison does not use the limit of poisoned players.
 */
export function addXaanPoisoning(game: Game): void {
  if (!game.has("Xaan")) return;
  const outsiders = game.players.map((player) => game.hasCharacterType(player, "outsider"));
  let maxOutsiders = 0;
  for (const role of game.rolesOfType("outsider")) maxOutsiders += CHARACTERS[role].maxCopies ?? 1;
  for (let count = 1; count <= maxOutsiders; count += 1) {
    const timing: Timing = `night_${count}`;
    const key = ["roleActive", timing, "Xaan"];
    const active = game.defer(["xaanActive", timing], () => game.sources(key)[0] ?? game.roleInPlay("Xaan"));
    const poisons = game.allOf([active, game.boolSumEquals(outsiders, count)]);
    for (const player of game.players)
      addPoisonOverride(game, player, timing, game.allOf([poisons, game.hasCharacterType(player, "townsfolk")]));
  }
}
