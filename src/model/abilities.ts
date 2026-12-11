import { CHARACTERS, type CharacterName } from "./characters";
import type { AbilityEvent, Bool, ChoiceAction, Game } from "./game";
import { phaseOf, timingOrder, type Timing } from "./timing";

/** Is true when the player has the ability of the character at this time. Without a timing, the result is for the start. */
export function hasAbilityAt(game: Game, player: string, role: CharacterName, timing?: Timing): Bool {
  if (timing === undefined) return game.actualIs(player, role);
  return game.defer(["ability", player, role, timing], () => {
    const earlier = game.abilityEvents.filter(
      (event) => event.player === player && event.role === role && timingOrder(event.timing) <= timingOrder(timing),
    );
    const gained = earlier.filter((event) => event.kind === "gain").map((event) => gainHolds(game, event, timing));
    const removed = earlier.filter((event) => event.kind === "remove").map((event) => event.active);
    return game.allOf([game.anyOf([game.characterAt(player, role, timing), ...gained]), game.anyOf(removed).not()]);
  });
}

function gainHolds(game: Game, gain: AbilityEvent, timing: Timing): Bool {
  if (gain.source === undefined) return gain.active;
  return game.allOf([
    gain.active,
    game.characterAt(gain.player, gain.source, timing),
    game.retainedThrough(gain.player, gain.source, gain.timing, timing),
  ]);
}

export function isDemonAt(game: Game, player: string, timing?: Timing): Bool {
  return game.anyOf(game.rolesOfType("demon").map((role) => hasAbilityAt(game, player, role, timing)));
}

/** Each player uses the ability of the character at most `count` times. */
export function enforceAbilityUseLimit(game: Game, role: CharacterName, count: number): void {
  for (const player of game.players) game.addAtMost(uses(game, player, role).map(activeOf), count);
}

export function abilityUsedBefore(game: Game, player: string, role: CharacterName, timing: Timing): Bool {
  return game.defer(["usedBefore", player, role, timing], () =>
    game.anyOf(
      uses(game, player, role)
        .filter((use) => timingOrder(use.timing) < timingOrder(timing))
        .map(activeOf),
    ),
  );
}

function uses(game: Game, player: string, role: CharacterName): AbilityEvent[] {
  return game.abilityEvents.filter((event) => event.kind === "use" && event.player === player && event.role === role);
}

function activeOf(event: AbilityEvent): Bool {
  return event.active;
}

/** Is true when the actor chose the target at night with the ability of the character. */
export function playerChosenAt(
  game: Game,
  choice: Pick<ChoiceAction, "actor" | "ability" | "timing">,
  target: string,
): Bool {
  const { actor, ability = "", timing } = choice;
  return game.defer(["chosen", actor, ability, target, timing], () =>
    game.anyOf(
      game.choiceActions
        .filter((action) => action.actor === actor && action.ability === choice.ability && action.timing === timing)
        .flatMap((action) => action.choices.get(target) ?? []),
    ),
  );
}

/** Returns the actions in which an actor chooses players at night with a character's ability. */
export function abilityChoices(game: Game): (ChoiceAction & { readonly ability: CharacterName })[] {
  return game.choiceActions.filter(
    (action): action is ChoiceAction & { readonly ability: CharacterName } => action.ability !== undefined,
  );
}

/** The player does not wake at this time while `active` is true. */
export function preventWakeAt(game: Game, player: string, timing: Timing, active: Bool): void {
  game.add(["wakePrevented", player, timing], active);
}

export function wakePreventedAt(game: Game, player: string, timing: Timing): Bool {
  const key = ["wakePrevented", player, timing];
  return game.defer(["isWakePrevented", player, timing], () => game.anyOf(game.sources(key)));
}

/** The player wakes for the character at this time while `active` is true. */
export function registerConditionalWake(
  game: Game,
  player: string,
  role: CharacterName,
  timing: Timing,
  active: Bool,
): void {
  game.add(["conditionalWake", player, role, timing], active);
}

/** Is true when the character wakes the player at this time. The player has the ability of the character. */
export function wakesAt(game: Game, player: string, role: CharacterName, timing: Timing): Bool {
  const character = CHARACTERS[role];
  const { phase, round: number } = phaseOf(timing);
  const round = phase === "night" ? number : 0;
  const schedule = { first: round === 1, second: round === 2, every: round >= 1, exceptFirst: round >= 2 };
  const scheduled = game.constantBool(character.wake !== undefined && schedule[character.wake]);
  const conditional = game.defer(["wakesOnCondition", player, role, timing], () =>
    game.anyOf(game.sources(["conditionalWake", player, role, timing])),
  );
  return game.allOf([
    character.onCondition === true ? game.anyOf([scheduled, conditional]) : scheduled,
    character.untilUsed === true ? abilityUsedBefore(game, player, role, timing).not() : game.constantBool(true),
    // An Exorcist can stop the wake of a Demon.
    character.type === "demon" ? wakePreventedAt(game, player, timing).not() : game.constantBool(true),
  ]);
}
