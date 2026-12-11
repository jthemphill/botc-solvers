import type { Bool, ChoiceAction, Game } from "./game";

/** While `active` is true, exactly `count` of the choices are true. No choice is true while `active` is false. */
export function constrainSelection(game: Game, choices: readonly Bool[], count: number, active: Bool): void {
  for (const selected of choices) game.addImplication(selected, active);
  game.addExactly(choices, count, active);
}

/** Makes one variable for each candidate. `count` candidates are selected while `active` is true. */
export function select(
  game: Game,
  candidates: readonly string[],
  active: Bool,
  count: number,
): ReadonlyMap<string, Bool> {
  const choices = new Map(candidates.map((candidate) => [candidate, game.newBool()]));
  constrainSelection(game, [...choices.values()], count, active);
  return choices;
}

/** Make choices for an action from its candidate list and specified count. */
export function choose(game: Game, action: Omit<ChoiceAction, "choices">, candidates: readonly string[]): ChoiceAction {
  const result = { ...action, choices: select(game, candidates, action.active, action.count) };
  game.registerChoiceAction(result);
  return result;
}
