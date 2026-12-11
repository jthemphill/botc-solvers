import type { Alignment, CharacterName, CharacterType } from "../model/characters";
import type { Bool, Game } from "../model/game";

export type Atom =
  | { readonly kind: "player"; readonly id: string }
  | { readonly kind: "role"; readonly id: CharacterName }
  | { readonly kind: "type"; readonly id: CharacterType }
  | { readonly kind: "alignment"; readonly id: Alignment };

/** The atom is in the set when `present` is true. */
export type Member = { readonly atom: Atom; readonly present: Bool };

/**
 * A set of atoms of one kind. Each atom occurs one time.
 * `one` is true when exactly one atom is present: a name, or a field of one player.
 */
export type SetValue = {
  readonly kind: "set";
  readonly of: Atom["kind"];
  readonly one: boolean;
  readonly members: readonly Member[];
};

export type Value =
  | { readonly kind: "bool"; readonly value: Bool }
  | { readonly kind: "number"; readonly value: number }
  | { readonly kind: "numberSet"; readonly values: readonly number[] }
  // A cardinality is the number of true literals.
  | { readonly kind: "cardinality"; readonly literals: readonly Bool[] }
  | SetValue;

/** Returns the name of the type of the value for an error message. */
export function describe(value: Value): string {
  if (value.kind !== "set") return value.kind;
  return value.one ? value.of : `${value.of}Set`;
}

/** Returns the atom of a value that is one name. */
export function atomOf(value: Value): Atom | undefined {
  return value.kind === "set" && value.one && value.members.length === 1 ? value.members[0]?.atom : undefined;
}

export function presences(members: readonly Member[]): Bool[] {
  return members.map((member) => member.present);
}

/** Makes a set. An atom that occurs many times is present when one of its occurrences is present. */
export function makeSet(game: Game, of: Atom["kind"], members: readonly Member[], one = false): SetValue {
  const groups = new Map<string, { readonly atom: Atom; readonly sources: Bool[] }>();
  for (const { atom, present } of members) {
    const group = groups.get(atom.id);
    if (group === undefined) groups.set(atom.id, { atom, sources: [present] });
    else group.sources.push(present);
  }
  const merged = [...groups.values()].map(({ atom, sources }) => ({ atom, present: game.anyOf(sources) }));
  return { kind: "set", of, one, members: merged };
}

function presenceIn(set: SetValue, atom: Atom): Bool | undefined {
  return set.members.find((member) => member.atom.id === atom.id)?.present;
}

/** Returns the members of the two sets. */
export function union(game: Game, left: SetValue, right: SetValue): readonly Member[] {
  return makeSet(game, left.of, [...left.members, ...right.members]).members;
}

/** Returns the members of `left` that are in `right` also. */
export function intersect(game: Game, left: SetValue, right: SetValue): readonly Member[] {
  return left.members.flatMap(({ atom, present }) => {
    const other = presenceIn(right, atom);
    return other === undefined ? [] : [{ atom, present: game.allOf([present, other]) }];
  });
}

/** Returns the members of `left` that are not in `right`. */
export function subtract(game: Game, left: SetValue, right: SetValue): readonly Member[] {
  return left.members.map(({ atom, present }) => ({
    atom,
    present: game.allOf([present, (presenceIn(right, atom) ?? game.constantBool(false)).not()]),
  }));
}

/** Is true when the cardinality or the number on the left is equal to the number on the right. */
export function equalNumber(game: Game, left: Value, right: Value): Bool | undefined {
  if (right.kind !== "number") return undefined;
  if (left.kind === "cardinality") return game.boolSumEquals(left.literals, right.value);
  return left.kind === "number" ? game.constantBool(left.value === right.value) : undefined;
}

/**
 * Two values with one atom each are equal when the atoms agree.
 * Two sets are equal when the members agree.
 * The result is undefined when the two values do not have the same type.
 */
export function equalSets(game: Game, left: Value, right: Value): Bool | undefined {
  if (left.kind !== "set" || right.kind !== "set" || left.of !== right.of || left.one !== right.one) return undefined;
  if (left.one) return game.anyOf(presences(intersect(game, left, right)));
  return game.anyOf(presences([...subtract(game, left, right), ...subtract(game, right, left)])).not();
}
