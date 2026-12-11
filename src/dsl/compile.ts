import type { Alignment, CharacterName, CharacterType } from "../model/characters";
import type { Bool, Game } from "../model/game";
import type { Timing } from "../model/timing";
import type { AstNode, BinaryOp, Quantifier } from "./ast";
import { callBuiltIn } from "./calls";
import { DslError, lex } from "./lex";
import { parse } from "./parse";
import {
  atomOf,
  describe,
  equalNumber,
  equalSets,
  intersect,
  makeSet,
  presences,
  subtract,
  union,
  type Atom,
  type Member,
  type SetValue,
  type Value,
} from "./values";

type Env = ReadonlyMap<string, Value>;
type Node<K extends AstNode["kind"]> = Extract<AstNode, { readonly kind: K }>;
/** A field that gives the character, the character type, or the alignment of a player. */
type Relation = { readonly of: "role" | "type" | "alignment"; readonly initial: boolean };

/** Each row holds the name of a character type, the name of the set of its characters, and the type. */
const TYPES: readonly (readonly [string, string, CharacterType])[] = [
  ["Townsfolk", "townsfolk", "townsfolk"],
  ["Outsider", "outsiders", "outsider"],
  ["Minion", "minions", "minion"],
  ["Demon", "demons", "demon"],
];
const ALIGNMENTS: readonly (readonly [string, Alignment])[] = [
  ["Good", "good"],
  ["Evil", "evil"],
];
const RELATIONS: ReadonlyMap<string, Relation> = new Map([
  ["role", { of: "role", initial: false }],
  ["initial_role", { of: "role", initial: true }],
  ["type", { of: "type", initial: false }],
  ["initial_type", { of: "type", initial: true }],
  ["alignment", { of: "alignment", initial: false }],
]);
/** A seat field gives these entries of the result of `Game.neighbors`. */
const SEATS: ReadonlyMap<string, readonly number[]> = new Map([
  ["left", [0]],
  ["right", [1]],
  ["neighbors", [0, 1]],
]);
const ELEMENT_LABELS: Readonly<Record<Atom["kind"], string>> = {
  player: "a player",
  role: "a role",
  type: "a character type",
  alignment: "an alignment",
};

const bool = (value: Bool): Value => ({ kind: "bool", value });
const role = (id: CharacterName): Atom => ({ kind: "role", id });
const player = (id: string): Atom => ({ kind: "player", id });

/** Each function is true when the number of true literals agrees with the quantifier. */
const QUANTIFIERS: Readonly<Record<Exclude<Quantifier, "all">, (game: Game, literals: readonly Bool[]) => Bool>> = {
  some: (game, literals) => game.anyOf(literals),
  no: (game, literals) => game.anyOf(literals).not(),
  one: (game, literals) => game.boolSumEquals(literals, 1),
  lone: (game, literals) => game.anyOf([game.boolSumEquals(literals, 0), game.boolSumEquals(literals, 1)]),
};

const OPERATORS: Readonly<Record<BinaryOp, (compiler: Compiler, node: Node<"binop">, env: Env) => Value>> = {
  and: (c, { left, right }, env) => bool(c.game.allOf([c.bool(left, env), c.bool(right, env)])),
  or: (c, { left, right }, env) => bool(c.game.anyOf([c.bool(left, env), c.bool(right, env)])),
  implies: (c, { left, right }, env) => bool(c.game.anyOf([c.bool(left, env).not(), c.bool(right, env)])),
  eq: (c, node, env) => bool(c.equal(node, env)),
  neq: (c, node, env) => bool(c.equal(node, env).not()),
  in: (c, node, env) => bool(c.member(node, env)),
  plus: (c, node, env) => c.combine(node, env, union),
  minus: (c, node, env) => c.combine(node, env, subtract),
  amp: (c, node, env) => c.combine(node, env, intersect),
};

class Compiler {
  private readonly domains: Readonly<Record<Relation["of"], readonly Atom[]>>;

  constructor(
    readonly game: Game,
    /** The time of the statement. Without a time, a character or an alignment is for the start. */
    private readonly timing: Timing | undefined,
  ) {
    this.domains = {
      role: game.script.map(role),
      type: TYPES.map(([, , id]) => ({ kind: "type", id })),
      alignment: ALIGNMENTS.map(([, id]) => ({ kind: "alignment", id })),
    };
  }

  /** Returns the value of each name. A later entry replaces an earlier entry with the same name. */
  names(): Env {
    const { players, script } = this.game;
    const named = (name: string, atom: Atom): [string, Value] => [name, this.constant(atom.kind, [atom], true)];
    return new Map([
      ...script.map((id) => named(id, role(id))),
      ...players.map((id) => named(id, player(id))),
      ...TYPES.map(([name, , id]) => named(name, { kind: "type", id })),
      ...TYPES.map(([, plural, id]): [string, Value] => [
        plural,
        this.constant("role", this.game.rolesOfType(id).map(role)),
      ]),
      ...ALIGNMENTS.map(([name, id]) => named(name, { kind: "alignment", id })),
      ["players", this.constant("player", players.map(player))],
    ]);
  }

  eval(node: AstNode, env: Env): Value {
    if (node.kind === "boollit") return bool(this.game.constantBool(node.value));
    if (node.kind === "number") return { kind: "number", value: node.value };
    if (node.kind !== "path") return this.compound(node, env);
    const value = env.get(node.root);
    if (value !== undefined) return value;
    throw new DslError(
      `Unknown identifier '${node.root}'. Expected a player, role, static player/role set, 'Good'/'Evil', a character type, or a bound variable.`,
      node.span,
    );
  }

  bool(node: AstNode, env: Env): Bool {
    const value = this.eval(node, env);
    if (value.kind === "bool") return value.value;
    throw new DslError(`Expected a boolean formula, got ${describe(value)}`, node.span);
  }

  equal(node: Node<"binop">, env: Env): Bool {
    const { game } = this;
    const left = this.eval(node.left, env);
    const right = this.eval(node.right, env);
    const result = equalNumber(game, left, right) ?? equalNumber(game, right, left) ?? equalSets(game, left, right);
    if (result !== undefined) return result;
    const sets = [left, right].every((value) => value.kind === "set" && !value.one);
    const message = sets
      ? "Set equality requires matching element types"
      : `Cannot compare ${describe(left)} with ${describe(right)}`;
    throw new DslError(message, node.span);
  }

  /** Is true when the atom on the left is in the set on the right. */
  member(node: Node<"binop">, env: Env): Bool {
    const { game } = this;
    const left = this.eval(node.left, env);
    const right = this.eval(node.right, env);
    if (left.kind === "cardinality" && right.kind === "numberSet")
      return game.anyOf(right.values.map((value) => game.boolSumEquals(left.literals, value)));
    if (left.kind !== "set" || !left.one)
      throw new DslError(`'in' requires an atom on the left and a set on the right`, node.span);
    if (right.kind !== "set") throw new DslError(`Expected a set, got ${describe(right)}`, node.right.span);
    if (left.of === right.of) return game.anyOf(presences(intersect(game, left, right)));
    const types = atomOf(left) === undefined ? "set types" : "atom and set types";
    throw new DslError(`'in' requires matching ${types}`, node.span);
  }

  /** Applies a set operator to two sets of the same kind. */
  combine(
    node: Node<"binop">,
    env: Env,
    operator: (game: Game, left: SetValue, right: SetValue) => readonly Member[],
  ): Value {
    const left = this.set(node.left, env);
    const right = this.set(node.right, env);
    if (left.of !== right.of)
      throw new DslError(`Cannot ${node.op === "plus" ? "union" : "combine"} sets of different kinds`, node.span);
    return { kind: "set", of: left.of, one: false, members: operator(this.game, left, right) };
  }

  private compound(node: Exclude<AstNode, Node<"boollit" | "number" | "path">>, env: Env): Value {
    const { game } = this;
    if (node.kind === "join") return node.inverse ? this.inverseJoin(node, env) : this.join(node, env);
    if (node.kind === "setlit") return this.setLiteral(node, env);
    if (node.kind === "comprehension") return this.filter(node, env);
    if (node.kind === "cardinality")
      return { kind: "cardinality", literals: presences(this.set(node.set, env).members) };
    if (node.kind === "call")
      return bool(callBuiltIn({ game, timing: this.timing }, node, (arg) => this.eval(arg, env)));
    if (node.kind === "not") return bool(this.bool(node.inner, env).not());
    if (node.kind === "quant") return bool(this.quant(node, env));
    if (node.kind === "multiplicity")
      return bool(QUANTIFIERS[node.quantifier](game, presences(this.set(node.set, env).members)));
    return OPERATORS[node.op](this, node, env);
  }

  private set(node: AstNode, env: Env): SetValue {
    const value = this.eval(node, env);
    if (value.kind === "set") return value;
    throw new DslError(`Expected a set, got ${describe(value)}`, node.span);
  }

  /** Makes a set of atoms that are always present. */
  private constant(of: Atom["kind"], atoms: readonly Atom[], one = false): SetValue {
    const present = this.game.constantBool(true);
    return { kind: "set", of, one, members: atoms.map((atom) => ({ atom, present })) };
  }

  /** Is true when the player has the character, the character type, or the alignment of the atom. */
  private holds(id: string, atom: Atom, initial: boolean): Bool {
    const { game } = this;
    const timing = initial ? undefined : this.timing;
    if (atom.kind === "role") return game.characterAt(id, atom.id, timing);
    if (atom.kind === "type") return game.hasCharacterType(id, atom.id, timing);
    if (atom.kind !== "alignment") return game.constantBool(false);
    if (timing === undefined) return atom.id === "good" ? game.isGood(id) : game.isEvil(id);
    return atom.id === "good" ? game.isGoodAt(id, timing) : game.isEvilAt(id, timing);
  }

  /** Applies a field to each player of a set. */
  private join(node: Node<"join">, env: Env): Value {
    const { game } = this;
    const source = this.eval(node.left, env);
    if (source.kind !== "set" || source.of !== "player")
      throw new DslError(`Cannot apply '.${node.field}' to a ${describe(source)}`, node.fieldSpan);
    const seats = SEATS.get(node.field);
    if (seats !== undefined) {
      const members = source.members.flatMap(({ atom: { id }, present }) => {
        const near = game.neighbors(id);
        return seats.map((seat) => ({ atom: player(near[seat] ?? id), present }));
      });
      return makeSet(game, "player", members, source.one && seats.length === 1);
    }
    const relation = RELATIONS.get(node.field);
    if (relation === undefined)
      throw new DslError(`Unknown field '${node.field}' on a ${source.one ? "player" : "player set"}`, node.fieldSpan);
    const members = source.members.flatMap(({ atom: { id }, present }) =>
      this.domains[relation.of].map((atom) => ({
        atom,
        present: game.allOf([present, this.holds(id, atom, relation.initial)]),
      })),
    );
    return makeSet(game, relation.of, members, source.one);
  }

  /** Returns the players that have a character, a character type, or an alignment of the set. */
  private inverseJoin(node: Node<"join">, env: Env): Value {
    const { game } = this;
    const source = this.set(node.left, env);
    const relation = RELATIONS.get(node.field);
    if (relation === undefined) throw new DslError(`Unknown inverse field '~${node.field}'`, node.fieldSpan);
    if (source.of !== relation.of)
      throw new DslError(`Cannot apply '.~${relation.of}' to a ${describe(source)}`, node.fieldSpan);
    const members = game.players.flatMap((id) =>
      source.members.map(({ atom, present }) => ({
        atom: player(id),
        present: game.allOf([present, this.holds(id, atom, relation.initial)]),
      })),
    );
    return makeSet(game, "player", members);
  }

  /** A set literal holds names of one kind, or numbers. */
  private setLiteral(node: Node<"setlit">, env: Env): Value {
    const values = node.elements.map((element) => this.eval(element, env));
    const mixed = (index: number, expected: string): never => {
      throw new DslError(`Mixed-type set literal; expected ${expected}`, node.elements[index]?.span ?? node.span);
    };
    const first = values[0];
    if (first?.kind === "number") {
      const numbers = values.map((value, index) => (value.kind === "number" ? value.value : mixed(index, "a number")));
      return { kind: "numberSet", values: numbers };
    }
    const of = first === undefined ? "player" : atomOf(first)?.kind;
    if (of === undefined)
      throw new DslError(
        `Set literals support only players, roles, character types, alignments, or numbers`,
        node.span,
      );
    const atoms = values.map((value, index) => {
      const atom = atomOf(value);
      return atom?.kind === of ? atom : mixed(index, ELEMENT_LABELS[of]);
    });
    return makeSet(this.game, of, this.constant(of, atoms).members);
  }

  /** Returns the members of the set that make the body true. The body is false when `negate` is true. */
  private filter(node: Node<"quant" | "comprehension">, env: Env, negate = false): SetValue {
    const source = this.set(node.set, env);
    const members = source.members.map(({ atom, present }) => {
      // The variable is the atom of the member.
      const body = this.bool(node.body, new Map(env).set(node.variable, this.constant(atom.kind, [atom], true)));
      return { atom, present: this.game.allOf([present, negate ? body.not() : body]) };
    });
    return { kind: "set", of: source.of, one: false, members };
  }

  private quant(node: Node<"quant">, env: Env): Bool {
    // The body is true for all members when no member makes the body false.
    const quantifier = node.quantifier === "all" ? "no" : node.quantifier;
    const matches = this.filter(node, env, node.quantifier === "all").members;
    return QUANTIFIERS[quantifier](this.game, presences(matches));
  }
}

/** Returns the value of a statement about the game. A time gives the characters and alignments at that time. */
export function compile(src: string, game: Game, timing?: Timing): Bool {
  const node = parse(lex(src));
  const compiler = new Compiler(game, timing);
  const value = compiler.eval(node, compiler.names());
  if (value.kind !== "bool")
    throw new DslError(`Expression has type '${describe(value)}', expected a boolean formula`, node.span);
  return value.value;
}
