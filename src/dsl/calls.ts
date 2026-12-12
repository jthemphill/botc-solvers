import type { CharacterName } from "../model/characters";
import { lleechHost } from "../model/effects";
import type { Bool, Game } from "../model/game";
import { globalDrunk, poisoned } from "../model/health";
import { fortuneTellerRedHerrings, malfunctionCountAt } from "../model/info";
import { chefCount, registersAsRole } from "../model/registration";
import { isTiming, type Timing } from "../model/timing";
import type { AstNode } from "./ast";
import { DslError } from "./lex";
import { atomOf, type Value } from "./values";

type CallNode = Extract<AstNode, { readonly kind: "call" }>;

/** The game and the time of the statement. Without a time, a character lookup is for the start. */
type Scope = { readonly game: Game; readonly timing?: Timing };

/** Report a type error at the argument that caused it. */
function argumentsOf(call: CallNode, evaluate: (node: AstNode) => Value) {
  function arg(index: number) {
    const node = call.args[index];
    if (!node) throw new DslError(`Missing argument ${index + 1} for ${call.name}`, call.span);
    return node;
  }
  function fail(index: number, expected: string): never {
    throw new DslError(`${call.name} argument ${index + 1} expected ${expected}`, arg(index).span);
  }
  return {
    number: (index: number) => {
      const value = evaluate(arg(index));
      return value.kind === "number" ? value.value : fail(index, "a number");
    },
    player: (index: number) => {
      const atom = atomOf(evaluate(arg(index)));
      return atom?.kind === "player" ? atom.id : fail(index, "a player");
    },
    role: (index: number) => {
      const atom = atomOf(evaluate(arg(index)));
      return atom?.kind === "role" ? atom.id : fail(index, "a role");
    },
    time: (index: number) => {
      const node = arg(index);
      return node.kind === "path" && isTiming(node.root) ? node.root : fail(index, "a timing identifier");
    },
  };
}

/** Is true when some adjacent players, `length` in number, are all Townsfolk. */
function townsfolkChain({ game, timing }: Scope, length: number): Bool {
  const townsfolk = game.players.map((player) => game.hasCharacterType(player, "townsfolk", timing));
  if (length > townsfolk.length) return game.constantBool(false);
  // The ring holds each player two times. Thus a chain can continue after the last seat.
  const ring = [...townsfolk, ...townsfolk];
  return game.anyOf(townsfolk.map((_, start) => game.allOf(ring.slice(start, start + length))));
}

/** Is true when two players with these characters sit at this distance. The distance is the shorter way round. */
function rolesAtDistance({ game, timing }: Scope, distance: number, left: CharacterName, right: CharacterName): Bool {
  const { players } = game;
  return game.anyOf(
    players.flatMap((leftPlayer, leftIndex) =>
      players.flatMap((rightPlayer, rightIndex) => {
        const clockwise = (rightIndex - leftIndex + players.length) % players.length;
        if (Math.min(clockwise, players.length - clockwise) !== distance) return [];
        return [game.allOf([game.characterAt(leftPlayer, left, timing), game.characterAt(rightPlayer, right, timing)])];
      }),
    ),
  );
}

type BuiltIn = readonly [parameters: readonly string[], run: () => Bool];

/** Each built-in reads the values it needs. A timing is a name in the expression. */
export function callBuiltIn(scope: Scope, node: CallNode, evaluate: (node: AstNode) => Value): Bool {
  const { game, timing } = scope;
  const { player, role, number, time } = argumentsOf(node, evaluate);
  const count = node.args.length;
  const calls: Readonly<Record<string, BuiltIn>> = {
    role_count: [
      ["n", "player", "role", "..."],
      () => {
        const wanted = number(0);
        const matches: Bool[] = [];
        for (let i = 1; i < count; i += 2) matches.push(game.characterAt(player(i), role(i + 1), timing));
        return game.boolSumEquals(matches, wanted);
      },
    ],
    role_distance: [["n", "role", "role"], () => rolesAtDistance(scope, number(0), role(1), role(2))],
    townsfolk_chain_length: [
      ["n"],
      () => {
        const length = number(0);
        if (length < 1) throw new DslError("Chain length must be a positive integer", node.span);
        return game.allOf([townsfolkChain(scope, length), townsfolkChain(scope, length + 1).not()]);
      },
    ],
    malfunctions: [["timing", "n"], () => malfunctionCountAt(game, time(0), number(1))],
    registers_as: [["player", "role"], () => registersAsRole(game, player(0), role(1), timing ?? "night_1")],
    role_at: [["player", "role", "timing"], () => game.characterAt(player(0), role(1), time(2))],
    fortune_teller_red_herring: [
      ["fortuneTeller", "player"],
      () => fortuneTellerRedHerrings(game, player(0)).get(player(1)) ?? game.constantBool(false),
    ],
    globally_drunk: [["player"], () => globalDrunk(game, player(0))],
    poisoned: [["player", "timing"], () => poisoned(game, player(0), time(1))],
    lleech_host: [["player"], () => lleechHost(game, player(0))],
    chef: [["n"], () => chefCount(game, number(0), timing ?? "night_1")],
  };
  const call = calls[node.name];
  if (!call || !Object.hasOwn(calls, node.name)) throw new DslError(`Unknown function '${node.name}'`, node.nameSpan);
  const [params, run] = call;
  const valid = node.name === "role_count" ? count >= 3 && count % 2 === 1 : count === params.length;
  if (!valid) throw new DslError(`${node.name}() takes (${params.join(", ")})`, node.span);
  return run();
}
