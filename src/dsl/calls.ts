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

/** Reads the arguments of one call. A reader throws an error when the argument has a different type. */
class Args {
  constructor(
    private readonly node: CallNode,
    private readonly usage: string,
    private readonly evaluate: (node: AstNode) => Value,
  ) {}

  get count(): number {
    return this.node.args.length;
  }

  number(index: number, position = ""): number {
    const value = this.evaluate(this.arg(index));
    return value.kind === "number" ? value.value : this.fail(index, `expects a number${position}`);
  }

  player(index: number, position = ""): string {
    const atom = atomOf(this.evaluate(this.arg(index)));
    return atom?.kind === "player" ? atom.id : this.fail(index, `expected a player${position}`);
  }

  role(index: number, position = ""): CharacterName {
    const atom = atomOf(this.evaluate(this.arg(index)));
    return atom?.kind === "role" ? atom.id : this.fail(index, `expected a role${position}`);
  }

  timing(index: number): Timing {
    const node = this.arg(index);
    if (node.kind === "path" && isTiming(node.root)) return node.root;
    throw new DslError(`Expected timing identifier`, node.span);
  }

  private arg(index: number): AstNode {
    const arg = this.node.args[index];
    if (arg === undefined) throw new DslError(this.usage, this.node.span);
    return arg.value;
  }

  private fail(index: number, expected: string): never {
    throw new DslError(`${this.node.name} ${expected}`, this.arg(index).span);
  }
}

type Call = {
  /** The parameter names for the usage message. */
  readonly params: readonly string[];
  /** Is true for a permitted number of arguments. The default is one argument for each parameter. */
  readonly accepts?: (count: number) => boolean;
  readonly run: (scope: Scope, args: Args) => Bool;
};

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

const CALLS: ReadonlyMap<string, Call> = new Map(
  Object.entries<Call>({
    role_count: {
      params: ["n", "player", "role", "..."],
      accepts: (count) => count >= 3 && count % 2 === 1,
      run: ({ game, timing }, args) => {
        const count = args.number(0, " first");
        const pairs: Bool[] = [];
        for (let index = 1; index < args.count; index += 2)
          pairs.push(game.characterAt(args.player(index), args.role(index + 1), timing));
        return game.boolSumEquals(pairs, count);
      },
    },
    role_distance: {
      params: ["n", "role", "role"],
      run: (scope, args) =>
        rolesAtDistance(scope, args.number(0, " first"), args.role(1, " second"), args.role(2, " third")),
    },
    townsfolk_chain_length: {
      params: ["n"],
      run: (scope, args) => {
        const length = args.number(0);
        if (length < 1) throw new DslError(`Chain length must be a positive integer`, { start: 0, end: 0 });
        return scope.game.allOf([townsfolkChain(scope, length), townsfolkChain(scope, length + 1).not()]);
      },
    },
    malfunctions: {
      params: ["timing", "n"],
      run: ({ game }, args) => malfunctionCountAt(game, args.timing(0), args.number(1, " second")),
    },
    // A registration observation without a time is for the first night.
    registers_as: {
      params: ["player", "role"],
      run: ({ game, timing }, args) => registersAsRole(game, args.player(0), args.role(1), timing ?? "night_1"),
    },
    role_at: {
      params: ["player", "role", "timing"],
      run: ({ game }, args) => game.characterAt(args.player(0, " first"), args.role(1, " second"), args.timing(2)),
    },
    fortune_teller_red_herring: {
      params: ["fortuneTeller", "player"],
      run: ({ game }, args) =>
        fortuneTellerRedHerrings(game, args.player(0, " first")).get(args.player(1, " second")) ??
        game.constantBool(false),
    },
    globally_drunk: { params: ["player"], run: ({ game }, args) => globalDrunk(game, args.player(0)) },
    poisoned: {
      params: ["player", "timing"],
      run: ({ game }, args) => poisoned(game, args.player(0, " first"), args.timing(1)),
    },
    lleech_host: { params: ["player"], run: ({ game }, args) => lleechHost(game, args.player(0)) },
    chef: { params: ["n"], run: ({ game, timing }, args) => chefCount(game, args.number(0), timing ?? "night_1") },
  }),
);

/** Makes the formula of one call of a built-in function. `evaluate` gives the value of an argument. */
export function callBuiltIn(scope: Scope, node: CallNode, evaluate: (node: AstNode) => Value): Bool {
  const call = CALLS.get(node.name);
  if (call === undefined) throw new DslError(`Unknown function '${node.name}'`, node.nameSpan);
  const usage = `${node.name}() takes (${call.params.join(", ")})`;
  const accepts = call.accepts ?? ((count: number): boolean => count === call.params.length);
  if (!accepts(node.args.length)) throw new DslError(usage, node.span);
  return call.run(scope, new Args(node, usage, evaluate));
}
