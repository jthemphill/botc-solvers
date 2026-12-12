import type { ClaimOf } from "../schema/puzzleDoc";
import { characterTypeBeforeEvent } from "./doc";
import { deathsBeforeInfo } from "./nightDeaths";
import { compile } from "../dsl/compile";
import { hasAbilityAt, isDemonAt, wakesAt } from "../model/abilities";
import type { Bool, Game } from "../model/game";
import { roleSoberAndHealthyAt } from "../model/health";
import { addInfoClaim, fortuneTellerRedHerrings, malfunctionCountAt } from "../model/info";
import {
  chefCount,
  registeredEvilCount,
  registersAsAlignment,
  registersAsCharacterType,
  registersAsEvil,
  registersAsRole,
} from "../model/registration";
import { day, night, phaseOf, previousDayForNight, type Timing } from "../model/timing";
import { agrees, reportNight, report, timingOf, recordAbilityUse, type ClaimContext, type Rules } from "./claimContext";

function roleAmong(game: Game, claim: ClaimOf<"Investigator" | "Washerwoman" | "Librarian">, ctx: ClaimContext): void {
  const { role } = claim;
  if (role === undefined) return;
  const timing = reportNight(claim);
  const learned = game.anyOf((claim.among ?? []).map((player) => registersAsRole(game, player, role, timing)));
  report(game, claim, ctx, { timing, learned });
}

function seenRole(game: Game, claim: ClaimOf<"Ravenkeeper" | "Undertaker">, ctx: ClaimContext): void {
  if (claim.player === undefined || claim.role === undefined) return;
  const timing = timingOf(claim);
  report(game, claim, ctx, { timing, learned: registersAsRole(game, claim.player, claim.role, timing) });
}

/** Returns the players in one direction from the player, nearest first. */
function seatsFrom(game: Game, player: string, direction: 1 | -1, players = game.players): string[] {
  const index = players.indexOf(player);
  const count = players.length;
  return Array.from(
    { length: count - 1 },
    (_, offset) => players[(index + direction * (offset + 1) + count) % count] ?? "",
  );
}

/** A player is dead at the start of this phase or dies before the report. */
function deadAtInfo(game: Game, ctx: ClaimContext, timing: Timing): Map<string, Bool> {
  const dead = deathsBeforeInfo(game, ctx.deaths, timing);
  for (const player of ctx.facts.deadBefore(timing)) dead.set(player, game.constantBool(true));
  return dead;
}

/** The Shugenja learns the direction of the nearest evil player. An equal distance permits each direction. */
function nearestEvilDirection(game: Game, player: string, direction: 1 | -1): Bool {
  const toward = seatsFrom(game, player, direction);
  const away = seatsFrom(game, player, direction === 1 ? -1 : 1);
  return game.anyOf(
    toward.map((seat, index) =>
      game.allOf([
        game.isEvil(seat),
        ...[...toward.slice(0, index), ...away.slice(0, index)].map((closer) => game.isEvil(closer).not()),
      ]),
    ),
  );
}

/** The Clockmaker learns the distance from the Demon to its nearest Minion. */
function demonMinionDistance(game: Game, distance: number): Bool {
  const count = game.players.length;
  const seatsAt = (index: number, wanted: (steps: number) => boolean): string[] =>
    game.players.filter((_, other) => {
      const clockwise = (other - index + count) % count;
      return wanted(Math.min(clockwise, count - clockwise));
    });
  const minion = (player: string): Bool => game.hasCharacterType(player, "minion");
  return game.anyOf(
    game.players.map((demon, index) =>
      game.allOf([
        game.hasCharacterType(demon, "demon"),
        game.anyOf(seatsAt(index, (steps) => steps === distance).map(minion)),
        ...seatsAt(index, (steps) => steps < distance).map((player) => minion(player).not()),
      ]),
    ),
  );
}

/** The Legionary learns the number of evil players between itself and the next living Legionary clockwise. */
function legionaryCount(game: Game, player: string, count: number, living: readonly string[]): Bool {
  if (!living.includes(player)) return game.constantBool(false);
  return game.anyOf(
    seatsFrom(game, player, 1, living).map((candidate, offset, seats) => {
      const between = seats.slice(0, offset);
      return game.allOf([
        game.actualIs(candidate, "Legionary"),
        ...between.map((seat) => game.actualIs(seat, "Legionary").not()),
        game.boolSumEquals(
          between.map((seat) => game.isEvil(seat)),
          count,
        ),
      ]);
    }),
  );
}

/** A Savant statement has two options. Exactly one is true. With a Vortox, each option is false. */
function savantStatement(game: Game, options: readonly Bool[], timing: Timing): Bool {
  const exactlyOne = game.boolSumEquals(options, 1);
  if (!game.has("Vortox")) return exactlyOne;
  const vortox = roleSoberAndHealthyAt(game, "Vortox", timing);
  return game.anyOf([game.allOf([vortox.not(), exactlyOne]), game.allOf([vortox, game.anyOf(options)])]);
}

/** The rules for claims about information that the claimant learned. */
export const REPORT_RULES: Rules = {
  /** Each statement of an Artist claim is one report. The expression gives the information. */
  Artist(game, claim, ctx) {
    for (const info of claim.info ?? []) {
      const expression = info.expression?.trim() ?? "";
      if (expression === "") continue;
      report(game, claim, ctx, { timing: timingOf(claim, info.timing), learned: compile(expression, game) });
    }
  },
  Godfather(game, claim, ctx) {
    const claimed = claim.outsiderRoles ?? [];
    if (claimed.length === 0) return;
    const learned = game.allOf(
      game.rolesOfType("outsider").map((role) => agrees(game.roleInPlay(role), claimed.includes(role))),
    );
    report(game, claim, ctx, { timing: reportNight(claim), learned });
  },
  Grandmother(game, claim, ctx) {
    const { grandchild, role } = claim;
    if (grandchild === undefined || role === undefined) return;
    const timing = reportNight(claim);
    const learned = game.allOf([game.isGood(grandchild), registersAsRole(game, grandchild, role, timing)]);
    report(game, claim, ctx, { timing, learned });
  },
  Mathematician(game, claim, ctx) {
    for (const { timing, count } of claim.malfunctions ?? [])
      report(game, claim, ctx, { timing, learned: malfunctionCountAt(game, timing, count, claim.name) });
  },
  "Town Crier"(game, claim, ctx) {
    for (const check of claim.checks) {
      const nominated = game.anyOf(check.nominators.map((player) => game.hasCharacterType(player, "minion")));
      report(game, claim, ctx, { timing: check.timing, learned: agrees(nominated, check.minionNominated) });
    }
  },
  Ravenkeeper: seenRole,
  Undertaker: seenRole,
  Investigator: roleAmong,
  Washerwoman: roleAmong,
  Librarian(game, claim, ctx) {
    if (claim.role !== undefined) return roleAmong(game, claim, ctx);
    const timing = reportNight(claim);
    const outsiders = game.players.map((player) => registersAsCharacterType(game, player, "outsider", timing));
    return report(game, claim, ctx, { timing, learned: game.boolSumEquals(outsiders, 0) });
  },
  Sage(game, claim, ctx) {
    const among = claim.demonAmong ?? [];
    if (among.length === 0) return;
    const timing = timingOf(claim);
    const learned = game.anyOf(among.map((player) => registersAsCharacterType(game, player, "demon", timing)));
    report(game, claim, ctx, { timing, learned });
  },
  "Snake Charmer"(game, claim, ctx) {
    for (const { player, demon, timing } of claim.checks) {
      // A check in a night with a death report uses the characters before the deaths.
      const event = ctx.timeline?.find((e) => e.type === "nightDeath" && e.timing === timing);
      if (event && game.rolesOfType("demon").length) {
        const learned = agrees(characterTypeBeforeEvent(game, ctx, player, "demon", event), demon);
        addInfoClaim(game, { player: claim.name, role: claim.type, timing, learned });
      } else report(game, claim, ctx, { timing, learned: agrees(isDemonAt(game, player, timing), demon) });
    }
  },
  Balloonist(game, claim, ctx) {
    const pairs = claim.differentCharacterTypePairs;
    if (pairs.length === 0) return;
    const types = ["townsfolk", "outsider", "minion", "demon"] as const;
    const sameType = ([left, right]: readonly [string, string]): Bool =>
      game.anyOf(
        types.map((type) => game.allOf([game.hasCharacterType(left, type), game.hasCharacterType(right, type)])),
      );
    report(game, claim, ctx, {
      timing: reportNight(claim),
      learned: game.allOf(pairs.map((pair) => sameType(pair).not())),
    });
  },
  Chef(game, claim, ctx) {
    if (claim.count === undefined) return;
    const timing = reportNight(claim);
    report(game, claim, ctx, { timing, learned: chefCount(game, claim.count, timing) });
  },
  Steward(game, claim, ctx) {
    if (claim.goodPlayer !== undefined)
      report(game, claim, ctx, { timing: reportNight(claim), learned: game.isGood(claim.goodPlayer) });
  },
  Chambermaid(game, claim, ctx) {
    for (const [index, check] of (claim.checks ?? []).entries()) {
      const timing = reportNight(claim, index + 1, check.timing);
      const wakes = [check.left, check.right].map((player) =>
        game.anyOf(
          game.script.map((role) =>
            game.allOf([hasAbilityAt(game, player, role, timing), wakesAt(game, player, role, timing)]),
          ),
        ),
      );
      report(game, claim, ctx, { timing, learned: game.boolSumEquals(wakes, check.count) });
    }
  },
  Clockmaker(game, claim, ctx) {
    if (claim.distance !== undefined)
      report(game, claim, ctx, {
        timing: reportNight(claim),
        learned: demonMinionDistance(game, claim.distance),
      });
  },
  Dreamer(game, claim, ctx) {
    const { player, roles } = claim;
    if (player === undefined || roles.length === 0) return;
    const timing = reportNight(claim);
    report(game, claim, ctx, {
      timing,
      learned: game.boolSumEquals(
        roles.map((role) => registersAsRole(game, player, role, timing)),
        1,
      ),
      // A Vortox shows two characters that the player does not have.
      vortoxFalse: game.allOf(roles.map((role) => game.characterAt(player, role, timing).not())),
    });
  },
  Empath(game, claim, ctx) {
    const { count } = claim;
    if (count === undefined) return;
    const timing = reportNight(claim);
    if (claim.timing === undefined) {
      const learned = registeredEvilCount(game, game.neighbors(claim.name), count, timing);
      return report(game, claim, ctx, { timing, learned });
    }
    const dead = deadAtInfo(game, ctx, timing);
    // On each side, a player is a neighbor if all closer players are dead.
    const evilNeighbor = (direction: 1 | -1): Bool => {
      let reached = game.constantBool(true);
      const options: Bool[] = [];
      for (const seat of seatsFrom(game, claim.name, direction)) {
        const died = dead.get(seat);
        const evil = registersAsEvil(game, seat, timing);
        if (!died) return game.anyOf([...options, game.allOf([reached, evil])]);
        options.push(game.allOf([reached, died.not(), evil]));
        reached = game.allOf([reached, died]);
      }
      throw new Error("Empath claims need at least one living neighbor in each direction.");
    };
    const learned = game.boolSumEquals([evilNeighbor(-1), evilNeighbor(1)], count);
    report(game, claim, ctx, { timing, learned });
  },
  Flowergirl(game, claim, ctx) {
    for (const vote of claim.votes ?? []) {
      // The Flowergirl learns at night about the votes of the previous day.
      const voteTiming =
        previousDayForNight(vote.timing) ?? (phaseOf(vote.timing).phase === "night" ? day(1) : vote.timing);
      const voted = game.anyOf(
        vote.voters.map((player) => registersAsCharacterType(game, player, "demon", voteTiming)),
      );
      report(game, claim, ctx, { timing: vote.timing, learned: agrees(voted, vote.demonVoted) });
    }
  },
  FortuneTeller(game, claim, ctx) {
    if (claim.checks.length === 0) return;
    const herrings = fortuneTellerRedHerrings(game, claim.name);
    for (const [index, check] of claim.checks.entries()) {
      const timing = check.timing ?? night(index + 1);
      const yes = game.anyOf(
        [check.left, check.right].flatMap((player) => [
          registersAsCharacterType(game, player, "demon", timing),
          herrings.get(player) ?? game.constantBool(false),
        ]),
      );
      report(game, claim, ctx, { timing, learned: agrees(yes, check.yes) });
    }
  },
  Juggler(game, claim, ctx) {
    const { correctCount } = claim;
    if (correctCount === undefined) return;
    const timing = reportNight(claim, 2);
    // The Juggler guesses on the day before it learns the count.
    const guessDay = day(Math.max(1, phaseOf(timing).round - 1));
    const correct = Object.entries(claim.guesses).map(([player, role]) =>
      registersAsRole(game, player, role, guessDay),
    );
    report(game, claim, ctx, { timing, learned: game.boolSumEquals(correct, correctCount) });
  },
  Shugenja(game, claim, ctx) {
    if (claim.evilDirection === undefined) return;
    const learned = nearestEvilDirection(game, claim.name, claim.evilDirection === "clockwise" ? 1 : -1);
    report(game, claim, ctx, { timing: reportNight(claim), learned });
  },
  Knight(game, claim, ctx) {
    const among = claim.noDemonAmong;
    if (among.length === 0) return;
    const learned = game.anyOf(among.map((player) => game.hasCharacterType(player, "demon"))).not();
    report(game, claim, ctx, { timing: reportNight(claim), learned });
  },
  VillageIdiot(game, claim, ctx) {
    for (const [index, check] of claim.checks.entries()) {
      const timing = reportNight(claim, index + 1, check.timing);
      const learned = registersAsAlignment(game, check.player, check.good ? "good" : "evil", timing);
      report(game, claim, ctx, { timing, learned });
    }
  },
  Legionary(game, claim, ctx) {
    for (const [index, entry] of (claim.counts ?? []).entries()) {
      const timing = entry.timing ?? night(index + 1);
      const living = ctx.facts.livingAt(timing);
      report(game, claim, ctx, { timing, learned: legionaryCount(game, claim.name, entry.count, living) });
    }
  },
  Noble(game, claim, ctx) {
    const one = claim.oneEvilAmong ?? [];
    if (one.length === 0 && claim.evilCount === undefined) return;
    const timing = reportNight(claim);
    const learned =
      one.length > 0
        ? registeredEvilCount(game, one, 1, timing)
        : registeredEvilCount(game, claim.among ?? [], claim.evilCount ?? 0, timing);
    report(game, claim, ctx, { timing, learned });
  },
  Oracle(game, claim, ctx) {
    const { count } = claim;
    if (count === undefined) return;
    const timing = timingOf(claim);
    const dead = [...deadAtInfo(game, ctx, timing)];
    const counts = (evil: (player: string) => Bool) =>
      game.boolSumEquals(
        dead.map(([player, died]) => game.allOf([died, evil(player)])),
        count,
      );
    report(game, claim, ctx, {
      timing,
      learned: counts((player) => registersAsEvil(game, player, night(1))),
      malfunctionLearned: counts((player) => game.isEvil(player)),
    });
  },
  Savant(game, claim, ctx) {
    if (claim.statements.length === 0) return;
    const timing = timingOf(claim);
    const learned = game.allOf(
      claim.statements.map(({ options }) =>
        savantStatement(
          game,
          options.map((source) => compile(source, game)),
          timing,
        ),
      ),
    );
    report(game, claim, ctx, { timing, learned });
  },
  Seamstress(game, claim, ctx) {
    if (claim.aligned === undefined) return;
    const timing = timingOf(claim);
    const [left, right] = claim.among;
    if (left === undefined || right === undefined) throw new Error("Seamstress needs two players.");
    // A player whose alignment changed registers with the new alignment.
    const evil = (player: string): Bool =>
      game.hasAlignmentOverrideAt(player, timing)
        ? game.isEvilAt(player, timing)
        : registersAsEvil(game, player, night(1));
    const different = game.boolSumEquals([evil(left), evil(right)], 1);
    report(game, claim, ctx, { timing, learned: agrees(different, !claim.aligned) });
    recordAbilityUse(game, claim, timing);
  },
};
