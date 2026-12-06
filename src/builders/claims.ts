import { compile } from "../dsl/compile";
import { hasAbilityAt, isDemonAt, preventWakeAt, wakesAt } from "../model/abilities";
import { constrainSelection } from "../model/actions";
import type { CharacterName } from "../model/characters";
import { addPersistentDrunking, addRoleDrunking, puzzlemasterDrunk } from "../model/effects";
import type { Bool, Game } from "../model/game";
import {
  addDrunkSource,
  isDroisonedAt,
  noDashiiPoisonedAt,
  roleSoberAndHealthyAt,
  soberAndHealthy,
  soberAndHealthyBeforeOwn,
} from "../model/health";
import {
  addInfoClaim,
  addRoleClaim,
  fortuneTellerRedHerrings,
  malfunctionCountAt,
  setPossibleActualRoles,
  type InfoClaim,
} from "../model/info";
import {
  chefCount,
  registerDifferently,
  registeredEvilCount,
  registersAsAlignment,
  registersAsCharacterType,
  registersAsEvil,
  registersAsRole,
} from "../model/registration";
import { day, healthTimingForDayAbility, night, type Timing } from "../model/timing";
import type { Claim } from "../schema/puzzleDoc";
import type { TimelineFacts } from "./timeline";

/** One set of players that can be dead when a character gets its information. */
export type LifeOption = { readonly dead: ReadonlySet<string>; readonly activeIf: Bool };

export type ClaimContext = {
  readonly facts: TimelineFacts;
  /** Returns each set of dead players that is possible at this time. Exactly one option is active. */
  readonly lifeOptions: (timing: Timing) => readonly LifeOption[];
  /** The claim gives reports only. It is not a claim of a starting character. */
  readonly infoOnly: boolean;
  /** The claimant can be a Mutant that claims a Townsfolk character. */
  readonly mutantBluff: boolean;
  /** A report adds no constraint. The Storyteller of an Atheist game can give any information. */
  readonly ignoreReports: boolean;
};

type ClaimType = Claim["type"];
type ClaimOf<T extends ClaimType> = Extract<Claim, { readonly type: T }>;
type Rule<T extends ClaimType> = (game: Game, claim: ClaimOf<T>, ctx: ClaimContext) => void;
type Report = Omit<InfoClaim, "player" | "role">;

/** These characters get their information on the first night. */
const FIRST_NIGHT_REPORTS: ReadonlySet<CharacterName> = new Set([
  "Balloonist",
  "Chef",
  "Clockmaker",
  "Godfather",
  "Grandmother",
  "Investigator",
  "Knight",
  "Librarian",
  "Noble",
  "Shugenja",
  "Steward",
  "Washerwoman",
]);

/** These characters get one report each night. The report number gives the night. */
const NIGHTLY_REPORTS: ReadonlySet<CharacterName> = new Set([
  "Chambermaid",
  "Dreamer",
  "Empath",
  "Fortune Teller",
  "Legionary",
  "Mathematician",
  "Snake Charmer",
  "Solar Prodigy",
  "Village Idiot",
]);

/** Returns the character of a claim. A Prodigy claim uses the Solar Prodigy for its custom reports. */
export function claimRole(type: ClaimType): CharacterName {
  if (type === "FortuneTeller") return "Fortune Teller";
  if (type === "VillageIdiot") return "Village Idiot";
  return type === "Prodigy" ? "Solar Prodigy" : type;
}

function defaultTiming(role: CharacterName, index: number): Timing | undefined {
  if (role === "Juggler") return night(2);
  if (FIRST_NIGHT_REPORTS.has(role)) return night(1);
  return NIGHTLY_REPORTS.has(role) ? night(index + 1) : undefined;
}

/** Returns the time of report number `index`. The order is: the entry, the claim, the default of the character. */
function timingOf(claim: Claim, index = 0, explicit?: Timing): Timing {
  const role = claimRole(claim.type);
  const timing = explicit ?? claim.timing ?? defaultTiming(role, index);
  if (timing === undefined) throw new Error(`${claim.name}'s ${role} info claim needs an explicit night or day.`);
  return timing;
}

function agrees(value: Bool, expected: boolean): Bool {
  return expected ? value : value.not();
}

/** Is true when the claimant has the claimed ability and is sober and healthy. */
function working(game: Game, claim: Claim, timing: Timing, healthTiming = timing): Bool {
  return game.allOf([
    hasAbilityAt(game, claim.name, claimRole(claim.type), timing),
    soberAndHealthy(game, claim.name, healthTiming),
  ]);
}

function report(game: Game, claim: Claim, ctx: ClaimContext, info: Report): void {
  if (!ctx.ignoreReports) addInfoClaim(game, { player: claim.name, role: claimRole(claim.type), ...info });
}

/** The claimant uses the ability one time. */
function useAbility(game: Game, claim: Claim, timing: Timing): void {
  const role = claimRole(claim.type);
  const active = hasAbilityAt(game, claim.name, role, timing);
  game.addAbilityEvent({ kind: "use", player: claim.name, role, timing, active });
}

/** Returns a night and the day of the same round. */
function nightAndDay(timing: Timing): Timing[] {
  const round = /^night_(\d+)$/.exec(timing)?.[1];
  return round === undefined ? [timing] : [timing, day(Number(round))];
}

function roleAmong(game: Game, claim: ClaimOf<"Investigator" | "Washerwoman" | "Librarian">, ctx: ClaimContext): void {
  const { role } = claim;
  if (role === undefined) return;
  const timing = timingOf(claim);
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

/** The Sailor chooses one of the candidates. The chosen player is drunk at each of the affected times. */
function sailorDrunking(game: Game, sailor: string, timing: Timing, candidates: readonly string[]): void {
  const active = game.newBool();
  const targets = [...new Set(candidates)].map((player) => ({ player, target: game.newBool() }));
  const ownSources: Bool[] = [];
  for (const affected of nightAndDay(timing))
    for (const { player, target } of targets) {
      const source = game.allOf([active, target]);
      addDrunkSource(game, player, [affected], source);
      if (affected === timing) ownSources.push(source);
    }
  const healthy = soberAndHealthyBeforeOwn(game, sailor, timing, { kind: "drunk", sources: ownSources });
  game.equate(active, game.allOf([hasAbilityAt(game, sailor, "Sailor", timing), healthy]));
  constrainSelection(
    game,
    targets.map(({ target }) => target),
    1,
    active,
  );
}

/** A Savant statement has two options. Exactly one is true. With a Vortox, each option is false. */
function savantStatement(game: Game, options: readonly Bool[], timing: Timing): Bool {
  const exactlyOne = game.boolSumEquals(options, 1);
  if (!game.has("Vortox")) return exactlyOne;
  const vortox = roleSoberAndHealthyAt(game, "Vortox", timing);
  return game.anyOf([game.allOf([vortox.not(), exactlyOne]), game.allOf([vortox, game.anyOf(options)])]);
}

const RULES: { readonly [T in ClaimType]?: Rule<T> } = {
  Assassin(game, claim) {
    if (claim.target !== undefined) useAbility(game, claim, timingOf(claim));
  },
  Philosopher(game, claim) {
    if (claim.role === undefined) return;
    const timing = timingOf(claim);
    useAbility(game, claim, timing);
    const active = game.allOf([game.actualIs(claim.name, "Philosopher"), soberAndHealthy(game, claim.name, timing)]);
    game.addAbilityEvent({ kind: "gain", player: claim.name, role: claim.role, timing, active, source: "Philosopher" });
  },
  Courtier(game, claim) {
    const timings = claim.drunkTimings ?? [];
    if (claim.role === undefined || timings.length === 0) return;
    const timing = timingOf(claim);
    useAbility(game, claim, timing);
    addRoleDrunking(game, claim.role, timings, { activeIf: working(game, claim, timing) });
  },
  Klutz(game, claim) {
    if (claim.chosen !== undefined)
      game.addImplication(working(game, claim, timingOf(claim)), game.isGood(claim.chosen));
  },
  Puzzlemaster(game, claim) {
    for (const [index, guess] of (claim.guesses ?? []).entries()) {
      const timing = timingOf(claim, index, guess.timing);
      const active = working(game, claim, timing, healthTimingForDayAbility(timing));
      const correct = puzzlemasterDrunk(game, guess.player);
      const demon = game.hasCharacterType(guess.learnedDemon, "demon");
      game.addImplication(game.allOf([active, correct]), demon);
      game.addImplication(game.allOf([active, correct.not()]), demon.not());
    }
  },
  Slayer(game, claim, ctx) {
    const { target, killed } = claim;
    if (target === undefined || killed === undefined) return;
    const timing = timingOf(claim);
    const active = working(game, claim, timing, healthTimingForDayAbility(timing));
    if (killed) game.addTruth(active);
    game.addImplication(active, agrees(registersAsCharacterType(game, target, "demon", timing), killed));
    if (!killed) return;
    // The game continues after the shot. Thus a Scarlet Woman became the Demon (Scarlet Woman oldid=1807).
    const catches =
      ctx.facts.livingAt(timing).length >= 5 ? game.roleInPlay("Scarlet Woman") : game.constantBool(false);
    game.addImplication(game.hasCharacterType(target, "demon"), catches);
  },
  Virgin(game, claim) {
    const { nominator, executed } = claim;
    if (nominator === undefined || executed === undefined) return;
    const timing = timingOf(claim);
    const active = working(game, claim, timing, healthTimingForDayAbility(timing));
    if (executed) game.addTruth(active);
    game.addImplication(active, agrees(registersAsCharacterType(game, nominator, "townsfolk", night(1)), executed));
  },
  Prodigy(game, claim) {
    for (const [index, check] of claim.checks.entries()) {
      const timing = timingOf(claim, index, check.timing);
      const different = (): Bool => registerDifferently(game, check.chosen, check.learned, night(1));
      addInfoClaim(game, { player: claim.name, role: "Solar Prodigy", timing, learned: different().not() });
      addInfoClaim(game, { player: claim.name, role: "Lunar Prodigy", timing, learned: different() });
    }
  },
  Acrobat(game, claim) {
    for (const [index, choice] of (claim.choices ?? []).entries()) {
      const timing = timingOf(claim, index, choice.timing);
      const active = working(game, claim, timing);
      const droisoned = game.anyOf([
        isDroisonedAt(game, choice.player, timing),
        noDashiiPoisonedAt(game, choice.player, timing),
      ]);
      if (choice.died) game.addTruth(active);
      game.addImplication(active, agrees(droisoned, choice.died));
    }
  },
  Sailor(game, claim) {
    for (const [index, choice] of (claim.choices ?? []).entries())
      sailorDrunking(game, claim.name, timingOf(claim, index, choice.timing), [claim.name, choice.player]);
  },
  Innkeeper(game, claim) {
    for (const [index, { players, timing: explicit }] of (claim.choices ?? []).entries()) {
      if (players.length !== 2 || new Set(players).size !== 2 || players.includes(claim.name)) continue;
      const timing = timingOf(claim, index, explicit);
      addPersistentDrunking(game, nightAndDay(timing), {
        activeIf: working(game, claim, timing),
        excludedPlayers: game.players.filter((player) => !players.includes(player)),
      });
    }
  },
  Exorcist(game, claim) {
    for (const [index, choice] of (claim.choices ?? []).entries()) {
      const timing = timingOf(claim, index, choice.timing);
      preventWakeAt(game, choice.player, timing, working(game, claim, timing));
    }
  },
  Godfather(game, claim, ctx) {
    const claimed = claim.outsiderRoles ?? [];
    if (claimed.length === 0) return;
    const learned = game.allOf(
      game.rolesOfType("outsider").map((role) => agrees(game.roleInPlay(role), claimed.includes(role))),
    );
    report(game, claim, ctx, { timing: timingOf(claim), learned });
  },
  Grandmother(game, claim, ctx) {
    const { grandchild, role } = claim;
    if (grandchild === undefined || role === undefined) return;
    const timing = timingOf(claim);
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
    const timing = timingOf(claim);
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
    for (const { player, demon, timing } of claim.checks)
      report(game, claim, ctx, { timing, learned: agrees(isDemonAt(game, player, timing), demon) });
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
      timing: timingOf(claim),
      learned: game.allOf(pairs.map((pair) => sameType(pair).not())),
    });
  },
  Chef(game, claim, ctx) {
    if (claim.count === undefined) return;
    const timing = timingOf(claim);
    report(game, claim, ctx, { timing, learned: chefCount(game, claim.count, timing) });
  },
  Steward(game, claim, ctx) {
    if (claim.goodPlayer !== undefined)
      report(game, claim, ctx, { timing: timingOf(claim), learned: game.isGood(claim.goodPlayer) });
  },
  Chambermaid(game, claim, ctx) {
    for (const [index, check] of (claim.checks ?? []).entries()) {
      const timing = timingOf(claim, index, check.timing);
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
      report(game, claim, ctx, { timing: timingOf(claim), learned: demonMinionDistance(game, claim.distance) });
  },
  Dreamer(game, claim, ctx) {
    const { player, roles } = claim;
    if (player === undefined || roles.length === 0) return;
    const timing = timingOf(claim);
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
    const timing = timingOf(claim);
    const evilNeighbors = (neighbors: readonly string[]): Bool => registeredEvilCount(game, neighbors, count, timing);
    // The Empath reads its nearest living neighbors. A death in the same night can change them.
    const learned =
      claim.timing === undefined
        ? evilNeighbors(game.neighbors(claim.name))
        : game.anyOf(
            ctx
              .lifeOptions(timing)
              .map(({ dead, activeIf }) =>
                game.allOf([activeIf, evilNeighbors(ctx.facts.neighbors(claim.name, dead))]),
              ),
          );
    report(game, claim, ctx, { timing, learned });
  },
  Flowergirl(game, claim, ctx) {
    for (const vote of claim.votes ?? []) {
      // The Flowergirl learns at night about the votes of the previous day.
      const round = /^night_(\d+)$/.exec(vote.timing)?.[1];
      const voteTiming = round === undefined ? vote.timing : day(Math.max(1, Number(round) - 1));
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
    const timing = timingOf(claim);
    // The Juggler guesses on the day before it learns the count.
    const guessDay = day(Math.max(1, Number(timing.split("_")[1]) - 1));
    const correct = Object.entries(claim.guesses).map(([player, role]) =>
      registersAsRole(game, player, role, guessDay),
    );
    report(game, claim, ctx, { timing, learned: game.boolSumEquals(correct, correctCount) });
  },
  Shugenja(game, claim, ctx) {
    if (claim.evilDirection === undefined) return;
    const learned = nearestEvilDirection(game, claim.name, claim.evilDirection === "clockwise" ? 1 : -1);
    report(game, claim, ctx, { timing: timingOf(claim), learned });
  },
  Knight(game, claim, ctx) {
    const among = claim.noDemonAmong;
    if (among.length > 2) throw new Error("Knight claims can include at most 2 non-Demon players.");
    if (among.length === 0) return;
    const learned = game.anyOf(among.map((player) => game.hasCharacterType(player, "demon"))).not();
    report(game, claim, ctx, { timing: timingOf(claim), learned });
  },
  VillageIdiot(game, claim, ctx) {
    for (const [index, check] of claim.checks.entries()) {
      const timing = timingOf(claim, index, check.timing);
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
    const timing = timingOf(claim);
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
    // The Oracle counts the dead evil players. A death in the same night can change the count.
    const counts = (evil: (players: readonly string[]) => Bool): Bool =>
      game.anyOf(
        ctx
          .lifeOptions(timing)
          .map(({ dead, activeIf }) => game.allOf([activeIf, evil(game.players.filter((player) => dead.has(player)))])),
      );
    report(game, claim, ctx, {
      timing,
      learned: counts((players) => registeredEvilCount(game, players, count, night(1))),
      malfunctionLearned: counts((players) =>
        game.boolSumEquals(
          players.map((player) => game.isEvil(player)),
          count,
        ),
      ),
    });
  },
  Savant(game, claim, ctx) {
    if (claim.statements.length === 0) return;
    const timing = timingOf(claim);
    const compileCtx = { players: game.players, script: game.script };
    const learned = game.allOf(
      claim.statements.map(({ options }) =>
        savantStatement(
          game,
          options.map((source) => compile(source, game, compileCtx)),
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
    useAbility(game, claim, timing);
  },
};

function runRule<T extends ClaimType>(type: T, claim: ClaimOf<T>, game: Game, ctx: ClaimContext): void {
  RULES[type]?.(game, claim, ctx);
}

/** A Prodigy claimant does not know which Prodigy it is. An evil player or the Drunk can make the claim also. */
function prodigyRoles(game: Game): CharacterName[] {
  return ["Solar Prodigy", "Lunar Prodigy", ...game.rolesAligned("evil"), "Drunk"];
}

/** Applies the claim of one player: the claimed character, the reports of its ability, and the custom reports. */
export function applyClaim(game: Game, claim: Claim, ctx: ClaimContext): void {
  if (claim.type === "Prodigy")
    setPossibleActualRoles(game, claim.name, claim.possibleActualRoles ?? prodigyRoles(game));
  else if (!ctx.infoOnly)
    addRoleClaim(game, {
      player: claim.name,
      apparentRole: claimRole(claim.type),
      alignment: claim.alignment,
      possibleActualRoles: claim.possibleActualRoles,
      mutantBluff: ctx.mutantBluff,
      timing: claim.roleTiming ?? night(1),
    });
  runRule(claim.type, claim, game, ctx);
  for (const info of claim.info ?? []) {
    const expression = info.expression?.trim() ?? "";
    if (expression === "") continue;
    const learned = compile(expression, game, { players: game.players, script: game.script });
    report(game, claim, ctx, { timing: timingOf(claim, 0, info.timing), learned });
  }
}
