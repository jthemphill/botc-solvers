import type { CharacterName } from "../model/characters";
import { hasAbilityAt } from "../model/abilities";
import type { Bool, Game } from "../model/game";
import { soberAndHealthy } from "../model/health";
import { addInfoClaim, type InfoClaim } from "../model/info";
import { day, night, phaseOf, type Timing } from "../model/timing";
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

export type ClaimType = Claim["type"];
export type ClaimOf<T extends ClaimType> = Extract<Claim, { readonly type: T }>;
export type Rule<T extends ClaimType> = (game: Game, claim: ClaimOf<T>, ctx: ClaimContext) => void;
/** One optional rule for each claim type. */
export type Rules = { readonly [T in ClaimType]?: Rule<T> };
/** A report of the claimant. The default character is the claimed character. */
export type Report = Omit<InfoClaim, "player" | "role"> & { readonly role?: CharacterName };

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
export function timingOf(claim: Claim, index = 0, explicit?: Timing): Timing {
  const role = claimRole(claim.type);
  const timing = explicit ?? claim.timing ?? defaultTiming(role, index);
  if (timing === undefined) throw new Error(`${claim.name}'s ${role} info claim needs an explicit night or day.`);
  return timing;
}

export function agrees(value: Bool, expected: boolean): Bool {
  return expected ? value : value.not();
}

/** Is true when the claimant has the claimed ability and is sober and healthy. */
export function working(game: Game, claim: Claim, timing: Timing, healthTiming = timing): Bool {
  return game.allOf([
    hasAbilityAt(game, claim.name, claimRole(claim.type), timing),
    soberAndHealthy(game, claim.name, healthTiming),
  ]);
}

export function report(game: Game, claim: Claim, ctx: ClaimContext, info: Report): void {
  if (!ctx.ignoreReports) addInfoClaim(game, { ...info, player: claim.name, role: info.role ?? claimRole(claim.type) });
}

/** The claimant uses the ability one time. */
export function recordAbilityUse(game: Game, claim: Claim, timing: Timing): void {
  const role = claimRole(claim.type);
  const active = hasAbilityAt(game, claim.name, role, timing);
  game.addAbilityEvent({ kind: "use", player: claim.name, role, timing, active });
}

/** Returns a night and the day of the same round. */
export function nightAndDay(timing: Timing): Timing[] {
  const { phase, round } = phaseOf(timing);
  return phase === "night" ? [timing, day(round)] : [timing];
}
