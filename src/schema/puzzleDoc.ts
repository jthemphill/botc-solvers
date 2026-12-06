import type { CharacterName } from "../model/characters";
import type { Timing } from "../model/timing";

export interface PuzzleDoc {
  readonly title?: string;
  readonly players: readonly string[];
  readonly script: readonly CharacterName[];
  readonly setup?: "standard" | "none" | "atheist";
  readonly uniqueCharacters?: boolean;
  readonly noKillSinking?: boolean;
  readonly constraints?: readonly PuzzleConstraintDoc[];
  readonly timeline?: readonly TimelineEventDoc[];
  readonly claims: readonly Claim[];
}

export interface PuzzleConstraintDoc {
  readonly source?: string;
  readonly kind?: "fact" | "assumption";
  readonly expression: string;
}

export type TimelineEventType =
  | "nominationDeath"
  | "witchCurse"
  | "slayerShot"
  | "execution"
  | "survivedExecution"
  | "nightDeath"
  | "tinkerDeath"
  | "resurrection"
  | "doomsayerDeath";

export interface TimelineEventDoc {
  readonly timing: Timing;
  readonly type: TimelineEventType;
  readonly players: readonly string[];
  readonly caller?: string;
  readonly sourceActedBeforeDeath?: boolean;
}

export const TIMELINE_DEATH_EVENT_TYPES = [
  "nominationDeath",
  "witchCurse",
  "slayerShot",
  "execution",
  "nightDeath",
  "tinkerDeath",
  "doomsayerDeath",
] as const satisfies readonly TimelineEventType[];

export const TIMELINE_EVENT_TYPES = [
  ...TIMELINE_DEATH_EVENT_TYPES,
  "survivedExecution",
  "resurrection",
] as const satisfies readonly TimelineEventType[];

export function isTimelineDeathEvent(event: TimelineEventDoc): boolean {
  return (TIMELINE_DEATH_EVENT_TYPES as readonly string[]).includes(event.type);
}

export type Claim =
  | AssassinClaim
  | AcrobatClaim
  | InvestigatorClaim
  | LibrarianClaim
  | WasherwomanClaim
  | ChefClaim
  | ChambermaidClaim
  | EmpathClaim
  | ExorcistClaim
  | DevilsAdvocateClaim
  | GodfatherClaim
  | GrandmotherClaim
  | InnkeeperClaim
  | FlowergirlClaim
  | FortuneTellerClaim
  | UndertakerClaim
  | LegionaryClaim
  | NobleClaim
  | OracleClaim
  | ProfessorClaim
  | SailorClaim
  | StewardClaim
  | KnightClaim
  | GamblerClaim
  | GossipClaim
  | PhilosopherClaim
  | PrincessClaim
  | ProdigyClaim
  | PuzzlemasterClaim
  | SeamstressClaim
  | JugglerClaim
  | DreamerClaim
  | ShugenjaClaim
  | ClockmakerClaim
  | CourtierClaim
  | MathematicianClaim
  | TownCrierClaim
  | RavenkeeperClaim
  | SageClaim
  | SlayerClaim
  | SnakeCharmerClaim
  | VillageIdiotClaim
  | KlutzClaim
  | VirginClaim
  | BalloonistClaim
  | SavantClaim
  | NightwatchmanClaim
  | MoonchildClaim
  | GoonClaim
  | BareClaim;

interface BaseClaim {
  /** Role claims use the initial character by default. This field gives the phase of a later character claim. */
  readonly roleTiming?: Timing;
  readonly source?: string;
  readonly name: string;
  readonly timing?: Timing;
  readonly alignment?: "good" | "evil";
  readonly possibleActualRoles?: readonly CharacterName[];
  readonly heardWidowCall?: boolean;
  readonly knownEvilTwin?: string;
  readonly nightwatchmanPings?: readonly NightwatchmanPingDoc[];
  readonly info?: readonly CustomInfoStatementDoc[];
}

export interface NightwatchmanPingDoc {
  readonly player: string;
  readonly timing: Timing;
}

export interface CustomInfoStatementDoc {
  readonly timing?: Timing;
  readonly role?: CharacterName;
  readonly expression?: string;
}

export interface AcrobatChoiceDoc {
  readonly player: string;
  readonly timing?: Timing;
  readonly died: boolean;
}

export interface AcrobatClaim extends BaseClaim {
  readonly type: "Acrobat";
  readonly choices?: readonly AcrobatChoiceDoc[];
}

export interface AssassinClaim extends BaseClaim {
  readonly type: "Assassin";
  readonly target?: string;
}

export interface InvestigatorClaim extends BaseClaim {
  readonly type: "Investigator";
  readonly role?: CharacterName;
  readonly among: readonly string[];
}

export interface LibrarianClaim extends BaseClaim {
  readonly type: "Librarian";
  readonly role?: CharacterName;
  readonly among?: readonly string[];
}

export interface WasherwomanClaim extends BaseClaim {
  readonly type: "Washerwoman";
  readonly role?: CharacterName;
  readonly among: readonly string[];
}

export interface ChefClaim extends BaseClaim {
  readonly type: "Chef";
  readonly count?: number;
}

export interface ChambermaidCheckDoc {
  readonly left: string;
  readonly right: string;
  readonly count: number;
  readonly timing?: Timing;
}

export interface ChambermaidClaim extends BaseClaim {
  readonly type: "Chambermaid";
  readonly checks?: readonly ChambermaidCheckDoc[];
}

export interface EmpathClaim extends BaseClaim {
  readonly type: "Empath";
  readonly count?: number;
}

export interface ExorcistChoiceDoc {
  readonly player: string;
  readonly timing?: Timing;
}

export interface ExorcistClaim extends BaseClaim {
  readonly type: "Exorcist";
  readonly choices?: readonly ExorcistChoiceDoc[];
}

export interface InnkeeperChoiceDoc {
  readonly players: readonly string[];
  readonly timing?: Timing;
}

export interface InnkeeperClaim extends BaseClaim {
  readonly type: "Innkeeper";
  readonly choices?: readonly InnkeeperChoiceDoc[];
}

export interface NightlyPlayerChoiceDoc {
  readonly player: string;
  readonly timing?: Timing;
}

export interface DevilsAdvocateClaim extends BaseClaim {
  readonly type: "Devil's Advocate";
  readonly choices?: readonly NightlyPlayerChoiceDoc[];
}

export interface SailorClaim extends BaseClaim {
  readonly type: "Sailor";
  readonly choices?: readonly NightlyPlayerChoiceDoc[];
}

export interface GrandmotherClaim extends BaseClaim {
  readonly type: "Grandmother";
  readonly grandchild?: string;
  readonly role?: CharacterName;
}

export interface GodfatherClaim extends BaseClaim {
  readonly type: "Godfather";
  readonly outsiderRoles?: readonly CharacterName[];
  readonly choices?: readonly NightlyPlayerChoiceDoc[];
}

export interface GoonAlignmentDoc {
  readonly timing: Timing;
  readonly alignment: "good" | "evil";
}

/** A Goon can report its alignment at given times. */
export interface GoonClaim extends BaseClaim {
  readonly type: "Goon";
  readonly alignments?: readonly GoonAlignmentDoc[];
}

export interface MoonchildClaim extends BaseClaim {
  readonly type: "Moonchild";
  readonly chosen?: string;
}

export interface FortuneTellerCheckDoc {
  readonly left: string;
  readonly right: string;
  readonly yes: boolean;
  readonly timing?: Timing;
}

export interface FlowergirlVoteDoc {
  readonly timing: Timing;
  readonly voters: readonly string[];
  readonly demonVoted: boolean;
}

export interface FlowergirlClaim extends BaseClaim {
  readonly type: "Flowergirl";
  readonly votes?: readonly FlowergirlVoteDoc[];
}

export interface FortuneTellerClaim extends BaseClaim {
  readonly type: "FortuneTeller";
  readonly checks: readonly FortuneTellerCheckDoc[];
}

export interface UndertakerClaim extends BaseClaim {
  readonly type: "Undertaker";
  readonly player?: string;
  readonly role?: CharacterName;
}

export interface LegionaryCountDoc {
  readonly count: number;
  readonly timing?: Timing;
  readonly alivePlayers?: readonly string[];
}

export interface LegionaryClaim extends BaseClaim {
  readonly type: "Legionary";
  readonly counts?: readonly LegionaryCountDoc[];
}

export interface NobleClaim extends BaseClaim {
  readonly type: "Noble";
  readonly oneEvilAmong?: readonly string[];
  readonly among?: readonly string[];
  readonly evilCount?: number;
}

export interface OracleClaim extends BaseClaim {
  readonly type: "Oracle";
  readonly count?: number;
}

export interface ProfessorClaim extends BaseClaim {
  readonly type: "Professor";
  readonly target?: string;
}

export interface StewardClaim extends BaseClaim {
  readonly type: "Steward";
  readonly goodPlayer?: string;
}

export interface KnightClaim extends BaseClaim {
  readonly type: "Knight";
  readonly noDemonAmong: readonly string[];
}

export interface GamblerGuessDoc {
  readonly player: string;
  readonly role: CharacterName;
  readonly timing?: Timing;
}

export interface GamblerClaim extends BaseClaim {
  readonly type: "Gambler";
  readonly guesses?: readonly GamblerGuessDoc[];
}

export interface GossipStatementDoc {
  readonly expression: string;
  readonly timing?: Timing;
}

export interface GossipClaim extends BaseClaim {
  readonly type: "Gossip";
  readonly statements?: readonly GossipStatementDoc[];
}

/** A claim about the ability that a Philosopher gained. It uses the name of the Philosopher claim. */
export type GainedAbilityDoc = Claim extends infer C ? (C extends Claim ? Omit<C, "name"> : never) : never;

export interface PhilosopherClaim extends BaseClaim {
  readonly type: "Philosopher";
  readonly role?: CharacterName;
  /** The reports from the ability of the chosen character. */
  readonly gained?: GainedAbilityDoc;
}

/** Returns the claim about the gained ability, with the name of the Philosopher. */
export function gainedAbilityClaim(claim: PhilosopherClaim): Claim | undefined {
  return claim.gained === undefined ? undefined : ({ ...claim.gained, name: claim.name } as Claim);
}

export function withoutName(claim: Claim): GainedAbilityDoc {
  const { name: _name, ...rest } = claim;
  return rest as GainedAbilityDoc;
}

const CLAIM_ROLE_NAMES: Readonly<Record<string, string>> = {
  FortuneTeller: "Fortune Teller",
  VillageIdiot: "Village Idiot",
};

/** Returns the character name for a claim type. */
export function claimRoleName(type: string): string {
  return CLAIM_ROLE_NAMES[type] ?? type;
}

/** Returns the structured claim type for a character, if the character has one. */
export function structuredClaimTypeForRole(role: string): Claim["type"] | undefined {
  return (STRUCTURED_CLAIM_TYPES as readonly string[]).find((type) => claimRoleName(type) === role) as
    Claim["type"] | undefined;
}

export interface PrincessNominationDoc {
  readonly player: string;
  readonly timing?: Timing;
}

export interface PrincessClaim extends BaseClaim {
  readonly type: "Princess";
  readonly nominations?: readonly PrincessNominationDoc[];
}

export interface ProdigyCheckDoc {
  readonly chosen: string;
  readonly learned: string;
  readonly timing?: Timing;
}

export interface ProdigyClaim extends BaseClaim {
  readonly type: "Prodigy";
  readonly checks: readonly ProdigyCheckDoc[];
}

export interface PuzzlemasterGuessDoc {
  readonly player: string;
  readonly learnedDemon: string;
  readonly timing?: Timing;
}

export interface PuzzlemasterClaim extends BaseClaim {
  readonly type: "Puzzlemaster";
  readonly guesses?: readonly PuzzlemasterGuessDoc[];
}

export interface SeamstressClaim extends BaseClaim {
  readonly type: "Seamstress";
  readonly among: readonly string[];
  readonly aligned?: boolean;
}

export interface JugglerClaim extends BaseClaim {
  readonly type: "Juggler";
  readonly guesses: Readonly<Record<string, CharacterName>>;
  readonly correctCount?: number;
}

export interface DreamerClaim extends BaseClaim {
  readonly type: "Dreamer";
  readonly player?: string;
  readonly roles: readonly CharacterName[];
}

export interface ShugenjaClaim extends BaseClaim {
  readonly type: "Shugenja";
  readonly evilDirection?: "clockwise" | "anticlockwise";
}

export interface ClockmakerClaim extends BaseClaim {
  readonly type: "Clockmaker";
  readonly distance?: number;
}

export interface CourtierClaim extends BaseClaim {
  readonly type: "Courtier";
  readonly role?: CharacterName;
  readonly drunkTimings?: readonly Timing[];
}

export interface MathematicianCountDoc {
  readonly timing: Timing;
  readonly count: number;
}

export interface MathematicianClaim extends BaseClaim {
  readonly type: "Mathematician";
  readonly malfunctions?: readonly MathematicianCountDoc[];
}

export interface TownCrierCheckDoc {
  readonly timing: Timing;
  readonly nominators: readonly string[];
  readonly minionNominated: boolean;
}

export interface TownCrierClaim extends BaseClaim {
  readonly type: "Town Crier";
  readonly checks: readonly TownCrierCheckDoc[];
}

export interface RavenkeeperClaim extends BaseClaim {
  readonly type: "Ravenkeeper";
  readonly player?: string;
  readonly role?: CharacterName;
}

export interface SageClaim extends BaseClaim {
  readonly type: "Sage";
  readonly demonAmong?: readonly string[];
}

export interface SlayerClaim extends BaseClaim {
  readonly type: "Slayer";
  readonly target?: string;
  readonly killed?: boolean;
  readonly gameContinued?: boolean;
}

export interface SnakeCharmerCheckDoc {
  readonly player: string;
  readonly demon: boolean;
  readonly timing: Timing;
}

export interface SnakeCharmerClaim extends BaseClaim {
  readonly type: "Snake Charmer";
  readonly checks: readonly SnakeCharmerCheckDoc[];
}

export interface VillageIdiotCheckDoc {
  readonly player: string;
  readonly good: boolean;
  readonly timing?: Timing;
}

export interface VillageIdiotClaim extends BaseClaim {
  readonly type: "VillageIdiot";
  readonly checks: readonly VillageIdiotCheckDoc[];
}

export interface KlutzClaim extends BaseClaim {
  readonly type: "Klutz";
  readonly chosen?: string;
}

export interface VirginClaim extends BaseClaim {
  readonly type: "Virgin";
  readonly nominator?: string;
  readonly executed?: boolean;
}

export interface BalloonistClaim extends BaseClaim {
  readonly type: "Balloonist";
  readonly differentCharacterTypePairs: readonly (readonly [string, string])[];
}

export interface SavantStatementDoc {
  readonly options: readonly string[];
}

export interface SavantClaim extends BaseClaim {
  readonly type: "Savant";
  readonly statements: readonly SavantStatementDoc[];
}

export interface NightwatchmanClaim extends BaseClaim {
  readonly type: "Nightwatchman";
  readonly chosen?: string;
  readonly learned?: boolean;
  readonly confirmedByChosen?: boolean;
}

export const BARE_CLAIM_TYPES = [
  "Alsaahir",
  "Artist",
  "Atheist",
  "Baron",
  "Boffin",
  "Butler",
  "Barber",
  "Cerenovus",
  "Damsel",
  "Drunk",
  "Evil Twin",
  "Fool",
  "Golem",
  "Goblin",
  "Hermit",
  "Imp",
  "Kazali",
  "Legion",
  "Leviathan",
  "Lord of Typhon",
  "Lunar Prodigy",
  "Lunatic",
  "Marionette",
  "Mastermind",
  "Mayor",
  "Minstrel",
  "Mutant",
  "No Dashii",
  "Pacifist",
  "Pit-Hag",
  "Po",
  "Poisoner",
  "Politician",
  "Poppy Grower",
  "Pukka",
  "Recluse",
  "Riot",
  "Saint",
  "Scarlet Woman",
  "Shabaloth",
  "Soldier",
  "Solar Prodigy",
  "Spy",
  "Sweetheart",
  "Tea Lady",
  "Tinker",
  "Vortox",
  "Widow",
  "Witch",
  "Xaan",
  "Zombuul",
] as const;

export type BareClaimType = (typeof BARE_CLAIM_TYPES)[number];

export interface BareClaim extends BaseClaim {
  readonly type: BareClaimType;
}

export const STRUCTURED_CLAIM_TYPES = [
  "Assassin",
  "Acrobat",
  "Investigator",
  "Librarian",
  "Washerwoman",
  "Chef",
  "Chambermaid",
  "Empath",
  "Exorcist",
  "Devil's Advocate",
  "Godfather",
  "Grandmother",
  "Innkeeper",
  "Flowergirl",
  "FortuneTeller",
  "Undertaker",
  "Legionary",
  "Noble",
  "Oracle",
  "Professor",
  "Sailor",
  "Steward",
  "Knight",
  "Gambler",
  "Gossip",
  "Philosopher",
  "Princess",
  "Prodigy",
  "Puzzlemaster",
  "Seamstress",
  "Juggler",
  "Dreamer",
  "Shugenja",
  "Clockmaker",
  "Courtier",
  "Mathematician",
  "Town Crier",
  "Ravenkeeper",
  "Sage",
  "Slayer",
  "Snake Charmer",
  "VillageIdiot",
  "Klutz",
  "Virgin",
  "Balloonist",
  "Savant",
  "Nightwatchman",
  "Moonchild",
  "Goon",
] as const satisfies readonly Claim["type"][];

export const SUPPORTED_CLAIM_TYPES = new Set<Claim["type"]>([...STRUCTURED_CLAIM_TYPES, ...BARE_CLAIM_TYPES]);
