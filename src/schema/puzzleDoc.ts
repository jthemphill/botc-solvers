import { CHARACTER_NAMES, type CharacterName, isCharacterName } from "../model/characters";
import type { Timing } from "../model/timing";
import type { Field, Fields, Kind } from "./claimField";
import { BARE_FIELDS, CLAIM_SPECS, SHARED_FIELDS } from "./claimSpec";

export type PuzzleDoc = {
  readonly title?: string;
  readonly players: readonly string[];
  readonly script: readonly CharacterName[];
  readonly setup?: "standard" | "none" | "atheist";
  readonly uniqueCharacters?: boolean;
  readonly noKillSinking?: boolean;
  readonly constraints?: readonly PuzzleConstraintDoc[];
  readonly timeline?: readonly TimelineEventDoc[];
  readonly claims: readonly Claim[];
};

export type PuzzleConstraintDoc = {
  readonly source?: string;
  readonly kind?: "fact" | "assumption";
  readonly expression: string;
};

const TIMELINE_DEATH_EVENT_TYPES = [
  "nominationDeath",
  "witchCurse",
  "slayerShot",
  "execution",
  "nightDeath",
  "tinkerDeath",
  "doomsayerDeath",
] as const;

export const TIMELINE_EVENT_TYPES = [...TIMELINE_DEATH_EVENT_TYPES, "survivedExecution", "resurrection"] as const;

export type TimelineEventType = (typeof TIMELINE_EVENT_TYPES)[number];

export type TimelineEventDoc = {
  readonly timing: Timing;
  readonly type: TimelineEventType;
  readonly players: readonly string[];
  readonly caller?: string;
  readonly sourceActedBeforeDeath?: boolean;
};

export function isTimelineDeathEvent(event: TimelineEventDoc): boolean {
  return TIMELINE_DEATH_EVENT_TYPES.some((type) => type === event.type);
}

/** The value type of each field kind that does not depend on the properties of the field. */
type SimpleValue = {
  player: string;
  players: readonly string[];
  pair: readonly string[];
  pairs: readonly (readonly [string, string])[];
  role: CharacterName;
  roles: readonly CharacterName[];
  guesses: Readonly<Record<string, CharacterName>>;
  timing: Timing;
  timings: readonly Timing[];
  text: string;
  expression: string;
  expressions: readonly string[];
  number: number;
  boolean: boolean;
  gained: GainedAbilityDoc;
};

type Value<F> = F extends { kind: "enum"; options: readonly (infer Option)[] }
  ? Option
  : F extends { kind: "rows"; fields: infer Row }
    ? readonly Shape<Row>[]
    : F extends { kind: infer K extends keyof SimpleValue }
      ? SimpleValue[K]
      : never;

type RequiredKey<F> = { [K in keyof F]: F[K] extends { required: true } ? K : never }[keyof F];

/** The document type of a record that has the given fields. */
type Shape<F> = { readonly [K in RequiredKey<F>]: Value<F[K]> } & {
  readonly [K in Exclude<keyof F, RequiredKey<F>>]?: Value<F[K]>;
};

type StructuredClaimType = keyof typeof CLAIM_SPECS;

/** The solver does not support a bare claim of these characters. The first two have a structured claim type. */
const NO_BARE_CLAIM = ["Fortune Teller", "Village Idiot", "Fang Gu", "Lleech", "Monk", "Vigormortis"] as const;

type BareClaimType = Exclude<CharacterName, StructuredClaimType | (typeof NO_BARE_CLAIM)[number]>;

type Shared = Shape<typeof SHARED_FIELDS>;
type ClaimMap = { [T in StructuredClaimType]: { readonly type: T } & Shared & Shape<(typeof CLAIM_SPECS)[T]> };

/** A claim of a type that has reports. */
export type StructuredClaim<T extends StructuredClaimType = StructuredClaimType> = { [K in T]: ClaimMap[K] }[T];

/** A claim is the reports of one player about one character. The claim spec gives the fields of each claim type. */
export type Claim = StructuredClaim | ({ readonly type: BareClaimType } & Shared);
export type ClaimOf<T extends Claim["type"]> = Extract<Claim, { type: T }>;

type WithoutName<C> = C extends unknown ? Omit<C, "name"> : never;

/** A claim about the ability that a Philosopher gained. It uses the name of the Philosopher claim. */
type GainedAbilityDoc = WithoutName<Claim>;

/** A claim, a gained ability, or a row, as the code that walks the claim spec reads it. */
export type FieldRecord = Readonly<Record<string, unknown>>;

export function isRecord(value: unknown): value is FieldRecord {
  return typeof value === "object" && value !== null && !Array.isArray(value);
}

/** Returns the value as a list. A value that is not a list gives an empty list. */
export function listOf(value: unknown): readonly unknown[] {
  return Array.isArray(value) ? value : [];
}

/** Returns each entry of a list with its position. A list entry has no identity, so the position is its key. */
export function positioned<T>(
  list: readonly T[],
): { readonly key: string; readonly index: number; readonly entry: T }[] {
  return list.map((entry, index) => ({ key: String(index), index, entry }));
}

/** Returns the record as a claim. Call this function only for a record that agrees with the claim spec. */
export function claimFromRecord(record: FieldRecord): Claim {
  // The claim type is a mapped type of the claim spec. The compiler cannot follow a walk over the spec.
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion
  return record as Claim;
}

function isStructuredClaimType(type: string): type is StructuredClaimType {
  return Object.hasOwn(CLAIM_SPECS, type);
}

function isBareClaimType(type: string): type is BareClaimType {
  return isCharacterName(type) && !isStructuredClaimType(type) && !NO_BARE_CLAIM.some((role) => role === type);
}

export function isStructuredClaim(claim: Claim): claim is StructuredClaim {
  return isStructuredClaimType(claim.type);
}

export function isClaimType(type: string): type is Claim["type"] {
  return isStructuredClaimType(type) || isBareClaimType(type);
}

const STRUCTURED_CLAIM_TYPES = Object.keys(CLAIM_SPECS).filter(isStructuredClaimType);
/** The claim types that have no reports. */
export const BARE_CLAIM_TYPES = CHARACTER_NAMES.filter(isBareClaimType);
export const SUPPORTED_CLAIM_TYPES: ReadonlySet<Claim["type"]> = new Set([
  ...STRUCTURED_CLAIM_TYPES,
  ...BARE_CLAIM_TYPES,
]);

const SPECS: Readonly<Record<string, Fields>> = CLAIM_SPECS;
const { name: _name, ...GAINED_SHARED_FIELDS } = SHARED_FIELDS;

/** Returns the fields of the reports of a claim type. */
export function reportFields(type: string): Fields {
  return SPECS[type] ?? BARE_FIELDS;
}

/** Returns the claim type of a claim or of a gained ability. */
export function typeOf(record: FieldRecord): string {
  const { type } = record;
  return typeof type === "string" ? type : "";
}

/** Returns all fields of a claim. */
export function claimFields(claim: FieldRecord): Fields {
  return { ...SHARED_FIELDS, ...reportFields(typeOf(claim)) };
}

/** Returns all fields of a gained ability. A gained ability has no name. */
export function gainedFields(gained: FieldRecord): Fields {
  return { ...GAINED_SHARED_FIELDS, ...reportFields(typeOf(gained)) };
}

const CLAIM_ROLE_NAMES: Readonly<Record<string, CharacterName>> = {
  FortuneTeller: "Fortune Teller",
  VillageIdiot: "Village Idiot",
};

/** Returns the character of a claim type. A Prodigy claim has no single character. */
export function claimRoleName(type: string): CharacterName | undefined {
  const role = CLAIM_ROLE_NAMES[type] ?? type;
  return isCharacterName(role) ? role : undefined;
}

/** Returns the structured claim type for a character, if the character has one. */
export function structuredClaimTypeForRole(role: CharacterName): StructuredClaimType | undefined {
  return STRUCTURED_CLAIM_TYPES.find((type) => claimRoleName(type) === role);
}

/** Returns the claim about the gained ability, with the name of the Philosopher. */
export function gainedAbilityClaim(claim: ClaimOf<"Philosopher">): Claim | undefined {
  return claim.gained === undefined ? undefined : claimFromRecord({ ...claim.gained, name: claim.name });
}

/** The value of a required field that has no `empty` value. An absent value has no entry. */
const REQUIRED_EMPTY: { readonly [K in Kind]?: unknown } = {
  player: "",
  players: [],
  pair: [],
  pairs: [],
  roles: [],
  guesses: {},
  timings: [],
  text: "",
  expression: "",
  expressions: [],
  number: 0,
  boolean: false,
  rows: [],
};

/** Returns the value of the field in a new claim or a new row. An absent field has the value `undefined`. */
export function emptyValue(field: Field): unknown {
  return field.empty ?? (field.required === true ? REQUIRED_EMPTY[field.kind] : undefined);
}

/** Returns the list as the document stores it. An optional list that has no `empty` value is absent when empty. */
export function listValue(field: Field, list: readonly unknown[]): unknown {
  return list.length === 0 && emptyValue(field) === undefined ? undefined : list;
}

/** Returns a record with the value of each field in a new claim or a new row. */
export function emptyRecord(fields: Fields): FieldRecord {
  return Object.fromEntries(
    Object.entries(fields).flatMap(([key, field]) => {
      const value = emptyValue(field);
      return value === undefined ? [] : [[key, value]];
    }),
  );
}

export function makeEmptyClaim(type: Claim["type"], name: string): Claim {
  return claimFromRecord({ type, name, ...emptyRecord(reportFields(type)) });
}
