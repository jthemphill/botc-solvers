import { type CharacterName, isCharacterName } from "../model/characters";
import { isTiming, type Timing } from "../model/timing";
import type { Field, Fields, Kind } from "./claimField";
import {
  type Claim,
  claimFields,
  claimFromRecord,
  claimRoleName,
  type FieldRecord,
  gainedFields,
  isClaimType,
  isRecord,
  typeOf,
  type PuzzleConstraintDoc,
  type PuzzleDoc,
  TIMELINE_EVENT_TYPES,
  type TimelineEventDoc,
} from "./puzzleDoc";

class ValidationError extends Error {
  constructor(
    message: string,
    readonly path: string,
  ) {
    super(`${message} at ${path}`);
  }
}

function expectRecord(value: unknown, path: string): FieldRecord {
  if (!isRecord(value)) throw new ValidationError("Expected object", path);
  return value;
}

function expectString(value: unknown, path: string): string {
  if (typeof value !== "string") throw new ValidationError("Expected string", path);
  return value;
}

function expectBool(value: unknown, path: string): boolean {
  if (typeof value !== "boolean") throw new ValidationError("Expected boolean", path);
  return value;
}

function expectRole(value: unknown, path: string): CharacterName {
  const role = expectString(value, path);
  if (!isCharacterName(role)) throw new ValidationError(`Unknown character '${role}'`, path);
  return role;
}

function expectTiming(value: unknown, path: string): Timing {
  if (typeof value !== "string" || !isTiming(value))
    throw new ValidationError("Expected a positive night or day", path);
  return value;
}

function expectOption(value: unknown, options: readonly string[], path: string): string {
  const option = options.find((candidate) => candidate === value);
  if (option === undefined) {
    const key = path.slice(path.lastIndexOf(".") + 1);
    const list = options.map((candidate) => `"${candidate}"`).join(" or ");
    throw new ValidationError(`${key} must be ${list}`, path);
  }
  return option;
}

function expectList<T>(value: unknown, path: string, element: (value: unknown, path: string) => T): T[] {
  if (!Array.isArray(value)) throw new ValidationError("Expected array", path);
  return value.map((entry: unknown, index) => element(entry, `${path}[${index}]`));
}

function expectPair(value: unknown, path: string): readonly [string, string] {
  if (!Array.isArray(value) || value.length !== 2) throw new ValidationError("Expected [left, right]", path);
  return [expectString(value[0], `${path}[0]`), expectString(value[1], `${path}[1]`)];
}

function expectInteger(value: unknown, min: number | undefined, path: string): number {
  if (typeof value !== "number" || !Number.isInteger(value)) throw new ValidationError("Expected integer", path);
  if (min !== undefined && value < min)
    throw new ValidationError(`Expected ${min === 0 ? "non-negative" : "positive"} integer`, path);
  return value;
}

function rejectLegacyFields(input: FieldRecord, keys: readonly string[], path: string): void {
  for (const key of keys) {
    if (input[key] !== undefined) throw new ValidationError(`Unsupported legacy field '${key}'`, `${path}.${key}`);
  }
}

/** Returns the value of one field as the document type of the field kind. Each parser rejects a bad value. */
const PARSERS: { readonly [K in Kind]: (field: Field<K>, value: unknown, path: string) => unknown } = {
  player: (_field, value, path) => expectString(value, path),
  players: (_field, value, path) => expectList(value, path, expectString),
  pair: (_field, value, path) => expectList(value, path, expectString),
  pairs: (_field, value, path) => expectList(value, path, expectPair),
  // An old editor wrote an empty string for a role that the user did not select.
  role: (field, value, path) => (value === "" && field.required !== true ? undefined : expectRole(value, path)),
  roles: (_field, value, path) => expectList(value, path, expectRole),
  guesses: (_field, value, path) =>
    Object.fromEntries(
      Object.entries(expectRecord(value, path)).map(([player, role]) => [
        player,
        expectRole(role, `${path}.${player}`),
      ]),
    ),
  timing: (_field, value, path) => expectTiming(value, path),
  timings: (_field, value, path) => expectList(value, path, expectTiming),
  text: (_field, value, path) => expectString(value, path),
  expression: (_field, value, path) => expectString(value, path),
  expressions: (_field, value, path) => expectList(value, path, expectString),
  number: (field, value, path) => expectInteger(value, field.min, path),
  boolean: (_field, value, path) => expectBool(value, path),
  enum: (field, value, path) => expectOption(value, field.options, path),
  rows: (field, value, path) => expectList(value, path, (row, rowPath) => parseRecord(field.fields, row, rowPath)),
  gained: (_field, value, path) => parseAbility(value, path, gainedFields),
};

const LIST_KINDS: ReadonlySet<Kind> = new Set(["players", "pair", "pairs", "roles", "timings", "expressions", "rows"]);

function parseField<K extends Kind>(field: Field<K>, input: unknown, path: string): unknown {
  const value = input === undefined && field.required === true && LIST_KINDS.has(field.kind) ? [] : input;
  if (value === undefined && field.required !== true) return undefined;
  const parsed = PARSERS[field.kind](field, value, path);
  if (field.tooMany !== undefined && Array.isArray(parsed) && parsed.length > (field.max ?? 0))
    throw new ValidationError(field.tooMany, path);
  return parsed;
}

/** Returns a record with the given fields only. The record has no key for an absent optional field. */
function parseRecord(fields: Fields, input: unknown, path: string): FieldRecord {
  const record = expectRecord(input, path);
  rejectLegacyFields(record, ["extraPossibleActualRoles", "previousRole", "survived"], path);
  if (record["info"] !== undefined && fields["info"] === undefined)
    throw new ValidationError("Only Artist claims may use custom info expressions", `${path}.info`);
  return Object.fromEntries(
    Object.entries(fields).flatMap(([key, field]) => {
      const value = parseField(field, record[key], `${path}.${key}`);
      return value === undefined ? [] : [[key, value]];
    }),
  );
}

/** Returns the type and the fields of a claim or of a gained ability. */
function parseAbility(input: unknown, path: string, fieldsOf: (record: FieldRecord) => Fields): FieldRecord {
  const record = expectRecord(input, path);
  const type = expectString(record["type"], `${path}.type`);
  if (!isClaimType(type)) throw new ValidationError(`Unsupported claim type '${type}'`, `${path}.type`);
  const fields = parseRecord(fieldsOf(record), record, path);
  const { among, aligned, gained, role } = fields;
  // These rules compare two fields. The claim spec gives rules for one field only.
  if (type === "Seamstress" && aligned !== undefined && Array.isArray(among) && among.length !== 2)
    throw new ValidationError("Seamstress 'among' must have exactly two players", `${path}.among`);
  if (type === "Philosopher" && isRecord(gained) && claimRoleName(typeOf(gained)) !== role)
    throw new ValidationError("The gained ability must be the chosen role", `${path}.gained.type`);
  return { type, ...fields };
}

function parseClaim(input: unknown, path: string): Claim {
  return claimFromRecord(parseAbility(input, path, claimFields));
}

function parseConstraint(input: unknown, path: string): PuzzleConstraintDoc {
  const entry = expectRecord(input, path);
  const { kind, source } = entry;
  if (kind !== undefined && kind !== "fact" && kind !== "assumption")
    throw new ValidationError("Expected fact or assumption", `${path}.kind`);
  return {
    expression: expectString(entry["expression"], `${path}.expression`),
    kind,
    source: source === undefined ? undefined : expectString(source, `${path}.source`),
  };
}

function parseTimelineEvent(input: unknown, path: string): TimelineEventDoc {
  const entry = expectRecord(input, path);
  const name = expectString(entry["type"], `${path}.type`);
  const type = TIMELINE_EVENT_TYPES.find((candidate) => candidate === name);
  if (type === undefined) {
    const types = TIMELINE_EVENT_TYPES.map((candidate) => `"${candidate}"`).join(", ");
    throw new ValidationError(`Timeline event type must be ${types}`, `${path}.type`);
  }
  const { caller, sourceActedBeforeDeath: acted } = entry;
  return {
    timing: expectTiming(entry["timing"], `${path}.timing`),
    type,
    players: expectList(entry["players"], `${path}.players`, expectString),
    caller: caller === undefined ? undefined : expectString(caller, `${path}.caller`),
    sourceActedBeforeDeath: acted === undefined ? undefined : expectBool(acted, `${path}.sourceActedBeforeDeath`),
  };
}

function optional<T>(value: unknown, path: string, parse: (value: unknown, path: string) => T): T | undefined {
  return value === undefined ? undefined : parse(value, path);
}

function parseSetup(value: unknown, path: string): NonNullable<PuzzleDoc["setup"]> {
  if (value !== "standard" && value !== "none" && value !== "atheist")
    throw new ValidationError(`setup must be "standard", "none", or "atheist"`, path);
  return value;
}

export function validatePuzzleDoc(input: unknown): PuzzleDoc {
  const doc = expectRecord(input, "$");
  rejectLegacyFields(doc, ["fixedRoles", "forbiddenRoles", "characterTypeCounts"], "$");
  return {
    title: optional(doc["title"], "$.title", expectString),
    players: expectList(doc["players"], "$.players", expectString),
    script: expectList(doc["script"], "$.script", expectRole),
    setup: optional(doc["setup"], "$.setup", parseSetup),
    uniqueCharacters: optional(doc["uniqueCharacters"], "$.uniqueCharacters", expectBool),
    noKillSinking: optional(doc["noKillSinking"], "$.noKillSinking", expectBool),
    constraints: optional(doc["constraints"], "$.constraints", (value, path) =>
      expectList(value, path, parseConstraint),
    ),
    timeline: optional(doc["timeline"], "$.timeline", (value, path) => expectList(value, path, parseTimelineEvent)),
    claims: expectList(doc["claims"], "$.claims", parseClaim),
  };
}
