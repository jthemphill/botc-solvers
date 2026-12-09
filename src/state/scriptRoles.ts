import { lex } from "../dsl/lex";
import { alignmentOf, CHARACTER_NAMES, type CharacterName, isCharacterName } from "../model/characters";
import type { Field, Fields, Kind } from "../schema/claimField";
import {
  type Claim,
  claimFields,
  claimRoleName,
  type FieldRecord,
  gainedFields,
  isRecord,
  listOf,
  type PuzzleDoc,
} from "../schema/puzzleDoc";

export const ALL_ROLE_NAMES: readonly CharacterName[] = CHARACTER_NAMES.toSorted((left, right) =>
  left.localeCompare(right),
);

const ROLE_BY_NORMALIZED_NAME = new Map(ALL_ROLE_NAMES.map((role) => [normalizeRoleName(role), role]));

export function normalizeRoleName(role: string): string {
  return role.toLowerCase().replace(/[^a-z0-9]+/g, "");
}

export function canonicalRoleName(role: string | undefined): CharacterName | undefined {
  if (role === undefined) return undefined;
  return isCharacterName(role) ? role : ROLE_BY_NORMALIZED_NAME.get(normalizeRoleName(role));
}

/** Returns the characters that the claims and the constraints name. The result type permits a search for any name. */
export function protectedScriptRoles(doc: PuzzleDoc): string[] {
  return mergeRoleNames([
    ...doc.claims.flatMap(claimScriptRoles),
    ...(doc.constraints ?? []).flatMap((constraint) => extractDslRoleNames(constraint.expression)),
  ]);
}

export function scriptWithProtectedRoles(script: readonly string[], doc: PuzzleDoc): CharacterName[] {
  return mergeRoleNames([...script, ...protectedScriptRoles(doc)]);
}

export function withProtectedScript(doc: PuzzleDoc): PuzzleDoc {
  return { ...doc, script: scriptWithProtectedRoles(doc.script, doc) };
}

/** Returns the characters in the value of one field. A field kind that has no entry holds no characters. */
const FIELD_ROLES: { readonly [K in Kind]?: (field: Field<K>, value: unknown) => readonly unknown[] } = {
  role: (_field, value) => [value],
  roles: (_field, value) => listOf(value),
  guesses: (_field, value) => (isRecord(value) ? Object.values(value) : []),
  expression: (_field, value) => extractDslRoleNames(value),
  expressions: (_field, value) => listOf(value).flatMap(extractDslRoleNames),
  rows: (field, value) => listOf(value).flatMap((row) => (isRecord(row) ? recordRoles(field.fields, row) : [])),
  gained: (_field, value) => (isRecord(value) ? recordRoles(gainedFields(value), value) : []),
};

function fieldRoles<K extends Kind>(field: Field<K>, value: unknown): readonly unknown[] {
  const roles = FIELD_ROLES[field.kind];
  return roles === undefined ? [] : roles(field, value);
}

function recordRoles(fields: Fields, record: FieldRecord): unknown[] {
  return Object.entries(fields).flatMap(([key, field]) => fieldRoles(field, record[key]));
}

/** Returns the characters that a claim names. The script must contain these characters. */
function claimScriptRoles(claim: Claim): CharacterName[] {
  return mergeRoleNames([
    ...(claim.type === "Prodigy" ? ["Solar Prodigy", "Lunar Prodigy"] : [claimRoleName(claim.type)]),
    ...((claim.nightwatchmanPings?.length ?? 0) > 0 ? ["Nightwatchman"] : []),
    ...recordRoles(claimFields(claim), claim),
  ]);
}

export function jugglerGuessRoleOptions(doc: PuzzleDoc, player: string): CharacterName[] {
  const claim = doc.claims.find((candidate) => candidate.name === player);
  const hidden = doc.script.filter((role) => alignmentOf(role) === "evil" || role === "Drunk");
  const claimed = claim === undefined ? undefined : claimRoleName(claim.type);
  return mergeRoleNames([claimed, ...hidden, ...doc.script]).filter((role) => doc.script.includes(role));
}

/** Returns the identifiers in an expression that are not function names. */
function extractDslRoleNames(source: unknown): string[] {
  if (typeof source !== "string") return [];
  try {
    const tokens = lex(source);
    return tokens.flatMap((token, index) =>
      token.kind === "ident" && tokens[index + 1]?.kind !== "lparen" ? [token.text] : [],
    );
  } catch {
    return [];
  }
}

/** Returns the canonical names of the values that are characters, without duplicates. */
function mergeRoleNames(roles: readonly unknown[]): CharacterName[] {
  const names = roles.flatMap((role) => (typeof role === "string" ? (canonicalRoleName(role) ?? []) : []));
  return [...new Set(names)];
}
