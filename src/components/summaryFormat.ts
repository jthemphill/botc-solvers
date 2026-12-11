import type { AstNode } from "../dsl/ast";
import { lex } from "../dsl/lex";
import { parse } from "../dsl/parse";

function formatJoinedList(values: readonly string[], conjunction: "and" | "or", empty: string): string {
  const visible = values.filter(Boolean);
  const last = visible.at(-1);
  if (last === undefined) return empty;
  if (visible.length <= 2) return visible.join(` ${conjunction} `);
  return `${visible.slice(0, -1).join(", ")}, ${conjunction} ${last}`;
}

export function formatList(values: readonly string[]): string {
  return formatJoinedList(values, "or", "Someone");
}

export function formatAndList(values: readonly string[], empty = "Someone"): string {
  return formatJoinedList(values, "and", empty);
}

function timingParts(timing: string): readonly [string, string] | undefined {
  const match = /^(night|day)_(\d+)$/.exec(timing);
  return match?.[1] === undefined || match[2] === undefined ? undefined : [match[1], match[2]];
}

/** Returns a timing as "Night 2". */
export function timingLabel(timing: string): string {
  const parts = timingParts(timing);
  return parts === undefined ? timing : `${parts[0].charAt(0).toUpperCase()}${parts[0].slice(1)} ${parts[1]}`;
}

/** Returns a timing as "N2". */
export function compactTimingLabel(timing: string): string {
  const parts = timingParts(timing);
  return parts === undefined ? timing : `${parts[0].charAt(0).toUpperCase()}${parts[1]}`;
}

type AstQuant = Extract<AstNode, { readonly kind: "quant" }>;

const COMPARED_FIELDS = ["role", "type", "initial_role", "initial_type"] as const;
type ComparedField = (typeof COMPARED_FIELDS)[number];

/** A comparison of one field of one player with one name. */
type Comparison = {
  readonly player: string;
  readonly field: ComparedField;
  readonly operator: "eq" | "neq";
  readonly value: string;
};

function pathName(node: AstNode): string | undefined {
  return node.kind === "path" ? node.root : undefined;
}

/** Returns the names in the list of nodes. The result is `undefined` when a node is not a name. */
function pathNames(nodes: readonly AstNode[]): readonly string[] | undefined {
  const names = nodes.flatMap((node) => pathName(node) ?? []);
  return names.length === nodes.length ? names : undefined;
}

function setNames(node: AstNode): readonly string[] | undefined {
  return node.kind === "setlit" ? pathNames(node.elements) : undefined;
}

function callArguments(node: AstNode, name: string): readonly string[] | undefined {
  return node.kind === "call" && node.name === name ? pathNames(node.args) : undefined;
}

function poisonedCall(node: AstNode): { readonly player: string; readonly timing: string } | undefined {
  const [player, timing, ...rest] = callArguments(node, "poisoned") ?? [];
  return player === undefined || timing === undefined || rest.length > 0 ? undefined : { player, timing };
}

function comparisonOf(subject: AstNode, object: AstNode, operator: "eq" | "neq"): Comparison | undefined {
  if (subject.kind !== "join" || subject.inverse || subject.left.kind !== "path") return undefined;
  const field = COMPARED_FIELDS.find((candidate) => candidate === subject.field);
  const value = pathName(object);
  return field === undefined || value === undefined ? undefined : { player: subject.left.root, field, operator, value };
}

function simpleComparison(node: AstNode): Comparison | undefined {
  if (node.kind !== "binop" || (node.op !== "eq" && node.op !== "neq")) return undefined;
  return comparisonOf(node.left, node.right, node.op) ?? comparisonOf(node.right, node.left, node.op);
}

function comparisonSummary({ player, field, operator, value }: Comparison): string {
  const vowel = /^[aeiou]/i.test(value) ? "an" : "a";
  const article = field === "role" || field === "initial_role" ? "the" : vowel;
  const negated = operator === "neq";
  if (field.startsWith("initial_"))
    return `${player} ${negated ? "did not start as" : "started as"} ${article} ${value}.`;
  return `${player} is${negated ? " not" : ""} ${article} ${value}.`;
}

function flattenOr(node: AstNode): readonly AstNode[] {
  return node.kind === "binop" && node.op === "or" ? [...flattenOr(node.left), ...flattenOr(node.right)] : [node];
}

function describeStartingRole(node: AstNode): string | undefined {
  if (node.kind !== "multiplicity" || node.quantifier !== "some" || node.set.kind !== "join") return undefined;
  const { inverse, field, left } = node.set;
  return inverse && field === "initial_role" && left.kind === "path"
    ? `someone started as the ${left.root}.`
    : undefined;
}

function describeRegistration(node: AstNode): string | undefined {
  const [player, role, ...rest] = callArguments(node, "registers_as") ?? [];
  return player === undefined || role === undefined || rest.length > 0
    ? undefined
    : `${player} registered as the ${role}.`;
}

function quantifiedComparison(node: AstQuant, none: boolean): string | undefined {
  const comparison = simpleComparison(node.body);
  if (comparison?.player !== node.variable || comparison.operator !== "eq") return undefined;
  if (pathName(node.set) === "players")
    return comparisonSummary({ ...comparison, player: none ? "nobody" : "someone" });
  const players = setNames(node.set);
  if (players === undefined) return undefined;
  return comparisonSummary({ ...comparison, player: `${none ? "none" : "at least one"} of ${formatAndList(players)}` });
}

function quantifiedPoisoned(node: AstQuant, none: boolean): string | undefined {
  const players = setNames(node.set);
  const poisoned = poisonedCall(node.body);
  if (players === undefined || poisoned?.player !== node.variable) return undefined;
  return `${none ? "none of " : ""}${formatList(players)} was poisoned on ${timingLabel(poisoned.timing).toLowerCase()}.`;
}

function quantifiedRoleAt(node: AstQuant): string | undefined {
  const [variable, role, timing, ...rest] = callArguments(node.body, "role_at") ?? [];
  if (pathName(node.set) !== "players" || variable !== node.variable || role === undefined || timing === undefined)
    return undefined;
  return rest.length > 0 ? undefined : `someone was the ${role} on ${timingLabel(timing).toLowerCase()}.`;
}

function describeQuantified(node: AstNode): string | undefined {
  if (node.kind !== "quant" || (node.quantifier !== "some" && node.quantifier !== "no")) return undefined;
  const none = node.quantifier === "no";
  return (
    quantifiedComparison(node, none) ?? quantifiedPoisoned(node, none) ?? (none ? undefined : quantifiedRoleAt(node))
  );
}

/** Describes alternatives that say that one of some players was poisoned at one time. */
function describePoisonedAlternatives(alternatives: readonly AstNode[]): string | undefined {
  const calls = alternatives.flatMap((node) => poisonedCall(node) ?? []);
  const timing = calls[0]?.timing;
  if (timing === undefined || calls.length !== alternatives.length || calls.some((call) => call.timing !== timing))
    return undefined;
  return `${formatList(calls.map((call) => call.player))} was poisoned on ${timingLabel(timing).toLowerCase()}.`;
}

/** Describes alternatives that compare one player with some names, or some players with one name. */
function describeComparisons(alternatives: readonly AstNode[]): string | undefined {
  const comparisons = alternatives.flatMap((node) => simpleComparison(node) ?? []);
  const [first] = comparisons;
  if (first === undefined || comparisons.length !== alternatives.length) return undefined;
  const same = (key: keyof Comparison) => comparisons.every((comparison) => comparison[key] === first[key]);
  if (first.operator === "eq" && same("player") && same("field") && same("operator"))
    return comparisonSummary({ ...first, value: formatList(comparisons.map((comparison) => comparison.value)) });
  if (same("field") && same("operator") && same("value"))
    return comparisonSummary({ ...first, player: formatList(comparisons.map((comparison) => comparison.player)) });
  return undefined;
}

/** Describes a name that is in the roles or the types of a set of players. */
function describeMembership(node: AstNode): string | undefined {
  if (node.kind !== "binop" || node.op !== "in" || node.right.kind !== "join" || node.right.inverse) return undefined;
  const { field: fieldName, left } = node.right;
  const field = COMPARED_FIELDS.find((candidate) => candidate === fieldName);
  const value = pathName(node.left);
  const players = setNames(left);
  if (field === undefined || value === undefined || players === undefined) return undefined;
  return comparisonSummary({ player: formatList(players), field, operator: "eq", value });
}

function describeStatement(node: AstNode): string | undefined {
  const alternatives = flattenOr(node);
  return (
    describeStartingRole(node) ??
    describeRegistration(node) ??
    describeQuantified(node) ??
    describePoisonedAlternatives(alternatives) ??
    describeComparisons(alternatives) ??
    describeMembership(node)
  );
}

/** Returns a sentence for a constraint expression. An expression without a known form stays as text. */
export function statementSummary(expression: string, learned = false): string {
  try {
    const node = parse(lex(expression));
    if (learned && node.kind === "boollit") return `I learned that the answer was ${node.value ? "yes" : "no"}.`;
    const summary = describeStatement(node);
    if (summary !== undefined) return learned ? `I learned that ${summary}` : summary;
  } catch {
    // If the parser fails, show the expression as text.
  }
  return expression;
}
