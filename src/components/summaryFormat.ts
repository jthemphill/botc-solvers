import type { AstNode } from "../dsl/ast";
import { lex } from "../dsl/lex";
import { parse } from "../dsl/parse";

const either = new Intl.ListFormat("en-US", { type: "disjunction" });
const together = new Intl.ListFormat("en-US");

export function formatList(values: readonly string[]): string {
  return either.format(values.filter(Boolean)) || "Someone";
}

export function formatAndList(values: readonly string[], empty = "Someone"): string {
  return together.format(values.filter(Boolean)) || empty;
}

export function timingLabel(timing: string): string {
  return timing.replace(/^night_(\d+)$/, "Night $1").replace(/^day_(\d+)$/, "Day $1");
}

export function compactTimingLabel(timing: string): string {
  return timing.replace(/^night_(\d+)$/, "N$1").replace(/^day_(\d+)$/, "D$1");
}

const fields = ["role", "type", "initial_role", "initial_type"] as const;
type Comparison = { player: string; field: (typeof fields)[number]; value: string; negative: boolean };
type Fact = Comparison | { player: string; field: "poisoned"; value: string; negative: false };

function sentence({ player, field, value, negative }: Fact): string {
  if (field === "poisoned") return `${player} was poisoned on ${timingLabel(value).toLowerCase()}.`;
  const article = field.endsWith("role") ? "the" : indefinite(value);
  const verb = field.startsWith("initial_") ? "started as" : "is";
  const negated = field.startsWith("initial_") ? "did not start as" : "is not";
  return `${player} ${negative ? negated : verb} ${article} ${value}.`;
}

function indefinite(value: string) {
  return /^[aeiou]/i.test(value) ? "an" : "a";
}

function names(nodes: readonly AstNode[]): string[] | undefined {
  if (nodes.every((node) => node.kind === "path")) return nodes.map((node) => node.root);
  return undefined;
}

function args(node: AstNode, name: string, count: number): string[] {
  if (node.kind !== "call" || node.name !== name || node.args.length !== count) return [];
  return names(node.args) ?? [];
}

function comparison(subject: AstNode, object: AstNode, op: "eq" | "neq" | "in"): Comparison | undefined {
  if (subject.kind !== "join" || subject.inverse || object.kind !== "path") return undefined;
  const field = fields.find((key) => key === subject.field);
  if (!field) return undefined;
  const { left } = subject;
  if (op === "in" && left.kind === "setlit") {
    const players = names(left.elements);
    if (players) return { player: formatList(players), field, value: object.root, negative: false };
  }
  if (op !== "in" && left.kind === "path")
    return { player: left.root, field, value: object.root, negative: op === "neq" };
  return undefined;
}

function fact(node: AstNode): Fact | undefined {
  if (node.kind === "binop" && (node.op === "eq" || node.op === "neq"))
    return comparison(node.left, node.right, node.op) ?? comparison(node.right, node.left, node.op);
  const [player, value] = args(node, "poisoned", 2);
  if (player !== undefined && value !== undefined) return { player, value, field: "poisoned", negative: false };
  return undefined;
}

function alternatives(node: AstNode): AstNode[] {
  return node.kind === "binop" && node.op === "or" ? [...alternatives(node.left), ...alternatives(node.right)] : [node];
}

/** Combine alternatives only when they differ in one name. */
function describeAlternatives(node: AstNode) {
  const facts = alternatives(node).map(fact);
  if (!facts.every((entry) => entry !== undefined)) return undefined;
  const [first] = facts;
  if (!first || !facts.every((entry) => entry.field === first.field && entry.negative === first.negative))
    return undefined;
  if (facts.every((entry) => entry.value === first.value))
    return sentence({ ...first, player: formatList(facts.map((entry) => entry.player)) });
  if (first.field !== "poisoned" && !first.negative && facts.every((entry) => entry.player === first.player))
    return sentence({ ...first, value: formatList(facts.map((entry) => entry.value)) });
  return undefined;
}

type Quantified = Extract<AstNode, { kind: "quant" }>;

function acrossPlayers({ body, variable }: Quantified, test: Fact | undefined, none: boolean) {
  if (test?.player === variable && !test.negative && test.field !== "poisoned")
    return sentence({ ...test, player: none ? "nobody" : "someone" });
  const [subject, role, timing] = args(body, "role_at", 3);
  if (!none && subject === variable && timing !== undefined)
    return `someone was the ${role} on ${timingLabel(timing).toLowerCase()}.`;
  return undefined;
}

function quantified(node: Quantified) {
  const { quantifier, set, variable, body } = node;
  if (quantifier !== "some" && quantifier !== "no") return undefined;
  const none = quantifier === "no";
  const test = fact(body);
  if (set.kind === "path" && set.root === "players") return acrossPlayers(node, test, none);
  if (set.kind !== "setlit" || test?.player !== variable || test.negative) return undefined;
  const players = names(set.elements);
  if (!players) return undefined;
  return sentence({ ...test, player: group(players, none, test.field === "poisoned") });
}

function group(players: readonly string[], none: boolean, poisoned: boolean) {
  if (poisoned) return (none ? "none of " : "") + formatList(players);
  return (none ? "none" : "at least one") + " of " + formatAndList(players);
}

function startingRole({ quantifier, set }: Extract<AstNode, { kind: "multiplicity" }>) {
  if (quantifier !== "some" || set.kind !== "join") return undefined;
  const { inverse, field, left } = set;
  if (inverse && field === "initial_role" && left.kind === "path") return `someone started as the ${left.root}.`;
  return undefined;
}

function describe(node: AstNode) {
  if (node.kind === "quant") return quantified(node);
  if (node.kind === "multiplicity") return startingRole(node);
  if (node.kind === "binop" && node.op === "in") {
    const test = comparison(node.right, node.left, "in");
    return test && sentence(test);
  }
  const [player, role] = args(node, "registers_as", 2);
  if (role !== undefined) return `${player} registered as the ${role}.`;
  return describeAlternatives(node);
}

export function statementSummary(expression: string, learned = false): string {
  try {
    const node = parse(lex(expression));
    if (learned && node.kind === "boollit") return `I learned that the answer was ${node.value ? "yes" : "no"}.`;
    const summary = describe(node);
    if (summary !== undefined) return learned ? `I learned that ${summary}` : summary;
  } catch {
    // Show the original text if the expression is incomplete.
  }
  return expression;
}
