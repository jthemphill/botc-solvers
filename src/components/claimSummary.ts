import { type Claim, type TimelineEventDoc, type TimelineEventType, gainedAbilityClaim } from "../schema/puzzleDoc";
import type { AstNode } from "../dsl/ast";
import { lex } from "../dsl/lex";
import { parse } from "../dsl/parse";

export function claimSummary(claim: Claim): string {
  const info = (claim.info ?? []).flatMap((report) => {
    if (!report.expression?.trim()) return [];
    const detail = statementSummary(report.expression.trim(), true);
    const phase = report.timing && report.timing !== claim.timing ? ` (info for ${timingLabel(report.timing)})` : "";
    return [[report.role, detail + phase].filter(Boolean).join(" · ")];
  });
  const pings = (claim.nightwatchmanPings ?? []).map(
    (ping) => `${compactTimingLabel(ping.timing)}: learned ${ping.player} is the Nightwatchman.`,
  );
  return [abilitySummary(claim), ...info, ...pings].filter(Boolean).join(" ");
}

function abilitySummary(claim: Claim): string {
  switch (claim.type) {
    case "Assassin":
      return claim.target === undefined
        ? "Assassin ability unused"
        : `${compactTimingLabel(claim.timing ?? "night_2")}: killed ${claim.target}`;
    case "Acrobat":
      return acrobatSummary(claim);
    case "Chef":
      return claim.count === undefined
        ? "No count reported"
        : `${claim.count} adjacent evil pair${claim.count === 1 ? "" : "s"}`;
    case "Chambermaid":
      return chambermaidSummary(claim);
    case "Empath":
      return empathSummary(claim);
    case "Exorcist":
      return exorcistSummary(claim);
    case "Innkeeper":
      return innkeeperSummary(claim);
    case "Goon":
      return (claim.alignments ?? []).length === 0
        ? ""
        : (claim.alignments ?? []).map((entry) => `${compactTimingLabel(entry.timing)}: ${entry.alignment}`).join("; ");
    case "Devil's Advocate":
      return nightlyChoiceSummary(claim.choices, "protected");
    case "Sailor":
      return nightlyChoiceSummary(claim.choices, "drank with");
    case "Godfather": {
      const known = formatAndList(claim.outsiderRoles ?? [], "none");
      const choices = nightlyChoiceSummary(claim.choices, "targeted");
      return `Known Outsiders: ${known}; ${choices}`;
    }
    case "Grandmother":
      return claim.grandchild === undefined
        ? "No Grandchild information"
        : `${claim.grandchild} is the ${claim.role ?? "unknown role"}`;
    case "Moonchild":
      return claim.chosen === undefined
        ? "No Moonchild choice"
        : `${compactTimingLabel(claim.timing ?? "day_1")}: chose ${claim.chosen}`;
    case "Flowergirl":
      return flowergirlSummary(claim);
    case "Investigator": {
      const role = claim.role ?? "a Minion";
      return `${formatList(claim.among)} is ${rolePhrase(role, "a Minion")}.`;
    }
    case "Librarian":
      return claim.role === undefined
        ? "0 Outsiders"
        : `${formatList(claim.among ?? [])} is ${rolePhrase(claim.role, "an Outsider")}.`;
    case "Washerwoman":
      return `${formatList(claim.among)} is ${rolePhrase(claim.role, "a Townsfolk")}.`;
    case "FortuneTeller":
      return fortuneTellerSummary(claim);
    case "Undertaker":
      return `${claim.player || "Executed player"} was ${claim.role || "unknown"}`;
    case "Noble":
      return `${formatList(claim.oneEvilAmong ?? claim.among ?? [])}: ${claim.evilCount ?? 1} evil`;
    case "Steward":
      return `${claim.goodPlayer || "Someone"} is good`;
    case "Knight":
      return knightSummary(claim.noDemonAmong);
    case "Gambler":
      return gamblerSummary(claim);
    case "Seamstress":
      return claim.aligned === undefined
        ? "No alignment reported"
        : `${formatPair(claim.among)} have ${claim.aligned ? "the same alignment" : "different alignments"}.`;
    case "Juggler":
      return jugglerSummary(claim);
    case "Dreamer":
      return `${claim.player || "Player"} is ${formatList(claim.roles)}`;
    case "Shugenja":
      return `Nearest evil player is ${claim.evilDirection}`;
    case "Clockmaker":
      return claim.distance === undefined
        ? "No Clockmaker number"
        : `Demon ${claim.distance} step${claim.distance === 1 ? "" : "s"} from nearest Minion`;
    case "Gossip":
      return gossipSummary(claim);
    case "Courtier":
      return courtierSummary(claim);
    case "Legionary":
      return legionarySummary(claim);
    case "Mathematician":
      return (claim.malfunctions ?? []).length === 0
        ? "No malfunction counts"
        : (claim.malfunctions ?? [])
            .map((entry) => `${entry.count} malfunction${entry.count === 1 ? "" : "s"} (${timingLabel(entry.timing)})`)
            .join("; ");
    case "Town Crier":
      return claim.checks
        .map(
          (check) =>
            `${timingLabel(check.timing)}: ${formatAndList(check.nominators, "Nobody")} -> ${check.minionNominated ? "yes" : "no"}`,
        )
        .join("; ");
    case "Oracle":
      return oracleSummary(claim);
    case "Professor": {
      if (claim.target === undefined) return "I did not use my ability.";
      const timing = claim.timing === undefined ? "that night" : sentenceTimingLabel(claim.timing);
      return `I chose to resurrect ${claim.target} on ${timing}.`;
    }
    case "Philosopher":
      return philosopherSummary(claim);
    case "Princess":
      return princessSummary(claim);
    case "Prodigy":
      return prodigySummary(claim);
    case "Puzzlemaster":
      return puzzlemasterSummary(claim);
    case "Ravenkeeper":
      return claim.player === undefined
        ? "No Ravenkeeper pick yet"
        : `${claim.player} is ${rolePhrase(claim.role, "unknown")}.`;
    case "Sage":
      return claim.demonAmong?.length ? `${formatList(claim.demonAmong)} is the Demon` : "No names reported";
    case "Slayer": {
      const target = claim.target ?? "someone";
      const timing = claim.timing === undefined ? "that day" : sentenceTimingLabel(claim.timing);
      if (claim.killed === true) return `I shot ${target} on ${timing} and they died.`;
      if (claim.killed === false) return `I shot ${target} on ${timing} and nothing happened.`;
      return `I shot ${target} on ${timing}.`;
    }
    case "Snake Charmer":
      return snakeCharmerSummary(claim);
    case "VillageIdiot": {
      if (claim.checks.length === 0) return "No checks yet";
      const showTimings = claim.checks.some((check) => check.timing !== undefined);
      const checks = claim.checks
        .map((check) => {
          const timing = showTimings && check.timing !== undefined ? `${compactTimingLabel(check.timing)} ` : "";
          return `${timing}${check.player} -> ${check.good ? "good" : "evil"}`;
        })
        .join(", ");
      return `I checked: ${checks}.`;
    }
    case "Klutz": {
      if (claim.chosen === undefined) return "No Klutz choice";
      return `Chose ${claim.chosen}.`;
    }
    case "Balloonist":
      return balloonistSummary(claim);
    case "Savant":
      return savantSummary(claim.statements[0]?.options ?? []);
    case "Virgin": {
      const nominator = claim.nominator ?? "Someone";
      const timing = claim.timing === undefined ? "that day" : sentenceTimingLabel(claim.timing);
      if (claim.executed === true) return `${nominator} nominated me on ${timing} and was executed.`;
      if (claim.executed === false) return `${nominator} nominated me on ${timing} and nothing happened.`;
      return `${nominator} nominated me on ${timing}.`;
    }
    case "Nightwatchman":
      return nightwatchmanSummary(claim) + (claim.confirmedByChosen ? " Confirmed by the chosen player." : "");
    default:
      return "";
  }
}

function nightlyChoiceSummary(
  choices: readonly { readonly player: string; readonly timing?: string }[] | undefined,
  verb: string,
): string {
  const entries = (choices ?? []).map(
    (choice, index) => `${compactTimingLabel(choice.timing ?? `night_${index + 1}`)}: ${verb} ${choice.player}`,
  );
  return entries.length === 0 ? "No choices" : entries.join("; ");
}

function statementSummary(expression: string, learned = false): string {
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

function describeStatement(node: AstNode): string | undefined {
  if (
    node.kind === "multiplicity" &&
    node.quantifier === "some" &&
    node.set.kind === "join" &&
    node.set.inverse &&
    node.set.field === "initial_role" &&
    node.set.left.kind === "path"
  ) {
    return `someone started as the ${node.set.left.root}.`;
  }
  const registration = callArguments(node, "registers_as");
  if (registration?.length === 2) {
    return `${registration[0]} registered as the ${registration[1]}.`;
  }

  if (node.kind === "quant") {
    const players = setNames(node.set);
    const roleComparison = simpleComparisonFromAst(node.body);
    if (
      roleComparison?.player === node.variable &&
      roleComparison.operator === "eq" &&
      (node.quantifier === "some" || node.quantifier === "no")
    ) {
      const subject = isPath(node.set, "players")
        ? node.quantifier === "no"
          ? "nobody"
          : "someone"
        : players && `${node.quantifier === "no" ? "none" : "at least one"} of ${formatAndList(players)}`;
      if (subject) return learnedComparisonSummary(subject, roleComparison.field, "eq", roleComparison.value);
    }

    const poisoned = poisonedCall(node.body);
    if (
      players !== undefined &&
      poisoned?.player === node.variable &&
      (node.quantifier === "some" || node.quantifier === "no")
    ) {
      return node.quantifier === "no"
        ? `none of ${formatList(players)} was poisoned on ${sentenceTimingLabel(poisoned.timing)}.`
        : `${formatList(players)} was poisoned on ${sentenceTimingLabel(poisoned.timing)}.`;
    }

    const timedRole = callArguments(node.body, "role_at");
    if (
      node.quantifier === "some" &&
      isPath(node.set, "players") &&
      timedRole?.length === 3 &&
      timedRole[0] === node.variable
    ) {
      return `someone was the ${timedRole[1]} on ${sentenceTimingLabel(timedRole[2] ?? "")}.`;
    }
  }

  const alternatives = flattenBinary(node, "or");
  const poisoned = alternatives.map(poisonedCall);
  if (poisoned.every((entry) => entry !== undefined)) {
    const visible = poisoned as { readonly player: string; readonly timing: string }[];
    const timing = visible[0]?.timing;
    if (timing !== undefined && visible.every((entry) => entry.timing === timing)) {
      return `${formatList(visible.map((entry) => entry.player))} was poisoned on ${sentenceTimingLabel(timing)}.`;
    }
  }

  const comparisons = alternatives.map(simpleComparisonFromAst);
  if (comparisons.every((comparison) => comparison !== undefined)) {
    const visible = comparisons as SimpleComparison[];
    const first = visible[0];
    if (first && visible.every((c) => c.player === first.player && c.field === first.field && c.operator === "eq")) {
      return learnedComparisonSummary(first.player, first.field, "eq", formatList(visible.map((c) => c.value)));
    }
    if (
      first !== undefined &&
      visible.every(
        (comparison) =>
          comparison.field === first.field &&
          comparison.operator === first.operator &&
          comparison.value === first.value,
      )
    ) {
      return learnedComparisonSummary(
        formatList(visible.map((comparison) => comparison.player)),
        first.field,
        first.operator,
        first.value,
      );
    }
  }

  const membership = joinedSetMembership(node);
  if (membership !== undefined) {
    return learnedComparisonSummary(membership.players, membership.field, "eq", membership.value);
  }

  const comparison = simpleComparisonFromAst(node);
  if (comparison !== undefined) {
    return learnedComparisonSummary(comparison.player, comparison.field, comparison.operator, comparison.value);
  }

  return undefined;
}

interface SimpleComparison {
  readonly player: string;
  readonly field: "role" | "type" | "initial_role" | "initial_type";
  readonly operator: "eq" | "neq";
  readonly value: string;
}

function simpleComparisonFromAst(node: AstNode): SimpleComparison | undefined {
  if (node.kind !== "binop" || (node.op !== "eq" && node.op !== "neq")) return undefined;
  const direct = playerField(node.left);
  const directValue = pathName(node.right);
  if (direct !== undefined && directValue !== undefined) {
    return { ...direct, operator: node.op, value: directValue };
  }
  const reverse = playerField(node.right);
  const reverseValue = pathName(node.left);
  return reverse === undefined || reverseValue === undefined
    ? undefined
    : { ...reverse, operator: node.op, value: reverseValue };
}

function learnedComparisonSummary(
  player: string,
  field: SimpleComparison["field"],
  operator: SimpleComparison["operator"],
  value: string,
): string {
  const article = field === "role" || field === "initial_role" ? "the" : /^[aeiou]/i.test(value) ? "an" : "a";
  if (field.startsWith("initial_"))
    return `${player} ${operator === "neq" ? "did not start as" : "started as"} ${article} ${value}.`;
  return `${player} is${operator === "neq" ? " not" : ""} ${article} ${value}.`;
}

function playerField(node: AstNode): Pick<SimpleComparison, "player" | "field"> | undefined {
  if (
    node.kind !== "join" ||
    node.inverse ||
    (node.field !== "role" &&
      node.field !== "type" &&
      node.field !== "initial_role" &&
      node.field !== "initial_type") ||
    node.left.kind !== "path"
  ) {
    return undefined;
  }
  return { player: node.left.root, field: node.field };
}

function joinedSetMembership(node: AstNode):
  | {
      readonly players: string;
      readonly field: "role" | "type" | "initial_role" | "initial_type";
      readonly value: string;
    }
  | undefined {
  if (
    node.kind !== "binop" ||
    node.op !== "in" ||
    node.right.kind !== "join" ||
    node.right.inverse ||
    (node.right.field !== "role" &&
      node.right.field !== "type" &&
      node.right.field !== "initial_role" &&
      node.right.field !== "initial_type")
  ) {
    return undefined;
  }
  const value = pathName(node.left);
  const players = setNames(node.right.left);
  return value === undefined || players === undefined
    ? undefined
    : { players: formatList(players), field: node.right.field, value };
}

function poisonedCall(node: AstNode): { readonly player: string; readonly timing: string } | undefined {
  const args = callArguments(node, "poisoned");
  return args?.length === 2 ? { player: args[0] ?? "Someone", timing: args[1] ?? "" } : undefined;
}

function callArguments(node: AstNode, name: string): readonly string[] | undefined {
  if (node.kind !== "call" || node.name !== name) return undefined;
  const args = node.args.map((arg) => pathName(arg.value));
  return args.every((arg) => arg !== undefined) ? (args as string[]) : undefined;
}

function flattenBinary(node: AstNode, op: "or"): readonly AstNode[] {
  return node.kind === "binop" && node.op === op
    ? [...flattenBinary(node.left, op), ...flattenBinary(node.right, op)]
    : [node];
}

function setNames(node: AstNode): readonly string[] | undefined {
  if (node.kind !== "setlit") return undefined;
  const names = node.elements.map(pathName);
  return names.every((name) => name !== undefined) ? (names as string[]) : undefined;
}

function pathName(node: AstNode): string | undefined {
  return node.kind === "path" && node.fields.length === 0 ? node.root : undefined;
}

function isPath(node: AstNode, name: string): boolean {
  return pathName(node) === name;
}

function acrobatSummary(claim: Extract<Claim, { readonly type: "Acrobat" }>): string {
  const choices = (claim.choices ?? [])
    .filter((choice) => choice.player.trim() !== "")
    .map((choice, index) => {
      const timing = choice.timing === undefined ? defaultNightLabel(index) : compactTimingLabel(choice.timing);
      return `${timing}: chose ${choice.player}, ${choice.died ? "died" : "survived"}`;
    });
  return choices.length === 0 ? "No Acrobat choices" : choices.join("; ");
}

function chambermaidSummary(claim: Extract<Claim, { readonly type: "Chambermaid" }>): string {
  const checks = (claim.checks ?? [])
    .filter((check) => check.left.trim() !== "" && check.right.trim() !== "")
    .map((check, index) => {
      const timing = check.timing === undefined ? defaultNightLabel(index) : compactTimingLabel(check.timing);
      return `${timing}: ${check.left} + ${check.right}, ${check.count} woke`;
    });
  return checks.length === 0 ? "No Chambermaid checks" : checks.join("; ");
}

function empathSummary(claim: Extract<Claim, { readonly type: "Empath" }>): string {
  const timing = claim.timing === undefined ? "" : `${compactTimingLabel(claim.timing)}: `;
  const count = claim.count === undefined ? "unknown" : String(claim.count);
  const evil = `${count} evil`;
  return `${timing}${evil} neighbor${claim.count === 1 ? "" : "s"}`;
}

function exorcistSummary(claim: Extract<Claim, { readonly type: "Exorcist" }>): string {
  const choices = (claim.choices ?? [])
    .filter((choice) => choice.player.trim() !== "")
    .map((choice, index) => {
      const timing = choice.timing === undefined ? defaultNightLabel(index + 1) : compactTimingLabel(choice.timing);
      return `${timing}: chose ${choice.player}`;
    });
  return choices.length === 0 ? "No Exorcist choices" : choices.join("; ");
}

function flowergirlSummary(claim: Extract<Claim, { readonly type: "Flowergirl" }>): string {
  const votes = (claim.votes ?? []).map(
    (vote) =>
      `${compactTimingLabel(vote.timing)}: ${formatAndList(vote.voters, "Nobody")} voted -> ${vote.demonVoted ? "yes" : "no"}`,
  );
  return votes.length === 0 ? "No Flowergirl votes" : votes.join("; ");
}

function fortuneTellerSummary(claim: Extract<Claim, { readonly type: "FortuneTeller" }>): string {
  const checks = claim.checks
    .filter((check) => check.left.trim() !== "" && check.right.trim() !== "")
    .map((check, index) => {
      const timing = check.timing === undefined ? defaultNightLabel(index) : compactTimingLabel(check.timing);
      return `${timing}: ${check.left} + ${check.right} -> ${check.yes ? "yes" : "no"}`;
    });
  return checks.length === 0 ? "I checked nobody yet" : checks.join("; ");
}

function gamblerSummary(claim: Extract<Claim, { readonly type: "Gambler" }>): string {
  const guesses = (claim.guesses ?? [])
    .filter((guess) => guess.player.trim() !== "" && guess.role.trim() !== "")
    .map((guess, index) => {
      const timing = guess.timing === undefined ? defaultNightLabel(index) : compactTimingLabel(guess.timing);
      return `${timing}: ${guess.player}=${guess.role}`;
    });
  return guesses.length === 0 ? "No Gambler guesses" : guesses.join("; ");
}

function rolePhrase(role: string | undefined, fallback: string): string {
  const value = role?.trim() || fallback;
  return /^(a|an|the)\s/i.test(value) ? value : `the ${value}`;
}

function jugglerSummary(claim: Extract<Claim, { readonly type: "Juggler" }>): string {
  const guesses = Object.entries(claim.guesses)
    .filter(([player, role]) => player.trim() !== "" && role.trim() !== "")
    .map(([player, role]) => `${player} as ${role}`);
  const correct = claim.correctCount === undefined ? "correct count unknown" : `${claim.correctCount} correct`;
  const result = claim.timing ? `${compactTimingLabel(claim.timing)} · ${correct}` : correct;
  return `D1 · ${guesses.join(", ") || "No guesses"}\n${result}`;
}

function balloonistSummary(claim: Extract<Claim, { readonly type: "Balloonist" }>): string {
  const pairs = claim.differentCharacterTypePairs
    .map(([left, right]) => [left.trim(), right.trim()] as const)
    .filter(([left, right]) => left !== "" && right !== "")
    .map(([left, right]) => `${left}/${right}`);

  return pairs.length === 0 ? "No Balloonist pairs yet" : `Different types: ${pairs.join("; ")}.`;
}

function gossipSummary(claim: Extract<Claim, { readonly type: "Gossip" }>): string {
  const statements = (claim.statements ?? [])
    .map((statement) => {
      const expression = statement.expression.trim();
      if (expression === "") return undefined;
      const timing = statement.timing ? `${compactTimingLabel(statement.timing)} · ` : "";
      return timing + statementSummary(expression);
    })
    .filter((statement): statement is string => statement !== undefined);

  return statements.length === 0 ? "No Gossip statements" : statements.join("\n");
}

function philosopherSummary(claim: Extract<Claim, { readonly type: "Philosopher" }>): string {
  if (claim.role === undefined) return "No Philosopher choice";
  const gained = gainedAbilityClaim(claim);
  return gained === undefined ? `Chose ${claim.role}.` : `Chose ${claim.role}; ${claimSummary(gained)}`;
}

function puzzlemasterSummary(claim: Extract<Claim, { readonly type: "Puzzlemaster" }>): string {
  const guesses = (claim.guesses ?? [])
    .filter((guess) => guess.player.trim() !== "" && guess.learnedDemon.trim() !== "")
    .map((guess, index) => {
      const timing = guess.timing === undefined ? `Guess ${index + 1}` : compactTimingLabel(guess.timing);
      return `${timing}: guessed ${guess.player}, learned ${guess.learnedDemon} is Demon`;
    });
  return guesses.length === 0 ? "No Puzzlemaster guesses" : guesses.join("; ");
}

function princessSummary(claim: Extract<Claim, { readonly type: "Princess" }>): string {
  const nominations = (claim.nominations ?? [])
    .filter((nomination) => nomination.player.trim() !== "")
    .map((nomination) => {
      const timing = nomination.timing === undefined ? "a day" : sentenceTimingLabel(nomination.timing);
      return `Nominated ${nomination.player} on ${timing}`;
    });
  return nominations.length === 0 ? "No Princess nominations" : nominations.join("; ");
}

function prodigySummary(claim: Extract<Claim, { readonly type: "Prodigy" }>): string {
  const checks = claim.checks
    .filter((check) => check.chosen.trim() !== "" && check.learned.trim() !== "")
    .map((check, index) => {
      const timing = check.timing === undefined ? defaultNightLabel(index) : compactTimingLabel(check.timing);
      return `${timing}: ${check.chosen} -> ${check.learned}`;
    });
  return checks.length === 0 ? "No Prodigy checks" : `I checked: ${checks.join(", ")}.`;
}

function snakeCharmerSummary(claim: Extract<Claim, { readonly type: "Snake Charmer" }>): string {
  const checks = claim.checks
    .filter((check) => check.player.trim() !== "")
    .map((check) => `${compactTimingLabel(check.timing)}: ${check.player} is ${check.demon ? "" : "not "}the Demon`);
  return checks.length === 0 ? "No check yet" : checks.join("; ");
}

function courtierSummary(claim: Extract<Claim, { readonly type: "Courtier" }>): string {
  const role = claim.role?.trim() || "no role";
  const choiceTiming = claim.timing === undefined ? "" : ` on ${compactTimingLabel(claim.timing)}`;
  const drunkTimings = (claim.drunkTimings ?? []).map(compactTimingLabel);
  const drunkSummary = drunkTimings.length === 0 ? "" : `; drunk ${drunkTimings.join(", ")}`;
  return `Chose ${role}${choiceTiming}${drunkSummary}.`;
}

function innkeeperSummary(claim: Extract<Claim, { readonly type: "Innkeeper" }>): string {
  const choices = (claim.choices ?? [])
    .filter((choice) => choice.players.length > 0)
    .map((choice, index) => {
      const timing = choice.timing === undefined ? defaultNightLabel(index + 1) : compactTimingLabel(choice.timing);
      return `${timing}: protected ${formatAndList(choice.players)}; one drunk`;
    });
  return choices.length === 0 ? "No Innkeeper choices" : choices.join("; ");
}

function legionarySummary(claim: Extract<Claim, { readonly type: "Legionary" }>): string {
  const counts = (claim.counts ?? []).map((entry, index) => {
    const timing = entry.timing === undefined ? defaultNightLabel(index) : compactTimingLabel(entry.timing);
    return `${timing}: ${entry.count} living evil`;
  });
  return counts.length === 0 ? "No Legionary counts" : counts.join("; ");
}

function oracleSummary(claim: Extract<Claim, { readonly type: "Oracle" }>): string {
  const count = claim.count === undefined ? "Unknown" : String(claim.count);
  return `${count} dead evil`;
}

function nightwatchmanSummary(claim: Extract<Claim, { readonly type: "Nightwatchman" }>): string {
  const chosen = claim.chosen?.trim();
  if (!chosen) return "No Nightwatchman choice";
  if (claim.learned === true) return `${chosen} learned Nightwatchman.`;
  if (claim.learned === false) return `${chosen} did not learn Nightwatchman.`;
  return `Chose ${chosen}.`;
}

function knightSummary(players: readonly string[]): string {
  const visible = players.filter(Boolean);
  if (visible.length === 0) return "No Knight picks yet";
  if (visible.length === 1) return `${visible[0]} is not the Demon.`;
  if (visible.length === 2) return `Neither ${visible[0]} nor ${visible[1]} is the Demon.`;
  return `None of ${formatList(visible)} are the Demon.`;
}

function savantSummary(options: readonly string[]): string {
  const expressions = options.map((option) => option.trim()).filter(Boolean);
  return expressions.length === 0
    ? "No Savant statements"
    : expressions.map((expression) => `“${statementSummary(expression)}”`).join(" / ");
}

export function formatList(values: readonly string[]): string {
  return formatJoinedList(values, "or", "Someone");
}

export function formatAndList(values: readonly string[], empty = "Someone"): string {
  return formatJoinedList(values, "and", empty);
}

function formatJoinedList(values: readonly string[], conjunction: "and" | "or", empty: string): string {
  const visible = values.filter(Boolean);
  if (visible.length === 0) return empty;
  if (visible.length === 1) return visible[0] as string;
  if (visible.length === 2) return `${visible[0]} ${conjunction} ${visible[1]}`;
  return `${visible.slice(0, -1).join(", ")}, ${conjunction} ${visible[visible.length - 1]}`;
}

function formatPair(values: readonly string[]): string {
  return formatAndList(values);
}

export function timingLabel(timing: string): string {
  const match = /^(night|day)_(\d+)$/.exec(timing);
  if (match === null) return timing;
  const [, period, number] = match;
  if (period === undefined || number === undefined) return timing;
  return `${period[0]?.toUpperCase()}${period.slice(1)} ${number}`;
}

function sentenceTimingLabel(timing: string): string {
  return timingLabel(timing).toLowerCase();
}

export function compactTimingLabel(timing: string): string {
  const match = /^(night|day)_(\d+)$/.exec(timing);
  if (match === null) return timing;
  const [, period, number] = match;
  if (period === undefined || number === undefined) return timing;
  return `${period[0]?.toUpperCase()}${number}`;
}

function defaultNightLabel(index: number): string {
  return `N${index + 1}`;
}

export const TIMELINE_EVENT_TYPE_OPTIONS: Array<{ type: TimelineEventType; label: string }> = [
  { type: "execution", label: "Execution" },
  { type: "survivedExecution", label: "Survived Execution" },
  { type: "nightDeath", label: "Night Death" },
  { type: "tinkerDeath", label: "Tinker Death" },
  { type: "resurrection", label: "Resurrection" },
  { type: "slayerShot", label: "Slayer Shot" },
  { type: "witchCurse", label: "Witch Curse" },
  { type: "nominationDeath", label: "Nomination Death" },
  { type: "doomsayerDeath", label: "Doomsayer Death" },
];

export function timelineEventAction(event: TimelineEventDoc): string {
  if (event.type === "nightDeath") return event.players.length === 1 ? "Death" : "Deaths";
  return TIMELINE_EVENT_TYPE_OPTIONS.find(({ type }) => type === event.type)!.label;
}
