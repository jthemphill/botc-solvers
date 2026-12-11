import type { Timing } from "../model/timing";
import {
  type Claim,
  type FieldRecord,
  gainedAbilityClaim,
  isStructuredClaim,
  type StructuredClaim,
  type TimelineEventDoc,
  type TimelineEventType,
} from "../schema/puzzleDoc";
import { compactTimingLabel, formatAndList, formatList, statementSummary, timingLabel } from "./summaryFormat";

export { compactTimingLabel, formatAndList, formatList, timingLabel } from "./summaryFormat";

export function claimSummary(claim: Claim): string {
  const pings = (claim.nightwatchmanPings ?? []).map(
    (ping) => `${compactTimingLabel(ping.timing)}: learned ${ping.player} is the Nightwatchman.`,
  );
  return [isStructuredClaim(claim) ? abilitySummary(claim) : "", ...pings].filter(Boolean).join(" ");
}

function abilitySummary<T extends StructuredClaim["type"]>(claim: StructuredClaim<T>): string {
  return SUMMARIES[claim.type](claim);
}

/** Returns the text, or the fallback when the text is absent or blank. */
function textOr(text: string | undefined, fallback: string): string {
  return text === undefined || text.trim() === "" ? fallback : text.trim();
}

function plural(count: number): string {
  return count === 1 ? "" : "s";
}

function rolePhrase(role: string | undefined, fallback: string): string {
  const value = textOr(role, fallback);
  return /^(a|an|the)\s/i.test(value) ? value : `the ${value}`;
}

type TimedRow = FieldRecord & { readonly timing?: Timing };

/** Returns the rows that have no blank text. A new row can have a blank player. */
function filled<R extends FieldRecord>(rows: readonly R[] | undefined): readonly R[] {
  return (rows ?? []).filter((row) =>
    Object.values(row).every((value) => typeof value !== "string" || value.trim() !== ""),
  );
}

/** Returns the timing of the row. A row without a timing gets the night of its position, from `firstNight`. */
function rowTiming(row: TimedRow, index: number, firstNight = 1): string {
  return row.timing === undefined ? `N${index + firstNight}` : compactTimingLabel(row.timing);
}

/** Returns one entry for each filled row, with the timing of the row. */
function timedRows<R extends TimedRow>(
  rows: readonly R[] | undefined,
  text: (row: R) => string,
  firstNight = 1,
): string[] {
  return filled(rows).map((row, index) => `${rowTiming(row, index, firstNight)}: ${text(row)}`);
}

function joinOr(entries: readonly string[], empty: string, separator = "; "): string {
  return entries.length === 0 ? empty : entries.join(separator);
}

function nightlyChoiceSummary(choices: readonly (TimedRow & { readonly player: string })[] | undefined, verb: string) {
  return joinOr(
    timedRows(choices, (choice) => `${verb} ${choice.player}`),
    "No choices",
  );
}

/** Returns the phrase for a day timing in a sentence. */
function onTiming(timing: Timing | undefined, fallback: string): string {
  return timing === undefined ? fallback : timingLabel(timing).toLowerCase();
}

function outcomeSummary(sentence: string, happened: boolean | undefined, yes: string): string {
  if (happened === undefined) return `${sentence}.`;
  return `${sentence} and ${happened ? yes : "nothing happened"}.`;
}

function knightSummary(players: readonly string[]): string {
  const [first, second, ...rest] = players.filter(Boolean);
  if (first === undefined) return "No Knight picks yet";
  if (second === undefined) return `${first} is not the Demon.`;
  if (rest.length === 0) return `Neither ${first} nor ${second} is the Demon.`;
  return `None of ${formatList(players)} are the Demon.`;
}

/** The summary of the reports of each claim type that has reports. */
const SUMMARIES: { readonly [T in StructuredClaim["type"]]: (claim: StructuredClaim<T>) => string } = {
  Assassin: (claim) =>
    claim.target === undefined
      ? "Assassin ability unused"
      : `${compactTimingLabel(claim.timing ?? "night_2")}: killed ${claim.target}`,
  Acrobat: (claim) =>
    joinOr(
      timedRows(claim.choices, (choice) => `chose ${choice.player}, ${choice.died ? "died" : "survived"}`),
      "No Acrobat choices",
    ),
  Artist: (claim) =>
    (claim.info ?? [])
      .flatMap((report) => {
        const expression = report.expression?.trim() ?? "";
        if (expression === "") return [];
        const same = report.timing === undefined || report.timing === claim.timing;
        return [statementSummary(expression, true) + (same ? "" : ` (info for ${timingLabel(report.timing)})`)];
      })
      .join(" "),
  Chef: (claim) =>
    claim.count === undefined ? "No count reported" : `${claim.count} adjacent evil pair${plural(claim.count)}`,
  Chambermaid: (claim) =>
    joinOr(
      timedRows(claim.checks, (check) => `${check.left} + ${check.right}, ${check.count} woke`),
      "No Chambermaid checks",
    ),
  Empath: (claim) => {
    const timing = claim.timing === undefined ? "" : `${compactTimingLabel(claim.timing)}: `;
    return `${timing}${claim.count ?? "unknown"} evil neighbor${plural(claim.count ?? 0)}`;
  },
  Exorcist: (claim) =>
    joinOr(
      timedRows(claim.choices, (choice) => `chose ${choice.player}`, 2),
      "No Exorcist choices",
    ),
  Innkeeper: (claim) => {
    const choices = (claim.choices ?? []).filter((choice) => choice.players.length > 0);
    return joinOr(
      timedRows(choices, (choice) => `protected ${formatAndList(choice.players)}; one drunk`, 2),
      "No Innkeeper choices",
    );
  },
  Goon: (claim) => timedRows(claim.alignments, (entry) => entry.alignment).join("; "),
  "Devil's Advocate": (claim) => nightlyChoiceSummary(claim.choices, "protected"),
  Sailor: (claim) => nightlyChoiceSummary(claim.choices, "drank with"),
  Godfather: (claim) =>
    `Known Outsiders: ${formatAndList(claim.outsiderRoles ?? [], "none")}; ${nightlyChoiceSummary(claim.choices, "targeted")}`,
  Grandmother: (claim) =>
    claim.grandchild === undefined
      ? "No Grandchild information"
      : `${claim.grandchild} is the ${claim.role ?? "unknown role"}`,
  Moonchild: (claim) =>
    claim.chosen === undefined
      ? "No Moonchild choice"
      : `${compactTimingLabel(claim.timing ?? "day_1")}: chose ${claim.chosen}`,
  Flowergirl: (claim) =>
    joinOr(
      timedRows(
        claim.votes,
        (vote) => `${formatAndList(vote.voters, "Nobody")} voted -> ${vote.demonVoted ? "yes" : "no"}`,
      ),
      "No Flowergirl votes",
    ),
  Investigator: (claim) => `${formatList(claim.among)} is ${rolePhrase(claim.role, "a Minion")}.`,
  Librarian: (claim) =>
    claim.role === undefined
      ? "0 Outsiders"
      : `${formatList(claim.among ?? [])} is ${rolePhrase(claim.role, "an Outsider")}.`,
  Washerwoman: (claim) => `${formatList(claim.among)} is ${rolePhrase(claim.role, "a Townsfolk")}.`,
  FortuneTeller: (claim) =>
    joinOr(
      timedRows(claim.checks, (check) => `${check.left} + ${check.right} -> ${check.yes ? "yes" : "no"}`),
      "I checked nobody yet",
    ),
  Undertaker: (claim) => `${textOr(claim.player, "Executed player")} was ${claim.role ?? "unknown"}`,
  Noble: (claim) => `${formatList(claim.oneEvilAmong ?? claim.among ?? [])}: ${claim.evilCount ?? 1} evil`,
  Steward: (claim) => `${textOr(claim.goodPlayer, "Someone")} is good`,
  Knight: (claim) => knightSummary(claim.noDemonAmong),
  Gambler: (claim) =>
    joinOr(
      timedRows(claim.guesses, (guess) => `${guess.player}=${guess.role}`),
      "No Gambler guesses",
    ),
  Seamstress: (claim) =>
    claim.aligned === undefined
      ? "No alignment reported"
      : `${formatAndList(claim.among)} have ${claim.aligned ? "the same alignment" : "different alignments"}.`,
  Juggler: (claim) => {
    const guesses = Object.entries(claim.guesses)
      .filter(([player]) => player.trim() !== "")
      .map(([player, role]) => `${player} as ${role}`);
    const correct = claim.correctCount === undefined ? "correct count unknown" : `${claim.correctCount} correct`;
    const result = claim.timing === undefined ? correct : `${compactTimingLabel(claim.timing)} · ${correct}`;
    return `D1 · ${joinOr(guesses, "No guesses", ", ")}\n${result}`;
  },
  Dreamer: (claim) => `${textOr(claim.player, "Player")} is ${formatList(claim.roles)}`,
  Shugenja: (claim) => `Nearest evil player is ${claim.evilDirection ?? "unknown"}`,
  Clockmaker: (claim) =>
    claim.distance === undefined
      ? "No Clockmaker number"
      : `Demon ${claim.distance} step${plural(claim.distance)} from nearest Minion`,
  Gossip: (claim) =>
    joinOr(
      filled(claim.statements).map((statement) => {
        const timing = statement.timing === undefined ? "" : `${compactTimingLabel(statement.timing)} · `;
        return timing + statementSummary(statement.expression.trim());
      }),
      "No Gossip statements",
      "\n",
    ),
  Courtier: (claim) => {
    const choiceTiming = claim.timing === undefined ? "" : ` on ${compactTimingLabel(claim.timing)}`;
    const drunk = (claim.drunkTimings ?? []).map(compactTimingLabel);
    return `Chose ${claim.role ?? "no role"}${choiceTiming}${drunk.length === 0 ? "" : `; drunk ${drunk.join(", ")}`}.`;
  },
  Legionary: (claim) =>
    joinOr(
      timedRows(claim.counts, (entry) => `${entry.count} living evil`),
      "No Legionary counts",
    ),
  Mathematician: (claim) =>
    joinOr(
      (claim.malfunctions ?? []).map(
        (entry) => `${entry.count} malfunction${plural(entry.count)} (${timingLabel(entry.timing)})`,
      ),
      "No malfunction counts",
    ),
  "Town Crier": (claim) =>
    claim.checks
      .map((check) => {
        const nominators = formatAndList(check.nominators, "Nobody");
        return `${timingLabel(check.timing)}: ${nominators} -> ${check.minionNominated ? "yes" : "no"}`;
      })
      .join("; "),
  Oracle: (claim) => `${claim.count ?? "Unknown"} dead evil`,
  Professor: (claim) =>
    claim.target === undefined
      ? "I did not use my ability."
      : `I chose to resurrect ${claim.target} on ${onTiming(claim.timing, "that night")}.`,
  Philosopher: (claim) => {
    if (claim.role === undefined) return "No Philosopher choice";
    const gained = gainedAbilityClaim(claim);
    return gained === undefined ? `Chose ${claim.role}.` : `Chose ${claim.role}; ${claimSummary(gained)}`;
  },
  Princess: (claim) =>
    joinOr(
      filled(claim.nominations).map(
        (nomination) => `Nominated ${nomination.player} on ${onTiming(nomination.timing, "a day")}`,
      ),
      "No Princess nominations",
    ),
  Prodigy: (claim) => {
    const checks = timedRows(claim.checks, (check) => `${check.chosen} -> ${check.learned}`);
    return checks.length === 0 ? "No Prodigy checks" : `I checked: ${checks.join(", ")}.`;
  },
  Puzzlemaster: (claim) =>
    joinOr(
      filled(claim.guesses).map((guess, index) => {
        const timing = guess.timing === undefined ? `Guess ${index + 1}` : compactTimingLabel(guess.timing);
        return `${timing}: guessed ${guess.player}, learned ${guess.learnedDemon} is Demon`;
      }),
      "No Puzzlemaster guesses",
    ),
  Ravenkeeper: (claim) =>
    claim.player === undefined ? "No Ravenkeeper pick yet" : `${claim.player} is ${rolePhrase(claim.role, "unknown")}.`,
  Sage: (claim) => (claim.demonAmong?.length ? `${formatList(claim.demonAmong)} is the Demon` : "No names reported"),
  Slayer: (claim) =>
    outcomeSummary(
      `I shot ${claim.target ?? "someone"} on ${onTiming(claim.timing, "that day")}`,
      claim.killed,
      "they died",
    ),
  "Snake Charmer": (claim) =>
    joinOr(
      timedRows(claim.checks, (check) => `${check.player} is ${check.demon ? "" : "not "}the Demon`),
      "No check yet",
    ),
  VillageIdiot: (claim) => {
    if (claim.checks.length === 0) return "No checks yet";
    const checks = claim.checks.map((check) => {
      const timing = check.timing === undefined ? "" : `${compactTimingLabel(check.timing)} `;
      return `${timing}${check.player} -> ${check.good ? "good" : "evil"}`;
    });
    return `I checked: ${checks.join(", ")}.`;
  },
  Klutz: (claim) => (claim.chosen === undefined ? "No Klutz choice" : `Chose ${claim.chosen}.`),
  Balloonist: (claim) => {
    const pairs = claim.differentCharacterTypePairs
      .filter(([left, right]) => left.trim() !== "" && right.trim() !== "")
      .map(([left, right]) => `${left.trim()}/${right.trim()}`);
    return pairs.length === 0 ? "No Balloonist pairs yet" : `Different types: ${pairs.join("; ")}.`;
  },
  Savant: (claim) =>
    joinOr(
      (claim.statements[0]?.options ?? [])
        .filter((option) => option.trim() !== "")
        .map((option) => `“${statementSummary(option.trim())}”`),
      "No Savant statements",
      " / ",
    ),
  Virgin: (claim) =>
    outcomeSummary(
      `${claim.nominator ?? "Someone"} nominated me on ${onTiming(claim.timing, "that day")}`,
      claim.executed,
      "was executed",
    ),
  Nightwatchman: (claim) => {
    const chosen = textOr(claim.chosen, "");
    const confirmed = claim.confirmedByChosen === true ? " Confirmed by the chosen player." : "";
    if (chosen === "") return `No Nightwatchman choice${confirmed}`;
    if (claim.learned === undefined) return `Chose ${chosen}.${confirmed}`;
    return `${chosen} ${claim.learned ? "learned" : "did not learn"} Nightwatchman.${confirmed}`;
  },
};

export const TIMELINE_EVENT_TYPE_OPTIONS: readonly { type: TimelineEventType; label: string }[] = [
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
  return TIMELINE_EVENT_TYPE_OPTIONS.find(({ type }) => type === event.type)?.label ?? event.type;
}
