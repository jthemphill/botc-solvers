import styles from "./PuzzlePreview.module.css";
import { CircleHelp } from "lucide-react";
import type { ReactNode } from "react";
import { CHARACTERS, isCharacterName } from "../model/characters";
import { type Claim, claimRoleName, positioned, type PuzzleConstraintDoc, type PuzzleDoc } from "../schema/puzzleDoc";
import { CharacterTag, characterColor } from "./CharacterArt";
import { PuzzleConventions } from "./ConstraintsEditor";
import { baseSetup, hiddenRoles, SetupCountSummary } from "./HiddenRolesEditor";
import { claimSummary, compactTimingLabel, timingLabel } from "./claimSummary";

/** The clues of consecutive claims that have the same heading. `first` is the position of the first claim. */
type ReportGroup = { readonly first: number; readonly role: string; readonly clues: readonly string[] };

/** The claim types whose summary gives the timing of the claim. */
const TIMED_SUMMARIES: ReadonlySet<string> = new Set(["Courtier", "Juggler", "Slayer", "Golem", "Professor", "Virgin"]);

function reportHeading(claim: Claim): string {
  const alignment = claim.alignment === undefined ? "" : ` (${claim.alignment})`;
  const timing = claim.roleTiming === undefined ? "" : ` on ${timingLabel(claim.roleTiming)}`;
  return `${claimRoleName(claim.type) ?? claim.type}${alignment}${timing}`;
}

function reportClue(claim: Claim): string {
  const summary = claimSummary(claim);
  const timing = claim.timing === undefined ? "" : compactTimingLabel(claim.timing);
  const timed = summary.startsWith(`${timing}:`) || TIMED_SUMMARIES.has(claim.type);
  return [
    timed ? "" : timing,
    summary,
    claim.heardWidowCall === true ? "Heard the Widow call" : "",
    claim.knownEvilTwin ? `Twin with ${claim.knownEvilTwin}` : "",
  ]
    .filter(Boolean)
    .join(" · ");
}

function reportGroups(claims: readonly Claim[]): readonly ReportGroup[] {
  const groups: ReportGroup[] = [];
  for (const [index, claim] of claims.entries()) {
    const role = reportHeading(claim);
    const last = groups.at(-1);
    if (last?.role === role) groups[groups.length - 1] = { ...last, clues: [...last.clues, reportClue(claim)] };
    else groups.push({ first: index, role, clues: [reportClue(claim)] });
  }
  return groups.length > 0 ? groups : [{ first: 0, role: "No claim", clues: [] }];
}

export function PlayerReports({ claims, player }: { claims: readonly Claim[]; player?: ReactNode }) {
  return reportGroups(claims).map(({ first, role, clues }) => (
    <small key={first}>
      <span className={styles.reportHeading}>
        {first === 0 && player}
        <strong>{role}</strong>
      </span>
      {clues.filter(Boolean).join(role.startsWith("Savant") ? "\n" : "; ")}
    </small>
  ));
}

export function SheetReports({
  doc,
  onEdit,
  side,
}: {
  doc: PuzzleDoc;
  onEdit: (index: number, trigger: HTMLButtonElement) => void;
  side: "left" | "right";
}) {
  const split = Math.ceil(doc.players.length / 2);
  return (
    <div className={styles.reports} data-side={side}>
      {positioned(doc.players).map(({ key, index, entry: name }) => {
        const seatSide = index < split ? "right" : "left";
        if (side !== seatSide) return null;
        const claims = doc.claims.filter((claim) => claim.name === name);
        return (
          <button
            key={key}
            type="button"
            data-color={characterColor(claims.at(-1)?.type)}
            data-report={index}
            data-player={name}
            data-hint={`Edit reports for ${name}.`}
            onClick={(event) => onEdit(index, event.currentTarget)}
          >
            <PlayerReports
              claims={claims}
              player={
                <b>
                  <small>{index + 1}</small>
                  {name}
                </b>
              }
            />
          </button>
        );
      })}
    </div>
  );
}

function missingSetupNote(doc: PuzzleDoc): string {
  if (doc.setup === "atheist") return "Atheist puzzle rules apply.";
  return doc.setup === "none" ? "Standard counts do not apply." : "No standard setup for this player count.";
}

function BaseSetupNotes({ doc }: { doc: PuzzleDoc }) {
  const counts = baseSetup(doc);
  return (
    <section>
      <h3>
        Base setup{" "}
        {counts && (
          <button
            type="button"
            aria-label="About base setup"
            data-info
            data-hint="These are the standard counts for this many seats. Character abilities may change them."
          >
            <CircleHelp size={15} aria-hidden="true" />
          </button>
        )}
      </h3>
      {counts ? <SetupCountSummary setupCounts={counts} /> : <p>{missingSetupNote(doc)}</p>}
      {doc.uniqueCharacters === false && <p>Characters can repeat.</p>}
    </section>
  );
}

/** The groups of hidden roles, in the sequence of the sheet. */
const HIDDEN_ROLE_GROUPS = ["demon", "minion", "Other", "outsider", "townsfolk"] as const;

function hiddenRoleGroup(role: string): (typeof HIDDEN_ROLE_GROUPS)[number] {
  return isCharacterName(role) ? CHARACTERS[role].type : "Other";
}

function HiddenRoleNotes({ doc }: { doc: PuzzleDoc }) {
  const roles = hiddenRoles(doc);
  return (
    <section aria-label="Potential hidden roles">
      <h3>Potential hidden roles</h3>
      {HIDDEN_ROLE_GROUPS.map((group) => {
        const members = roles.filter((role) => hiddenRoleGroup(role) === group);
        return (
          members.length > 0 && (
            <div key={group} className={styles.roles}>
              <span>{group}</span>
              {members.map((role) => (
                <CharacterTag key={role} role={role} help />
              ))}
            </div>
          )
        );
      })}
      {roles.length === 0 && <p>No hidden roles selected.</p>}
    </section>
  );
}

function constraintKindLabel(kind: PuzzleConstraintDoc["kind"]): string {
  if (kind === "assumption") return "Assumption";
  return kind === "fact" ? "Fact" : "Constraint";
}

export function SheetNotes({ doc }: { doc: PuzzleDoc }) {
  const constraints = positioned(doc.constraints ?? []);
  return (
    <div className={styles.notes}>
      <BaseSetupNotes doc={doc} />
      <HiddenRoleNotes doc={doc} />
      <section>
        <PuzzleConventions doc={doc} />
        {doc.noKillSinking && <p>Abilities never target dead players to kill.</p>}
      </section>
      {constraints.length > 0 && (
        <section className={styles.constraints}>
          {constraints.map(({ key, entry: { expression, kind, source } }) => (
            <p key={key}>
              <strong>{constraintKindLabel(kind)}</strong> · {expression}
              {source && ` (${source})`}
            </p>
          ))}
        </section>
      )}
    </div>
  );
}
