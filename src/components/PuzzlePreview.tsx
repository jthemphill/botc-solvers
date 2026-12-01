import styles from "./PuzzlePreview.module.css";
import { CircleHelp } from "lucide-react";
import type { ReactNode } from "react";
import { ROLE_CLASSES } from "../model/roleRegistry";
import type { Claim, PuzzleDoc } from "../schema/puzzleDoc";
import { canonicalRoleName } from "../state/scriptRoles";
import { CharacterTag, characterColor } from "./CharacterArt";
import { PuzzleConventions } from "./ConstraintsEditor";
import { baseSetup, hiddenRoles, SetupCountSummary } from "./HiddenRolesEditor";
import { claimSummary, compactTimingLabel, timingLabel } from "./claimSummary";

export function PlayerReports({ claims, player }: { claims: readonly Claim[]; player?: ReactNode }) {
  const groups: { role: string; clues: string[] }[] = [];
  for (const claim of claims) {
    let role = canonicalRoleName(claim.type) ?? claim.type;
    if (claim.alignment) role += ` (${claim.alignment})`;
    if (claim.roleTiming) role += ` on ${timingLabel(claim.roleTiming)}`;
    const summary = claimSummary(claim);
    const timing = claim.timing && compactTimingLabel(claim.timing);
    const clue = [
      timing &&
        !summary.startsWith(`${timing}:`) &&
        !["Courtier", "Juggler", "Slayer", "Professor", "Virgin"].includes(claim.type) &&
        timing,
      summary,
      claim.heardWidowCall && "Heard the Widow call",
      claim.knownEvilTwin && `Twin with ${claim.knownEvilTwin}`,
    ]
      .filter(Boolean)
      .join(" · ");
    const last = groups.at(-1);
    if (last?.role === role) last.clues.push(clue);
    else groups.push({ role, clues: [clue] });
  }
  if (!groups.length) groups.push({ role: "No claim", clues: [] });
  return groups.map(({ role, clues }, i) => (
    <small key={i}>
      <span className={styles.reportHeading}>
        {i === 0 && player}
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
      {doc.players.map((name, index) => {
        const seatSide = index < split ? "right" : "left";
        if (side !== seatSide) return null;
        const claims = doc.claims.filter((claim) => claim.name === name);
        return (
          <button
            key={index}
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

export function SheetNotes({ doc }: { doc: PuzzleDoc }) {
  const counts = baseSetup(doc);
  const groups = new Map<string, string[]>();
  for (const role of hiddenRoles(doc)) {
    const type = ROLE_CLASSES.get(role)?.characterType ?? "Other";
    if (!groups.has(type)) groups.set(type, []);
    groups.get(type)!.push(role);
  }
  return (
    <div className={styles.notes}>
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
        {counts ? (
          <SetupCountSummary setupCounts={counts} />
        ) : (
          <p>
            {doc.setup === "atheist"
              ? "Atheist puzzle rules apply."
              : doc.setup === "none"
                ? "Standard counts do not apply."
                : "No standard setup for this player count."}
          </p>
        )}
        {doc.uniqueCharacters === false && <p>Characters can repeat.</p>}
      </section>
      <section aria-label="Potential hidden roles">
        <h3>Potential hidden roles</h3>
        {[...groups]
          .sort(([a], [b]) => a.localeCompare(b))
          .map(([type, roles]) => (
            <div key={type} className={styles.roles}>
              <span>{type}</span>
              {roles.map((role) => (
                <CharacterTag key={role} role={role} help />
              ))}
            </div>
          ))}
        {!groups.size && <p>No hidden roles selected.</p>}
      </section>
      <section>
        <PuzzleConventions doc={doc} />
        {doc.noKillSinking && <p>Abilities never target dead players to kill.</p>}
      </section>
      {!!doc.constraints?.length && (
        <section className={styles.constraints}>
          {doc.constraints.map(({ expression, kind, source }, i) => (
            <p key={i}>
              <strong>{kind === "assumption" ? "Assumption" : kind === "fact" ? "Fact" : "Constraint"}</strong> ·{" "}
              {expression}
              {source && ` (${source})`}
            </p>
          ))}
        </section>
      )}
    </div>
  );
}
