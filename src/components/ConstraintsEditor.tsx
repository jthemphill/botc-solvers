import styles from "./ConstraintsEditor.module.css";
import type { Dispatch } from "react";
import type { PuzzleConstraintDoc, PuzzleDoc } from "../schema/puzzleDoc";
import type { PuzzleAction } from "../state/puzzleDoc";
import { formatList } from "./claimSummary";

type Props = {
  doc: PuzzleDoc;
  dispatch: Dispatch<PuzzleAction>;
};

type Rule = {
  label: string;
  checked: (doc: PuzzleDoc) => boolean;
  /** Gives the action that sets the rule. A rule with its default value is not in the puzzle. */
  set: (checked: boolean) => PuzzleAction;
};

const ADVANCED_RULES: readonly Rule[] = [
  {
    label: "Use standard setup counts",
    checked: (doc) => doc.setup !== "none" && doc.setup !== "atheist",
    set: (checked) => ({ type: "setSetup", setup: checked ? undefined : "none" }),
  },
  {
    label: "Atheist puzzle rules",
    checked: (doc) => doc.setup === "atheist",
    set: (checked) => ({ type: "setSetup", setup: checked ? "atheist" : undefined }),
  },
  {
    label: "Unique actual characters",
    checked: (doc) => doc.uniqueCharacters !== false,
    set: (checked) => ({ type: "setUniqueCharacters", uniqueCharacters: checked ? undefined : false }),
  },
  {
    label: "Abilities never target dead players to kill",
    checked: (doc) => doc.noKillSinking === true,
    set: (checked) => ({ type: "setNoKillSinking", noKillSinking: checked ? true : undefined }),
  },
];

const KINDS = ["fact", "assumption"] as const;

export function PuzzleConventions({ doc }: { doc: PuzzleDoc }) {
  const restrictions = doc.claims.flatMap((claim) =>
    claim.possibleActualRoles?.length
      ? [`${claim.name} must start as the ${formatList(claim.possibleActualRoles)}.`]
      : [],
  );
  return (
    <div className="overview-conventions">
      <h3>Puzzle conventions</h3>
      <p>Good players report honestly. Evil players claim a different character.</p>
      <p>The game continues after the last event.</p>
      {[...new Set(restrictions)].map((restriction) => (
        <p key={restriction}>
          <b>{restriction}</b>
        </p>
      ))}
    </div>
  );
}

type ListProps = {
  constraints: readonly PuzzleConstraintDoc[];
  onChange: (constraints: readonly PuzzleConstraintDoc[]) => void;
};

function CustomConstraints({ constraints, onChange }: ListProps) {
  const update = (index: number, change: Partial<PuzzleConstraintDoc>) =>
    onChange(constraints.map((constraint, i) => (i === index ? { ...constraint, ...change } : constraint)));
  return (
    <>
      {/* The position in the list identifies a constraint. */}
      {Array.from(constraints.entries(), ([index, constraint]) => (
        <div key={index} className="claim-block">
          <header>
            <strong>Custom constraint {index + 1}</strong>
            <button type="button" onClick={() => onChange(constraints.filter((_, i) => i !== index))}>
              Remove
            </button>
          </header>
          <div className="field-grid">
            <span>Expression</span>
            <textarea
              aria-label={`Custom constraint ${index + 1} expression`}
              value={constraint.expression}
              onChange={(event) => update(index, { expression: event.target.value })}
            />
            <span>Source</span>
            <input
              aria-label={`Custom constraint ${index + 1} source`}
              value={constraint.source ?? ""}
              onChange={(event) => update(index, { source: event.target.value || undefined })}
            />
            <span>Kind</span>
            <select
              aria-label={`Custom constraint ${index + 1} kind`}
              value={constraint.kind ?? ""}
              onChange={(event) => update(index, { kind: KINDS.find((kind) => kind === event.target.value) })}
            >
              <option value="">-</option>
              {KINDS.map((kind) => (
                <option key={kind} value={kind}>
                  {kind}
                </option>
              ))}
            </select>
          </div>
        </div>
      ))}
      <button type="button" onClick={() => onChange([...constraints, { expression: "" }])}>
        + Add custom constraint
      </button>
    </>
  );
}

export function ConstraintsEditor({ doc, dispatch }: Props) {
  return (
    <section className={`${styles.root} paper-card panel constraints-editor`}>
      <header className="section-heading">
        <div>
          <span className="eyebrow">Puzzle logic</span>
          <h2>Rules & constraints</h2>
        </div>
      </header>
      <PuzzleConventions doc={doc} />
      <h3>Custom constraints</h3>
      <CustomConstraints
        constraints={doc.constraints ?? []}
        onChange={(next) => dispatch({ type: "setConstraints", constraints: next.length === 0 ? undefined : next })}
      />
      <details className="advanced-puzzle-rules">
        <summary>Advanced puzzle rules</summary>
        <p>
          Most puzzles can use the inferred defaults. Change these only when the published rules explicitly require it.
        </p>
        {ADVANCED_RULES.map(({ label, checked, set }) => (
          <label key={label} className="checkbox-row">
            <input
              type="checkbox"
              aria-label={label}
              checked={checked(doc)}
              onChange={(event) => dispatch(set(event.target.checked))}
            />
            <span>{label}</span>
          </label>
        ))}
      </details>
    </section>
  );
}
