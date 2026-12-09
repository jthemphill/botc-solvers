import styles from "./PuzzleHeader.module.css";
import { CircleHelp, Clock3, Layers, MessageSquare, Pencil, UsersRound } from "lucide-react";
import { useRef, useState, type Dispatch } from "react";
import type { PuzzleDoc } from "../schema/puzzleDoc";
import type { PuzzleAction } from "../state/puzzleDoc";
import { puzzleTitle } from "../workspace";

type Props = {
  doc: PuzzleDoc;
  example: boolean;
  sheet: boolean;
  dispatch: Dispatch<PuzzleAction>;
};

/** Shows the title. Changes the title when the user edits it. */
function Title({ title, shown, dispatch }: { title: string; shown: string; dispatch: Dispatch<PuzzleAction> }) {
  const [draft, setDraft] = useState<string>();
  const rename = useRef<HTMLButtonElement>(null);
  const finish = (commit: boolean) => {
    const next = draft?.trim();
    if (commit && next && next !== title) dispatch({ type: "setTitle", title: next });
    setDraft(undefined);
  };
  if (draft === undefined) {
    return (
      <button
        ref={rename}
        className={styles.rename}
        type="button"
        data-hint="Rename this puzzle."
        onClick={() => setDraft(title)}
      >
        {shown}
        <Pencil size={16} aria-hidden="true" />
        <span className="sr-only">Rename puzzle</span>
      </button>
    );
  }
  return (
    <input
      className={styles.input}
      type="text"
      aria-label="Title"
      autoFocus
      onFocus={(event) => event.currentTarget.select()}
      value={draft}
      onChange={(event) => setDraft(event.target.value)}
      onBlur={() => finish(true)}
      onKeyDown={(event) => {
        if (event.key !== "Enter" && event.key !== "Escape") return;
        finish(event.key === "Enter");
        requestAnimationFrame(() => rename.current?.focus());
      }}
    />
  );
}

function Counts({ doc }: { doc: PuzzleDoc }) {
  const counts = [
    [UsersRound, doc.players.length, "player"],
    [Layers, doc.script.length, "character"],
    [MessageSquare, doc.claims.length, "claim"],
    [Clock3, doc.timeline?.length ?? 0, "event"],
  ] as const;
  return (
    <div className={styles.counts}>
      {counts.map(([Icon, count, label]) => (
        <span key={label}>
          <Icon size={15} aria-hidden="true" />
          {count} {label}
          {count === 1 ? "" : "s"}
        </span>
      ))}
    </div>
  );
}

const objective = (
  <div className={styles.objective}>
    What was each player’s starting character?
    <button
      type="button"
      aria-label="How to read the puzzle"
      data-info
      data-hint="Read the seats clockwise. Each token shows a claimed character. Hover or tap it for the ability. Select a report to edit it. D means day and N means night."
    >
      <CircleHelp size={15} aria-hidden="true" />
      <span>How to read the puzzle</span>
    </button>
  </div>
);

export function PuzzleHeader({ doc, example, dispatch, sheet }: Props) {
  const title = puzzleTitle(doc);
  // The title of a numbered puzzle shows the number in the badge.
  const [, number, name = title] = /^Puzzle (\d+[a-z]?)\s*[-—–]\s*(.+)$/i.exec(title) ?? [];
  return (
    <header className={styles.header} data-sheet={sheet}>
      <div className="container">
        <div className={styles.context}>
          {!sheet && <span className="eyebrow">Puzzle workspace</span>}
          <span className={styles.badge}>
            {example ? "Example" : "Draft"}
            {number && ` · #${number}`}
          </span>
        </div>
        <h1>
          <Title title={title} shown={name} dispatch={dispatch} />
        </h1>
        {sheet ? objective : <Counts doc={doc} />}
      </div>
    </header>
  );
}
