import styles from "./App.module.css";
import {
  Eye,
  ChevronUp,
  Clock3,
  Layers,
  Printer,
  ScrollText,
  SlidersHorizontal,
  Sparkles,
  UsersRound,
} from "lucide-react";
import { useEffect, useReducer, useRef, useState } from "react";
import { ImportExportBar } from "./components/ImportExportBar";
import { PuzzleHeader } from "./components/PuzzleHeader";
import { Tooltips } from "./components/Tooltips";
import { ResultsView } from "./components/ResultsView";
import {
  PuzzleWorkspace,
  editorSection,
  type EditorSection,
  type WorkspacePage,
} from "./components/SeatingChartEditor";
import type { PuzzleDoc } from "./schema/puzzleDoc";
import { puzzleState, reducer, type PuzzleState, type SolverState } from "./state/puzzleDoc";
import { useSolver } from "./state/useSolver";
import { newDraftId, saveWorkspace, type Workspace } from "./workspace";

const SOLUTION_LIMIT = 10;

const SECTIONS = [
  { id: "sheet", label: "Puzzle sheet", icon: ScrollText },
  { id: "players", label: "Players & claims", icon: UsersRound },
  { id: "script", label: "Character script", icon: Layers },
  { id: "timeline", label: "Timeline", icon: Clock3 },
  { id: "rules", label: "Rules & constraints", icon: SlidersHorizontal },
] as const;

const SAVE_LABELS = { saving: "Saving…", saved: "Saved locally", failed: "Local save unavailable" };

export function App({ initial }: { initial: Workspace }) {
  const [session, setSession] = useState({ workspace: initial, key: 0 });
  const open = (workspace: Workspace) => {
    setSession((current) => ({ workspace, key: current.key + 1 }));
    window.scrollTo(0, 0);
  };
  return <Studio key={session.key} initial={session.workspace} onOpen={open} />;
}

/** Saves the puzzle after each change. Gives the status of the save of the current puzzle. */
function useSaveStatus(initial: Workspace, doc: PuzzleDoc, draftId: string): keyof typeof SAVE_LABELS {
  const [result, setResult] = useState<{ doc: PuzzleDoc; status: "saved" | "failed" }>();
  useEffect(() => {
    let active = true;
    const report = (status: "saved" | "failed") => {
      if (active) setResult({ doc, status });
    };
    // The first change makes the puzzle a draft.
    const source: Workspace["source"] = doc === initial.doc ? initial.source : { kind: "draft", id: draftId };
    void saveWorkspace({ doc, source }).then(
      () => report("saved"),
      () => report("failed"),
    );
    return () => {
      active = false;
    };
  }, [doc, draftId, initial]);
  return result?.doc === doc ? result.status : "saving";
}

function SectionNav({ section, onSection }: { section: EditorSection; onSection: (section: EditorSection) => void }) {
  return (
    <nav aria-label="Puzzle sections">
      {SECTIONS.map(({ id, label, icon: Icon }) => (
        <button
          type="button"
          key={id}
          aria-label={label}
          aria-current={section === id ? "step" : undefined}
          onClick={() => onSection(id)}
        >
          <Icon size={17} aria-hidden="true" />
          <span className={styles.label}>{label}</span>
          <span className={styles.shortLabel}>{id}</span>
        </button>
      ))}
    </nav>
  );
}

function Studio({ initial, onOpen }: { initial: Workspace; onOpen: (puzzle: Workspace) => void }) {
  const [state, dispatch] = useReducer(reducer, initial.doc, puzzleState);
  const { doc } = state;
  const [page, setPage] = useState<WorkspacePage>(initial.source.kind === "example" ? "sheet" : "players");
  const section = editorSection(page);
  const sheet = section === "sheet";
  const content = useRef<HTMLDivElement>(null);
  const [draftId] = useState(() => (initial.source.kind === "draft" ? initial.source.id : newDraftId()));
  const saving = useSaveStatus(initial, doc, draftId);
  useSolver(doc, SOLUTION_LIMIT, dispatch);
  const showSection = (id: EditorSection) => {
    setPage(id);
    const area = content.current;
    if (area && area.getBoundingClientRect().top < 0) area.scrollIntoView({ block: "start" });
  };
  return (
    <>
      <ImportExportBar doc={doc} draftId={draftId} onOpen={onOpen} />
      <main>
        <PuzzleHeader
          doc={doc}
          dispatch={dispatch}
          example={doc === initial.doc && initial.source.kind === "example"}
          sheet={sheet}
        />
        <div className={styles.nav}>
          <div className="container">
            <SectionNav section={section} onSection={showSection} />
            <span className={styles.saved} data-status={saving}>
              {SAVE_LABELS[saving]}
            </span>
            {sheet && (
              <button
                type="button"
                aria-label="Print sheet"
                className={styles.print}
                data-hint="Print the clues without solutions."
                onClick={() => window.print()}
              >
                <Printer size={16} aria-hidden="true" />
                <span>Print sheet</span>
              </button>
            )}
          </div>
        </div>
        <div ref={content} className={`container ${styles.content}`} data-entry={initial.doc.claims.length === 0}>
          {saving === "failed" && (
            <p role="alert" className="error">
              This browser couldn’t save the draft. Export JSON to keep a copy.
            </p>
          )}
          <PuzzleWorkspace doc={doc} dispatch={dispatch} page={page} onPage={setPage} />
          <SolutionCheck key={sheet ? "sheet" : "editor"} state={state} sheet={sheet} />
        </div>
      </main>
      <Tooltips key={section} doc={doc} />
    </>
  );
}

/** Gives the heading and the description of the solver state. */
function solverMessage(solver: SolverState): readonly [string, string] {
  if (solver.phase === "idle") return ["Ready for clues", "Add players and characters to start the solver."];
  if (solver.phase === "failed") return ["Check the puzzle details", solver.message.split("\n")[0] ?? solver.message];
  if (solver.phase !== "done") return ["Finding solutions…", "Checking the current puzzle."];
  const { worlds, summary } = solver;
  if (summary.status === "unknown") {
    return ["Search incomplete", summary.reason ?? "The solver stopped before completing the search."];
  }
  if (worlds.length === 0) return ["No matching solutions", "Review the script, claims, and events."];
  const count = `${worlds.length}${summary.stopped === "limit" ? "+" : ""}`;
  return [
    `${count} possible solution${worlds.length === 1 ? "" : "s"}`,
    "Based on the current clues and modeled rules.",
  ];
}

function SolutionCheck({ state, sheet }: { state: PuzzleState; sheet: boolean }) {
  const [open, setOpen] = useState(false);
  // The puzzle sheet hides the solver until the user asks for the solutions.
  const covered = sheet && !open;
  const { doc, solver } = state;
  const [heading, description] = solverMessage(solver);
  return (
    <section className={`solve-panel ${styles.solver}`} data-covered={covered} aria-label="Solutions">
      <div className={styles.check}>
        {covered ? (
          <span className={styles.credit}>Official character text © The Pandemonium Institute</span>
        ) : (
          <>
            <span className={styles.solverIcon} aria-hidden="true">
              <Sparkles size={23} />
            </span>
            <div>
              <span className="eyebrow">Live solver</span>
              <h2 aria-live="polite">{heading}</h2>
            </div>
            <p>{description}</p>
          </>
        )}
        <button
          type="button"
          className={covered ? undefined : "primary-button"}
          data-hint={covered ? "Reveal possible starting characters. The solver has partial rule coverage." : undefined}
          aria-expanded={open}
          aria-controls="solutions-panel"
          disabled={solver.phase === "idle" && !open}
          onClick={(event) => {
            setOpen(!open);
            const panel = event.currentTarget.closest("section");
            if (covered) requestAnimationFrame(() => panel?.scrollIntoView({ block: "start" }));
          }}
        >
          {open ? (
            <>
              Hide solutions <ChevronUp size={15} aria-hidden="true" />
            </>
          ) : (
            <>
              <Eye size={15} aria-hidden="true" /> View solutions
            </>
          )}
        </button>
      </div>
      <div id="solutions-panel" hidden={!open}>
        {open && <ResultsView solver={solver} players={doc.players} limit={SOLUTION_LIMIT} />}
      </div>
    </section>
  );
}
