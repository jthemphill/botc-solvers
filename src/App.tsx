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
import { PuzzleWorkspace, type WorkspacePage, editorSection } from "./components/SeatingChartEditor";
import { puzzleState, reducer, type PuzzleState } from "./state/puzzleDoc";
import { useSolver } from "./state/useSolver";
import { newDraftId, saveWorkspace, type Workspace } from "./workspace";

const SOLUTION_LIMIT = 10;
const SOLVE_DEBOUNCE_MS = 250;

const sections = [
  { id: "sheet", label: "Puzzle sheet", icon: ScrollText },
  { id: "players", label: "Players & claims", icon: UsersRound },
  { id: "script", label: "Character script", icon: Layers },
  { id: "timeline", label: "Timeline", icon: Clock3 },
  { id: "rules", label: "Rules & constraints", icon: SlidersHorizontal },
] as const;

export function App({ initial }: { initial: Workspace }) {
  const [session, setSession] = useState({ initial, key: 0 });
  function openPuzzle(initial: Workspace) {
    setSession((current) => ({ initial, key: current.key + 1 }));
    window.scrollTo(0, 0);
  }
  return <Studio key={session.key} initial={session.initial} onOpen={openPuzzle} />;
}

function Studio({ initial, onOpen }: { initial: Workspace; onOpen: (puzzle: Workspace) => void }) {
  const [state, dispatch] = useReducer(reducer, initial.doc, puzzleState);
  const { doc } = state;
  const [page, setPage] = useState<WorkspacePage>(initial.source.kind === "example" ? "sheet" : "players");
  const section = editorSection(page);
  const sheet = section === "sheet";
  const content = useRef<HTMLDivElement>(null);
  const [draftId] = useState(() => (initial.source.kind === "draft" ? initial.source.id : newDraftId()));
  const [saving, setSaving] = useState<"saving" | "saved" | "failed">("saving");
  const original = initial.doc === doc;
  const { solve, cancel } = useSolver();

  useEffect(() => {
    let active = true;
    setSaving("saving");
    void saveWorkspace({ doc, source: original ? initial.source : { kind: "draft", id: draftId } }).then(
      () => {
        if (active) setSaving("saved");
      },
      () => {
        if (active) setSaving("failed");
      },
    );
    return () => {
      active = false;
    };
  }, [doc, draftId, initial, original]);

  useEffect(() => {
    if (doc.players.length === 0 || doc.script.length === 0) return;

    let active = true;
    const timer = window.setTimeout(() => {
      dispatch({ type: "solve", status: "started", doc });
      void solve(doc, SOLUTION_LIMIT).then(
        ({ worlds, summary }) => {
          if (active) dispatch({ type: "solve", status: "succeeded", doc, worlds, summary });
        },
        (error: unknown) => {
          if (!active) return;
          dispatch({
            type: "solve",
            status: "failed",
            doc,
            message: error instanceof Error ? error.message : String(error),
          });
        },
      );
    }, SOLVE_DEBOUNCE_MS);

    return () => {
      active = false;
      window.clearTimeout(timer);
      cancel();
    };
  }, [doc, solve, cancel]);

  return (
    <>
      <ImportExportBar doc={doc} draftId={draftId} onOpen={onOpen} />
      <main>
        <PuzzleHeader
          doc={doc}
          dispatch={dispatch}
          example={original && initial.source.kind === "example"}
          sheet={sheet}
        />
        <div className={styles.nav}>
          <div className="container">
            <nav aria-label="Puzzle sections">
              {sections.map(({ id, label, icon: Icon }) => (
                <button
                  type="button"
                  key={id}
                  aria-label={label}
                  aria-current={section === id ? "step" : undefined}
                  onClick={() => {
                    setPage(id);
                    if (content.current && content.current.getBoundingClientRect().top < 0) {
                      content.current.scrollIntoView({ block: "start" });
                    }
                  }}
                >
                  <Icon size={17} aria-hidden="true" />
                  <span className={styles.label}>{label}</span>
                  <span className={styles.shortLabel}>{id}</span>
                </button>
              ))}
            </nav>
            <span className={styles.saved} data-status={saving}>
              {saving === "saved" ? "Saved locally" : saving === "saving" ? "Saving…" : "Local save unavailable"}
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

function SolutionCheck({ state, sheet }: { state: PuzzleState; sheet: boolean }) {
  const [open, setOpen] = useState(false);
  const covered = sheet && !open;
  const { doc, solver } = state;
  let heading = "Ready for clues";
  let description = "Add players and characters to start the solver.";
  if (solver.phase === "waiting" || solver.phase === "running") {
    heading = "Finding solutions…";
    description = "Checking the current puzzle.";
  } else if (solver.phase === "failed") {
    heading = "Check the puzzle details";
    description = solver.message.split("\n")[0] ?? solver.message;
  } else if (solver.phase === "done") {
    const { worlds, summary } = solver;
    if (summary.status === "unknown") {
      heading = "Search incomplete";
      description = summary.reason ?? "The solver stopped before completing the search.";
    } else if (worlds.length === 0) {
      heading = "No matching solutions";
      description = "Review the script, claims, and events.";
    } else {
      heading = `${worlds.length}${summary.stopped === "limit" ? "+" : ""} possible solution${worlds.length === 1 ? "" : "s"}`;
      description = "Based on the current clues and modeled rules.";
    }
  }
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
            if (covered) {
              const panel = event.currentTarget.closest("section");
              requestAnimationFrame(() => panel?.scrollIntoView({ block: "start" }));
            }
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
