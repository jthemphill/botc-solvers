import styles from "./PuzzleLibrary.module.css";
import { BookOpen, ChevronRight, FilePenLine, Search, Trash2, X } from "lucide-react";
import { useEffect, useRef, useState } from "react";
import type { PuzzleExample } from "../examples/puzzleCatalog";
import {
  blankPuzzle,
  deleteDraft,
  loadDrafts,
  loadExamples,
  openExample,
  type Draft,
  type Workspace,
} from "../workspace";

interface Props {
  draftId: string;
  onOpen: (workspace: Workspace) => void;
  onClose: () => void;
}

export function PuzzleLibrary({ draftId, onOpen, onClose }: Props) {
  const modal = useRef<HTMLDialogElement>(null);
  const [examples, setExamples] = useState<readonly PuzzleExample[]>();
  const [exampleError, setExampleError] = useState("");
  const [drafts, setDrafts] = useState<Draft[]>();
  const [personal, setPersonal] = useState(false);
  const [query, setQuery] = useState("");
  const [setupOnly, setSetupOnly] = useState(false);
  const [removing, setRemoving] = useState<string>();
  const [error, setError] = useState("");
  useEffect(() => {
    const dialog = modal.current!;
    dialog.showModal();
    dialog.querySelector("input")?.focus();
    void loadExamples().then(setExamples, () =>
      setExampleError("Couldn’t load the examples. Reopen the library to try again."),
    );
    void loadDrafts().then(setDrafts, () => setError("Local drafts are unavailable in this browser."));
    return () => dialog.close();
  }, []);

  const remove = async (id: string) => {
    try {
      await deleteDraft(id);
      if (!modal.current) return;
      if (id === draftId) onOpen(blankPuzzle);
      else setDrafts((all) => all?.filter((entry) => entry.id !== id));
    } catch {
      setError("Couldn’t delete the draft.");
    }
    setRemoving(undefined);
  };

  const entries = personal
    ? (drafts ?? []).map(({ id, doc }) => ({
        id,
        data: doc,
        label: doc.title || "Untitled puzzle",
        open: () => onOpen({ source: { kind: "draft", id }, doc }),
      }))
    : (examples ?? []).map((example) => ({ ...example, open: () => onOpen(openExample(example, setupOnly)) }));
  const message = personal ? error : exampleError;
  const loading = personal ? !drafts : !examples;
  const search = query
    .toLowerCase()
    .trim()
    .replace(/^#0*(?=\d)/, "");
  const matches = entries.filter(
    ({ label, data, id }) =>
      label.toLowerCase().includes(search) ||
      (!personal && id.includes(search)) ||
      data.script.some((role) => role.toLowerCase().includes(search)),
  );

  return (
    <dialog ref={modal} className={styles.dialog} aria-labelledby="library-title" onCancel={onClose}>
      <header className="section-heading">
        <div>
          <span className="eyebrow">Collection</span>
          <h2 id="library-title">Puzzle library</h2>
        </div>
        <button type="button" aria-label="Close library" onClick={onClose}>
          <X size={17} />
        </button>
      </header>
      <div className={styles.collections} aria-label="Collections">
        <button type="button" aria-pressed={!personal} onClick={() => setPersonal(false)}>
          <BookOpen size={15} aria-hidden="true" />
          Examples {examples && <small>{examples.length}</small>}
        </button>
        <button type="button" aria-pressed={personal} onClick={() => setPersonal(true)}>
          <FilePenLine size={15} aria-hidden="true" />
          My drafts {drafts && <small>{drafts.length}</small>}
        </button>
      </div>
      <label className={styles.search}>
        <Search size={16} aria-hidden="true" />
        <input
          type="search"
          placeholder="Search by title, number, or character…"
          aria-label="Search puzzles"
          value={query}
          onChange={(event) => setQuery(event.target.value)}
        />
      </label>
      {!personal && (
        <label className={styles.template}>
          <input type="checkbox" checked={setupOnly} onChange={(event) => setSetupOnly(event.target.checked)} />
          <span>
            <strong>Use setup only</strong>
            <small>Keep the seating, script, and setup rules. Write your own clues.</small>
          </span>
        </label>
      )}
      {message && <p role="alert">{message}</p>}
      {loading && !message && <p role="status">Loading puzzles…</p>}
      <ul className={styles.entries} key={String(personal)}>
        {matches.map(({ label, id, data, open }) => (
          <li key={id}>
            <button type="button" onClick={open}>
              <span>
                {label}
                <small>
                  {data.players.length} players · {data.script.length} characters
                </small>
              </span>
              <ChevronRight size={16} aria-hidden="true" />
            </button>
            {personal &&
              (removing === id ? (
                <div>
                  <button type="button" onClick={() => void remove(id)}>
                    Delete
                  </button>
                  <button type="button" onClick={() => setRemoving(undefined)}>
                    Cancel
                  </button>
                </div>
              ) : (
                <button type="button" onClick={() => setRemoving(id)} aria-label={`Delete draft ${label}`}>
                  <Trash2 size={15} />
                </button>
              ))}
          </li>
        ))}
        {!loading && matches.length === 0 && (
          <li>
            {personal && !drafts?.length
              ? "Edit a puzzle to start a local draft."
              : "No puzzles match. Try another title or character."}
          </li>
        )}
      </ul>
      <footer>
        {personal
          ? "Drafts live in this browser. Export JSON to share a puzzle."
          : "Editing an example creates a separate draft in this browser."}
      </footer>
    </dialog>
  );
}
