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
  puzzleTitle,
  type Draft,
  type Workspace,
} from "../workspace";
import { Modal } from "./Modal";

type Props = {
  draftId: string;
  onOpen: (workspace: Workspace) => void;
  onClose: () => void;
};

/** A puzzle in the list. An example and a draft have the same fields. */
type Entry = PuzzleExample & { open: () => void };

function matches({ label, id, data }: Entry, search: string, personal: boolean): boolean {
  return (
    label.toLowerCase().includes(search) ||
    (!personal && id.includes(search)) ||
    data.script.some((role) => role.toLowerCase().includes(search))
  );
}

function EntryRow({ entry, onRemove }: { entry: Entry; onRemove?: () => void }) {
  const [confirming, setConfirming] = useState(false);
  return (
    <li>
      <button type="button" onClick={entry.open}>
        <span>
          {entry.label}
          <small>
            {entry.data.players.length} players · {entry.data.script.length} characters
          </small>
        </span>
        <ChevronRight size={16} aria-hidden="true" />
      </button>
      {onRemove && !confirming && (
        <button type="button" onClick={() => setConfirming(true)} aria-label={`Delete draft ${entry.label}`}>
          <Trash2 size={15} />
        </button>
      )}
      {onRemove && confirming && (
        <div>
          <button
            type="button"
            onClick={() => {
              setConfirming(false);
              onRemove();
            }}
          >
            Delete
          </button>
          <button type="button" onClick={() => setConfirming(false)}>
            Cancel
          </button>
        </div>
      )}
    </li>
  );
}

/** The puzzles of one tab. `empty` is the message for a list with no puzzle. */
type TabsProps = {
  personal: boolean;
  onPersonal: (personal: boolean) => void;
  /** The number of puzzles in each collection that is loaded. */
  counts: { examples?: number; drafts?: number };
};

function Tabs({ personal, onPersonal, counts }: TabsProps) {
  return (
    <div className={styles.collections} aria-label="Collections">
      <button type="button" aria-pressed={!personal} onClick={() => onPersonal(false)}>
        <BookOpen size={15} aria-hidden="true" />
        Examples {counts.examples !== undefined && <small>{counts.examples}</small>}
      </button>
      <button type="button" aria-pressed={personal} onClick={() => onPersonal(true)}>
        <FilePenLine size={15} aria-hidden="true" />
        My drafts {counts.drafts !== undefined && <small>{counts.drafts}</small>}
      </button>
    </div>
  );
}

type Collection = { entries: Entry[] | undefined; error: string; empty: string; note: string };
const NO_MATCH = "No puzzles match. Try another title or character.";

/** Loads the examples and the drafts. Gives the collection that the user selected. */
function useCollection({ draftId, onOpen }: Props, personal: boolean, setupOnly: boolean) {
  const [examples, setExamples] = useState<readonly PuzzleExample[]>();
  const [exampleError, setExampleError] = useState("");
  const [drafts, setDrafts] = useState<Draft[]>();
  const [draftError, setDraftError] = useState("");
  const mounted = useRef(true);
  useEffect(() => {
    mounted.current = true;
    void loadExamples().then(setExamples, () =>
      setExampleError("Couldn’t load the examples. Reopen the library to try again."),
    );
    void loadDrafts().then(setDrafts, () => setDraftError("Local drafts are unavailable in this browser."));
    return () => {
      mounted.current = false;
    };
  }, []);

  const remove = async (id: string) => {
    try {
      await deleteDraft(id);
      if (!mounted.current) return;
      if (id === draftId) onOpen(blankPuzzle);
      else setDrafts((all) => all?.filter((entry) => entry.id !== id));
    } catch {
      setDraftError("Couldn’t delete the draft.");
    }
  };
  const collection: Collection = personal
    ? {
        entries: drafts?.map(({ id, doc }) => {
          const open = () => onOpen({ source: { kind: "draft", id }, doc });
          return { id, label: puzzleTitle(doc), data: doc, open };
        }),
        error: draftError,
        empty: drafts?.length ? NO_MATCH : "Edit a puzzle to start a local draft.",
        note: "Drafts live in this browser. Export JSON to share a puzzle.",
      }
    : {
        entries: examples?.map(({ id, label, data }) => {
          const open = () => onOpen(openExample({ id, label, data }, setupOnly));
          return { id, label, data, open };
        }),
        error: exampleError,
        empty: NO_MATCH,
        note: "Editing an example creates a separate draft in this browser.",
      };
  return { collection, counts: { examples: examples?.length, drafts: drafts?.length }, remove };
}

export function PuzzleLibrary(props: Props) {
  const [personal, setPersonal] = useState(false);
  const [query, setQuery] = useState("");
  const [setupOnly, setSetupOnly] = useState(false);
  const { collection, counts, remove } = useCollection(props, personal, setupOnly);
  const { entries, error } = collection;
  const search = query
    .toLowerCase()
    .trim()
    .replace(/^#0*(?=\d)/, "");
  const found = entries?.filter((entry) => matches(entry, search, personal)) ?? [];
  return (
    <Modal className={styles.dialog} aria-labelledby="library-title" focus="input" onClose={props.onClose}>
      <header className="section-heading">
        <div>
          <span className="eyebrow">Collection</span>
          <h2 id="library-title">Puzzle library</h2>
        </div>
        <button type="button" aria-label="Close library" onClick={props.onClose}>
          <X size={17} />
        </button>
      </header>
      <Tabs personal={personal} onPersonal={setPersonal} counts={counts} />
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
      {error && <p role="alert">{error}</p>}
      {!entries && !error && <p role="status">Loading puzzles…</p>}
      <ul className={styles.entries} key={String(personal)}>
        {found.map((entry) => (
          <EntryRow key={entry.id} entry={entry} onRemove={personal ? () => void remove(entry.id) : undefined} />
        ))}
        {entries && found.length === 0 && <li>{collection.empty}</li>}
      </ul>
      <footer>{collection.note}</footer>
    </Modal>
  );
}
