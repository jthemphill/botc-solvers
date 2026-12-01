import { openDB, type DBSchema } from "idb";
import firstExample from "./examples/puzzle-34-the-vortox-conjecture.json";
import type { PuzzleExample } from "./examples/puzzleCatalog";
import type { PuzzleDoc } from "./schema/puzzleDoc";
import { validatePuzzleDoc } from "./schema/validate";
import { docReducer, initialDoc } from "./state/puzzleDoc";

type Source = { kind: "example"; id: string } | { kind: "draft"; id: string } | { kind: "blank" };
export interface Workspace {
  source: Source;
  doc: PuzzleDoc;
}

export const blankPuzzle: Workspace = { source: { kind: "blank" }, doc: initialDoc };

export function newDraftId() {
  return crypto.getRandomValues(new Uint32Array(4)).join("-");
}

export function importPuzzle(data: unknown): Workspace {
  return { source: { kind: "draft", id: newDraftId() }, doc: readPuzzle(data) };
}

function readPuzzle(data: unknown) {
  return docReducer(initialDoc, { type: "load", doc: validatePuzzleDoc(data) });
}

export function openExample(example: PuzzleExample, setupOnly = false): Workspace {
  const doc = readPuzzle(example.data);
  if (!setupOnly) return { source: { kind: "example", id: example.id }, doc };

  const { players, script, setup, uniqueCharacters, noKillSinking } = doc;
  return {
    source: { kind: "draft", id: newDraftId() },
    doc: { ...initialDoc, players, script, setup, uniqueCharacters, noKillSinking },
  };
}

export interface Draft {
  id: string;
  edited: number;
  doc: PuzzleDoc;
}

interface PuzzleLibrary extends DBSchema {
  drafts: { key: string; value: Draft };
  workspace: { key: "current"; value: Source };
}

// Drafts include unfinished reports. Store the editor document before import validation.
const database = Promise.resolve().then(() =>
  openDB<PuzzleLibrary>("clocktower-puzzle-studio", 1, {
    upgrade(db) {
      db.createObjectStore("drafts", { keyPath: "id" });
      db.createObjectStore("workspace");
    },
  }),
);

const featured: PuzzleExample = {
  id: "puzzle-34-the-vortox-conjecture",
  label: firstExample.title,
  data: firstExample,
};

export async function loadExamples() {
  const { PUZZLE_EXAMPLES } = await import("./examples/puzzleCatalog");
  return PUZZLE_EXAMPLES;
}

export async function restoreWorkspace(): Promise<Workspace> {
  try {
    const db = await database;
    const source = await db.get("workspace", "current");
    if (source?.kind === "blank") return blankPuzzle;
    if (source?.kind === "draft") {
      const draft = await db.get("drafts", source.id);
      if (draft) return { source, doc: draft.doc };
    }
    if (source?.kind === "example" && source.id !== featured.id) {
      const example = (await loadExamples()).find(({ id }) => id === source.id);
      if (example) return openExample(example);
    }
  } catch {
    // Users can still edit and export a puzzle when the browser blocks storage.
  }
  return openExample(featured);
}

export async function saveWorkspace({ source, doc }: Workspace) {
  const db = await database;
  const tx = db.transaction(["drafts", "workspace"], "readwrite");
  await Promise.all([
    source.kind === "draft" && tx.objectStore("drafts").put({ id: source.id, edited: Date.now(), doc }),
    tx.objectStore("workspace").put(source, "current"),
    tx.done,
  ]);
}

export async function loadDrafts() {
  const db = await database;
  return (await db.getAll("drafts")).sort((a, b) => b.edited - a.edited);
}

export async function deleteDraft(id: string) {
  const db = await database;
  await db.delete("drafts", id);
}
