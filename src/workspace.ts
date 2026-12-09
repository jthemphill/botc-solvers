import { openDB } from "idb";
import firstExample from "./examples/puzzle-34-the-vortox-conjecture.json";
import type { PuzzleExample } from "./examples/puzzleCatalog";
import type { PuzzleDoc } from "./schema/puzzleDoc";
import { validatePuzzleDoc } from "./schema/validate";
import { docReducer, initialDoc } from "./state/puzzleDoc";

type Source = { kind: "example"; id: string } | { kind: "draft"; id: string } | { kind: "blank" };
export type Workspace = { source: Source; doc: PuzzleDoc };
export type Draft = { id: string; edited: number; doc: PuzzleDoc };

type PuzzleLibrary = {
  drafts: { key: string; value: Draft };
  workspace: { key: "current"; value: Source };
};

export const blankPuzzle: Workspace = { source: { kind: "blank" }, doc: initialDoc };

/** Gives the title of the puzzle. A puzzle with no title or an empty title gets the given title. */
export function puzzleTitle(doc: PuzzleDoc, untitled = "Untitled puzzle"): string {
  return doc.title === undefined || doc.title === "" ? untitled : doc.title;
}

export function newDraftId() {
  return crypto.getRandomValues(new Uint32Array(4)).join("-");
}

function readPuzzle(data: unknown) {
  return docReducer(initialDoc, { type: "load", doc: validatePuzzleDoc(data) });
}

export function importPuzzle(data: unknown): Workspace {
  return { source: { kind: "draft", id: newDraftId() }, doc: readPuzzle(data) };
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

/** Opens the puzzle that the user had open last. */
async function lastWorkspace(): Promise<Workspace | undefined> {
  const db = await database;
  const source = await db.get("workspace", "current");
  if (source === undefined) return undefined;
  if (source.kind === "blank") return blankPuzzle;
  if (source.kind === "draft") {
    const draft = await db.get("drafts", source.id);
    return draft && { source, doc: draft.doc };
  }
  // The featured example does not need the catalog.
  if (source.id === featured.id) return undefined;
  const example = (await loadExamples()).find(({ id }) => id === source.id);
  return example && openExample(example);
}

export async function restoreWorkspace(): Promise<Workspace> {
  // Users can still edit and export a puzzle when the browser blocks storage.
  const last = await lastWorkspace().catch(() => undefined);
  return last ?? openExample(featured);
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
  const drafts = await (await database).getAll("drafts");
  drafts.sort((a, b) => b.edited - a.edited);
  return drafts;
}

export async function deleteDraft(id: string) {
  await (await database).delete("drafts", id);
}
