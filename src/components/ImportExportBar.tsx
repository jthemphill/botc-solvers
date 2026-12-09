import styles from "./ImportExportBar.module.css";
import { BookOpen, Download, Plus, Upload, X } from "lucide-react";
import { useLayoutEffect, useRef, useState } from "react";
import type { PuzzleDoc } from "../schema/puzzleDoc";
import { blankPuzzle, importPuzzle, puzzleTitle, type Workspace } from "../workspace";
import { CharacterArt } from "./CharacterArt";
import { PuzzleLibrary } from "./PuzzleLibrary";

type Props = {
  doc: PuzzleDoc;
  draftId: string;
  onOpen: (workspace: Workspace) => void;
};

type FileAction =
  { phase: "idle" | "library" } | { phase: "reading"; file: File } | { phase: "error"; message: string };

function exportFile(doc: PuzzleDoc) {
  const url = URL.createObjectURL(new Blob([JSON.stringify(doc, null, 2)], { type: "application/json" }));
  const link = document.createElement("a");
  link.href = url;
  link.download = `${puzzleTitle(doc, "puzzle")
    .toLowerCase()
    .replace(/[^a-z0-9]+/g, "-")}.json`;
  link.click();
  URL.revokeObjectURL(url);
}

type ToolbarProps = {
  onLibrary: () => void;
  onImport: (file: File) => void;
  onExport: () => void;
  onNew: () => void;
};

function Toolbar({ onLibrary, onImport, onExport, onNew }: ToolbarProps) {
  const file = useRef<HTMLInputElement>(null);
  return (
    <nav aria-label="Puzzle files">
      <button
        type="button"
        aria-label="Puzzle library"
        data-hint="Browse the original examples and your saved drafts."
        aria-haspopup="dialog"
        onClick={onLibrary}
      >
        <BookOpen size={17} aria-hidden="true" />
        <span>Puzzle library</span>
      </button>
      <i aria-hidden="true" />
      <button
        type="button"
        aria-label="Import JSON"
        data-hint="Open a puzzle from a JSON file."
        onClick={() => file.current?.click()}
      >
        <Upload size={16} aria-hidden="true" />
        <span>Import</span>
      </button>
      <input
        ref={file}
        type="file"
        accept="application/json,.json"
        hidden
        onChange={(event) => {
          const chosen = event.target.files?.[0];
          if (chosen) onImport(chosen);
          event.target.value = "";
        }}
      />
      <button
        type="button"
        aria-label="Export JSON"
        data-hint="Download the clues as an editable JSON file."
        onClick={onExport}
      >
        <Download size={16} aria-hidden="true" />
        <span>Export</span>
      </button>
      <button type="button" className={styles.newPuzzle} onClick={onNew}>
        <Plus size={16} aria-hidden="true" />
        <span>New puzzle</span>
      </button>
    </nav>
  );
}

export function ImportExportBar({ doc, draftId, onOpen }: Props) {
  const [action, setAction] = useState<FileAction>({ phase: "idle" });
  const idle = () => setAction({ phase: "idle" });

  // A new action stops the import of the file.
  useLayoutEffect(() => {
    if (action.phase !== "reading") return undefined;
    let current = true;
    async function read(file: File) {
      try {
        const text = await file.text();
        if (current) onOpen(importPuzzle(JSON.parse(text)));
      } catch (error) {
        if (current) setAction({ phase: "error", message: error instanceof Error ? error.message : String(error) });
      }
    }
    void read(action.file);
    return () => {
      current = false;
    };
  }, [action, onOpen]);

  return (
    <>
      <header className={styles.toolbar} aria-label="Application toolbar">
        <div className="container">
          <div className={styles.brand} aria-label="Clocktower Puzzle Studio">
            <CharacterArt role="tower" />
            <span>Clocktower</span>
            <small>Community Puzzle Studio</small>
          </div>
          <Toolbar
            onLibrary={() => setAction({ phase: "library" })}
            onImport={(file) => setAction({ phase: "reading", file })}
            onExport={() => exportFile(doc)}
            onNew={() => onOpen(blankPuzzle)}
          />
        </div>
      </header>
      {action.phase === "error" && (
        <div className={styles.error} role="alert">
          <span>Couldn’t open the puzzle. {action.message}</span>
          <button type="button" aria-label="Dismiss import error" onClick={idle}>
            <X size={15} />
          </button>
        </div>
      )}
      {action.phase === "library" && <PuzzleLibrary draftId={draftId} onOpen={onOpen} onClose={idle} />}
    </>
  );
}
