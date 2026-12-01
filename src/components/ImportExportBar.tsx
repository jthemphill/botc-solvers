import styles from "./ImportExportBar.module.css";
import { BookOpen, Download, Plus, Upload, X } from "lucide-react";
import { useRef, useState } from "react";
import type { PuzzleDoc } from "../schema/puzzleDoc";
import { blankPuzzle, importPuzzle, type Workspace } from "../workspace";
import { CharacterArt } from "./CharacterArt";
import { PuzzleLibrary } from "./PuzzleLibrary";

interface Props {
  doc: PuzzleDoc;
  draftId: string;
  onOpen: (workspace: Workspace) => void;
}

export function ImportExportBar({ doc, draftId, onOpen }: Props) {
  const fileRef = useRef<HTMLInputElement>(null);
  const pending = useRef<File | null>(null);
  const [library, setLibrary] = useState(false);
  const [error, setError] = useState<string>();

  const importFile = async (file: File) => {
    pending.current = file;
    try {
      const text = await file.text();
      if (pending.current === file && fileRef.current) onOpen(importPuzzle(JSON.parse(text)));
    } catch (e) {
      if (pending.current === file) setError(e instanceof Error ? e.message : String(e));
    } finally {
      if (pending.current === file) pending.current = null;
    }
  };

  const exportFile = () => {
    const blob = new Blob([JSON.stringify(doc, null, 2)], { type: "application/json" });
    const url = URL.createObjectURL(blob);
    const a = document.createElement("a");
    a.href = url;
    a.download = `${(doc.title || "puzzle").toLowerCase().replace(/[^a-z0-9]+/g, "-")}.json`;
    a.click();
    URL.revokeObjectURL(url);
  };

  return (
    <>
      <header className={styles.toolbar} aria-label="Application toolbar">
        <div className="container">
          <div className={styles.brand} aria-label="Clocktower Puzzle Studio">
            <CharacterArt role="tower" />
            <span>Clocktower</span>
            <small>Community Puzzle Studio</small>
          </div>
          <nav aria-label="Puzzle files">
            <button
              type="button"
              aria-label="Puzzle library"
              data-hint="Browse the original examples and your saved drafts."
              aria-haspopup="dialog"
              onClick={() => setLibrary(true)}
            >
              <BookOpen size={17} aria-hidden="true" />
              <span>Puzzle library</span>
            </button>
            <i aria-hidden="true" />
            <button
              type="button"
              aria-label="Import JSON"
              data-hint="Open a puzzle from a JSON file."
              onClick={() => fileRef.current?.click()}
            >
              <Upload size={16} aria-hidden="true" />
              <span>Import</span>
            </button>
            <input
              ref={fileRef}
              type="file"
              accept="application/json,.json"
              hidden
              onChange={(e) => {
                const file = e.target.files?.[0];
                if (file) void importFile(file);
                e.target.value = "";
              }}
            />
            <button
              type="button"
              aria-label="Export JSON"
              data-hint="Download the clues as an editable JSON file."
              onClick={exportFile}
            >
              <Download size={16} aria-hidden="true" />
              <span>Export</span>
            </button>
            <button type="button" className={styles.newPuzzle} onClick={() => onOpen(blankPuzzle)}>
              <Plus size={16} aria-hidden="true" />
              <span>New puzzle</span>
            </button>
          </nav>
        </div>
      </header>
      {error && (
        <div className={styles.error} role="alert">
          <span>Couldn’t open the puzzle. {error}</span>
          <button type="button" aria-label="Dismiss import error" onClick={() => setError(undefined)}>
            <X size={15} />
          </button>
        </div>
      )}
      {library && <PuzzleLibrary draftId={draftId} onOpen={onOpen} onClose={() => setLibrary(false)} />}
    </>
  );
}
