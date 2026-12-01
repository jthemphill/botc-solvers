import styles from "./RosterEditor.module.css";
import { useEffect, useLayoutEffect, useRef, useState, type Dispatch, type ReactNode } from "react";
import { ChevronRight, ClipboardPaste, Plus } from "lucide-react";
import { CharacterTag } from "./CharacterArt";
import { SUPPORTED_CLAIM_TYPES, type PuzzleDoc } from "../schema/puzzleDoc";
import type { PuzzleAction } from "../state/puzzleDoc";
import { normalizeRoleName } from "../state/scriptRoles";
import { ClaimTypeahead, makeEmptyClaim } from "./ClaimsEditor";

const claimTypes = [...SUPPORTED_CLAIM_TYPES];
const claimTypeFor = (role: string) => claimTypes.find((type) => normalizeRoleName(type) === normalizeRoleName(role));

interface Props {
  doc: PuzzleDoc;
  dispatch: Dispatch<PuzzleAction>;
  selectedIndex: number;
  onSelect: (index: number) => void;
  onEdit: (index: number) => void;
  details: ReactNode;
}

export function RosterEditor({ doc, dispatch, selectedIndex, onSelect, onEdit, details }: Props) {
  const [pasteOpen, setPasteOpen] = useState(false);
  const [draft, setDraft] = useState("");
  const dialog = useRef<HTMLDialogElement>(null);
  const roster = useRef<HTMLElement>(null);
  const nextNameToFocus = useRef<number | undefined>(undefined);
  const canReplace = doc.claims.length === 0 && !doc.timeline?.length && !doc.constraints?.length;
  const rows = draft
    .split(/\n|,/)
    .map((line) => line.trim())
    .filter(Boolean)
    .map((line) => {
      const [name = "", role = "", ...extra] = line.split(/\t|\s*=\s*/);
      return { name: name.trim(), role: role.trim(), extra, type: role.trim() ? claimTypeFor(role.trim()) : undefined };
    });
  const error = rows.some((row) => row.extra.length)
    ? "Use one name and one character per line. Add report details in the claim editor."
    : rows.some((row) => !row.name)
      ? "Each player needs a name."
      : new Set(rows.map((row) => row.name)).size !== rows.length
        ? "Use a different name for each player."
        : rows.some((row) => row.role && !row.type)
          ? "One of the characters is not supported. Check its spelling."
          : !canReplace && rows.some((row) => doc.players.includes(row.name))
            ? "These names are already in the roster. Edit their rows instead."
            : (canReplace ? rows.length : doc.players.length + rows.length) > 20
              ? "Use up to 20 players."
              : undefined;

  useEffect(() => {
    if (pasteOpen) {
      dialog.current?.showModal();
      dialog.current?.querySelector("textarea")?.focus();
    } else dialog.current?.close();
  }, [pasteOpen]);

  useLayoutEffect(() => {
    const index = nextNameToFocus.current;
    nextNameToFocus.current = undefined;
    if (index !== undefined) roster.current?.querySelectorAll<HTMLInputElement>(".roster-name")[index]?.focus();
  }, [doc.claims.length, doc.players.length]);

  const applyRoster = () => {
    if (error || !rows.length) return;
    dispatch({
      type: "load",
      doc: {
        ...doc,
        players: [...(canReplace ? [] : doc.players), ...rows.map((row) => row.name)],
        claims: [...doc.claims, ...rows.flatMap((row) => (row.type ? [makeEmptyClaim(row.type, row.name)] : []))],
      },
    });
    onSelect(canReplace ? 0 : doc.players.length);
    setPasteOpen(false);
    setDraft("");
  };

  return (
    <section ref={roster} className={`${styles.root} paper-card roster-editor`} aria-label="Player roster">
      <header className="section-heading">
        <div>
          <span className="eyebrow">Player setup</span>
          <h2>Player roster</h2>
        </div>
        <button type="button" onClick={() => setPasteOpen(true)}>
          <ClipboardPaste size={15} aria-hidden="true" />
          Paste roster
        </button>
      </header>
      <p className="lede">Edit names and select a character to enter claim details.</p>
      <div className="roster-columns" aria-hidden="true">
        <span>Seat</span>
        <span>Player</span>
        <span>Claimed character</span>
      </div>
      <div className="roster-rows">
        {doc.players.map((name, index) => {
          const claims = doc.claims.filter((claim) => claim.name === name);
          const role = claims.at(-1)?.type;
          const expanded = selectedIndex === index;
          return (
            <div className={`roster-row${expanded ? " selected" : ""}`} key={index}>
              <span className="roster-seat">{String(index + 1).padStart(2, "0")}</span>
              <PlayerName
                name={name}
                index={index}
                players={doc.players}
                onChange={(next) => dispatch({ type: "renamePlayer", index, name: next })}
              />
              <div className="roster-reports">
                {!role && (
                  <ClaimTypeahead
                    value={undefined}
                    ariaLabel={`Claim for ${name}`}
                    onChange={(type) => {
                      if (window.matchMedia("(min-width: 761px)").matches) nextNameToFocus.current = index + 1;
                      dispatch({ type: "addClaim", claim: makeEmptyClaim(type, name) });
                      onSelect(index);
                    }}
                  />
                )}
                <button
                  className="roster-report"
                  data-player={name}
                  data-hint="Select to edit reports."
                  type="button"
                  aria-label={`Edit claims for ${name}`}
                  aria-expanded={expanded}
                  onClick={() => onEdit(index)}
                >
                  {role && <CharacterTag role={role} />}
                  {claims.length > 1 && (
                    <small>
                      +{claims.length - 1}
                      <span className="sr-only"> · {claims.length} reports</span>
                    </small>
                  )}
                  <ChevronRight size={15} aria-hidden="true" />
                </button>
              </div>
              {expanded && details}
            </div>
          );
        })}
      </div>
      <footer className="roster-footer">
        <button
          type="button"
          disabled={doc.players.length >= 20}
          onClick={() => {
            nextNameToFocus.current = doc.players.length;
            dispatch({ type: "setPlayerCount", count: doc.players.length + 1 });
          }}
        >
          <Plus size={15} aria-hidden="true" /> Add player
        </button>
        <select
          aria-label="Player count"
          title="Set the number of seats"
          value={doc.players.length}
          onChange={(e) => dispatch({ type: "setPlayerCount", count: Number(e.target.value) })}
        >
          {Array.from({ length: 21 }, (_, i) => (
            <option value={i} key={i}>
              {i} seat{i === 1 ? "" : "s"}
            </option>
          ))}
          {doc.players.length > 20 && <option value={doc.players.length}>{doc.players.length} seats</option>}
        </select>
      </footer>
      <dialog
        aria-label="Paste roster"
        ref={dialog}
        className="roster-dialog"
        onCancel={() => setPasteOpen(false)}
        onClose={() => setPasteOpen(false)}
      >
        <form
          onSubmit={(event) => {
            event.preventDefault();
            applyRoster();
          }}
        >
          <header className="section-heading">
            <div>
              <h2>Paste your roster</h2>
              <p>Names in clockwise order. Add a claimed character with = or a tab.</p>
            </div>
            <button type="button" aria-label="Close roster entry" onClick={() => setPasteOpen(false)}>
              ×
            </button>
          </header>
          <label htmlFor="roster-paste">Players and claimed characters</label>
          <textarea
            id="roster-paste"
            autoFocus
            value={draft}
            onChange={(event) => setDraft(event.target.value)}
            placeholder={"Anna = Empath\nTim = Fortune Teller\nSula = Steward"}
            onKeyDown={(event) => {
              if (event.key === "Enter" && (event.metaKey || event.ctrlKey)) {
                event.preventDefault();
                applyRoster();
              }
            }}
          />
          <p className="roster-paste-help">
            You can also paste comma-separated names or two columns from a spreadsheet.{" "}
            {canReplace ? "This sets the seating order." : "New players will be added after the last seat."}
          </p>
          <p role="status" className={error ? "error" : "roster-preview"}>
            {error ?? `${rows.length} players · ${rows.filter((row) => row.type).length} claims`}
          </p>
          <footer>
            <span>⌘ / Ctrl + Enter to apply</span>
            <button className="primary-button" type="submit" disabled={!!error || !rows.length}>
              Use roster
            </button>
          </footer>
        </form>
      </dialog>
    </section>
  );
}

function PlayerName({
  name,
  index,
  players,
  onChange,
}: {
  name: string;
  index: number;
  players: readonly string[];
  onChange: (name: string) => void;
}) {
  const [draft, setDraft] = useState(name);
  useEffect(() => setDraft(name), [name]);
  const invalid = !draft.trim() || (draft.trim() !== name && players.includes(draft.trim()));
  const commit = () => {
    if (!invalid && draft.trim() !== name) onChange(draft.trim());
    else setDraft(name);
  };
  return (
    <input
      className="roster-name"
      type="text"
      aria-label={`Player ${index + 1} name`}
      value={draft}
      aria-invalid={invalid}
      title={invalid ? "Use a unique, nonempty name." : undefined}
      onChange={(event) => setDraft(event.target.value)}
      onFocus={(event) => event.currentTarget.select()}
      onBlur={commit}
      onKeyDown={(event) => {
        if (event.key === "Enter") {
          event.preventDefault();
          commit();
          event.currentTarget.closest(".roster-row")?.querySelector<HTMLInputElement>(".roster-reports input")?.focus();
        }
        if (event.key === "Escape") setDraft(name);
      }}
    />
  );
}
