import styles from "./RosterEditor.module.css";
import { useLayoutEffect, useRef, useState, type Dispatch, type ReactNode } from "react";
import { ChevronRight, ClipboardPaste, Plus } from "lucide-react";
import { CharacterTag } from "./CharacterArt";
import { SUPPORTED_CLAIM_TYPES, type PuzzleDoc } from "../schema/puzzleDoc";
import type { PuzzleAction } from "../state/puzzleDoc";
import { normalizeRoleName } from "../state/scriptRoles";
import { ClaimTypeahead, makeEmptyClaim } from "./ClaimsEditor";
import { Modal } from "./Modal";

const MAX_PLAYERS = 20;
const SEAT_COUNTS = Array.from({ length: MAX_PLAYERS + 1 }, (_, seats) => seats);

type Props = {
  doc: PuzzleDoc;
  dispatch: Dispatch<PuzzleAction>;
  /** The index of the player whose reports are open. */
  selected: number | undefined;
  /** Opens the reports of the player. */
  onSelect: (index: number) => void;
  /** Opens or closes the reports of the player. */
  onEdit: (index: number) => void;
  /** The reports of the selected player. */
  details: ReactNode;
};

function parseRoster(text: string) {
  const lines = text.split(/\n|,/).map((line) => line.trim());
  return lines.filter(Boolean).map((line) => {
    const [name = "", role = "", ...extra] = line.split(/\t|\s*=\s*/);
    const type = [...SUPPORTED_CLAIM_TYPES].find((claim) => normalizeRoleName(claim) === normalizeRoleName(role));
    return { name: name.trim(), role: role.trim(), type, extra: extra.length > 0 };
  });
}

/** Gives the first problem that prevents the use of the pasted rows. */
function rosterError(rows: ReturnType<typeof parseRoster>, doc: PuzzleDoc, replace: boolean): string | undefined {
  const names = rows.map((row) => row.name);
  const problems: readonly (readonly [boolean, string])[] = [
    [rows.some((row) => row.extra), "Use one name and one character per line. Add report details in the claim editor."],
    [names.includes(""), "Each player needs a name."],
    [new Set(names).size !== names.length, "Use a different name for each player."],
    [rows.some((row) => row.role && !row.type), "One of the characters is not supported. Check its spelling."],
    [
      !replace && names.some((name) => doc.players.includes(name)),
      "These names are already in the roster. Edit their rows instead.",
    ],
    [(replace ? 0 : doc.players.length) + rows.length > MAX_PLAYERS, `Use up to ${MAX_PLAYERS} players.`],
  ];
  return problems.find(([found]) => found)?.[1];
}

type PasteProps = Pick<Props, "doc" | "dispatch" | "onSelect"> & {
  draft: string;
  onDraft: (draft: string) => void;
  onClose: () => void;
};

function PasteRoster({ doc, dispatch, onSelect, draft, onDraft, onClose }: PasteProps) {
  // A puzzle with no observations has the default seats. The pasted roster replaces them.
  const replace = doc.claims.length === 0 && !doc.timeline?.length && !doc.constraints?.length;
  const rows = parseRoster(draft);
  const claims = rows.flatMap((row) => (row.type ? [makeEmptyClaim(row.type, row.name)] : []));
  const error = rosterError(rows, doc, replace);
  const apply = () => {
    if (error || !rows.length) return;
    const players = [...(replace ? [] : doc.players), ...rows.map((row) => row.name)];
    dispatch({ type: "load", doc: { ...doc, players, claims: [...doc.claims, ...claims] } });
    onSelect(replace ? 0 : doc.players.length);
    onDraft("");
    onClose();
  };
  return (
    <Modal aria-label="Paste roster" className="roster-dialog" focus="textarea" onClose={onClose}>
      <form
        onSubmit={(event) => {
          event.preventDefault();
          apply();
        }}
      >
        <header className="section-heading">
          <div>
            <h2>Paste your roster</h2>
            <p>Names in clockwise order. Add a claimed character with = or a tab.</p>
          </div>
          <button type="button" aria-label="Close roster entry" onClick={onClose}>
            ×
          </button>
        </header>
        <label htmlFor="roster-paste">Players and claimed characters</label>
        <textarea
          id="roster-paste"
          value={draft}
          onChange={(event) => onDraft(event.target.value)}
          placeholder={"Anna = Empath\nTim = Fortune Teller\nSula = Steward"}
          onKeyDown={(event) => {
            if (event.key !== "Enter" || !(event.metaKey || event.ctrlKey)) return;
            event.preventDefault();
            apply();
          }}
        />
        <p className="roster-paste-help">
          You can also paste comma-separated names or two columns from a spreadsheet.{" "}
          {replace ? "This sets the seating order." : "New players will be added after the last seat."}
        </p>
        <p role="status" className={error ? "error" : "roster-preview"}>
          {error ?? `${rows.length} players · ${claims.length} claims`}
        </p>
        <footer>
          <span>⌘ / Ctrl + Enter to apply</span>
          <button className="primary-button" type="submit" disabled={!!error || !rows.length}>
            Use roster
          </button>
        </footer>
      </form>
    </Modal>
  );
}

function PlayerName({ doc, dispatch, index, name }: Pick<Props, "doc" | "dispatch"> & { index: number; name: string }) {
  // The control shows the name of the player when the user does not edit it.
  const [draft, setDraft] = useState<string>();
  const next = (draft ?? name).trim();
  const invalid = !next || (next !== name && doc.players.includes(next));
  const commit = () => {
    if (!invalid) dispatch({ type: "renamePlayer", index, name: next });
    setDraft(undefined);
  };
  return (
    <input
      className="roster-name"
      type="text"
      aria-label={`Player ${index + 1} name`}
      value={draft ?? name}
      aria-invalid={invalid}
      title={invalid ? "Use a unique, nonempty name." : undefined}
      onChange={(event) => setDraft(event.target.value)}
      onFocus={(event) => event.currentTarget.select()}
      onBlur={commit}
      onKeyDown={(event) => {
        if (event.key === "Escape") setDraft(undefined);
        if (event.key !== "Enter") return;
        event.preventDefault();
        commit();
        event.currentTarget.closest(".roster-row")?.querySelector<HTMLInputElement>(".roster-reports input")?.focus();
      }}
    />
  );
}

type RowProps = Props & { index: number; name: string; onClaim: () => void };

function RosterRow({ doc, dispatch, selected, onSelect, onEdit, details, index, name, onClaim }: RowProps) {
  const claims = doc.claims.filter((claim) => claim.name === name);
  const role = claims.at(-1)?.type;
  const expanded = selected === index;
  return (
    <div className={`roster-row${expanded ? " selected" : ""}`}>
      <span className="roster-seat">{String(index + 1).padStart(2, "0")}</span>
      <PlayerName doc={doc} dispatch={dispatch} index={index} name={name} />
      <div className="roster-reports">
        {!role && (
          <ClaimTypeahead
            value={undefined}
            ariaLabel={`Claim for ${name}`}
            onChange={(type) => {
              onClaim();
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
}

function SeatCount({ count, onCount, onAdd }: { count: number; onCount: (count: number) => void; onAdd: () => void }) {
  return (
    <footer className="roster-footer">
      <button type="button" disabled={count >= MAX_PLAYERS} onClick={onAdd}>
        <Plus size={15} aria-hidden="true" /> Add player
      </button>
      <select
        aria-label="Player count"
        title="Set the number of seats"
        value={count}
        onChange={(event) => onCount(Number(event.target.value))}
      >
        {(count > MAX_PLAYERS ? [...SEAT_COUNTS, count] : SEAT_COUNTS).map((seats) => (
          <option value={seats} key={seats}>
            {seats} seat{seats === 1 ? "" : "s"}
          </option>
        ))}
      </select>
    </footer>
  );
}

export function RosterEditor(props: Props) {
  const { doc, dispatch } = props;
  const count = doc.players.length;
  const setCount = (next: number) => dispatch({ type: "setPlayerCount", count: next });
  const [pasting, setPasting] = useState(false);
  const [draft, setDraft] = useState("");
  const roster = useRef<HTMLElement>(null);
  // The name of this seat gets the focus after the next render.
  const nameToFocus = useRef<number>(undefined);
  useLayoutEffect(() => {
    const index = nameToFocus.current;
    nameToFocus.current = undefined;
    if (index !== undefined) roster.current?.querySelectorAll<HTMLInputElement>(".roster-name")[index]?.focus();
  });

  return (
    <section ref={roster} className={`${styles.root} paper-card roster-editor`} aria-label="Player roster">
      <header className="section-heading">
        <div>
          <span className="eyebrow">Player setup</span>
          <h2>Player roster</h2>
        </div>
        <button type="button" onClick={() => setPasting(true)}>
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
        {/* A row is a seat. The row stays when the user changes the name of its player. */}
        {Array.from(doc.players.entries(), ([index, name]) => (
          <RosterRow
            key={index}
            {...props}
            index={index}
            name={name}
            onClaim={() => {
              if (window.matchMedia("(min-width: 761px)").matches) nameToFocus.current = index + 1;
            }}
          />
        ))}
      </div>
      <SeatCount
        count={count}
        onCount={setCount}
        onAdd={() => {
          nameToFocus.current = count;
          setCount(count + 1);
        }}
      />
      {pasting && <PasteRoster {...props} draft={draft} onDraft={setDraft} onClose={() => setPasting(false)} />}
    </section>
  );
}
