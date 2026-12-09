import styles from "./SeatingChartEditor.module.css";
import { useRef, useState, type CSSProperties, type Dispatch, type KeyboardEvent, type PointerEvent } from "react";
import { CircleDot, GripVertical, List, MousePointer2 } from "lucide-react";
import { CharacterArt, characterColor } from "./CharacterArt";
import type { PuzzleDoc } from "../schema/puzzleDoc";
import type { PuzzleAction } from "../state/puzzleDoc";
import { canonicalRoleName } from "../state/scriptRoles";
import { compactTimingLabel, formatAndList, timelineEventAction, timingLabel } from "./claimSummary";
import { PlayerReports, SheetReports } from "./PuzzlePreview";
import { deathEvent, EVENT_KINDS } from "./timelineEvents";
import { seatPreview, useSeatGesture, type SeatGesture } from "./useSeatGesture";

/** The time in which a second tap or click on a seat starts a rename. */
export const DOUBLE_TAP_WINDOW_MS = 450;

type CssVariables = CSSProperties & Record<`--${string}`, string | number>;

type Props = {
  doc: PuzzleDoc;
  dispatch: Dispatch<PuzzleAction>;
  /** The square shows the puzzle sheet. The user cannot move or rename the seats. */
  sheet: boolean;
  /** The index of the player whose reports are open. */
  selected: number | undefined;
  onSelect: (index: number) => void;
  /** Opens or closes the reports of the player. The sheet gives the report that the user selected. */
  onEdit: (index: number, report?: HTMLButtonElement) => void;
  /** Tells the workspace that the user starts to rename the player. */
  onRename: (index: number) => void;
  /** Opens the event with this index. Starts a new event for the selected player if there is no index. */
  onEvent: (index: number | undefined) => void;
};
type SquareProps = Props & { drag: SeatGesture };
type PlayerProps = SquareProps & { index: number; player: string };

/** Gives the class and the names of the flags that are set. */
function classes(base: string, flags: Record<string, boolean>): string {
  return [base, ...Object.keys(flags).filter((name) => flags[name])].join(" ");
}

function seatPosition(index: number, count: number): CssVariables {
  const angle = (index * 2 * Math.PI) / count;
  return { "--seat-x": Math.sin(angle), "--seat-y": -Math.cos(angle) };
}

/** Gives the claims of the player and the event that shows the player as dead. */
function playerFacts(doc: PuzzleDoc, player: string) {
  const claims = doc.claims.filter((claim) => claim.name === player);
  return { claims, role: claims.at(-1)?.type, death: deathEvent(doc.timeline ?? [], player) };
}

/** Makes the Enter key and the Space key click an element that has the button role. */
function clickOnKey(event: KeyboardEvent<HTMLElement>) {
  if (event.key !== "Enter" && event.key !== " ") return;
  event.preventDefault();
  event.currentTarget.click();
}

function RenameInput(props: { player: string; label: string; className?: string; onDone: (name: string) => void }) {
  const [draft, setDraft] = useState(props.player);
  const keyDown = (event: KeyboardEvent) => {
    event.stopPropagation();
    if (event.key !== "Enter" && event.key !== "Escape") return;
    event.preventDefault();
    props.onDone(event.key === "Enter" ? draft.trim() : props.player);
  };
  return (
    <input
      className={props.className}
      type="text"
      value={draft}
      autoFocus
      aria-label={props.label}
      draggable={false}
      onFocus={(event) => event.currentTarget.select()}
      onChange={(event) => setDraft(event.target.value)}
      onBlur={() => props.onDone(draft.trim())}
      onClick={(event) => event.stopPropagation()}
      onDoubleClick={(event) => event.stopPropagation()}
      onPointerUp={(event) => event.stopPropagation()}
      onKeyDown={keyDown}
    />
  );
}

/** Gives the rename control of a player. The control exists while the user renames the player. */
function useRename({ index, player, dispatch, onRename }: PlayerProps, label: string, className?: string) {
  const [renaming, setRenaming] = useState(false);
  const done = (name: string) => {
    setRenaming(false);
    if (name !== player) dispatch({ type: "renamePlayer", index, name });
  };
  return {
    start: () => {
      onRename(index);
      setRenaming(true);
    },
    input: renaming ? <RenameInput player={player} label={label} className={className} onDone={done} /> : undefined,
  };
}

/** Gives the attributes that let the user select, drag, and rename a seat in the circle. */
function useSeatControls(props: PlayerProps, rename: ReturnType<typeof useRename>) {
  const { drag, index, onEdit } = props;
  const lastTap = useRef(-Infinity);
  // On the sheet, a click pins the tooltip of the seat.
  if (props.sheet) return { "data-info": true, onKeyDown: clickOnKey };
  return {
    "data-hint": "Select to edit reports. Drag to reorder or double-click to rename.",
    "aria-expanded": props.selected === index,
    onPointerDown: (event: PointerEvent<HTMLElement>) => {
      if (!rename.input) drag.down(event, index);
    },
    // A touch pointer gives no double-click event.
    onPointerUp: (event: PointerEvent) => {
      if (!drag.isTap(event) || event.pointerType === "mouse") return;
      const second = event.timeStamp - lastTap.current <= DOUBLE_TAP_WINDOW_MS;
      lastTap.current = second ? -Infinity : event.timeStamp;
      if (!second) return;
      event.preventDefault();
      rename.start();
    },
    onClick: () => {
      if (drag.allowClick() && !rename.input) onEdit(index);
    },
    onDoubleClick: rename.start,
    onKeyDown: (event: KeyboardEvent) => {
      if (event.key !== "Enter" && event.key !== " " && event.key !== "F2") return;
      event.preventDefault();
      if (event.key === "F2") rename.start();
      else onEdit(index);
    },
  };
}

function Seat(props: PlayerProps) {
  const { doc, index, player } = props;
  const rename = useRename(props, `Rename ${player}`, "seat-name-input");
  const controls = useSeatControls(props, rename);
  const { role, death } = playerFacts(doc, player);
  const kind = death && EVENT_KINDS[death.type];
  const title = canonicalRoleName(role) ?? role ?? "No claim";
  const preview = seatPreview(props.drag.gesture, index);
  const about = props.sheet ? "Show role details." : "Drag to reorder seats. Double-click to rename.";
  return (
    <div
      data-seat-index={index}
      data-preview-index={preview.index}
      data-color={characterColor(role)}
      data-player={player}
      className={classes("seat-button", {
        selected: props.selected === index,
        dragging: preview.dragging,
        editing: !!rename.input,
      })}
      style={seatPosition(preview.index, doc.players.length)}
      role="button"
      tabIndex={0}
      aria-label={`Seat ${index + 1}: ${player}${kind ? `, ${kind.label}` : ""}. ${title}. ${about}`}
      {...controls}
    >
      <CharacterArt role={role} />
      <span className="seat-number" aria-hidden="true">
        {preview.index + 1}
      </span>
      {rename.input ?? (
        <span className="seat-caption">
          <strong className="seat-player-name">{player}</strong>
          <span className="seat-character">{title}</span>
        </span>
      )}
      {kind && (
        <span className={`seat-death-badge ${kind.mark}`} aria-hidden="true">
          {kind.glyph}
        </span>
      )}
    </div>
  );
}

function SeatCircle(props: SquareProps) {
  const { players } = props.doc;
  const { gesture } = props.drag;
  const circle = gesture.phase === "circle" ? gesture : undefined;
  // The seat that the user drags follows the pointer.
  const offset: CssVariables | undefined = circle && {
    "--desktop-drag-x": `${circle.x}px`,
    "--desktop-drag-y": `${circle.y}px`,
  };
  const size = { tight: players.length > 8, dense: players.length > 10, many: players.length > 14 };
  return (
    <div className={classes("seating-chart", size)} aria-label="Clockwise seating chart">
      <div className="seat-orbit" style={offset}>
        <div className="seating-ring" aria-hidden="true">
          <span />
        </div>
        {circle && circle.toIndex !== circle.fromIndex && (
          <div
            className="seat-drop-placeholder"
            style={seatPosition(circle.toIndex, players.length)}
            aria-hidden="true"
          />
        )}
        {players.map((player, index) => (
          <Seat key={player} {...props} index={index} player={player} />
        ))}
      </div>
    </div>
  );
}

function PlayerRow(props: PlayerProps) {
  const { doc, drag, index, player } = props;
  const rename = useRename(props, `Rename ${player} on mobile`);
  const { claims, role, death } = playerFacts(doc, player);
  const preview = seatPreview(drag.gesture, index);
  return (
    <article
      data-seat-index={index}
      data-drop-target={preview.target || undefined}
      className={classes("mobile-player-row", {
        selected: props.selected === index,
        dragging: preview.dragging,
        "shift-up": preview.index < index,
        "shift-down": preview.index > index,
      })}
    >
      <button
        type="button"
        className="mobile-drag-handle"
        aria-label={`Reorder ${player}`}
        data-hint={`Drag to reorder ${player}.`}
        onPointerDown={(event) => {
          if (!rename.input) drag.down(event, index);
        }}
      >
        ⋮⋮
      </button>
      <button
        type="button"
        className="mobile-player-main"
        onClick={() => props.onEdit(index)}
        onDoubleClick={rename.start}
        aria-label={`Player ${index + 1}: ${player}. Double-click to rename.`}
      >
        <span className="mobile-player-role" data-color={characterColor(role)}>
          <CharacterArt role={role} />
        </span>
        <span className="mobile-player-copy">
          <span>{rename.input ?? <strong>{player}</strong>}</span>
          <PlayerReports claims={claims} />
        </span>
      </button>
      <button
        type="button"
        className="mobile-player-event"
        aria-label={`${death ? "Edit" : "Add"} event for ${player}`}
        onClick={() => {
          props.onSelect(index);
          props.onEvent(death && doc.timeline?.indexOf(death));
        }}
      >
        {death ? compactTimingLabel(death.timing) : "+"}
      </button>
    </article>
  );
}

function PlayerList(props: SquareProps) {
  const { gesture } = props.drag;
  const list = gesture.phase === "list" ? gesture : undefined;
  // The row that the user drags follows the pointer. The rows that it passes move by its height.
  const motion: CssVariables | undefined = list && {
    "--mobile-drag-row-height": `${list.rowHeight}px`,
    "--mobile-drag-offset-y": `${list.offsetY}px`,
  };
  return (
    <section className="board-list" aria-label="Players in seating order">
      <div className={classes("mobile-player-list", { "drag-active": !!list })} style={motion}>
        {props.doc.players.map((player, index) => (
          <PlayerRow key={player} {...props} index={index} player={player} />
        ))}
      </div>
    </section>
  );
}

/** Lists the public events on the puzzle sheet. */
function SheetEvents({ doc, onEvent }: Props) {
  const timeline = doc.timeline ?? [];
  if (timeline.length === 0) return null;
  return (
    <section className={styles.events} aria-label="Puzzle timeline">
      <h3>Public events</h3>
      {/* The position in the timeline identifies an event. */}
      {Array.from(timeline.entries(), ([index, event]) => (
        <button type="button" key={index} data-hint="Edit this public event." onClick={() => onEvent(index)}>
          <span className={`seat-death-badge ${EVENT_KINDS[event.type].mark}`} aria-hidden="true">
            {EVENT_KINDS[event.type].glyph}
          </span>
          <span>
            <b>{timingLabel(event.timing)}</b> {timelineEventAction(event)}
            <strong>{formatAndList(event.players, "Nobody")}</strong>
            {event.caller && ` (called by ${event.caller})`}
            {event.sourceActedBeforeDeath && " · Curse set before Witch died"}
          </span>
        </button>
      ))}
    </section>
  );
}

const VIEWS = [
  { view: "circle", label: "Seating chart", text: "Circle", icon: <CircleDot size={14} aria-hidden="true" /> },
  { view: "list", label: "Report list", text: "List", icon: <List size={15} aria-hidden="true" /> },
] as const;
type View = (typeof VIEWS)[number]["view"];

function BoardHeader({ view, onView }: { view: View; onView: (view: View) => void }) {
  return (
    <header className="board-header">
      <div>
        <span className="eyebrow">Seating preview</span>
        <h2>Town square</h2>
      </div>
      <div className="board-views" aria-label="Seating view">
        {VIEWS.map((option) => (
          <button
            type="button"
            key={option.view}
            aria-label={option.label}
            aria-pressed={view === option.view}
            onClick={() => onView(option.view)}
          >
            {option.icon}
            {option.text}
          </button>
        ))}
      </div>
    </header>
  );
}

const boardFooter = (
  <footer className="board-footer">
    <span>
      <MousePointer2 size={13} aria-hidden="true" />
      Select a seat to edit
    </span>
    <i aria-hidden="true" />
    <span>
      <GripVertical size={14} aria-hidden="true" />
      Drag to reorder
    </span>
  </footer>
);

/** Shows the seats in a circle or in a list. The puzzle sheet also shows the reports and the public events. */
export function TownSquare(props: Props) {
  const { doc, dispatch, sheet, onSelect, onEdit } = props;
  const [view, setView] = useState<View>("circle");
  const mode = sheet ? "sheet" : view;
  const drag = useSeatGesture(
    doc.players,
    mode,
    (fromIndex, toIndex) => {
      dispatch({ type: "movePlayerTo", fromIndex, toIndex });
      onSelect(toIndex);
    },
    (index) => {
      dispatch({ type: "removePlayer", index });
      onSelect(index);
    },
  );
  const square = { ...props, drag };
  return (
    <section className="town-square" aria-label="Town square" {...drag.board}>
      {!sheet && <BoardHeader view={view} onView={setView} />}
      <div className="square-content" {...(sheet && { role: "region", "aria-label": "Player claim summaries" })}>
        {drag.gesture.phase === "circle" && (
          <div
            className={classes("seat-trash-zone", { "drop-target": drag.gesture.overTrash })}
            aria-label="Trash zone for removing seats"
          >
            Remove seat
          </div>
        )}
        {doc.players.length === 0 && <p className="board-empty">Add a player to start the circle.</p>}
        {mode === "list" ? <PlayerList {...square} /> : <SeatCircle {...square} />}
        {sheet && (
          <>
            <SheetEvents {...props} />
            <SheetReports doc={doc} onEdit={onEdit} side="right" />
            <SheetReports doc={doc} onEdit={onEdit} side="left" />
          </>
        )}
      </div>
      {!sheet && boardFooter}
    </section>
  );
}
