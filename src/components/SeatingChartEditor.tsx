import styles from "./SeatingChartEditor.module.css";
import {
  useEffect,
  useLayoutEffect,
  useRef,
  useState,
  type CSSProperties,
  type Dispatch,
  type KeyboardEvent,
  type PointerEvent,
} from "react";
import {
  CircleDot,
  GripVertical,
  List,
  MousePointer2,
  Plus,
  Moon,
  Sun,
  ArrowLeft,
  ArrowRight,
  Check,
  ChevronRight,
} from "lucide-react";
import { CharacterArt, CharacterTag, characterColor } from "./CharacterArt";
import { RosterEditor } from "./RosterEditor";
import { ConstraintsEditor } from "./ConstraintsEditor";
import { HiddenRolesEditor } from "./HiddenRolesEditor";
import {
  isTimelineDeathEvent,
  type Claim,
  type PuzzleDoc,
  type TimelineEventDoc,
  type TimelineEventType,
} from "../schema/puzzleDoc";
import { sortTimelineEvents, type PuzzleAction } from "../state/puzzleDoc";
import { canonicalRoleName } from "../state/scriptRoles";
import { ClaimBody, ClaimTypeahead, makeEmptyClaim } from "./ClaimsEditor";
import {
  compactTimingLabel,
  formatAndList,
  timingLabel,
  TIMELINE_EVENT_TYPE_OPTIONS,
  timelineEventAction,
} from "./claimSummary";
import { PlayerReports, SheetNotes, SheetReports } from "./PuzzlePreview";

interface Props {
  doc: PuzzleDoc;
  dispatch: Dispatch<PuzzleAction>;
}

export type EditorSection = "players" | "script" | "timeline" | "rules" | "sheet";

interface WorkspaceProps extends Props {
  section: EditorSection;
  onSection: (section: EditorSection) => void;
}

interface ClaimEditorProps extends Props {
  selectedIndex: number;
  onSelect: (index: number) => void;
  onClose: () => void;
}
interface MobileDragPreview {
  readonly fromIndex: number;
  readonly toIndex: number;
  readonly offsetY: number;
  readonly rowHeight: number;
}

interface MobileDragOrigin {
  readonly fromIndex: number;
  readonly startY: number;
  readonly rows: readonly { readonly index: number; readonly centerY: number }[];
}

interface DesktopDragOrigin {
  readonly fromIndex: number;
  readonly startX: number;
  readonly startY: number;
  readonly seats: readonly { readonly index: number; readonly centerX: number; readonly centerY: number }[];
}

const DOUBLE_TAP_WINDOW_MS = 450;
const DESKTOP_DRAG_THRESHOLD_PX = 7;
const TIMELINE_DAY_OPTIONS = ["day_1", "day_2", "day_3", "day_4", "day_5"];
const TIMELINE_NIGHT_OPTIONS = ["night_1", "night_2", "night_3", "night_4", "night_5"];

export function PuzzleWorkspace({ doc, dispatch, section, onSection }: WorkspaceProps) {
  const sheet = section === "sheet";
  const players = doc.players;
  const [selectedIndex, onSelect] = useState(0);
  const [detailsOpen, setDetailsOpen] = useState(false);
  const [view, setView] = useState<"circle" | "list">("circle");
  const [focusEditor, setFocusEditor] = useState(false);
  const trigger = useRef<HTMLElement | null>(null);
  const editor = useRef<HTMLDivElement>(null);
  const selectedName = players[selectedIndex];
  const showDetails = section === "players" && detailsOpen;

  const openClaims = (index: number) => {
    onSection("players");
    onSelect(index);
    setDetailsOpen(true);
  };
  const onEdit = (index: number, report?: HTMLButtonElement) => {
    if (showDetails && index === selectedIndex) {
      setDetailsOpen(false);
    } else {
      trigger.current = report ?? (document.activeElement instanceof HTMLElement ? document.activeElement : null);
      openClaims(index);
    }
  };
  const closeClaims = () => {
    setDetailsOpen(false);
    const button = trigger.current;
    if (button?.matches("[data-report]")) {
      onSection("sheet");
      requestAnimationFrame(() => document.querySelector<HTMLElement>(`[data-report="${selectedIndex}"]`)?.focus());
    } else if (button?.isConnected) button.focus();
    else editor.current?.querySelector<HTMLButtonElement>(".selected .roster-report")?.focus();
    trigger.current = null;
  };
  const selectFromRoster = (index: number) => {
    trigger.current = null;
    openClaims(index);
  };
  const editTimeline = () => {
    onSection("timeline");
    setFocusEditor(true);
  };
  useLayoutEffect(() => {
    if (focusEditor) {
      editor.current?.focus();
      setFocusEditor(false);
    }
  }, [focusEditor]);
  const timeline = doc.timeline ?? [];
  const [draggedIndex, setDraggedIndex] = useState<number | undefined>(undefined);
  const [desktopDropIndex, setDesktopDropIndex] = useState<number | undefined>(undefined);
  const [desktopDragOffset, setDesktopDragOffset] = useState({ x: 0, y: 0 });
  const [mobileDragPreview, setMobileDragPreview] = useState<MobileDragPreview | undefined>(undefined);
  const [editingIndex, setEditingIndex] = useState<number | undefined>(undefined);
  const [selectedTimelineIndex, setSelectedTimelineIndex] = useState<number | undefined>(undefined);
  const [eventComposer, setEventComposer] = useState<
    { readonly player: string; readonly type: TimelineEventType; readonly timing: string } | undefined
  >(undefined);
  const [draftName, setDraftName] = useState("");
  const [trashDropActive, setTrashDropActive] = useState(false);
  const lastSeatTap = useRef<{ index: number; time: number }>({ index: -1, time: 0 });
  const mobileDragOrigin = useRef<MobileDragOrigin | undefined>(undefined);
  const mobileDropIndex = useRef<number | undefined>(undefined);
  const desktopDragOrigin = useRef<DesktopDragOrigin | undefined>(undefined);
  const desktopDragActive = useRef(false);
  const desktopDropIndexRef = useRef<number | undefined>(undefined);
  const desktopTrashActive = useRef(false);
  const eventDialog = useRef<HTMLDialogElement>(null);
  const composing = eventComposer !== undefined;
  const dragEnded = useRef(false);
  useEffect(() => {
    if (composing) eventDialog.current?.showModal();
  }, [composing]);
  useEffect(() => {
    if (selectedIndex >= players.length) onSelect(Math.max(0, players.length - 1));
  }, [onSelect, players.length, selectedIndex]);

  useEffect(() => {
    if (editingIndex !== undefined && editingIndex >= players.length) {
      setEditingIndex(undefined);
      setDraftName("");
    }
  }, [editingIndex, players.length]);

  useEffect(() => {
    if (selectedTimelineIndex !== undefined && selectedTimelineIndex >= timeline.length) {
      setSelectedTimelineIndex(timeline.length === 0 ? undefined : timeline.length - 1);
    }
  }, [selectedTimelineIndex, timeline.length]);

  const setTimeline = (next: PuzzleDoc["timeline"]) => {
    dispatch({ type: "setTimeline", timeline: next });
  };

  const updateTimelineEvent = (index: number, event: TimelineEventDoc) => {
    const nextTimeline = sortTimelineEvents(
      timeline.map((entry, eventIndex) => (eventIndex === index ? event : entry)),
    );
    setTimeline(nextTimeline);
    const nextIndex = nextTimeline.indexOf(event);
    setSelectedTimelineIndex(nextIndex === -1 ? undefined : nextIndex);
  };

  const removeTimelineEvent = (index: number) => {
    setTimeline(timeline.filter((_, eventIndex) => eventIndex !== index));
    setSelectedTimelineIndex((current) => {
      if (current === undefined) return undefined;
      if (current === index) return undefined;
      return current > index ? current - 1 : current;
    });
  };

  const appendTimelineEvent = (nextEvent: TimelineEventDoc) => {
    const nextTimeline = sortTimelineEvents([...timeline, nextEvent]);
    setTimeline(nextTimeline);
    const nextIndex = nextTimeline.indexOf(nextEvent);
    setSelectedTimelineIndex(nextIndex === -1 ? undefined : nextIndex);
  };

  const addTimelineEvent = (player = selectedName ?? players[0], type: TimelineEventType = "execution") => {
    if (player === undefined) return;
    const timing = defaultTimingForType(
      type,
      type === "nightDeath" ? nextTimelineTiming(timeline, "nightDeath") : nextTimelineTiming(timeline, "execution"),
    );
    appendTimelineEvent({ timing, type, players: [player] });
  };

  const openEventComposer = (player: string) => {
    setEventComposer({
      player,
      type: "execution",
      timing: nextTimelineTiming(timeline, "execution"),
    });
  };

  const commitEventComposer = () => {
    if (eventComposer === undefined) return;
    appendTimelineEvent({
      type: eventComposer.type,
      timing: eventComposer.timing,
      players: [eventComposer.player],
    });
    setEventComposer(undefined);
    editTimeline();
  };

  const beginRename = (index: number, name: string) => {
    setDraggedIndex(undefined);
    setDesktopDropIndex(undefined);
    setTrashDropActive(false);
    onSelect(index);
    setDetailsOpen(false);
    setEditingIndex(index);
    setDraftName(name);
  };

  const commitRename = () => {
    if (editingIndex === undefined) return;
    const currentName = players[editingIndex];
    const nextName = draftName.trim();
    if (currentName !== undefined && nextName !== currentName) {
      dispatch({ type: "renamePlayer", index: editingIndex, name: nextName });
    }
    setEditingIndex(undefined);
    setDraftName("");
  };

  const cancelRename = () => {
    setEditingIndex(undefined);
    setDraftName("");
  };

  const clearDesktopSeatDrag = () => {
    desktopDragOrigin.current = undefined;
    desktopDragActive.current = false;
    desktopDropIndexRef.current = undefined;
    desktopTrashActive.current = false;
    setDraggedIndex(undefined);
    setDesktopDropIndex(undefined);
    setDesktopDragOffset({ x: 0, y: 0 });
    setTrashDropActive(false);
  };

  const startDesktopSeatDrag = (event: PointerEvent<HTMLElement>, index: number) => {
    if (editingIndex === index) return;
    const chart = event.currentTarget.closest<HTMLElement>(".seating-chart");
    if (chart === null) return;
    event.currentTarget.setPointerCapture(event.pointerId);
    dragEnded.current = false;
    desktopDragOrigin.current = {
      fromIndex: index,
      startX: event.clientX,
      startY: event.clientY,
      seats: [...chart.querySelectorAll<HTMLElement>(".seat-button")].map((seat) => {
        const rect = seat.getBoundingClientRect();
        return {
          index: Number(seat.dataset.seatIndex),
          centerX: rect.left + rect.width / 2,
          centerY: rect.top + rect.height / 2,
        };
      }),
    };
    desktopDragActive.current = false;
    desktopDropIndexRef.current = index;
    desktopTrashActive.current = false;
  };

  const moveDesktopSeatDrag = (event: PointerEvent<HTMLElement>) => {
    const origin = desktopDragOrigin.current;
    if (origin === undefined) return;
    const offsetX = event.clientX - origin.startX;
    const offsetY = event.clientY - origin.startY;
    if (!desktopDragActive.current && Math.hypot(offsetX, offsetY) < DESKTOP_DRAG_THRESHOLD_PX) return;
    event.preventDefault();
    if (!desktopDragActive.current) {
      desktopDragActive.current = true;
      setDraggedIndex(origin.fromIndex);
      setDesktopDropIndex(origin.fromIndex);
    }
    setDesktopDragOffset({ x: offsetX, y: offsetY });

    const trashRect = document.querySelector<HTMLElement>(".seat-trash-zone")?.getBoundingClientRect();
    const overTrash =
      trashRect !== undefined &&
      event.clientX >= trashRect.left &&
      event.clientX <= trashRect.right &&
      event.clientY >= trashRect.top &&
      event.clientY <= trashRect.bottom;
    desktopTrashActive.current = overTrash;
    setTrashDropActive(overTrash);
    if (overTrash) return;

    const target = origin.seats.reduce<(typeof origin.seats)[number] | undefined>((closest, seat) => {
      if (closest === undefined) return seat;
      const distance = Math.hypot(seat.centerX - event.clientX, seat.centerY - event.clientY);
      const closestDistance = Math.hypot(closest.centerX - event.clientX, closest.centerY - event.clientY);
      return distance < closestDistance ? seat : closest;
    }, undefined);
    const toIndex = target?.index ?? origin.fromIndex;
    desktopDropIndexRef.current = toIndex;
    setDesktopDropIndex(toIndex);
  };

  const finishDesktopSeatDrag = (event: PointerEvent<HTMLElement>) => {
    const origin = desktopDragOrigin.current;
    if (origin === undefined) return;
    if (!desktopDragActive.current) {
      desktopDragOrigin.current = undefined;
      return;
    }
    event.preventDefault();
    moveDesktopSeatDrag(event);
    const fromIndex = origin.fromIndex;
    const toIndex = desktopDropIndexRef.current;
    dragEnded.current = true;
    const removePlayer = desktopTrashActive.current;
    clearDesktopSeatDrag();
    if (removePlayer) {
      dispatch({ type: "removePlayer", index: fromIndex });
      onSelect(Math.max(0, Math.min(fromIndex, players.length - 2)));
      return;
    }
    if (toIndex === undefined || fromIndex === toIndex || toIndex < 0 || toIndex >= players.length) return;
    dispatch({ type: "movePlayerTo", fromIndex, toIndex });
    onSelect(toIndex);
  };

  const startMobileSeatDrag = (event: PointerEvent<HTMLButtonElement>, index: number) => {
    if (editingIndex === index) return;
    event.preventDefault();
    const row = event.currentTarget.closest<HTMLElement>("[data-seat-index]");
    const list = row?.closest<HTMLElement>(".mobile-player-list");
    if (row === null || row === undefined || list === null || list === undefined) return;
    event.currentTarget.setPointerCapture(event.pointerId);
    const rowRect = row.getBoundingClientRect();
    mobileDragOrigin.current = {
      fromIndex: index,
      startY: event.clientY,
      rows: [...list.querySelectorAll<HTMLElement>("[data-seat-index]")].map((entry) => {
        const rect = entry.getBoundingClientRect();
        return { index: Number(entry.dataset.seatIndex), centerY: rect.top + rect.height / 2 };
      }),
    };
    mobileDropIndex.current = index;
    setMobileDragPreview({ fromIndex: index, toIndex: index, offsetY: 0, rowHeight: rowRect.height });
    setDraggedIndex(index);
    setTrashDropActive(false);
  };

  const moveMobileSeatDrag = (event: PointerEvent<HTMLElement>) => {
    const origin = mobileDragOrigin.current;
    if (origin === undefined) return;
    event.preventDefault();
    const target = origin.rows.reduce<(typeof origin.rows)[number] | undefined>((closest, row) => {
      if (closest === undefined) return row;
      return Math.abs(row.centerY - event.clientY) < Math.abs(closest.centerY - event.clientY) ? row : closest;
    }, undefined);
    const toIndex = target?.index ?? origin.fromIndex;
    mobileDropIndex.current = toIndex;
    setMobileDragPreview((current) =>
      current === undefined ? current : { ...current, toIndex, offsetY: event.clientY - origin.startY },
    );
  };

  const clearMobileSeatDrag = () => {
    mobileDragOrigin.current = undefined;
    mobileDropIndex.current = undefined;
    setMobileDragPreview(undefined);
    setDraggedIndex(undefined);
  };

  const finishMobileSeatDrag = (event: PointerEvent<HTMLElement>) => {
    const origin = mobileDragOrigin.current;
    if (origin === undefined) return;
    event.preventDefault();
    moveMobileSeatDrag(event);
    const fromIndex = origin.fromIndex;
    const toIndex = mobileDropIndex.current;
    clearMobileSeatDrag();
    if (
      toIndex === undefined ||
      !Number.isInteger(toIndex) ||
      fromIndex === toIndex ||
      toIndex < 0 ||
      toIndex >= players.length
    )
      return;
    dispatch({ type: "movePlayerTo", fromIndex, toIndex });
    onSelect(toIndex);
  };

  const handleSeatPointerUp = (event: PointerEvent<HTMLDivElement>, index: number, player: string) => {
    if (desktopDragActive.current || event.pointerType === "mouse" || editingIndex === index) return;
    const now = Date.now();
    if (lastSeatTap.current.index === index && now - lastSeatTap.current.time <= DOUBLE_TAP_WINDOW_MS) {
      event.preventDefault();
      beginRename(index, player);
      lastSeatTap.current = { index: -1, time: 0 };
      return;
    }
    lastSeatTap.current = { index, time: now };
  };

  const handleSeatKeyDown = (event: KeyboardEvent<HTMLDivElement>, index: number, player: string) => {
    if (event.key === "Enter" || event.key === " ") {
      event.preventDefault();
      onEdit(index);
    } else if (event.key === "F2") {
      event.preventDefault();
      beginRename(index, player);
    }
  };

  return (
    <div className={`${styles.root} workspace-grid`} data-section={section}>
      <section
        className="town-square"
        aria-label="Town square"
        onPointerMove={moveDesktopSeatDrag}
        onPointerUp={finishDesktopSeatDrag}
        onPointerCancel={clearDesktopSeatDrag}
      >
        {!sheet && (
          <header className="board-header">
            <div>
              <span className="eyebrow">Seating preview</span>
              <h2>Town square</h2>
            </div>
            <div className="board-views" aria-label="Seating view">
              <button
                type="button"
                aria-label="Seating chart"
                aria-pressed={view === "circle"}
                onClick={() => setView("circle")}
              >
                <CircleDot size={14} aria-hidden="true" />
                Circle
              </button>
              <button
                type="button"
                aria-label="Report list"
                aria-pressed={view === "list"}
                onClick={() => setView("list")}
              >
                <List size={15} aria-hidden="true" />
                List
              </button>
            </div>
          </header>
        )}
        <div
          className="square-content"
          role={sheet ? "region" : undefined}
          aria-label={sheet ? "Player claim summaries" : undefined}
        >
          {draggedIndex !== undefined && view === "circle" && (
            <div
              className={`seat-trash-zone${trashDropActive ? " drop-target" : ""}`}
              aria-label="Trash zone for removing seats"
            >
              Remove seat
            </div>
          )}
          {players.length === 0 && <p className="board-empty">Add a player to start the circle.</p>}
          {!sheet && view === "list" && (
            <section className="board-list" aria-label="Players in seating order">
              <div
                className={`mobile-player-list${mobileDragPreview === undefined ? "" : " drag-active"}`}
                onPointerMove={moveMobileSeatDrag}
                onPointerUp={finishMobileSeatDrag}
                onPointerCancel={clearMobileSeatDrag}
              >
                {players.map((player, index) => {
                  const claims = doc.claims.filter((claim) => claim.name === player);
                  const primaryClaim = claims.at(-1);
                  const deathMarker = deathMarkerForPlayer(doc.timeline, player);
                  const deathClass = deathMarker === undefined ? undefined : deathMarkerClass(deathMarker);
                  const deathIndex = deathMarker ? timeline.indexOf(deathMarker) : -1;
                  const isEditing = editingIndex === index;
                  const dragDirection =
                    mobileDragPreview === undefined || mobileDragPreview.fromIndex === mobileDragPreview.toIndex
                      ? ""
                      : mobileDragPreview.fromIndex < mobileDragPreview.toIndex
                        ? " down"
                        : " up";
                  const shiftClass =
                    mobileDragPreview === undefined || index === mobileDragPreview.fromIndex
                      ? ""
                      : mobileDragPreview.fromIndex < mobileDragPreview.toIndex &&
                          index > mobileDragPreview.fromIndex &&
                          index <= mobileDragPreview.toIndex
                        ? " shift-up"
                        : mobileDragPreview.fromIndex > mobileDragPreview.toIndex &&
                            index >= mobileDragPreview.toIndex &&
                            index < mobileDragPreview.fromIndex
                          ? " shift-down"
                          : "";
                  const isDropTarget = mobileDragPreview !== undefined && index === mobileDragPreview.toIndex;
                  const dragStyle =
                    mobileDragPreview === undefined
                      ? undefined
                      : ({
                          "--mobile-drag-row-height": `${mobileDragPreview.rowHeight}px`,
                          "--mobile-drag-offset-y": `${mobileDragPreview.offsetY}px`,
                        } as CSSProperties);
                  return (
                    <article
                      key={`${player}-mobile`}
                      data-seat-index={index}
                      data-drop-target={isDropTarget ? "true" : undefined}
                      className={`mobile-player-row${showDetails && index === selectedIndex ? " selected" : ""}${
                        index === draggedIndex ? " dragging" : ""
                      }${shiftClass}${isDropTarget ? ` drop-target${dragDirection}` : ""}`}
                      style={dragStyle}
                    >
                      <button
                        type="button"
                        className="mobile-drag-handle"
                        aria-label={`Reorder ${player}`}
                        data-hint={`Drag to reorder ${player}.`}
                        onPointerDown={(event) => startMobileSeatDrag(event, index)}
                      >
                        ⋮⋮
                      </button>
                      <button
                        type="button"
                        className="mobile-player-main"
                        onClick={() => onEdit(index)}
                        onDoubleClick={() => beginRename(index, player)}
                        aria-label={`Player ${index + 1}: ${player}. Double-click to rename.`}
                      >
                        <span className="mobile-player-role" data-color={characterColor(primaryClaim?.type)}>
                          <CharacterArt role={primaryClaim?.type} />
                        </span>
                        <span className="mobile-player-copy">
                          <span>
                            {isEditing ? (
                              <input
                                type="text"
                                value={draftName}
                                autoFocus
                                aria-label={`Rename ${player} on mobile`}
                                onFocus={(event) => event.currentTarget.select()}
                                onChange={(event) => setDraftName(event.target.value)}
                                onBlur={commitRename}
                                onClick={(event) => event.stopPropagation()}
                                onKeyDown={(event) => {
                                  event.stopPropagation();
                                  if (event.key === "Enter") commitRename();
                                  if (event.key === "Escape") cancelRename();
                                }}
                              />
                            ) : (
                              <strong>{player}</strong>
                            )}
                          </span>
                          <PlayerReports claims={claims} />
                        </span>
                      </button>
                      <button
                        type="button"
                        className={`mobile-player-event${deathClass === undefined ? "" : ` ${deathClass}`}`}
                        aria-label={deathMarker === undefined ? `Add event for ${player}` : `Edit event for ${player}`}
                        onClick={() => {
                          onSelect(index);
                          if (deathIndex >= 0) {
                            setSelectedTimelineIndex(deathIndex);
                            editTimeline();
                          } else openEventComposer(player);
                        }}
                      >
                        {deathMarker === undefined ? "+" : compactTimingLabel(deathMarker.timing)}
                      </button>
                    </article>
                  );
                })}
              </div>
            </section>
          )}

          {(sheet || view === "circle") && (
            <div
              className={`seating-chart${players.length > 8 ? " tight" : ""}${players.length > 10 ? " dense" : ""}${players.length > 14 ? " many" : ""}`}
              aria-label="Clockwise seating chart"
            >
              <div className="seat-orbit">
                <div className="seating-ring" aria-hidden="true">
                  <span />
                </div>
                {draggedIndex !== undefined && desktopDropIndex !== undefined && draggedIndex !== desktopDropIndex && (
                  <div
                    className="seat-drop-placeholder"
                    style={seatPosition(desktopDropIndex, players.length)}
                    aria-hidden="true"
                  />
                )}
                {players.map((player, index) => {
                  const role = claimIndexesForPlayer(doc, player).at(-1)?.[0].type;
                  const title = canonicalRoleName(role) ?? role ?? "No claim";
                  const deathMarker = deathMarkerForPlayer(doc.timeline, player);
                  const deathClass = deathMarker === undefined ? undefined : deathMarkerClass(deathMarker);
                  const deathLabel = deathMarker === undefined ? "" : `, ${deathMarkerLabel(deathMarker)}`;
                  const isEditing = editingIndex === index;
                  const previewIndex = previewSeatIndex(index, draggedIndex, desktopDropIndex);
                  const seatStyle = {
                    ...seatPosition(previewIndex, players.length),
                    ...(index === draggedIndex
                      ? {
                          "--desktop-drag-x": `${desktopDragOffset.x}px`,
                          "--desktop-drag-y": `${desktopDragOffset.y}px`,
                        }
                      : {}),
                  } as CSSProperties;
                  return (
                    <div
                      key={player}
                      data-seat-index={index}
                      data-preview-index={previewIndex}
                      data-color={characterColor(role)}
                      data-player={player}
                      data-info={sheet || undefined}
                      data-hint={
                        sheet ? undefined : "Select to edit reports. Drag to reorder or double-click to rename."
                      }
                      className={`seat-button${deathClass === undefined ? "" : ` death-${deathClass}`}${
                        showDetails && index === selectedIndex ? " selected" : ""
                      }${index === draggedIndex ? " dragging" : ""}${isEditing ? " editing" : ""}`}
                      style={seatStyle}
                      role="button"
                      tabIndex={0}
                      onPointerDown={sheet ? undefined : (event) => startDesktopSeatDrag(event, index)}
                      onClick={
                        sheet
                          ? undefined
                          : () => {
                              if (!dragEnded.current && !isEditing) onEdit(index);
                              dragEnded.current = false;
                            }
                      }
                      onDoubleClick={sheet ? undefined : () => beginRename(index, player)}
                      onPointerUp={sheet ? undefined : (event) => handleSeatPointerUp(event, index, player)}
                      onKeyDown={(event) => {
                        if (!sheet) handleSeatKeyDown(event, index, player);
                        else if (event.key === "Enter" || event.key === " ") {
                          event.preventDefault();
                          event.currentTarget.click();
                        }
                      }}
                      aria-expanded={sheet ? undefined : showDetails && index === selectedIndex}
                      aria-label={`Seat ${index + 1}: ${player}${deathLabel}. ${title}.${sheet ? " Show role details." : " Drag to reorder seats. Double-click to rename."}`}
                    >
                      <CharacterArt role={role} />
                      <span className="seat-number" aria-hidden="true">
                        {previewIndex + 1}
                      </span>
                      {isEditing ? (
                        <input
                          className="seat-name-input"
                          type="text"
                          value={draftName}
                          autoFocus
                          aria-label={`Rename ${player}`}
                          draggable={false}
                          onFocus={(event) => event.currentTarget.select()}
                          onChange={(event) => setDraftName(event.target.value)}
                          onBlur={commitRename}
                          onClick={(event) => event.stopPropagation()}
                          onDoubleClick={(event) => event.stopPropagation()}
                          onPointerUp={(event) => event.stopPropagation()}
                          onKeyDown={(event) => {
                            event.stopPropagation();
                            if (event.key === "Enter") {
                              event.preventDefault();
                              commitRename();
                            } else if (event.key === "Escape") {
                              event.preventDefault();
                              cancelRename();
                            }
                          }}
                        />
                      ) : (
                        <span className="seat-caption">
                          <strong className="seat-player-name">{player}</strong>
                          <span className="seat-character">{title}</span>
                        </span>
                      )}
                      {deathMarker !== undefined && deathClass !== undefined && (
                        <span className={`seat-death-badge ${deathClass}`} aria-hidden="true">
                          {timelineEventGlyph(deathMarker)}
                        </span>
                      )}
                    </div>
                  );
                })}
              </div>
            </div>
          )}
          {sheet && (
            <>
              {timeline.length > 0 && (
                <section className={styles.events} aria-label="Puzzle timeline">
                  <h3>Public events</h3>
                  {timeline.map((event, i) => (
                    <button
                      type="button"
                      key={i}
                      data-hint="Edit this public event."
                      onClick={() => {
                        setSelectedTimelineIndex(i);
                        editTimeline();
                      }}
                    >
                      <span className={`seat-death-badge ${deathMarkerClass(event)}`} aria-hidden="true">
                        {timelineEventGlyph(event)}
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
              )}
              <SheetReports doc={doc} onEdit={onEdit} side="right" />
              <SheetReports doc={doc} onEdit={onEdit} side="left" />
            </>
          )}
        </div>
        {!sheet && (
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
        )}
      </section>
      <div ref={editor} tabIndex={-1} className="editor-area">
        {section === "players" && (
          <RosterEditor
            doc={doc}
            dispatch={dispatch}
            selectedIndex={detailsOpen ? selectedIndex : -1}
            onSelect={selectFromRoster}
            onEdit={onEdit}
            details={
              <ClaimEditor
                doc={doc}
                dispatch={dispatch}
                selectedIndex={selectedIndex}
                onSelect={selectFromRoster}
                onClose={closeClaims}
              />
            }
          />
        )}
        {sheet && <SheetNotes doc={doc} />}
        {section === "script" && <HiddenRolesEditor doc={doc} dispatch={dispatch} />}
        {section === "rules" && <ConstraintsEditor doc={doc} dispatch={dispatch} />}
        {section === "timeline" && (
          <TimelineStrip
            timeline={timeline}
            players={players}
            selectedIndex={selectedTimelineIndex}
            onSelect={setSelectedTimelineIndex}
            onUpdate={updateTimelineEvent}
            onRemove={removeTimelineEvent}
            onAdd={() => addTimelineEvent()}
          />
        )}
      </div>
      {eventComposer !== undefined && (
        <dialog
          className="event-composer-sheet"
          aria-labelledby="event-composer-title"
          ref={eventDialog}
          onCancel={() => setEventComposer(undefined)}
        >
          <header>
            <h3 id="event-composer-title">Add event for {eventComposer.player}</h3>
            <button type="button" aria-label="Close event editor" onClick={() => setEventComposer(undefined)}>
              ×
            </button>
          </header>
          <div className="event-quick-actions">
            <button
              type="button"
              className={eventComposer.type === "execution" ? "active" : undefined}
              onClick={() =>
                setEventComposer({
                  ...eventComposer,
                  type: "execution",
                  timing: nextTimelineTiming(timeline, "execution"),
                })
              }
            >
              <span aria-hidden="true">X</span>
              Executed
            </button>
            <button
              type="button"
              className={eventComposer.type === "nightDeath" ? "active" : undefined}
              onClick={() =>
                setEventComposer({
                  ...eventComposer,
                  type: "nightDeath",
                  timing: nextTimelineTiming(timeline, "nightDeath"),
                })
              }
            >
              <span aria-hidden="true">N</span>
              Killed at night
            </button>
            <button
              type="button"
              className={
                eventComposer.type !== "execution" && eventComposer.type !== "nightDeath" ? "active" : undefined
              }
              onClick={() =>
                setEventComposer({
                  ...eventComposer,
                  type: "witchCurse",
                  timing: defaultTimingForType("witchCurse", eventComposer.timing),
                })
              }
            >
              <span aria-hidden="true">…</span>
              Other event
            </button>
          </div>
          <label>
            Cause
            <select
              value={eventComposer.type}
              onChange={(event) => {
                const type = event.target.value as TimelineEventType;
                setEventComposer({
                  ...eventComposer,
                  type,
                  timing: defaultTimingForType(type, eventComposer.timing),
                });
              }}
            >
              {TIMELINE_EVENT_TYPE_OPTIONS.map((option) => (
                <option key={option.type} value={option.type}>
                  {option.label}
                </option>
              ))}
            </select>
          </label>
          <label>
            Timing
            <TimelineTimingSelect
              type={eventComposer.type}
              value={eventComposer.timing}
              onChange={(timing) => setEventComposer({ ...eventComposer, timing })}
            />
          </label>
          <button type="button" className="primary-action" onClick={commitEventComposer}>
            Add event
          </button>
        </dialog>
      )}
    </div>
  );
}

function ClaimEditor({ doc, dispatch, selectedIndex, onSelect, onClose }: ClaimEditorProps) {
  const players = doc.players;
  const name = players[selectedIndex];
  const [newType, setNewType] = useState<Claim["type"]>();
  const panel = useRef<HTMLElement>(null);

  useLayoutEffect(() => {
    const el = panel.current;
    if (!el) return;
    const reveal = () => {
      const top = el.getBoundingClientRect().top;
      if (top < 60 || top > window.innerHeight - 190) el.parentElement?.scrollIntoView({ block: "start" });
    };
    const active = document.activeElement;
    if (active?.matches(".seat-button, .mobile-player-main") && !active.matches(":focus-visible")) {
      // Keep the seat under the pointer until the player can double-click to rename it.
      const timer = window.setTimeout(reveal, DOUBLE_TAP_WINDOW_MS);
      return () => window.clearTimeout(timer);
    }
    if (active === document.body || active?.closest(".town-square")) el.focus({ preventScroll: true });
    reveal();
  }, [selectedIndex]);

  if (name === undefined) return null;
  const claims = claimIndexesForPlayer(doc, name);
  const add = (type: Claim["type"]) => dispatch({ type: "addClaim", claim: makeEmptyClaim(type, name) });
  const move = (toIndex: number) => {
    dispatch({ type: "movePlayerTo", fromIndex: selectedIndex, toIndex });
    onSelect(toIndex);
  };

  return (
    <section
      ref={panel}
      tabIndex={-1}
      className="claims-panel"
      id="claims-panel"
      aria-label="Puzzle workbench"
      onKeyDown={(event) => {
        if (event.key === "Escape" && !event.defaultPrevented) onClose();
      }}
    >
      <header className="section-heading">
        <div>
          <span className="eyebrow">Seat {selectedIndex + 1} · Claim details</span>
          <h3>{name}</h3>
        </div>
        <button type="button" aria-label="Close claim editor" onClick={onClose}>
          <Check size={14} aria-hidden="true" />
          Done
        </button>
      </header>
      {claims.length === 0 && (
        <label className="first-claim">
          Claimed character
          <ClaimTypeahead value={undefined} onChange={add} />
        </label>
      )}
      <div className="selected-claims">
        {claims.map(([claim, index]) => (
          <div key={index} className="claim-block">
            <header>
              <CharacterTag role={claim.type} help />
              <button type="button" onClick={() => dispatch({ type: "removeClaim", index })}>
                Remove
              </button>
            </header>
            <ClaimBody
              doc={doc}
              claim={claim}
              onChange={(nextClaim) => dispatch({ type: "updateClaim", index, claim: nextClaim })}
            />
          </div>
        ))}
      </div>
      {claims.length > 0 && (
        <details className="inline-add-report">
          <summary>Add another report</summary>
          <div className="claim-add-row">
            <ClaimTypeahead value={newType} onChange={setNewType} />
            <button
              type="button"
              disabled={!newType}
              onClick={() => {
                if (newType) add(newType);
              }}
            >
              + Add claim
            </button>
          </div>
        </details>
      )}
      <details className="seat-options">
        <summary>Seat options</summary>
        <div className="row">
          <button type="button" disabled={!selectedIndex} onClick={() => move(selectedIndex - 1)}>
            Move earlier
          </button>
          <button type="button" disabled={selectedIndex === players.length - 1} onClick={() => move(selectedIndex + 1)}>
            Move later
          </button>
          <button
            type="button"
            onClick={() => {
              onClose();
              dispatch({ type: "removePlayer", index: selectedIndex });
            }}
          >
            Remove player
          </button>
        </div>
      </details>
      <footer className="inline-player-navigation">
        <button
          type="button"
          aria-label="Previous player"
          disabled={selectedIndex <= 0}
          onClick={() => onSelect(selectedIndex - 1)}
        >
          <ArrowLeft size={14} aria-hidden="true" /> Previous
        </button>
        <button
          type="button"
          aria-label="Next player"
          disabled={selectedIndex >= players.length - 1}
          onClick={() => onSelect(selectedIndex + 1)}
        >
          Next player <ArrowRight size={14} aria-hidden="true" />
        </button>
      </footer>
    </section>
  );
}
function TimelineTimingSelect({
  type,
  value,
  onChange,
}: {
  type: TimelineEventType;
  value: string;
  onChange: (timing: string) => void;
}) {
  return (
    <select value={value} onChange={(event) => onChange(event.target.value)}>
      {timingOptionsForType(type, value).map((timing) => (
        <option key={timing} value={timing}>
          {timingLabel(timing)}
        </option>
      ))}
    </select>
  );
}

function TimelinePlayerPicker({
  players,
  value,
  onChange,
  maxSelections,
}: {
  players: readonly string[];
  value: readonly string[];
  onChange: (players: readonly string[]) => void;
  maxSelections?: number;
}) {
  const singleSelection = maxSelections === 1;
  return (
    <div className="timeline-player-picker">
      {players.map((player) => {
        const selected = value.includes(player);
        return (
          <label key={player}>
            <input
              type={singleSelection ? "radio" : "checkbox"}
              name={singleSelection ? "timeline-event-player" : undefined}
              checked={selected}
              onChange={(event) => {
                if (event.target.checked) {
                  if (singleSelection) onChange([player]);
                  else if (!selected && (maxSelections === undefined || value.length < maxSelections))
                    onChange([...value, player]);
                  return;
                }
                if (singleSelection) return;
                onChange(value.filter((name) => name !== player));
              }}
            />
            {player}
          </label>
        );
      })}
    </div>
  );
}

function defaultTimingForType(type: TimelineEventType, currentTiming: string): string {
  if (type === "tinkerDeath") return /^(night|day)_\d+$/.test(currentTiming) ? currentTiming : "day_1";
  if (type === "nightDeath" || type === "resurrection")
    return currentTiming.startsWith("night_") ? currentTiming : "night_2";
  return currentTiming.startsWith("day_") ? currentTiming : "day_1";
}

function timingOptionsForType(type: TimelineEventType, currentTiming: string): readonly string[] {
  const base =
    type === "tinkerDeath"
      ? [...TIMELINE_DAY_OPTIONS, ...TIMELINE_NIGHT_OPTIONS]
      : type === "nightDeath" || type === "resurrection"
        ? TIMELINE_NIGHT_OPTIONS
        : TIMELINE_DAY_OPTIONS;
  return base.includes(currentTiming) ? base : [currentTiming, ...base];
}

function normalizeTimelinePlayers(type: TimelineEventType, players: readonly string[]): readonly string[] {
  const uniquePlayers = players.filter((player, index) => players.indexOf(player) === index);
  return type === "nightDeath" ? uniquePlayers : uniquePlayers.slice(0, 1);
}

function nextTimelineTiming(
  timeline: readonly TimelineEventDoc[],
  type: Extract<TimelineEventType, "execution" | "nightDeath">,
): string {
  const prefix = type === "execution" ? "day" : "night";
  const fallback = type === "execution" ? 1 : 2;
  const latest = timeline.reduce((max, event) => {
    const match = new RegExp(`^${prefix}_(\\d+)$`).exec(event.timing);
    if (match === null) return max;
    return Math.max(max, Number(match[1]));
  }, 0);
  return `${prefix}_${Math.max(fallback, latest + 1)}`;
}

function TimelineStrip({
  timeline,
  players,
  selectedIndex,
  onSelect,
  onUpdate,
  onRemove,
  onAdd,
}: {
  timeline: readonly TimelineEventDoc[];
  players: readonly string[];
  selectedIndex: number | undefined;
  onSelect: (index: number | undefined) => void;
  onUpdate: (index: number, event: TimelineEventDoc) => void;
  onRemove: (index: number) => void;
  onAdd: () => void;
}) {
  const selectedEvent = selectedIndex === undefined ? undefined : timeline[selectedIndex];
  return (
    <section id="event-history" className="paper-card timeline-strip" aria-label="Puzzle timeline">
      <div className="timeline-main">
        <header className="section-heading">
          <div>
            <span className="eyebrow">Public events</span>
            <h2>Game timeline</h2>
          </div>
          <button type="button" onClick={onAdd} disabled={players.length === 0}>
            <Plus size={15} aria-hidden="true" />
            Add event
          </button>
        </header>
        <p className="lede">Record what the town observed, in day and night order.</p>
        {timeline.length === 0 ? (
          <p className="timeline-empty">Add an execution, night death, or other public event.</p>
        ) : (
          <ol className="timeline-event-list">
            {timeline.map((event, index) => {
              const deathClass = deathMarkerClass(event);
              const selected = index === selectedIndex;
              return (
                <li key={`${event.timing}-${event.type}-${index}`} className={`timeline-event ${deathClass}`}>
                  <button
                    type="button"
                    className={selected ? "selected" : undefined}
                    aria-pressed={selected}
                    aria-label={`${timingLabel(event.timing)} ${timelineEventAction(event)}: ${formatAndList(event.players, "Nobody")}`}
                    onClick={() => onSelect(selected ? undefined : index)}
                  >
                    <span
                      className={`timeline-node ${event.timing.startsWith("day") ? "day" : "night"}`}
                      aria-hidden="true"
                    >
                      {event.timing.startsWith("day") ? <Sun size={18} /> : <Moon size={18} />}
                    </span>
                    <span className="timeline-event-card">
                      <small>{timingLabel(event.timing)}</small>
                      <strong>{timelineEventAction(event)}</strong>
                    </span>
                    <span className="event-players">{formatAndList(event.players, "Nobody")}</span>
                    <ChevronRight size={14} aria-hidden="true" />
                  </button>
                </li>
              );
            })}
          </ol>
        )}

        {selectedEvent !== undefined && selectedIndex !== undefined && (
          <TimelineEventDetails
            event={selectedEvent}
            players={players}
            onChange={(event) => onUpdate(selectedIndex, event)}
            onRemove={() => onRemove(selectedIndex)}
          />
        )}
      </div>
    </section>
  );
}

function TimelineEventDetails({
  event,
  players,
  onChange,
  onRemove,
}: {
  event: TimelineEventDoc;
  players: readonly string[];
  onChange: (event: TimelineEventDoc) => void;
  onRemove: () => void;
}) {
  const setType = (type: TimelineEventType) => {
    onChange({
      ...event,
      type,
      timing: defaultTimingForType(type, event.timing),
      players: normalizeTimelinePlayers(type, event.players),
      caller: timelineEventHasCaller(type) ? event.caller : undefined,
      sourceActedBeforeDeath: type === "witchCurse" ? event.sourceActedBeforeDeath : undefined,
    });
  };

  return (
    <div className="timeline-event-details">
      <label>
        Cause
        <select value={event.type} onChange={(changeEvent) => setType(changeEvent.target.value as TimelineEventType)}>
          {TIMELINE_EVENT_TYPE_OPTIONS.map((option) => (
            <option key={option.type} value={option.type}>
              {option.label}
            </option>
          ))}
        </select>
      </label>
      <label>
        Timing
        <TimelineTimingSelect
          type={event.type}
          value={event.timing}
          onChange={(timing) => onChange({ ...event, timing })}
        />
      </label>
      <div className="timeline-detail-players">
        <span>Players</span>
        <TimelinePlayerPicker
          players={players}
          value={event.players}
          onChange={(nextPlayers) => onChange({ ...event, players: normalizeTimelinePlayers(event.type, nextPlayers) })}
          maxSelections={event.type === "nightDeath" ? undefined : 1}
        />
      </div>
      {timelineEventHasCaller(event.type) && (
        <label>
          Caller
          <select
            value={event.caller ?? ""}
            onChange={(changeEvent) => onChange({ ...event, caller: changeEvent.target.value || undefined })}
          >
            <option value="">-</option>
            {players.map((player) => (
              <option key={player} value={player}>
                {player}
              </option>
            ))}
          </select>
        </label>
      )}
      {event.type === "witchCurse" && (
        <label>
          <input
            type="checkbox"
            checked={event.sourceActedBeforeDeath ?? false}
            onChange={(changeEvent) =>
              onChange({ ...event, sourceActedBeforeDeath: changeEvent.target.checked || undefined })
            }
          />
          Curse set before Witch died
        </label>
      )}
      <button type="button" onClick={onRemove}>
        Remove Event
      </button>
    </div>
  );
}

function timelineEventHasCaller(type: TimelineEventType): boolean {
  return type === "doomsayerDeath" || type === "witchCurse" || type === "nominationDeath" || type === "slayerShot";
}

function claimIndexesForPlayer(doc: PuzzleDoc, player: string): Array<[Claim, number]> {
  return doc.claims.flatMap((claim, index) => (claim.name === player ? [[claim, index] as [Claim, number]] : []));
}

function deathMarkerForPlayer(timeline: PuzzleDoc["timeline"], player: string): TimelineEventDoc | undefined {
  const events = timeline ?? [];
  for (let index = events.length - 1; index >= 0; index -= 1) {
    const event = events[index] as TimelineEventDoc;
    if (!event.players.includes(player)) continue;
    if (event.type === "resurrection") return undefined;
    if (isTimelineDeathEvent(event)) return event;
  }
  return undefined;
}

function deathMarkerClass(
  event: TimelineEventDoc,
): "nomination-death" | "witch-curse" | "slayer-shot" | "execution" | "survived-execution" | "night-kill" {
  const type = event.type;
  if (type === "nominationDeath") return "nomination-death";
  if (type === "witchCurse") return "witch-curse";
  if (type === "slayerShot") return "slayer-shot";
  if (type === "survivedExecution") return "survived-execution";
  if (type === "resurrection") return "survived-execution";
  return type === "execution" ? "execution" : "night-kill";
}

function deathMarkerLabel(event: TimelineEventDoc): string {
  const type = event.type;
  if (type === "nominationDeath") return "died while nominating";
  if (type === "witchCurse") return "died to a Witch curse";
  if (type === "slayerShot") return "died to a Slayer shot";
  if (type === "survivedExecution") return "survived execution";
  if (type === "resurrection") return "resurrected";
  if (type === "execution") return "executed";
  if (type === "tinkerDeath") return "died to the Tinker ability";
  if (type === "doomsayerDeath") return "died to the Doomsayer";
  return "killed at night";
}

function timelineEventGlyph(event: TimelineEventDoc): string {
  const type = event.type;
  if (type === "nominationDeath") return "!";
  if (type === "witchCurse") return "✦";
  if (type === "slayerShot") return "➶";
  if (type === "survivedExecution") return "S";
  if (type === "resurrection") return "↑";
  if (type === "execution") return "X";
  if (type === "tinkerDeath") return "T";
  if (type === "doomsayerDeath") return "D";
  return "☾";
}

function seatPosition(index: number, count: number): CSSProperties {
  const angle = (index * 2 * Math.PI) / count;
  return { "--seat-x": Math.sin(angle), "--seat-y": -Math.cos(angle) } as CSSProperties;
}

function previewSeatIndex(index: number, draggedIndex: number | undefined, dropIndex: number | undefined): number {
  if (draggedIndex === undefined || dropIndex === undefined || draggedIndex === dropIndex || index === draggedIndex)
    return index;
  if (draggedIndex < dropIndex && index > draggedIndex && index <= dropIndex) return index - 1;
  if (draggedIndex > dropIndex && index >= dropIndex && index < draggedIndex) return index + 1;
  return index;
}
