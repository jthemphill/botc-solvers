import { useLayoutEffect, useRef, useState, type PointerEvent } from "react";

type Mode = "circle" | "list" | "sheet";
type SeatCenter = { index: number; x: number; y: number };
type Origin = {
  pointerId: number;
  fromIndex: number;
  startX: number;
  startY: number;
  seats: SeatCenter[];
  /** The players and the mode at the start of the gesture. */
  players: readonly string[];
  mode: Mode;
};

type ActiveGesture =
  | ({ phase: "pressed" } & Origin)
  | ({ phase: "circle"; toIndex: number; x: number; y: number; overTrash: boolean } & Origin)
  | ({ phase: "list"; toIndex: number; offsetY: number; rowHeight: number } & Origin);

type Gesture = ActiveGesture | { phase: "idle" | "released" };

export type SeatGesture = ReturnType<typeof useSeatGesture>;

const idle: Gesture = { phase: "idle" };
const DRAG_THRESHOLD = 7;

function isActive(gesture: Gesture): gesture is ActiveGesture {
  return gesture.phase !== "idle" && gesture.phase !== "released";
}

function isOver(element: Element | null | undefined, event: PointerEvent): boolean {
  const box = element?.getBoundingClientRect();
  return (
    box !== undefined &&
    event.clientX >= box.left &&
    event.clientX <= box.right &&
    event.clientY >= box.top &&
    event.clientY <= box.bottom
  );
}

/** Finds the centers of the seats in the circle or in the list that contains the element. */
function seatCenters(element: HTMLElement): SeatCenter[] {
  const board = element.closest(".mobile-player-list, .seating-chart");
  return Array.from(board?.querySelectorAll<HTMLElement>("[data-seat-index]") ?? [], (seat) => {
    const box = seat.getBoundingClientRect();
    return { index: Number(seat.dataset["seatIndex"]), x: box.left + box.width / 2, y: box.top + box.height / 2 };
  });
}

type Board = Pick<Origin, "players" | "mode">;

/** Starts a gesture on a seat. A drag in the list starts immediately. */
function press(event: PointerEvent<HTMLElement>, fromIndex: number, board: Board): ActiveGesture {
  const target = event.currentTarget;
  target.setPointerCapture(event.pointerId);
  const { pointerId, clientX: startX, clientY: startY } = event;
  const origin = { ...board, pointerId, fromIndex, startX, startY, seats: seatCenters(target) };
  if (board.mode !== "list") return { phase: "pressed", ...origin };
  event.preventDefault();
  const rowHeight = target.closest("[data-seat-index]")?.getBoundingClientRect().height ?? 0;
  return { phase: "list", ...origin, rowHeight, offsetY: 0, toIndex: fromIndex };
}

/** Moves the gesture to the position of the pointer. */
function sample(active: ActiveGesture, event: PointerEvent<HTMLElement>): ActiveGesture {
  const x = event.clientX - active.startX;
  const y = event.clientY - active.startY;
  if (active.phase === "pressed" && Math.hypot(x, y) < DRAG_THRESHOLD) return active;
  const distance = (seat: SeatCenter) =>
    Math.hypot(active.phase === "list" ? 0 : seat.x - event.clientX, seat.y - event.clientY);
  let nearest = active.seats[0];
  for (const seat of active.seats) if (nearest === undefined || distance(seat) < distance(nearest)) nearest = seat;
  const toIndex = nearest?.index ?? active.fromIndex;
  if (active.phase === "list") return { ...active, toIndex, offsetY: y };
  const trash = event.currentTarget.closest(".town-square")?.querySelector(".seat-trash-zone");
  return { ...active, phase: "circle", x, y, overTrash: isOver(trash, event), toIndex };
}

/** Describes one seat while the user drags a seat. `index` is the position that the seat shows. */
export function seatPreview(gesture: Gesture, index: number) {
  if (gesture.phase !== "circle" && gesture.phase !== "list") return { index, dragging: false, target: false };
  const { fromIndex, toIndex } = gesture;
  // The seats between the start and the target of the drag move one position toward the start.
  let shown = index;
  if (fromIndex < index && index <= toIndex) shown = index - 1;
  if (toIndex <= index && index < fromIndex) shown = index + 1;
  return { index: shown, dragging: fromIndex === index, target: toIndex === index };
}

/** Tracks a pointer that drags a seat to a different seat or to the trash zone. */
export function useSeatGesture(
  players: readonly string[],
  mode: Mode,
  move: (from: number, to: number) => void,
  remove: (index: number) => void,
) {
  const [gesture, render] = useState<Gesture>(idle);
  // Pointer events can arrive before React renders the previous event.
  const current = useRef<Gesture>(idle);
  const update = (next: Gesture) => {
    current.current = next;
    render(next);
  };
  const owned = (event: PointerEvent) => {
    const active = current.current;
    return isActive(active) && active.pointerId === event.pointerId ? active : undefined;
  };
  // A gesture stops when the players or the mode change.
  useLayoutEffect(() => {
    const active = current.current;
    if (!isActive(active) || (active.players === players && active.mode === mode)) return;
    current.current = idle;
    render(idle);
  }, [players, mode]);

  /** Ends the gesture. A drop moves or removes the seat. */
  function end(event: PointerEvent<HTMLElement>, drop: boolean) {
    const active = owned(event);
    if (!active) return;
    update(active.phase === "circle" ? { phase: "released" } : idle);
    if (!drop || active.phase === "pressed") return;
    event.preventDefault();
    const last = sample(active, event);
    if (last.phase === "circle" && last.overTrash) remove(active.fromIndex);
    else if (last.phase !== "pressed" && last.toIndex !== active.fromIndex) move(active.fromIndex, last.toIndex);
  }

  return {
    gesture,
    down: (event: PointerEvent<HTMLElement>, fromIndex: number) => {
      if (isActive(current.current) || event.button !== 0 || !event.isPrimary) return;
      update(press(event, fromIndex, { players, mode }));
    },
    /** The element that contains the seats uses these handlers. */
    board: {
      onPointerMove: (event: PointerEvent<HTMLElement>) => {
        const active = owned(event);
        const next = active && sample(active, event);
        if (next === active || next === undefined) return;
        event.preventDefault();
        update(next);
      },
      onPointerUp: (event: PointerEvent<HTMLElement>) => end(event, true),
      onPointerCancel: (event: PointerEvent<HTMLElement>) => end(event, false),
      onLostPointerCapture: (event: PointerEvent<HTMLElement>) => end(event, false),
    },
    isTap: (event: PointerEvent) => owned(event)?.phase === "pressed",
    /** Tells if a click is a selection. The click that ends a drag is not a selection. */
    allowClick: () => {
      const { phase } = current.current;
      if (phase === "released") update(idle);
      return phase === "idle";
    },
  };
}
