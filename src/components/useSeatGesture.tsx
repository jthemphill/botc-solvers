import { useLayoutEffect, useRef, useState, type PointerEvent } from "react";

interface SeatCenter {
  index: number;
  x: number;
  y: number;
}

interface Origin {
  pointerId: number;
  fromIndex: number;
  startX: number;
  startY: number;
  seats: SeatCenter[];
}

type ActiveGesture =
  | ({ phase: "pressed" } & Origin)
  | ({ phase: "circle"; toIndex: number; x: number; y: number; overTrash: boolean } & Origin)
  | ({ phase: "list"; toIndex: number; offsetY: number; rowHeight: number } & Origin);

type Gesture = ActiveGesture | { phase: "idle" | "released" };

function isActive(gesture: Gesture): gesture is ActiveGesture {
  return gesture.phase !== "idle" && gesture.phase !== "released";
}

const idle = { phase: "idle" } as const;
const dragThreshold = 7;

function sample(active: ActiveGesture, event: PointerEvent<HTMLElement>): ActiveGesture {
  const x = event.clientX - active.startX;
  const y = event.clientY - active.startY;
  if (active.phase === "pressed" && Math.hypot(x, y) < dragThreshold) return active;
  const distance = (seat: SeatCenter) =>
    Math.hypot(active.phase === "list" ? 0 : seat.x - event.clientX, seat.y - event.clientY);
  const nearest = active.seats.reduce((best, seat) => (distance(seat) < distance(best) ? seat : best));
  if (active.phase === "list") return { ...active, toIndex: nearest.index, offsetY: y };
  const trash = event.currentTarget.closest(".town-square")?.querySelector(".seat-trash-zone")?.getBoundingClientRect();
  const overTrash =
    !!trash &&
    event.clientX >= trash.left &&
    event.clientX <= trash.right &&
    event.clientY >= trash.top &&
    event.clientY <= trash.bottom;
  return { ...active, phase: "circle", x, y, overTrash, toIndex: nearest.index };
}

export function useSeatGesture(
  players: readonly string[],
  mode: "circle" | "list" | "sheet",
  move: (from: number, to: number) => void,
  remove: (index: number) => void,
) {
  const [gesture, render] = useState<Gesture>(idle);
  // Pointer events can arrive before React renders the previous event.
  const current = useRef<Gesture>(idle);
  function update(next: Gesture) {
    current.current = next;
    render(next);
  }
  useLayoutEffect(() => {
    if (isActive(current.current)) update(idle);
  }, [players, mode]);

  function down(event: PointerEvent<HTMLElement>, fromIndex: number) {
    if (mode === "sheet" || isActive(current.current) || event.button !== 0 || !event.isPrimary) return;
    const list = mode === "list";
    const board = event.currentTarget.closest(list ? ".mobile-player-list" : ".seating-chart");
    const elements = board?.querySelectorAll<HTMLElement>("[data-seat-index]");
    if (!elements?.length) return;
    const seats = Array.from(elements, (el) => {
      const rect = el.getBoundingClientRect();
      return { index: Number(el.dataset.seatIndex), x: rect.left + rect.width / 2, y: rect.top + rect.height / 2 };
    });
    event.currentTarget.setPointerCapture(event.pointerId);
    const origin = { pointerId: event.pointerId, fromIndex, startX: event.clientX, startY: event.clientY, seats };
    if (list) {
      event.preventDefault();
      const row = event.currentTarget.closest<HTMLElement>("[data-seat-index]")!;
      update({
        phase: "list",
        ...origin,
        rowHeight: row.getBoundingClientRect().height,
        offsetY: 0,
        toIndex: fromIndex,
      });
    } else update({ phase: "pressed", ...origin });
  }

  function pointerMove(event: PointerEvent<HTMLElement>) {
    const active = current.current;
    if (!isActive(active) || active.pointerId !== event.pointerId) return;
    const next = sample(active, event);
    if (active === next) return;
    event.preventDefault();
    update(next);
  }

  function up(event: PointerEvent<HTMLElement>) {
    const active = current.current;
    if (!isActive(active) || active.pointerId !== event.pointerId) return;
    update(active.phase === "circle" ? { phase: "released" } : idle);
    if (active.phase === "pressed") return;
    event.preventDefault();
    const drop = sample(active, event);
    if (drop.phase === "circle" && drop.overTrash) remove(active.fromIndex);
    else if ((drop.phase === "circle" || drop.phase === "list") && drop.toIndex !== active.fromIndex)
      move(active.fromIndex, drop.toIndex);
  }

  function cancel(event: PointerEvent<HTMLElement>) {
    const active = current.current;
    if (!isActive(active) || active.pointerId !== event.pointerId) return;
    update(active.phase === "circle" ? { phase: "released" } : idle);
  }

  return {
    gesture,
    down,
    pointerMove,
    up,
    cancel,
    isTap: (pointerId: number) => current.current.phase === "pressed" && current.current.pointerId === pointerId,
    allowClick: () => {
      const phase = current.current.phase;
      if (phase === "released") update(idle);
      return phase === "idle";
    },
  };
}
