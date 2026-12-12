import { phaseOf, type Timing } from "../model/timing";
import { isTimelineDeathEvent, type TimelineEventDoc, type TimelineEventType } from "../schema/puzzleDoc";

type Phase = "day" | "night";

type EventKind = {
  /** The CSS class of the event marker. */
  readonly mark: string;
  /** The words that a seat label uses for a player with this event. */
  readonly label: string;
  readonly glyph: string;
  /** The phases in which the event can occur. A new event uses the first phase. */
  readonly phases: readonly [Phase, ...Phase[]];
  /** A different player can cause the event. */
  readonly caller?: true;
};

export const EVENT_KINDS: Record<TimelineEventType, EventKind> = {
  execution: { mark: "execution", label: "executed", glyph: "X", phases: ["day"] },
  survivedExecution: { mark: "survived-execution", label: "survived execution", glyph: "S", phases: ["day"] },
  nightDeath: { mark: "night-kill", label: "killed at night", glyph: "☾", phases: ["night"] },
  tinkerDeath: { mark: "night-kill", label: "died to the Tinker ability", glyph: "T", phases: ["day", "night"] },
  resurrection: { mark: "survived-execution", label: "resurrected", glyph: "↑", phases: ["night"] },
  slayerShot: { mark: "slayer-shot", label: "died to a Slayer shot", glyph: "➶", phases: ["day"], caller: true },
  witchCurse: { mark: "witch-curse", label: "died to a Witch curse", glyph: "✦", phases: ["day"], caller: true },
  nominationDeath: {
    mark: "nomination-death",
    label: "died while nominating",
    glyph: "!",
    phases: ["day"],
    caller: true,
  },
  doomsayerDeath: { mark: "night-kill", label: "died to the Doomsayer", glyph: "D", phases: ["day"], caller: true },
};

/** The title of each event is its name with a space before each capital letter. */
export function eventTitle(type: string): string {
  return type.charAt(0).toUpperCase() + type.slice(1).replace(/[A-Z]/g, " $&");
}

export function timelineEventAction(event: TimelineEventDoc): string {
  if (event.type === "nightDeath") return event.players.length === 1 ? "Death" : "Deaths";
  return eventTitle(event.type);
}

/** The first day and the first night in which a public event can occur. */
const FIRST: Record<Phase, number> = { day: 1, night: 2 };

/** Keeps the timing if the event type can occur in its phase. */
export function timingForType(type: TimelineEventType, timing: Timing): Timing {
  const { phases } = EVENT_KINDS[type];
  return phases.includes(phaseOf(timing).phase) ? timing : `${phases[0]}_${FIRST[phases[0]]}`;
}

export function timingOptions(type: TimelineEventType, timing: Timing): readonly Timing[] {
  const options = EVENT_KINDS[type].phases.flatMap((phase) =>
    [1, 2, 3, 4, 5].map((number): Timing => `${phase}_${number}`),
  );
  return options.includes(timing) ? options : [timing, ...options];
}

/** Gives the first timing in the phase that is after all events in that phase. */
export function nextTiming(timeline: readonly TimelineEventDoc[], phase: Phase): Timing {
  const used = timeline.map((event) => phaseOf(event.timing)).filter((timing) => timing.phase === phase);
  return `${phase}_${Math.max(FIRST[phase], ...used.map((timing) => timing.round + 1))}`;
}

/** Finds the event that shows the player as dead. A later resurrection removes it. */
export function deathEvent(timeline: readonly TimelineEventDoc[], player: string): TimelineEventDoc | undefined {
  let last: TimelineEventDoc | undefined;
  for (const event of timeline) {
    const changesLife = event.type === "resurrection" || isTimelineDeathEvent(event);
    if (changesLife && event.players.includes(player)) last = event;
  }
  return last?.type === "resurrection" ? undefined : last;
}
