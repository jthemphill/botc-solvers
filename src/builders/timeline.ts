import { day, isTiming, night, timingOrder, type Timing } from "../model/timing";
import { isTimelineDeathEvent, type PuzzleDoc, type TimelineEventDoc } from "../schema/puzzleDoc";

/** A death occurs after the start of its phase. */
export function deathEventOrder(event: TimelineEventDoc): number {
  return timingOrder(event.timing) + 0.5;
}

type Life = { readonly dead: ReadonlySet<string>; readonly living: readonly string[] };

/** The public facts of a puzzle: the phases in use, the reported events, and the living players at each time. */
export class TimelineFacts {
  readonly timings: readonly Timing[];
  readonly nights: readonly Timing[];
  /** Each night and each day through the last round, in time order. A persistent effect applies at these times. */
  readonly phases: readonly Timing[];
  readonly finalLiving: readonly string[];
  private readonly life = new Map<number, Life>();

  constructor(private readonly doc: PuzzleDoc) {
    this.timings = collectTimings(doc);
    const lastRound = Math.max(1, ...this.timings.map((timing) => Math.floor(timingOrder(timing) / 2)));
    this.nights = Array.from({ length: lastRound }, (_, index) => night(index + 1));
    this.phases = this.nights.flatMap((timing, index) => [timing, day(index + 1)]);
    this.finalLiving = this.lifeBefore(Infinity).living;
  }

  /** Returns the players of the events of one type at one time. Returns `undefined` when no event has a report. */
  reportedPlayers(type: TimelineEventDoc["type"], timing: Timing): ReadonlySet<string> | undefined {
    const events = (this.doc.timeline ?? []).filter((event) => event.type === type && event.timing === timing);
    return events.length === 0 ? undefined : new Set(events.flatMap((event) => event.players));
  }

  nightDeaths(timing: Timing): ReadonlySet<string> {
    return this.reportedPlayers("nightDeath", timing) ?? new Set();
  }

  executions(timing: Timing): ReadonlySet<string> {
    return this.reportedPlayers("execution", timing) ?? new Set();
  }

  previousTiming(timing: Timing): Timing | undefined {
    return this.timings.findLast((candidate) => timingOrder(candidate) < timingOrder(timing));
  }

  deadBefore(timing: Timing): ReadonlySet<string> {
    return this.lifeBefore(timingOrder(timing)).dead;
  }

  livingAt(timing: Timing): readonly string[] {
    return this.lifeBefore(timingOrder(timing)).living;
  }

  /** Returns the nearest player that is not dead on each side of the player. */
  neighbors(player: string, dead: ReadonlySet<string>): [string, string] {
    const index = this.doc.players.indexOf(player);
    if (index === -1) throw new Error(`Unknown player '${player}'.`);
    return [this.nearestLiving(index, -1, dead), this.nearestLiving(index, 1, dead)];
  }

  private nearestLiving(index: number, direction: -1 | 1, dead: ReadonlySet<string>): string {
    const { players } = this.doc;
    for (let offset = 1; offset < players.length; offset += 1) {
      const neighbor = players[(index + direction * offset + players.length) % players.length];
      if (neighbor !== undefined && !dead.has(neighbor)) return neighbor;
    }
    throw new Error("Empath claims need at least one living neighbor in each direction.");
  }

  private lifeBefore(order: number): Life {
    const known = this.life.get(order);
    if (known !== undefined) return known;
    const dead = new Set<string>();
    for (const event of this.doc.timeline ?? []) {
      if (deathEventOrder(event) >= order) continue;
      if (isTimelineDeathEvent(event)) for (const player of event.players) dead.add(player);
      if (event.type === "resurrection") for (const player of event.players) dead.delete(player);
    }
    const life = { dead, living: this.doc.players.filter((player) => !dead.has(player)) };
    this.life.set(order, life);
    return life;
  }
}

/** A report without a time in one of these lists has the night of its position in the list. */
const NIGHTLY_LISTS = new Set(["checks", "counts", "malfunctions"]);

/** Returns each phase that the claims and the events use, in time order. */
function collectTimings(doc: PuzzleDoc): readonly Timing[] {
  const timings = new Set<Timing>();
  const add = (value: unknown): void => {
    if (typeof value === "string" && isTiming(value)) timings.add(value);
  };
  const visit = (value: unknown): void => {
    if (Array.isArray(value)) value.forEach(visit);
    else if (typeof value === "object" && value !== null)
      for (const [key, child] of Object.entries(value)) {
        if (key === "timing" || key === "roleTiming" || key === "drunkTimings") [child].flat().forEach(add);
        else visit(child);
      }
  };
  visit(doc.claims);
  visit(doc.timeline);
  for (const claim of doc.claims) {
    if (claim.type === "Juggler") add(claim.timing ?? night(2));
    for (const [key, entries] of Object.entries(claim)) {
      if (!NIGHTLY_LISTS.has(key) || !Array.isArray(entries)) continue;
      entries.forEach((entry: { readonly timing?: unknown }, index) => {
        add(entry.timing ?? claim.timing ?? night(index + 1));
      });
    }
  }
  return [...timings].toSorted((left, right) => timingOrder(left) - timingOrder(right));
}
