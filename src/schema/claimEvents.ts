import { timingOrder } from "../model/timing";
import type { Claim, PuzzleDoc, TimelineEventDoc } from "./puzzleDoc";

export function sortTimelineEvents(events: readonly TimelineEventDoc[]): TimelineEventDoc[] {
  return events.toSorted((a, b) => timingOrder(a.timing) - timingOrder(b.timing));
}

function death(claim?: Claim): TimelineEventDoc | undefined {
  if (claim?.type !== "Slayer" && claim?.type !== "Golem") return undefined;
  if (!claim.killed || !claim.target) return undefined;
  const event = { timing: claim.timing ?? "day_1", players: [claim.target] };
  return claim.type === "Golem"
    ? { ...event, type: "nominationDeath", caller: claim.name }
    : { ...event, type: "slayerShot" };
}

function matches(event: TimelineEventDoc, report: TimelineEventDoc): boolean {
  return (
    event.type === report.type &&
    event.timing === report.timing &&
    (report.caller === undefined || event.caller === report.caller)
  );
}

/** Remove the old report. Keep a death if another claim reports it. */
export function claimTimeline(doc: PuzzleDoc, old?: Claim): TimelineEventDoc[] {
  const removed = death(old);
  const timeline = (doc.timeline ?? []).flatMap((event) => {
    if (!removed || !matches(event, removed)) return [event];
    const players = event.players.filter((player) => !removed.players.includes(player));
    return players.length ? [{ ...event, players }] : [];
  });
  for (const claim of doc.claims) {
    const report = death(claim);
    if (
      report &&
      !timeline.some(
        (event) => matches(event, report) && event.players.some((player) => report.players.includes(player)),
      )
    )
      timeline.push(report);
  }
  return timeline;
}

/** Older documents put the nomination in the timeline only. */
export function withGolemNominations(doc: PuzzleDoc): PuzzleDoc {
  if (!doc.claims.some((claim) => claim.type === "Golem")) return doc;
  const timeline = sortTimelineEvents(claimTimeline({ ...doc, claims: doc.claims.filter((c) => c.type === "Golem") }));
  const claims = doc.claims.flatMap((claim): Claim[] => {
    if (claim.type !== "Golem" || claim.target) return [claim];
    const nominations = timeline.filter(
      (event) =>
        event.type === "nominationDeath" &&
        event.caller === claim.name &&
        (claim.timing === undefined || event.timing === claim.timing),
    );
    const reports = nominations.flatMap(({ players, timing }) =>
      players.map((target) => ({ ...claim, timing, target, killed: true })),
    );
    return reports.length ? reports : [claim];
  });
  return { ...doc, claims, timeline };
}
