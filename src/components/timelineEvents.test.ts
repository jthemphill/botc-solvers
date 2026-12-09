import { expect, test } from "bun:test";
import type { TimelineEventDoc } from "../schema/puzzleDoc";
import { deathEvent, nextTiming, timingForType, timingOptions } from "./timelineEvents";

const execution: TimelineEventDoc = { timing: "day_1", type: "execution", players: ["Ada"] };
const nightDeath: TimelineEventDoc = { timing: "night_2", type: "nightDeath", players: ["Bea", "Cy"] };
const resurrection: TimelineEventDoc = { timing: "night_3", type: "resurrection", players: ["Ada"] };

test("a cause keeps the timing only in a phase in which the cause can occur", () => {
  expect(timingForType("execution", "day_3")).toBe("day_3");
  expect(timingForType("execution", "night_3")).toBe("day_1");
  expect(timingForType("nightDeath", "day_3")).toBe("night_2");
  expect(timingForType("tinkerDeath", "night_4")).toBe("night_4");
  expect(timingForType("tinkerDeath", "day_4")).toBe("day_4");
});

test("the timing options include a timing that is not in the standard range", () => {
  expect(timingOptions("execution", "day_2")).toEqual(["day_1", "day_2", "day_3", "day_4", "day_5"]);
  expect(timingOptions("execution", "day_7")[0]).toBe("day_7");
  expect(timingOptions("tinkerDeath", "night_1")).toHaveLength(10);
});

test("a new event comes after all events in its phase", () => {
  expect(nextTiming([], "day")).toBe("day_1");
  expect(nextTiming([], "night")).toBe("night_2");
  expect(nextTiming([execution, nightDeath], "day")).toBe("day_2");
  expect(nextTiming([execution, nightDeath], "night")).toBe("night_3");
});

test("the last death shows a player as dead until a later resurrection", () => {
  expect(deathEvent([execution, nightDeath], "Ada")).toBe(execution);
  expect(deathEvent([execution, nightDeath], "Cy")).toBe(nightDeath);
  expect(deathEvent([execution, nightDeath], "Dee")).toBeUndefined();
  expect(deathEvent([execution, resurrection], "Ada")).toBeUndefined();
  expect(deathEvent([{ ...execution, type: "survivedExecution" }], "Ada")).toBeUndefined();
});
