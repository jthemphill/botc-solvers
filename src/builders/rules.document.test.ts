import { beforeAll, expect, test } from "bun:test";
import { buildFromDoc } from "../builders/buildFromDoc";
import { compile } from "../dsl/compile";
import { validatePuzzleDoc } from "../schema/validate";
import { loadKissat, type SatBackend } from "../model/sat";

// These tests give a puzzle document to the document builder.
// The rules of the Pit-Hag, the Shabaloth, the execution, and the horizon are in the builder.

let backend: SatBackend;
beforeAll(async () => {
  backend = await loadKissat();
});
const claim = (name: string, type: string, timing?: string) => ({ name, type, timing, possibleActualRoles: [type] });
const build = (doc: unknown) => buildFromDoc(validatePuzzleDoc(doc), backend);

// The Pit-Hag selects one player and one character each night after the first night.
// The character change keeps the player's alignment.
// https://wiki.bloodontheclocktower.com/Pit-Hag (oldid=2998)
const pitHag = () => ({
  players: ["A", "B", "C", "D", "E"],
  script: ["Slayer", "Chef", "Steward", "Pit-Hag", "Imp", "Artist", "Sage"],
  setup: "none",
  claims: [
    claim("A", "Slayer", "night_1"),
    claim("B", "Chef", "night_1"),
    claim("C", "Steward", "day_2"),
    claim("D", "Pit-Hag"),
    claim("E", "Imp"),
  ],
});

test("one Pit-Hag cannot transform two players in the same night", async () => {
  const game = build(pitHag());
  game.addTruth(game.characterAt("A", "Artist", "night_2"));
  game.addTruth(game.characterAt("B", "Sage", "night_2"));
  expect(await game.solveAll()).toHaveLength(0);
});

test("a changed-role report constrains a legal transition without starting-role overrides", async () => {
  const doc = pitHag();
  const game = build({ ...doc, claims: [...doc.claims, { name: "A", type: "Artist", roleTiming: "day_2" }] });
  game.addTruth(game.characterAt("A", "Artist", "day_2"));
  game.addFalse(game.characterAt("A", "Slayer", "day_2"));
  game.addTruth(compile("A.role == Artist && A.type == Townsfolk", game, "day_2"));
  const worlds = await game.solveAll({ limit: 1 });
  expect(worlds).toHaveLength(1);
  const changes = worlds[0]!.trace.transitions;
  expect(changes.some((change) => change.player === "A" && change.character === "Artist")).toBe(true);
});

// The Shabaloth selects two players each night after the first night.
// Each target can be alive or dead.
// https://wiki.bloodontheclocktower.com/Shabaloth (oldid=1790)
const shabaloth = () => ({
  players: ["A", "B", "C", "D", "E"],
  script: ["Shabaloth", "Baron", "Slayer", "Steward", "Chef"],
  setup: "none",
  claims: [
    claim("A", "Shabaloth"),
    claim("B", "Baron"),
    claim("C", "Slayer"),
    claim("D", "Steward"),
    claim("E", "Chef"),
  ],
});
test("redundant first-night observations cannot change Shabaloth mechanics", async () => {
  for (const firstNight of [[], [{ type: "nightDeath", timing: "night_1", players: [] }]]) {
    const game = build({
      ...shabaloth(),
      timeline: [...firstNight, { type: "nightDeath", timing: "night_2", players: ["B"] }],
    });
    expect(await game.solveAll()).toHaveLength(0);
  }
});
test("Shabaloth can attack two dead players without causing a death", async () => {
  const game = build({
    ...shabaloth(),
    timeline: [
      { type: "nightDeath", timing: "night_2", players: ["B", "C"] },
      { type: "nightDeath", timing: "night_3", players: [] },
    ],
  });
  expect(await game.solveAll()).toHaveLength(1);
});

test("puzzles continue after the final recorded event", async () => {
  const doc = {
    ...shabaloth(),
    script: ["Imp", "Baron", "Slayer", "Steward", "Chef"],
    claims: [{ name: "A", type: "Slayer" }, ...shabaloth().claims.slice(1)],
  };
  for (const executed of ["C", "A"]) {
    const game = build({ ...doc, timeline: [{ type: "execution", timing: "day_1", players: [executed] }] });
    game.fixActual("A", "Imp");
    // Execution of the only Demon ends the game.
    expect(await game.solveAll()).toHaveLength(executed === "A" ? 0 : 1);
  }
});

test("names and titles have no effect on the modeled horizon", async () => {
  for (const title of ["a title", "night_9000"]) {
    const game = build({ ...pitHag(), title });
    expect((await game.solveAll({ limit: 1 }))[0]!.actions.every((action) => action.timing === "night_2")).toBe(true);
  }
});

test("information report times set the final modeled phase", async () => {
  const doc = pitHag();
  const game = build({
    ...doc,
    claims: [...doc.claims, { type: "Artist", name: "D", info: [{ timing: "day_3", expression: "false" }] }],
  });
  const worlds = await game.solveAll({ limit: 1 });
  expect(worlds[0]!.actions.some((action) => action.timing === "night_3" && action.active)).toBe(true);
});

test("initial role claims and explicit later role claims share a trace", async () => {
  const doc = {
    players: ["A"],
    script: ["Chef", "Artist"],
    setup: "none",
    claims: [claim("A", "Chef", "night_2"), { type: "Artist", name: "A", roleTiming: "day_2" }],
  };
  expect(await build(doc).solveAll()).toHaveLength(0);
  const changed = build(doc);
  changed.replaceCharacter("A", "Artist", "night_2");
  expect(await changed.solveAll()).toHaveLength(1);
});

// The Clockmaker learns the number of steps from the Demon to its nearest Minion.
// https://wiki.bloodontheclocktower.com/Clockmaker
const clockmaker = (distance: number, names = ["A", "B", "C", "D", "E"]) => ({
  players: names,
  script: ["Clockmaker", "Chef", "Baron", "Soldier", "Imp"],
  setup: "none",
  claims: ["Clockmaker", "Chef", "Baron", "Soldier", "Imp"].map((type, index) => ({
    ...claim(names[index] ?? "", type),
    ...(type === "Clockmaker" && { distance }),
  })),
});

test("a Clockmaker number is the number of steps from the Demon to the nearest Minion", async () => {
  // The Imp is in seat 5 and the Baron is in seat 3. The short way has 2 steps.
  expect(await build(clockmaker(2)).solveAll()).toHaveLength(1);
  expect(await build(clockmaker(1)).solveAll()).toHaveLength(0);
  expect(await build(clockmaker(3)).solveAll()).toHaveLength(0);
  expect(await build(clockmaker(2, ["Uma", "Vic", "Wes", "Xena", "Yan"])).solveAll()).toHaveLength(1);
});

test("a report of a character that has no default time needs a time", () => {
  const doc = {
    players: ["A", "B"],
    script: ["Oracle", "Imp"],
    setup: "none",
    claims: [{ name: "A", type: "Oracle", count: 0 }, claim("B", "Imp")],
  };
  expect(() => build(doc)).toThrow("A's Oracle info claim needs an explicit night or day.");
  expect(() => build({ ...doc, claims: [{ name: "A", type: "Oracle", count: 0, timing: "night_2" }] })).not.toThrow();
});
