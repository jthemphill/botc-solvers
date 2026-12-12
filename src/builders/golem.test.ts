import { beforeAll, expect, test } from "bun:test";
import { loadKissat, type SatBackend } from "../model/sat";
import { fixPoisoned } from "../model/health";
import type { CharacterName } from "../model/characters";
import { validatePuzzleDoc } from "../schema/validate";
import { buildFromDoc } from "./buildFromDoc";
import { docReducer } from "../state/puzzleDoc";
import { withGolemNominations } from "../schema/claimEvents";
import { TimelineFacts } from "./timeline";

let backend: SatBackend;
beforeAll(async () => {
  backend = await loadKissat();
});

function nomination(target: string, killed?: boolean, timing = "day_1") {
  return { type: "Golem", name: "A", target, killed, timing };
}

function build(claims: readonly unknown[], targetRole: CharacterName = "Chef", timeline: readonly unknown[] = []) {
  const roles: CharacterName[] = ["Golem", targetRole, "Imp", "Soldier", "Saint"];
  const doc = validatePuzzleDoc({
    players: ["A", "B", "C", "D", "E"],
    script: roles,
    setup: "none",
    claims,
    timeline,
  });
  const game = buildFromDoc(doc, backend);
  doc.players.forEach((player, index) => game.fixActual(player, roles[index]!));
  return game;
}

test("Golem nominations kill a living non-Demon and spare a Demon", async () => {
  expect(await build([nomination("B", true)]).solveAll()).toHaveLength(1);
  expect(await build([nomination("C", false)]).solveAll()).toHaveLength(1);
});

test("Golem nominations reject an unexplained survival or a Demon death", async () => {
  expect(await build([nomination("B", false)]).solveAll()).toHaveLength(0);
  expect(await build([nomination("C", true)]).solveAll()).toHaveLength(0);
});

test("Recluse registration permits either Golem outcome", async () => {
  expect(await build([nomination("B", false)], "Recluse").solveAll()).toHaveLength(1);
  expect(await build([nomination("B", true)], "Recluse").solveAll()).toHaveLength(1);
});

test("a poisoned Golem cannot kill through their nomination", async () => {
  for (const killed of [false, true]) {
    const game = build([nomination("B", killed)]);
    fixPoisoned(game, "A", true, "night_1");
    expect(await game.solveAll()).toHaveLength(killed ? 0 : 1);
  }
});

test("Golem nominations respect protection and dead nominees", async () => {
  expect(await build([nomination("B", false)], "Sailor").solveAll()).toHaveLength(1);
  expect(await build([nomination("B", true)], "Sailor").solveAll()).toHaveLength(0);
  const timeline = [{ type: "execution", timing: "day_1", players: ["B"] }];
  expect(await build([nomination("B", false, "day_2")], "Chef", timeline).solveAll()).toHaveLength(1);
  expect(await build([nomination("B", true, "day_2")], "Chef", timeline).solveAll()).toHaveLength(0);
});

test("a Golem cannot nominate twice, but duplicate reports describe one nomination", async () => {
  expect(await build([nomination("C", false), nomination("C", false, "day_2")]).solveAll()).toHaveLength(0);
  expect(await build([nomination("B", true), nomination("B", true)]).solveAll()).toHaveLength(1);
  expect(await build([nomination("B", true), nomination("B", false)]).solveAll()).toHaveLength(0);
});

test("a Golem nomination and its timeline death describe one event", async () => {
  expect(
    await build([nomination("B", true)], "Chef", [
      { type: "nominationDeath", timing: "day_1", caller: "A", players: ["B"] },
    ]).solveAll(),
  ).toHaveLength(1);
});

test("bare Golem claims and missing nomination outcomes leave the result unknown", async () => {
  expect(await build([{ type: "Golem", name: "A" }]).solveAll()).toHaveLength(1);
  expect(await build([nomination("B")]).solveAll()).toHaveLength(1);
});

test("a claimed Golem death precedes a later resurrection in the life history", () => {
  const doc = withGolemNominations(
    validatePuzzleDoc({
      players: ["A", "B"],
      script: ["Golem", "Professor"],
      claims: [nomination("B", true)],
      timeline: [{ type: "resurrection", timing: "night_2", players: ["B"] }],
    }),
  );
  expect(new TimelineFacts(doc).finalLiving).toEqual(["A", "B"]);
});

test("dead players cannot nominate and nominations occur during the day", async () => {
  expect(await build([nomination("B", false, "night_1")]).solveAll()).toHaveLength(0);
  expect(
    await build([nomination("B", false, "day_2")], "Chef", [
      { type: "execution", timing: "day_1", players: ["A"] },
    ]).solveAll(),
  ).toHaveLength(0);
});

test("a timeline death contradicts a surviving Golem nominee, including the Recluse", async () => {
  expect(
    await build([nomination("B", false)], "Recluse", [
      { type: "nominationDeath", timing: "day_1", caller: "A", players: ["B"] },
    ]).solveAll(),
  ).toHaveLength(0);
});

test("a Golem nomination consumes the Fool's protection before a later execution", async () => {
  expect(
    await build([nomination("B", false)], "Fool", [{ type: "execution", timing: "day_2", players: ["B"] }]).solveAll(),
  ).toHaveLength(1);
  expect(
    await build([nomination("B", false)], "Fool", [
      { type: "survivedExecution", timing: "day_2", players: ["B"] },
    ]).solveAll(),
  ).toHaveLength(0);
});

test("evil players can bluff a Golem nomination without causing a death", async () => {
  for (const killed of [false, true]) {
    const doc = validatePuzzleDoc({
      players: ["A", "B", "C", "D", "E"],
      script: ["Golem", "Baron", "Chef", "Imp", "Soldier", "Saint"],
      setup: "none",
      claims: [nomination("B", killed)],
    });
    const game = buildFromDoc(doc, backend);
    (["Baron", "Chef", "Imp", "Soldier", "Saint"] as const).forEach((role, index) =>
      game.fixActual(doc.players[index]!, role),
    );
    expect(await game.solveAll()).toHaveLength(killed ? 0 : 1);
  }
});

test("Golem outcomes survive player renaming, redundant facts, and repeated reports", async () => {
  for (const killed of [true, false]) {
    const doc = validatePuzzleDoc({
      players: ["A", "B", "C", "D", "E"],
      script: ["Golem", "Chef", "Imp", "Soldier", "Saint"],
      setup: "none",
      claims: [nomination("B", killed), nomination("B", killed)],
    });
    const renamed = docReducer(docReducer(doc, { type: "renamePlayer", index: 0, name: "Zoe" }), {
      type: "renamePlayer",
      index: 1,
      name: "Yara",
    });
    const game = buildFromDoc(renamed, backend);
    doc.script.forEach((role, index) => game.fixActual(renamed.players[index]!, role));
    game.fixActual("Zoe", "Golem");
    expect(await game.solveAll()).toHaveLength(killed ? 1 : 0);
  }
});
