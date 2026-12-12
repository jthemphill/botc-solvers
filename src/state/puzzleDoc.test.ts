import { describe, expect, test } from "bun:test";
import type { PuzzleDoc } from "../schema/puzzleDoc";
import type { SerializableWorld } from "../worker/protocol";
import { docReducer as reducer, reducer as puzzleReducer, puzzleState } from "./puzzleDoc";

describe("puzzle document reducer", () => {
  test("Golem nominations maintain deaths through edits, renames, and removal", () => {
    const doc: PuzzleDoc = { players: ["A", "B", "C"], script: ["Golem"], claims: [] };
    const claim = { type: "Golem", name: "A", target: "B", timing: "day_1", killed: true } as const;
    const added = reducer(doc, { type: "addClaim", claim });
    expect(added.timeline).toEqual([{ type: "nominationDeath", timing: "day_1", caller: "A", players: ["B"] }]);
    const renamed = reducer(added, { type: "renamePlayer", index: 1, name: "Bea" });
    expect(renamed.claims).toEqual([{ ...claim, target: "Bea" }]);
    expect(renamed.timeline?.[0]?.players).toEqual(["Bea"]);
    const changed = reducer(renamed, {
      type: "updateClaim",
      index: 0,
      claim: { ...claim, target: "C", timing: "day_2" },
    });
    expect(changed.timeline).toEqual([{ type: "nominationDeath", timing: "day_2", caller: "A", players: ["C"] }]);
    const survived = reducer(changed, { type: "updateClaim", index: 0, claim: { ...claim, killed: false } });
    expect(survived.timeline).toBeUndefined();
    const duplicate = reducer(added, { type: "addClaim", claim });
    expect(reducer(duplicate, { type: "removeClaim", index: 0 }).timeline).toEqual(added.timeline);
    expect(reducer(added, { type: "removeClaim", index: 0 }).timeline).toBeUndefined();
  });

  test("loading Golem claims shares nomination details with the timeline", () => {
    const doc: PuzzleDoc = {
      players: ["A", "B"],
      script: ["Golem"],
      claims: [{ type: "Golem", name: "A" }],
      timeline: [{ type: "nominationDeath", timing: "day_3", caller: "A", players: ["B"] }],
    };
    const loaded = reducer(doc, { type: "load", doc });
    expect(loaded.claims).toEqual([{ type: "Golem", name: "A", target: "B", timing: "day_3", killed: true }]);
    expect(loaded.timeline).toEqual(doc.timeline);
    expect(reducer(doc, { type: "load", doc: { ...loaded, timeline: undefined } })).toEqual(loaded);
    expect(reducer(doc, { type: "load", doc: loaded })).toEqual(loaded);
  });

  test("claim roles are added to the protected script", () => {
    const doc: PuzzleDoc = {
      players: ["A", "B", "C"],
      script: [],
      claims: [],
    };

    const withClaim = reducer(doc, {
      type: "addClaim",
      claim: { type: "Investigator", name: "A", role: "Poisoner", among: ["B", "C"] },
    });
    const withCourtier = reducer(doc, {
      type: "addClaim",
      claim: { type: "Courtier", name: "A", role: "Vortox", drunkTimings: ["night_1"] },
    });

    expect(withClaim.script).toContain("Investigator");
    expect(withClaim.script).toContain("Poisoner");
    expect(withCourtier.script).toContain("Courtier");
    expect(withCourtier.script).toContain("Vortox");
  });

  test("setScript cannot remove roles referenced by claims or role constraints", () => {
    const doc: PuzzleDoc = {
      players: ["A", "B", "C"],
      script: ["Imp", "Juggler", "Savant"],
      constraints: [{ expression: "A.role == Savant" }, { expression: "C.role != Vortox" }],
      claims: [
        { type: "Juggler", name: "B", possibleActualRoles: ["Juggler", "Drunk"], guesses: { A: "Imp" } },
        { type: "Recluse", name: "C", timing: "night_1" },
        { type: "Imp", name: "C", timing: "night_2", alignment: "good" },
      ],
    };

    const next = reducer(doc, { type: "setScript", script: ["Drunk"] });

    expect(next.script).toEqual(["Drunk", "Juggler", "Imp", "Recluse", "Savant", "Vortox"]);
  });

  test("savant DSL role identifiers protect matching script roles", () => {
    const doc: PuzzleDoc = {
      players: ["A", "B"],
      script: [],
      claims: [
        {
          type: "Savant",
          name: "A",
          statements: [{ options: ["some p: players | p.role == ScarletWoman", "B.role == `No Dashii`"] }],
        },
      ],
    };

    const loaded = reducer(doc, { type: "load", doc });

    expect(loaded.script).toContain("Savant");
    expect(loaded.script).toContain("Scarlet Woman");
    expect(loaded.script).toContain("No Dashii");
  });

  test("savant DSL function names do not protect matching role names", () => {
    const doc: PuzzleDoc = {
      players: ["A", "B"],
      script: [],
      claims: [
        {
          type: "Savant",
          name: "A",
          statements: [{ options: ["chef(1)", "B.role == Empath"] }],
        },
      ],
    };

    const loaded = reducer(doc, { type: "load", doc });

    expect(loaded.script).not.toContain("Chef");
    expect(loaded.script).toContain("Empath");
  });

  test("custom info DSL role identifiers protect matching script roles", () => {
    const doc: PuzzleDoc = {
      players: ["A", "B"],
      script: [],
      claims: [
        {
          type: "Artist",
          name: "A",
          info: [{ timing: "night_1", expression: "B.role == `No Dashii`" }],
        },
      ],
    };

    const loaded = reducer(doc, { type: "load", doc });

    expect(loaded.script).toContain("Artist");
    expect(loaded.script).toContain("No Dashii");
  });

  test("load sorts timeline events", () => {
    const doc: PuzzleDoc = {
      players: ["A", "B", "C"],
      script: [],
      timeline: [
        { timing: "night_2", type: "nightDeath", players: ["B"] },
        { timing: "day_1", type: "execution", players: ["A"] },
        { timing: "night_1", type: "nightDeath", players: ["C"] },
      ],
      claims: [],
    };

    const loaded = reducer(doc, { type: "load", doc });

    expect(loaded.timeline).toEqual([
      { timing: "night_1", type: "nightDeath", players: ["C"] },
      { timing: "day_1", type: "execution", players: ["A"] },
      { timing: "night_2", type: "nightDeath", players: ["B"] },
    ]);
  });

  test("load preserves an explicit night with no deaths", () => {
    const input: PuzzleDoc = {
      players: ["A", "B"],
      script: ["Chef", "Imp"],
      claims: [],
      timeline: [{ timing: "night_2", type: "nightDeath", players: [] }],
    };
    const doc = reducer(input, {
      type: "load",
      doc: input,
    });

    expect(doc.timeline).toEqual([{ timing: "night_2", type: "nightDeath", players: [] }]);
  });

  test("Fortune Teller checks stay in one claim", () => {
    const doc: PuzzleDoc = {
      players: ["A", "B", "C"],
      script: [],
      claims: [
        {
          type: "FortuneTeller",
          name: "A",
          checks: [
            { left: "B", right: "C", yes: true, timing: "night_1" },
            { left: "A", right: "B", yes: false, timing: "night_2" },
          ],
        },
      ],
    };

    const loaded = reducer(doc, { type: "load", doc });

    // The editor shows the checks of one claim as a list, so a load keeps them together.
    expect(loaded.claims).toEqual(doc.claims);
  });

  test("Snake Charmer checks stay in one claim", () => {
    const doc: PuzzleDoc = {
      players: ["A", "B", "C"],
      script: [],
      claims: [
        {
          type: "Snake Charmer",
          name: "A",
          checks: [
            { player: "B", demon: false, timing: "night_1" },
            { player: "C", demon: true, timing: "night_2" },
          ],
        },
      ],
    };

    const loaded = reducer(doc, { type: "load", doc });

    // The editor shows the checks of one claim as a list, so a load keeps them together.
    expect(loaded.claims).toEqual(doc.claims);
  });

  test("setPlayerCount removes affected player references", () => {
    const doc: PuzzleDoc = {
      players: ["A", "B", "C"],
      script: ["Investigator"],
      timeline: [
        { timing: "day_1", type: "execution", players: ["B"] },
        { timing: "day_1", type: "doomsayerDeath", players: ["B"], caller: "C" },
        { timing: "night_2", type: "nightDeath", players: ["C"], caller: "C" },
      ],
      claims: [{ type: "Investigator", name: "A", among: ["B", "C"] }],
    };

    const next = reducer(doc, { type: "setPlayerCount", count: 2 });

    expect(next.players).toEqual(["A", "B"]);
    expect(next.timeline).toEqual([
      { timing: "day_1", type: "execution", players: ["B"] },
      { timing: "day_1", type: "doomsayerDeath", players: ["B"], caller: undefined },
    ]);
    expect(next.claims).toEqual([{ type: "Investigator", name: "A", among: ["B"] }]);
  });

  test("renamePlayer updates timeline references", () => {
    const doc: PuzzleDoc = {
      players: ["A", "B", "C"],
      script: [],
      timeline: [
        { timing: "day_1", type: "doomsayerDeath", players: ["B"], caller: "C" },
        { timing: "day_1", type: "doomsayerDeath", players: ["C"], caller: "B" },
      ],
      claims: [{ type: "Chambermaid", name: "A", checks: [{ left: "B", right: "C", count: 1 }] }],
    };

    const next = reducer(doc, { type: "renamePlayer", index: 1, name: "Bea" });

    expect(next.players).toEqual(["A", "Bea", "C"]);
    expect(next.timeline).toEqual([
      { timing: "day_1", type: "doomsayerDeath", players: ["Bea"], caller: "C" },
      { timing: "day_1", type: "doomsayerDeath", players: ["C"], caller: "Bea" },
    ]);
    expect(next.claims).toEqual([{ type: "Chambermaid", name: "A", checks: [{ left: "Bea", right: "C", count: 1 }] }]);
  });

  test("player edits update Innkeeper choices", () => {
    const doc: PuzzleDoc = {
      players: ["A", "B", "C"],
      script: ["Innkeeper"],
      claims: [{ type: "Innkeeper", name: "A", choices: [{ players: ["B", "C"], timing: "night_2" }] }],
    };

    const renamed = reducer(doc, { type: "renamePlayer", index: 1, name: "Bea" });
    expect(renamed.claims).toEqual([
      { type: "Innkeeper", name: "A", choices: [{ players: ["Bea", "C"], timing: "night_2" }] },
    ]);

    const removed = reducer(renamed, { type: "setPlayerCount", count: 2 });
    expect(removed.claims).toEqual([
      { type: "Innkeeper", name: "A", choices: [{ players: ["Bea"], timing: "night_2" }] },
    ]);
  });

  test("player edits update structured Bad Moon Rising targets", () => {
    const doc: PuzzleDoc = {
      players: ["A", "B", "C"],
      script: ["Assassin", "Devil's Advocate", "Godfather", "Grandmother", "Sailor", "Moonchild"],
      claims: [
        { type: "Assassin", name: "A", target: "B", timing: "night_2" },
        { type: "Devil's Advocate", name: "A", choices: [{ player: "B", timing: "night_2" }] },
        { type: "Godfather", name: "A", choices: [{ player: "B", timing: "night_2" }] },
        { type: "Grandmother", name: "A", grandchild: "B", role: "Chef" },
        { type: "Sailor", name: "A", choices: [{ player: "B", timing: "night_2" }] },
        { type: "Moonchild", name: "A", chosen: "B", timing: "day_2" },
      ],
    };

    const renamed = reducer(doc, { type: "renamePlayer", index: 1, name: "Bea" });
    expect(renamed.claims).toEqual([
      { type: "Assassin", name: "A", target: "Bea", timing: "night_2" },
      { type: "Devil's Advocate", name: "A", choices: [{ player: "Bea", timing: "night_2" }] },
      { type: "Godfather", name: "A", choices: [{ player: "Bea", timing: "night_2" }] },
      { type: "Grandmother", name: "A", grandchild: "Bea", role: "Chef" },
      { type: "Sailor", name: "A", choices: [{ player: "Bea", timing: "night_2" }] },
      { type: "Moonchild", name: "A", chosen: "Bea", timing: "day_2" },
    ]);
  });

  test("renamePlayer updates Slayer targets", () => {
    const doc: PuzzleDoc = {
      players: ["A", "B"],
      script: ["Slayer"],
      claims: [{ type: "Slayer", name: "A", timing: "day_1", target: "B", killed: false }],
    };

    const next = reducer(doc, { type: "renamePlayer", index: 1, name: "Bea" });

    expect(next.claims).toEqual([{ type: "Slayer", name: "A", timing: "day_1", target: "Bea", killed: false }]);
  });

  test("renamePlayer updates Professor targets", () => {
    const doc: PuzzleDoc = {
      players: ["A", "B"],
      script: ["Professor"],
      claims: [{ type: "Professor", name: "A", timing: "night_2", target: "B" }],
    };

    const next = reducer(doc, { type: "renamePlayer", index: 1, name: "Bea" });

    expect(next.claims).toEqual([{ type: "Professor", name: "A", timing: "night_2", target: "Bea" }]);
  });

  test("removePlayer removes empty timeline events", () => {
    const doc: PuzzleDoc = {
      players: ["A", "B"],
      script: [],
      timeline: [{ timing: "night_2", type: "nightDeath", players: ["B"] }],
      claims: [],
    };

    const next = reducer(doc, { type: "removePlayer", index: 1 });

    expect(next.players).toEqual(["A"]);
    expect(next.timeline).toEqual([]);
  });

  test("setTimeline records manual deaths and executions", () => {
    const doc: PuzzleDoc = {
      players: ["A", "B", "C"],
      script: [],
      claims: [],
    };

    const next = reducer(doc, {
      type: "setTimeline",
      timeline: [
        { timing: "day_1", type: "execution", players: ["A"] },
        { timing: "night_2", type: "nightDeath", players: ["B", "C"] },
      ],
    });

    expect(next.timeline).toEqual([
      { timing: "day_1", type: "execution", players: ["A"] },
      { timing: "night_2", type: "nightDeath", players: ["B", "C"] },
    ]);
  });

  test("setTimeline sorts modified events by timing", () => {
    const doc: PuzzleDoc = {
      players: ["A", "B", "C", "D"],
      script: [],
      claims: [],
    };

    const next = reducer(doc, {
      type: "setTimeline",
      timeline: [
        { timing: "night_2", type: "nightDeath", players: ["B"] },
        { timing: "day_1", type: "execution", players: ["A"] },
        { timing: "day_1", type: "doomsayerDeath", players: ["C"], caller: "D" },
        { timing: "night_1", type: "nightDeath", players: ["D"] },
      ],
    });

    expect(next.timeline).toEqual([
      { timing: "night_1", type: "nightDeath", players: ["D"] },
      { timing: "day_1", type: "execution", players: ["A"] },
      { timing: "day_1", type: "doomsayerDeath", players: ["C"], caller: "D" },
      { timing: "night_2", type: "nightDeath", players: ["B"] },
    ]);
  });

  test("setTimeline normalizes invalid and empty events", () => {
    const doc: PuzzleDoc = {
      players: ["A", "B", "C"],
      script: [],
      claims: [],
    };

    const next = reducer(doc, {
      type: "setTimeline",
      timeline: [
        { timing: "day_1", type: "execution", players: ["A", "B"] },
        { timing: "night_2", type: "nightDeath", players: ["B", "Z", "B"] },
        { timing: "day_2", type: "execution", players: ["Z"] },
      ],
    });

    expect(next.timeline).toEqual([
      { timing: "day_1", type: "execution", players: ["A"] },
      { timing: "night_2", type: "nightDeath", players: ["B"] },
    ]);

    const cleared = reducer(next, { type: "setTimeline", timeline: [] });
    expect(cleared.timeline).toBeUndefined();
  });

  test("killed Slayer claims maintain a matching timeline event", () => {
    const doc: PuzzleDoc = {
      players: ["A", "B", "C"],
      script: ["Slayer"],
      claims: [],
    };

    const withKill = reducer(doc, {
      type: "addClaim",
      claim: { type: "Slayer", name: "A", timing: "day_1", target: "B", killed: true },
    });

    expect(withKill.claims).toEqual([{ type: "Slayer", name: "A", timing: "day_1", target: "B", killed: true }]);
    expect(withKill.timeline).toEqual([{ timing: "day_1", type: "slayerShot", players: ["B"] }]);

    const withChangedKill = reducer(withKill, {
      type: "updateClaim",
      index: 0,
      claim: { type: "Slayer", name: "A", timing: "day_2", target: "C", killed: true },
    });

    expect(withChangedKill.timeline).toEqual([{ timing: "day_2", type: "slayerShot", players: ["C"] }]);

    const withNoKill = reducer(withChangedKill, {
      type: "updateClaim",
      index: 0,
      claim: { type: "Slayer", name: "A", timing: "day_2", target: "C", killed: false },
    });

    expect(withNoKill.timeline).toBeUndefined();
  });

  test("movePlayerTo reorders players without changing claims", () => {
    const doc: PuzzleDoc = {
      players: ["A", "B", "C", "D"],
      script: ["Investigator"],
      claims: [{ type: "Investigator", name: "A", among: ["B", "C"] }],
    };

    const next = reducer(doc, { type: "movePlayerTo", fromIndex: 0, toIndex: 2 });

    expect(next.players).toEqual(["B", "C", "A", "D"]);
    expect(next.claims).toEqual(doc.claims);
  });

  test("solve action stores current results and ignores stale completions", () => {
    const doc: PuzzleDoc = {
      title: "First",
      players: ["A"],
      script: ["Imp"],
      claims: [],
    };
    const nextDoc: PuzzleDoc = {
      ...doc,
      title: "Second",
      players: ["B"],
    };
    const worlds: readonly SerializableWorld[] = [
      {
        actual: new Map([["A", "Imp"]]),
        apparent: new Map([["A", "Imp"]]),
        drunk: new Set(),
        trace: { initial: { A: "Imp" }, transitions: [], snapshots: [] },
        actions: [],
      },
    ];

    const summary = {
      status: "sat",
      complete: true,
      stopped: "exhausted",
      projection: "initialCharacters",
      buildMs: 0,
      metrics: { variables: 0, clauses: 1, backendCalls: 1, finalizeMs: 0, solveMs: 0 },
    } as const;
    const solving = puzzleReducer(puzzleState(doc), { type: "solve", doc, solver: { phase: "running" } });
    const done = { type: "solve", doc, solver: { phase: "done", worlds, summary } } as const;
    const solved = puzzleReducer(solving, done);
    expect(puzzleReducer(solved, done)).toBe(solved);

    expect(solved.solver).toEqual({ phase: "done", worlds, summary });

    const loaded = puzzleReducer(solving, { type: "load", doc: nextDoc });
    const staleCompletion = puzzleReducer(loaded, done);

    expect(staleCompletion.doc.title).toBe("Second");
    expect(staleCompletion).toBe(loaded);
    expect(staleCompletion.solver.phase).toBe("waiting");
  });
});
