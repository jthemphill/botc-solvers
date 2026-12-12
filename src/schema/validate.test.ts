import { describe, expect, test } from "bun:test";
import { validatePuzzleDoc } from "./validate";

const baseDoc = {
  players: ["You"],
  script: ["Savant"],
};

describe("validatePuzzleDoc", () => {
  test("preserves Golem nomination fields and rejects invalid outcomes", () => {
    const claim = { type: "Golem", name: "A", target: "B", timing: "day_2", killed: false } as const;
    const doc = { players: ["A", "B"], script: ["Golem"], claims: [claim] };
    expect(validatePuzzleDoc(doc).claims).toEqual([claim]);
    expect(() => validatePuzzleDoc({ ...doc, claims: [{ ...claim, killed: "no" }] })).toThrow();
    expect(() => validatePuzzleDoc({ ...doc, claims: [{ ...claim, target: 2 }] })).toThrow();
  });

  test("accepts one statement per Savant claim", () => {
    const doc = validatePuzzleDoc({
      ...baseDoc,
      claims: [
        {
          type: "Savant",
          name: "You",
          timing: "day_1",
          statements: [{ options: ["true", "false"] }],
        },
      ],
    });

    expect(doc.claims[0]).toEqual({
      type: "Savant",
      name: "You",
      timing: "day_1",
      statements: [{ options: ["true", "false"] }],
    });
  });

  test("rejects multiple statements in one Savant claim", () => {
    expect(() =>
      validatePuzzleDoc({
        ...baseDoc,
        claims: [
          {
            type: "Savant",
            name: "You",
            timing: "day_1",
            statements: [{ options: ["true", "false"] }, { options: ["true", "false"] }],
          },
        ],
      }),
    ).toThrow("Savant claims must have exactly one statement");
  });

  test("rejects Knight claims with more than two players", () => {
    expect(() =>
      validatePuzzleDoc({
        ...baseDoc,
        players: ["You", "A", "B"],
        script: ["Knight"],
        claims: [{ type: "Knight", name: "You", noDemonAmong: ["You", "A", "B"] }],
      }),
    ).toThrow("Knight 'noDemonAmong' must have at most 2 players");
  });

  test("accepts Innkeeper nightly choices and rejects more than two players", () => {
    const doc = validatePuzzleDoc({
      ...baseDoc,
      players: ["You", "A", "B"],
      script: ["Innkeeper"],
      claims: [{ type: "Innkeeper", name: "You", choices: [{ players: ["A", "B"], timing: "night_2" }] }],
    });
    expect(doc.claims[0]).toEqual({
      type: "Innkeeper",
      name: "You",
      choices: [{ players: ["A", "B"], timing: "night_2" }],
    });

    expect(() =>
      validatePuzzleDoc({
        ...baseDoc,
        players: ["You", "A", "B", "C"],
        script: ["Innkeeper"],
        claims: [{ type: "Innkeeper", name: "You", choices: [{ players: ["A", "B", "C"], timing: "night_2" }] }],
      }),
    ).toThrow("Innkeeper choice must have at most 2 players");
  });

  test("accepts structured Bad Moon Rising actions and choices", () => {
    const claims = [
      { type: "Assassin", name: "You", target: "A", timing: "night_2" },
      { type: "Devil's Advocate", name: "A", choices: [{ player: "B", timing: "night_2" }] },
      {
        type: "Godfather",
        name: "B",
        outsiderRoles: ["Moonchild", "Tinker"],
        choices: [{ player: "A", timing: "night_3" }],
      },
      { type: "Grandmother", name: "A", grandchild: "B", role: "Chef" },
      { type: "Sailor", name: "B", choices: [{ player: "You", timing: "night_2" }] },
      { type: "Moonchild", name: "You", chosen: "A", timing: "day_2" },
    ] as const;
    const doc = validatePuzzleDoc({
      ...baseDoc,
      players: ["You", "A", "B"],
      script: ["Assassin", "Devil's Advocate", "Godfather", "Grandmother", "Sailor", "Moonchild", "Tinker", "Chef"],
      timeline: [{ type: "tinkerDeath", timing: "day_2", players: ["B"] }],
      claims,
    });

    expect(doc.claims).toEqual(claims);
    expect(doc.timeline).toEqual([{ type: "tinkerDeath", timing: "day_2", players: ["B"] }]);
  });

  test("accepts Artist custom info statements and constraints", () => {
    const doc = validatePuzzleDoc({
      ...baseDoc,
      players: ["You", "A"],
      script: ["Artist", "Imp"],
      constraints: [{ expression: "You.role != Imp" }],
      claims: [
        {
          type: "Artist",
          name: "You",
          info: [{ timing: "night_1", expression: "A.role == Imp" }],
        },
      ],
    });

    expect(doc.constraints).toEqual([{ expression: "You.role != Imp" }]);
    expect(doc.claims).toEqual([
      { type: "Artist", name: "You", info: [{ timing: "night_1", expression: "A.role == Imp" }] },
    ]);
  });

  test("accepts hidden-role knowledge on claims", () => {
    const doc = validatePuzzleDoc({
      ...baseDoc,
      script: ["Chef", "Widow", "Evil Twin"],
      claims: [
        {
          type: "Chef",
          name: "You",
          count: 0,
          alignment: "good",
          possibleActualRoles: ["Chef", "Drunk"],
          heardWidowCall: true,
          knownEvilTwin: "A",
        },
      ],
    });

    expect(doc.claims[0]).toEqual({
      type: "Chef",
      name: "You",
      count: 0,
      alignment: "good",
      possibleActualRoles: ["Chef", "Drunk"],
      heardWidowCall: true,
      knownEvilTwin: "A",
    });
  });

  test("rejects invalid claimed alignments", () => {
    expect(() =>
      validatePuzzleDoc({
        ...baseDoc,
        claims: [{ type: "Imp", name: "You", alignment: "neutral" }],
      }),
    ).toThrow('alignment must be "good" or "evil"');
  });

  test("accepts Prodigy checks", () => {
    const doc = validatePuzzleDoc({
      ...baseDoc,
      players: ["You", "A", "B"],
      script: ["Solar Prodigy", "Lunar Prodigy"],
      claims: [{ type: "Prodigy", name: "You", checks: [{ chosen: "A", learned: "B", timing: "night_1" }] }],
    });

    expect(doc.claims[0]).toEqual({
      type: "Prodigy",
      name: "You",
      checks: [{ chosen: "A", learned: "B", timing: "night_1" }],
    });
  });

  test("rejects custom info expressions on non-Artist claims", () => {
    expect(() =>
      validatePuzzleDoc({
        ...baseDoc,
        players: ["You", "A"],
        script: ["Savant", "Imp"],
        claims: [
          {
            type: "Savant",
            name: "You",
            info: [{ timing: "night_1", expression: "A.role == Imp" }],
            statements: [{ options: ["true", "false"] }],
          },
        ],
      }),
    ).toThrow("Only Artist claims may use custom info expressions");
  });

  test("accepts timeline events", () => {
    const doc = validatePuzzleDoc({
      ...baseDoc,
      players: ["You", "A"],
      script: ["Savant", "Imp"],
      timeline: [
        { timing: "day_1", type: "nominationDeath", players: ["You"] },
        { timing: "day_1", type: "witchCurse", players: ["A"] },
        { timing: "day_1", type: "slayerShot", players: ["You"] },
        { timing: "day_1", type: "execution", players: ["A"] },
        { timing: "day_1", type: "doomsayerDeath", players: ["A"], caller: "You" },
        { timing: "night_2", type: "nightDeath", players: ["You"] },
      ],
      claims: [{ type: "Savant", name: "You", statements: [{ options: ["true", "false"] }] }],
    });

    expect(doc.timeline).toEqual([
      { timing: "day_1", type: "nominationDeath", players: ["You"] },
      { timing: "day_1", type: "witchCurse", players: ["A"] },
      { timing: "day_1", type: "slayerShot", players: ["You"] },
      { timing: "day_1", type: "execution", players: ["A"] },
      { timing: "day_1", type: "doomsayerDeath", players: ["A"], caller: "You" },
      { timing: "night_2", type: "nightDeath", players: ["You"] },
    ]);
  });

  test("accepts top-level constraints", () => {
    const doc = validatePuzzleDoc({
      ...baseDoc,
      constraints: [{ expression: "#{p : players | p.role == Imp} == 1" }],
      claims: [],
    });

    expect(doc.constraints).toEqual([{ expression: "#{p : players | p.role == Imp} == 1" }]);
  });

  test("rejects legacy top-level role fields", () => {
    expect(() =>
      validatePuzzleDoc({
        ...baseDoc,
        fixedRoles: [{ name: "You", roles: ["Savant"] }],
        claims: [],
      }),
    ).toThrow("Unsupported legacy field 'fixedRoles'");

    expect(() =>
      validatePuzzleDoc({
        ...baseDoc,
        forbiddenRoles: [{ name: "You", roles: ["Imp"] }],
        claims: [],
      }),
    ).toThrow("Unsupported legacy field 'forbiddenRoles'");
  });

  test("rejects legacy claim role extras", () => {
    expect(() =>
      validatePuzzleDoc({
        ...baseDoc,
        script: ["Savant", "Drunk"],
        claims: [
          {
            type: "Savant",
            name: "You",
            statements: [{ options: ["true", "false"] }],
            extraPossibleActualRoles: ["Drunk"],
          },
        ],
      }),
    ).toThrow("Unsupported legacy field 'extraPossibleActualRoles'");
  });

  test("rejects legacy Gambler survival outcomes", () => {
    expect(() =>
      validatePuzzleDoc({
        ...baseDoc,
        script: ["Gambler", "Chef"],
        claims: [
          {
            type: "Gambler",
            name: "You",
            guesses: [{ player: "A", role: "Chef", timing: "night_2", survived: true }],
          },
        ],
      }),
    ).toThrow("Unsupported legacy field 'survived'");
  });

  test("rejects unknown timeline event types", () => {
    expect(() =>
      validatePuzzleDoc({
        ...baseDoc,
        timeline: [{ timing: "day_1", type: "death", players: ["You"] }],
        claims: [],
      }),
    ).toThrow(
      'Timeline event type must be "nominationDeath", "witchCurse", "slayerShot", "execution", "nightDeath", "tinkerDeath", "doomsayerDeath", "survivedExecution"',
    );
  });

  test("accepts standard role info fields", () => {
    const doc = validatePuzzleDoc({
      ...baseDoc,
      players: ["You", "A", "B"],
      script: ["Chambermaid", "Clockmaker", "Courtier", "Klutz", "Mathematician", "Oracle", "Sage", "Snake Charmer"],
      claims: [
        { type: "Chambermaid", name: "You", checks: [{ left: "A", right: "B", timing: "night_1", count: 1 }] },
        { type: "Clockmaker", name: "You", distance: 3 },
        { type: "Courtier", name: "You", timing: "night_1", role: "Vortox", drunkTimings: ["night_1"] },
        { type: "Klutz", name: "You", timing: "night_2", chosen: "A" },
        { type: "Mathematician", name: "You", malfunctions: [{ timing: "night_1", count: 1 }] },
        { type: "Oracle", name: "You", timing: "night_2", count: 1 },
        { type: "Sage", name: "You", demonAmong: ["A", "B"] },
        { type: "Snake Charmer", name: "You", checks: [{ player: "A", demon: false, timing: "night_1" }] },
      ],
    });

    expect(doc.claims).toEqual([
      { type: "Chambermaid", name: "You", checks: [{ left: "A", right: "B", timing: "night_1", count: 1 }] },
      { type: "Clockmaker", name: "You", distance: 3 },
      { type: "Courtier", name: "You", timing: "night_1", role: "Vortox", drunkTimings: ["night_1"] },
      { type: "Klutz", name: "You", timing: "night_2", chosen: "A" },
      { type: "Mathematician", name: "You", malfunctions: [{ timing: "night_1", count: 1 }] },
      { type: "Oracle", name: "You", timing: "night_2", count: 1 },
      { type: "Sage", name: "You", demonAmong: ["A", "B"] },
      { type: "Snake Charmer", name: "You", checks: [{ player: "A", demon: false, timing: "night_1" }] },
    ]);
  });
});

test("preserves role timing and sources and accepts title strings that resemble timings", () => {
  const doc = validatePuzzleDoc({
    title: "night_0",
    players: ["A"],
    script: ["Chef"],
    claims: [{ type: "Chef", name: "A", timing: "night_2", roleTiming: "day_1", source: "setup record" }],
    constraints: [{ expression: "A.initial_role == Chef", source: "setup record", kind: "fact" }],
  });
  expect(doc.claims[0]?.roleTiming).toBe("day_1");
  expect(doc.constraints?.[0]?.source).toBe("setup record");
  expect(() => validatePuzzleDoc({ ...doc, claims: [{ type: "Chef", name: "A", timing: "night_0" }] })).toThrow(
    "positive",
  );
});

test("drops fields that the schema does not have", () => {
  const doc = validatePuzzleDoc({
    players: ["A", "B"],
    script: ["Slayer", "Legionary", "Artist"],
    claims: [
      { type: "Slayer", name: "A", target: "B", killed: true, gameContinued: true },
      { type: "Legionary", name: "A", counts: [{ count: 1, alivePlayers: ["A", "B"] }] },
      { type: "Artist", name: "A", info: [{ role: "Artist", expression: "true" }] },
    ],
  });
  expect(JSON.parse(JSON.stringify(doc.claims))).toEqual([
    { type: "Slayer", name: "A", target: "B", killed: true },
    { type: "Legionary", name: "A", counts: [{ count: 1 }] },
    { type: "Artist", name: "A", info: [{ expression: "true" }] },
  ]);
});

test("accepts only the characters of the character table", () => {
  const doc = { players: ["A"], script: ["Chef"], claims: [] };
  expect(validatePuzzleDoc(doc).script).toEqual(["Chef"]);
  expect(() => validatePuzzleDoc({ ...doc, script: ["Cook"] })).toThrow("Unknown character 'Cook' at $.script[0]");
  expect(() => validatePuzzleDoc({ ...doc, claims: [{ type: "Undertaker", name: "A", role: "Cook" }] })).toThrow(
    "Unknown character 'Cook' at $.claims[0].role",
  );
  // An old editor wrote an empty string for a role that the user did not select.
  const unselected = validatePuzzleDoc({ ...doc, claims: [{ type: "Undertaker", name: "A", role: "" }] });
  expect(JSON.parse(JSON.stringify(unselected.claims))).toEqual([{ type: "Undertaker", name: "A" }]);
});

test("rejects a timing that is not a positive night or day in lists and in timeline events", () => {
  const doc = { players: ["A"], script: ["Courtier"], claims: [] };
  const courtier = { type: "Courtier", name: "A", role: "Courtier" };
  expect(validatePuzzleDoc({ ...doc, claims: [{ ...courtier, drunkTimings: ["night_2"] }] }).claims).toHaveLength(1);
  expect(() => validatePuzzleDoc({ ...doc, claims: [{ ...courtier, drunkTimings: ["soon"] }] })).toThrow(
    "Expected a positive night or day at $.claims[0].drunkTimings[0]",
  );
  expect(() =>
    validatePuzzleDoc({ ...doc, timeline: [{ timing: "day_0", type: "execution", players: ["A"] }] }),
  ).toThrow("Expected a positive night or day at $.timeline[0].timing");
});
