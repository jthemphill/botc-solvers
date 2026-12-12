import { describe, expect, test } from "bun:test";
import { claimSummary } from "./claimSummary";

describe("claimSummary", () => {
  test("summarizes Golem nominations and unknown outcomes", () => {
    const claim = { type: "Golem", name: "Ann", target: "Eve", timing: "day_3" } as const;
    expect(claimSummary(claim)).toBe("I nominated Eve on day 3.");
    expect(claimSummary({ ...claim, killed: true })).toBe("I nominated Eve on day 3 and they died.");
    expect(claimSummary({ ...claim, killed: false })).toBe("I nominated Eve on day 3 and nothing happened.");
    expect(claimSummary({ type: "Golem", name: "Ann" })).toBe("I am the Golem");
  });

  test("summarizes Professor actions with target and timing", () => {
    expect(claimSummary({ type: "Professor", name: "Ann", timing: "night_3", target: "Eve" })).toBe(
      "I chose to resurrect Eve on night 3.",
    );
    expect(claimSummary({ type: "Professor", name: "Ann" })).toBe("I did not use my ability.");
  });

  test("summarizes Slayer no-kill shots with target and timing", () => {
    expect(claimSummary({ type: "Slayer", name: "Adam", timing: "day_3", target: "Matthew", killed: false })).toBe(
      "I shot Matthew on day 3 and nothing happened.",
    );
  });

  test("summarizes timed Empath counts", () => {
    expect(
      claimSummary({
        type: "Empath",
        name: "Aoife",
        timing: "night_2",
        count: 1,
      }),
    ).toBe("N2: 1 evil neighbor");
  });

  test("summarizes every Fortune Teller check with timing", () => {
    expect(
      claimSummary({
        type: "FortuneTeller",
        name: "Olivia",
        checks: [
          { left: "Aoife", right: "Tim", yes: false, timing: "night_1" },
          { left: "Aoife", right: "Olivia", yes: false, timing: "night_2" },
        ],
      }),
    ).toBe("N1: Aoife + Tim -> no; N2: Aoife + Olivia -> no");
  });

  test("summarizes Prodigy checks", () => {
    expect(
      claimSummary({
        type: "Prodigy",
        name: "Matt",
        checks: [
          { chosen: "Dan", learned: "Tim", timing: "night_1" },
          { chosen: "Sarah", learned: "Dan", timing: "night_2" },
        ],
      }),
    ).toBe("I checked: N1: Dan -> Tim, N2: Sarah -> Dan.");
  });

  test("summarizes Exorcist and Princess claims", () => {
    expect(
      claimSummary({
        type: "Exorcist",
        name: "Matthew",
        choices: [
          { player: "Jasmine", timing: "night_2" },
          { player: "Aoife", timing: "night_3" },
        ],
      }),
    ).toBe("N2: chose Jasmine; N3: chose Aoife");
    expect(
      claimSummary({
        type: "Princess",
        name: "Jasmine",
        nominations: [{ player: "You", timing: "day_1" }],
      }),
    ).toBe("Nominated You on day 1");
  });

  test("summarizes Innkeeper choices", () => {
    expect(
      claimSummary({
        type: "Innkeeper",
        name: "Cara",
        choices: [
          { players: ["Ann", "Bob"], timing: "night_2" },
          { players: ["Drew", "Eve"], timing: "night_3" },
        ],
      }),
    ).toBe("N2: protected Ann and Bob; one drunk; N3: protected Drew and Eve; one drunk");
  });

  test("summarizes Bad Moon Rising actions and on-death choices", () => {
    expect(claimSummary({ type: "Assassin", name: "Ada", target: "Gia", timing: "night_2" })).toBe("N2: killed Gia");
    expect(
      claimSummary({
        type: "Godfather",
        name: "Cara",
        outsiderRoles: ["Moonchild", "Tinker"],
        choices: [{ player: "Gia", timing: "night_3" }],
      }),
    ).toBe("Known Outsiders: Moonchild and Tinker; N3: targeted Gia");
    expect(claimSummary({ type: "Grandmother", name: "Drew", grandchild: "Eve", role: "Chef" })).toBe(
      "Eve is the Chef",
    );
    expect(claimSummary({ type: "Moonchild", name: "Finn", chosen: "Gia", timing: "day_2" })).toBe("D2: chose Gia");
  });

  test("uses conjunctions for collective player lists", () => {
    expect(
      claimSummary({
        type: "Town Crier",
        name: "Ann",
        checks: [{ timing: "night_2", nominators: ["Bob", "Cara"], minionNominated: false }],
      }),
    ).toBe("Night 2: Bob and Cara -> no");
    expect(
      claimSummary({
        type: "Flowergirl",
        name: "Ann",
        votes: [{ timing: "night_2", voters: ["Bob", "Cara", "Drew"], demonVoted: true }],
      }),
    ).toBe("N2: Bob, Cara, and Drew voted -> yes");
  });

  test("uses consistent role-info wording for top-three claims", () => {
    expect(claimSummary({ type: "Investigator", name: "You", role: "Poisoner", among: ["A", "B"] })).toBe(
      "A or B is the Poisoner.",
    );
    expect(claimSummary({ type: "Washerwoman", name: "You", role: "Chef", among: ["A", "B"] })).toBe(
      "A or B is the Chef.",
    );
    expect(claimSummary({ type: "Librarian", name: "You", role: "Drunk", among: ["A", "B"] })).toBe(
      "A or B is the Drunk.",
    );
  });

  test("turns common Artist expressions into human-readable statements", () => {
    expect(
      claimSummary({
        type: "Artist",
        name: "Steph",
        info: [{ timing: "night_2", expression: "Aoife.role == `No Dashii`" }],
      }),
    ).toBe("I learned that Aoife is the No Dashii. (info for Night 2)");
    expect(
      claimSummary({
        type: "Artist",
        name: "Tom",
        info: [{ expression: "Jasmine.role == Poisoner or Fraser.role == Poisoner or Dan.role == Poisoner" }],
      }),
    ).toBe("I learned that Jasmine, Fraser, or Dan is the Poisoner.");
    expect(
      claimSummary({
        type: "Artist",
        name: "Tom",
        info: [{ expression: "Poisoner in {Jasmine, Fraser, Dan}.role" }],
      }),
    ).toBe("I learned that Jasmine, Fraser, or Dan is the Poisoner.");
    expect(
      claimSummary({
        type: "Artist",
        name: "Sarah",
        info: [{ expression: "Demon in {Tom, Matt}.type" }],
      }),
    ).toBe("I learned that Tom or Matt is a Demon.");
    expect(
      claimSummary({
        type: "Artist",
        name: "Adam",
        info: [{ expression: "some p : {Oscar, Hannah, Jasmine} | poisoned(p, day_1)" }],
      }),
    ).toBe("I learned that Oscar, Hannah, or Jasmine was poisoned on day 1.");
  });
});

test("Artist summaries preserve the distinction between starting and current characters", () => {
  expect(claimSummary({ type: "Artist", name: "A", info: [{ expression: "B.initial_role != Chef" }] })).toBe(
    "I learned that B did not start as the Chef.",
  );
  expect(claimSummary({ type: "Artist", name: "A", info: [{ expression: "B.role != Chef" }] })).toBe(
    "I learned that B is not the Chef.",
  );
});
