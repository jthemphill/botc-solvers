import type { Fields } from "./claimField";

const timing = { kind: "timing", label: "Timing" } as const;
const actionTiming = { kind: "timing", label: "Action timing", fallback: "night_2", empty: "night_2" } as const;
const choiceTiming = { kind: "timing", label: "Choice timing", empty: "night_1" } as const;
const dayTiming = { ...timing, fallback: "day_1", empty: "day_1" } as const;
const nextNight = { ...timing, required: true, next: 1 } as const;
const yesNo = ["yes", "no"] as const;
const alignment = { kind: "enum", label: "Claimed alignment", options: ["good", "evil"] } as const;
const count = { kind: "number", label: "Count", empty: 0 } as const;
const among = { kind: "players", label: "Among", max: 2, required: true } as const;
const chosen = { kind: "player", label: "Chosen player" } as const;
const died = { kind: "boolean", label: "Target died", options: yesNo } as const;
const player = (label: string) => ({ kind: "player", label, required: true }) as const;
const number = (label: string) => ({ kind: "number", label, min: 0, required: true }) as const;
const flag = (label: string) => ({ kind: "boolean", label, required: true }) as const;
const pair = { left: player("Left"), right: player("Right") };
const chosenRole = { kind: "role", label: "Chosen role" } as const;

function rows<const F extends Fields>(item: string, fields: F) {
  return { kind: "rows", item, fields } as const;
}

function checks<const F extends Fields>(fields: F) {
  return { ...rows("check", fields), required: true } as const;
}

function choices<const F extends Fields>(fields: F) {
  return { ...rows("choice", fields), empty: [] } as const;
}

function nightlyChoices(label: string) {
  return choices({ timing: { kind: "timing", label: "Choice timing", next: 1 }, player: player(label) });
}

export const SHARED_FIELDS = {
  name: { kind: "player", required: true },
  timing: { kind: "timing" },
  nightwatchmanPings: {
    ...rows("Nightwatchman signal", {
      player: player("Learned Nightwatchman"),
      timing: { kind: "timing", label: "Signal timing", required: true, empty: "night_1" },
    }),
    add: "received Nightwatchman signal",
  },
  source: { kind: "text", label: "Source", aria: "Claim source" },
  roleTiming: { kind: "timing", label: "Character claim refers to", blank: "Starting character" },
  alignment,
  possibleActualRoles: { kind: "roles", label: "Possible actual roles" },
  heardWidowCall: { kind: "boolean", label: "Heard the Widow's call" },
  knownEvilTwin: { kind: "player", label: "Known Evil Twin" },
} as const satisfies Fields;

export const BARE_FIELDS = { timing } as const;

/** The document type, validator, and editor use the same fields. */
export const CLAIM_SPECS = {
  Assassin: { target: { kind: "player", label: "Kill target" }, timing: actionTiming },
  Acrobat: {
    choices: choices({
      timing: { kind: "timing", label: "Choice timing" },
      player: player("Chosen player"),
      died: flag("Died"),
    }),
  },
  Artist: {
    timing,
    info: {
      ...rows("info", {
        timing: { ...timing, inherit: true, empty: "night_1" },
        expression: { kind: "expression", label: "Expression" },
      }),
      label: "Info",
    },
  },
  Investigator: {
    role: { kind: "role", label: "Minion role", aria: "Investigator minion role", only: "minion" },
    among,
    timing,
  },
  Librarian: {
    role: { kind: "role", label: "Role", aria: "Librarian outsider role", only: "outsider" },
    among: { kind: "players", label: "Among", max: 2 },
    timing,
  },
  Washerwoman: {
    role: { kind: "role", label: "Role", aria: "Washerwoman townsfolk role", only: "townsfolk" },
    among,
    timing,
  },
  Chef: { count, timing },
  Chambermaid: { checks: { ...rows("check", { ...pair, count: number("Count"), timing }), empty: [] } },
  Empath: { count, timing },
  Exorcist: {
    choices: choices({
      timing: { kind: "timing", label: "Choice timing", fallback: "night_2" },
      player: player("Chosen player"),
    }),
  },
  "Devil's Advocate": { choices: nightlyChoices("Protected player") },
  Godfather: {
    outsiderRoles: { kind: "roles", label: "Known Outsiders", aria: "Godfather known Outsiders", empty: [] },
    choices: nightlyChoices("Revenge target"),
  },
  Grandmother: {
    grandchild: { kind: "player", label: "Grandchild", notSelf: true },
    role: { kind: "role", label: "Grandchild role" },
    timing: { kind: "timing", empty: "night_1" },
  },
  Innkeeper: {
    choices: choices({
      timing: { kind: "timing", label: "Choice timing", fallback: "night_2", next: 2 },
      players: {
        ...among,
        label: "Protected players",
        notSelf: true,
        tooMany: "Innkeeper choice must have at most 2 players",
      },
    }),
  },
  Flowergirl: {
    votes: {
      ...rows("vote", {
        timing: { kind: "timing", label: "Vote timing", required: true, empty: "day_1" },
        voters: { kind: "players", label: "Voters", required: true },
        demonVoted: { ...flag("Demon voted"), options: yesNo },
      }),
      empty: [],
    },
  },
  FortuneTeller: { checks: checks({ ...pair, yes: flag("Saw demon"), timing }) },
  Undertaker: {
    player: { kind: "player", label: "Executed player" },
    role: { kind: "role", label: "Role learned", aria: "Undertaker learned role" },
    timing: { ...timing, fallback: "night_2" },
  },
  Legionary: { counts: { ...rows("count", { count: number("Living evil"), timing }), empty: [] } },
  Noble: {
    oneEvilAmong: { kind: "players", label: "One evil among", max: 3, empty: [] },
    among: { kind: "players" },
    evilCount: { kind: "number" },
  },
  Oracle: { count: { kind: "number", label: "Dead evil count", min: 0 }, timing },
  Professor: { target: { kind: "player", label: "Resurrection target" }, timing: actionTiming },
  Sailor: { choices: nightlyChoices("Drinking partner") },
  Steward: { goodPlayer: { kind: "player", label: "Good player" } },
  Knight: {
    noDemonAmong: { ...among, label: "No demon among", tooMany: "Knight 'noDemonAmong' must have at most 2 players" },
  },
  Gambler: {
    guesses: {
      ...rows("guess", {
        player: player("Player"),
        role: { kind: "role", label: "Role", aria: "Gambler guessed role", required: true },
        timing,
      }),
      empty: [],
    },
  },
  Gossip: {
    statements: {
      ...rows("statement", {
        timing: { ...timing, fallback: "day_1" },
        expression: { kind: "expression", label: "Statement", required: true },
      }),
      empty: [],
    },
  },
  Philosopher: {
    role: { ...chosenRole, aria: "Philosopher chosen role" },
    timing: choiceTiming,
    gained: { kind: "gained" },
  },
  Princess: {
    nominations: {
      ...rows("nomination", {
        timing: { ...dayTiming, label: "Nomination timing" },
        player: player("Nominated player"),
      }),
      empty: [],
    },
  },
  Prodigy: {
    checks: checks({
      timing: { kind: "timing", label: "Check timing" },
      chosen: player("Chosen player"),
      learned: player("Learned player"),
    }),
  },
  Puzzlemaster: {
    guesses: rows("guess", {
      timing: { kind: "timing", label: "Guess timing", empty: "day_1" },
      player: player("Guessed drunk"),
      learnedDemon: player("Learned Demon"),
    }),
    timing,
  },
  Seamstress: {
    among: { kind: "pair", label: "Left", second: "Right", required: true },
    aligned: { kind: "boolean", label: "Same alignment", options: ["same", "different"] },
    timing,
  },
  Juggler: {
    correctCount: { kind: "number", label: "Correct count" },
    guesses: { kind: "guesses", label: "Guesses", required: true },
    timing: { ...timing, fallback: "night_2" },
  },
  Dreamer: {
    player: { kind: "player", label: "Player checked" },
    roles: { kind: "roles", label: "Possible roles", aria: "Dreamer possible roles", max: 2, required: true },
    timing,
  },
  Shugenja: {
    evilDirection: {
      kind: "enum",
      label: "Evil direction",
      options: ["clockwise", "anticlockwise"],
      empty: "clockwise",
    },
    timing,
  },
  Clockmaker: { distance: { kind: "number", label: "Demon-minion distance", min: 1 }, timing },
  Courtier: {
    role: { ...chosenRole, aria: "Courtier chosen role" },
    timing: choiceTiming,
    drunkTimings: { kind: "timings", label: "Drunk timing", item: "timing", empty: ["night_1"] },
  },
  Mathematician: { malfunctions: rows("count", { timing: nextNight, count: number("Malfunctions") }) },
  "Town Crier": {
    checks: checks({
      timing: { ...nextNight, next: 2 },
      nominators: { kind: "players", label: "Nominators", required: true },
      minionNominated: flag("Minion nominated"),
    }),
  },
  Ravenkeeper: {
    player: { kind: "player", label: "Player seen" },
    role: { kind: "role", label: "Role seen", aria: "Ravenkeeper seen role" },
    timing: { ...actionTiming, label: "Timing" },
  },
  Sage: { demonAmong: { kind: "players", label: "Demon among", max: 2, empty: [] }, timing },
  Golem: {
    target: { kind: "player", label: "Nominated player" },
    timing: { kind: "timing", label: "Nomination timing", fallback: "day_1" },
    killed: died,
  },
  Slayer: {
    target: { kind: "player", label: "Shot player" },
    timing: { ...dayTiming, label: "Shot timing" },
    killed: { ...died, empty: false },
  },
  "Snake Charmer": {
    checks: checks({
      player: player("Checked player"),
      demon: { ...flag("Is Demon"), options: yesNo },
      timing: nextNight,
    }),
  },
  VillageIdiot: {
    checks: checks({
      timing,
      player: player("Checked player"),
      good: { ...flag("Registers as"), options: ["Good", "Evil"], tiles: true, empty: true },
    }),
  },
  Klutz: { chosen, timing: { ...timing, fallback: "day_1" } },
  Virgin: {
    nominator: { kind: "player", label: "Nominator" },
    executed: { kind: "boolean", label: "Nominator executed", options: yesNo },
    timing: dayTiming,
  },
  Balloonist: {
    differentCharacterTypePairs: { kind: "pairs", required: true },
    timing: { ...timing, fallback: "night_2" },
  },
  Savant: {
    timing: { ...timing, empty: "day_1" },
    statements: {
      kind: "rows",
      label: "Statement (exactly one option is true)",
      required: true,
      max: 1,
      tooMany: "Savant claims must have exactly one statement",
      empty: [{ options: ["", ""] }],
      fields: { options: { kind: "expressions", label: "Option", item: "option", required: true } },
    },
  },
  Nightwatchman: {
    chosen,
    learned: { kind: "boolean", label: "Learned", options: yesNo },
    confirmedByChosen: { kind: "boolean", label: "Confirmed by chosen" },
    timing,
  },
  Moonchild: { chosen, timing: { ...dayTiming, label: "Choice timing" } },
  Goon: {
    alignments: rows("alignment", {
      timing: { ...nextNight, label: "Alignment timing" },
      alignment: { ...alignment, label: "Reported alignment", required: true, empty: "evil" },
    }),
  },
} as const satisfies Readonly<Record<string, Fields>>;
