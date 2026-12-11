import type { Fields } from "./claimField";

const TIMING = { kind: "timing", label: "Timing" } as const;

/** The nightly choices of one player that the Devil's Advocate, the Sailor, and the Godfather report. */
function nightlyChoices(label: string) {
  return {
    kind: "rows",
    item: "choice",
    empty: [],
    fields: {
      timing: { kind: "timing", label: "Choice timing", next: 1 },
      player: { kind: "player", label, required: true },
    },
  } as const;
}

/** The fields that each claim has. `name` is the claimant. */
export const SHARED_FIELDS = {
  name: { kind: "player", required: true },
  timing: { kind: "timing" },
  nightwatchmanPings: {
    kind: "rows",
    item: "Nightwatchman signal",
    add: "received Nightwatchman signal",
    fields: {
      player: { kind: "player", label: "Learned Nightwatchman", required: true },
      timing: { kind: "timing", label: "Signal timing", required: true, empty: "night_1" },
    },
  },
  source: { kind: "text", label: "Source", aria: "Claim source" },
  /** A claim refers to the starting character by default. This field gives the phase of a later character. */
  roleTiming: { kind: "timing", label: "Character claim refers to", blank: "Starting character" },
  alignment: { kind: "enum", label: "Claimed alignment", options: ["good", "evil"] },
  possibleActualRoles: { kind: "roles", label: "Possible actual roles" },
  heardWidowCall: { kind: "boolean", label: "Heard the Widow's call" },
  knownEvilTwin: { kind: "player", label: "Known Evil Twin" },
} as const satisfies Fields;

/** The report fields of a claim type that has no entry in `CLAIM_SPECS`. */
export const BARE_FIELDS = { timing: TIMING } as const satisfies Fields;

/** The report fields of each claim type that has reports. Each consumer of claims reads this table. */
export const CLAIM_SPECS = {
  Assassin: {
    target: { kind: "player", label: "Kill target" },
    timing: { kind: "timing", label: "Action timing", fallback: "night_2", empty: "night_2" },
  },
  Acrobat: {
    choices: {
      kind: "rows",
      item: "choice",
      empty: [],
      fields: {
        timing: { kind: "timing", label: "Choice timing" },
        player: { kind: "player", label: "Chosen player", required: true },
        died: { kind: "boolean", label: "Died", required: true },
      },
    },
  },
  Artist: {
    timing: TIMING,
    info: {
      kind: "rows",
      label: "Info",
      item: "info",
      fields: {
        timing: { kind: "timing", label: "Timing", inherit: true, empty: "night_1" },
        expression: { kind: "expression", label: "Expression" },
      },
    },
  },
  Investigator: {
    role: { kind: "role", label: "Minion role", aria: "Investigator minion role", only: "minion" },
    among: { kind: "players", label: "Among", max: 2, required: true },
    timing: TIMING,
  },
  Librarian: {
    role: { kind: "role", label: "Role", aria: "Librarian outsider role", only: "outsider" },
    among: { kind: "players", label: "Among", max: 2 },
    timing: TIMING,
  },
  Washerwoman: {
    role: { kind: "role", label: "Role", aria: "Washerwoman townsfolk role", only: "townsfolk" },
    among: { kind: "players", label: "Among", max: 2, required: true },
    timing: TIMING,
  },
  Chef: { count: { kind: "number", label: "Count", empty: 0 }, timing: TIMING },
  Chambermaid: {
    checks: {
      kind: "rows",
      item: "check",
      empty: [],
      fields: {
        left: { kind: "player", label: "Left", required: true },
        right: { kind: "player", label: "Right", required: true },
        count: { kind: "number", label: "Count", min: 0, required: true },
        timing: TIMING,
      },
    },
  },
  Empath: { count: { kind: "number", label: "Count", empty: 0 }, timing: TIMING },
  Exorcist: {
    choices: {
      kind: "rows",
      item: "choice",
      empty: [],
      fields: {
        timing: { kind: "timing", label: "Choice timing", fallback: "night_2" },
        player: { kind: "player", label: "Chosen player", required: true },
      },
    },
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
    choices: {
      kind: "rows",
      item: "choice",
      empty: [],
      fields: {
        timing: { kind: "timing", label: "Choice timing", fallback: "night_2", next: 2 },
        players: {
          kind: "players",
          label: "Protected players",
          notSelf: true,
          required: true,
          max: 2,
          tooMany: "Innkeeper choice must have at most 2 players",
        },
      },
    },
  },
  Flowergirl: {
    votes: {
      kind: "rows",
      item: "vote",
      empty: [],
      fields: {
        timing: { kind: "timing", label: "Vote timing", required: true, empty: "day_1" },
        voters: { kind: "players", label: "Voters", required: true },
        demonVoted: { kind: "boolean", label: "Demon voted", required: true, options: ["yes", "no"] },
      },
    },
  },
  FortuneTeller: {
    checks: {
      kind: "rows",
      item: "check",
      required: true,
      fields: {
        left: { kind: "player", label: "Left", required: true },
        right: { kind: "player", label: "Right", required: true },
        yes: { kind: "boolean", label: "Saw demon", required: true },
        timing: TIMING,
      },
    },
  },
  Undertaker: {
    player: { kind: "player", label: "Executed player" },
    role: { kind: "role", label: "Role learned", aria: "Undertaker learned role" },
    timing: { kind: "timing", label: "Timing", fallback: "night_2" },
  },
  Legionary: {
    counts: {
      kind: "rows",
      item: "count",
      empty: [],
      fields: { count: { kind: "number", label: "Living evil", min: 0, required: true }, timing: TIMING },
    },
  },
  Noble: {
    oneEvilAmong: { kind: "players", label: "One evil among", max: 3, empty: [] },
    among: { kind: "players" },
    evilCount: { kind: "number" },
  },
  Oracle: { count: { kind: "number", label: "Dead evil count", min: 0 }, timing: TIMING },
  Professor: {
    target: { kind: "player", label: "Resurrection target" },
    timing: { kind: "timing", label: "Action timing", fallback: "night_2", empty: "night_2" },
  },
  Sailor: { choices: nightlyChoices("Drinking partner") },
  Steward: { goodPlayer: { kind: "player", label: "Good player" } },
  Knight: {
    noDemonAmong: {
      kind: "players",
      label: "No demon among",
      required: true,
      max: 2,
      tooMany: "Knight 'noDemonAmong' must have at most 2 players",
    },
  },
  Gambler: {
    guesses: {
      kind: "rows",
      item: "guess",
      empty: [],
      fields: {
        player: { kind: "player", label: "Player", required: true },
        role: { kind: "role", label: "Role", aria: "Gambler guessed role", required: true },
        timing: TIMING,
      },
    },
  },
  Gossip: {
    statements: {
      kind: "rows",
      item: "statement",
      empty: [],
      fields: {
        timing: { kind: "timing", label: "Timing", fallback: "day_1" },
        expression: { kind: "expression", label: "Statement", required: true },
      },
    },
  },
  Philosopher: {
    role: { kind: "role", label: "Chosen role", aria: "Philosopher chosen role" },
    timing: { kind: "timing", label: "Choice timing", empty: "night_1" },
    gained: { kind: "gained" },
  },
  Princess: {
    nominations: {
      kind: "rows",
      item: "nomination",
      empty: [],
      fields: {
        timing: { kind: "timing", label: "Nomination timing", fallback: "day_1", empty: "day_1" },
        player: { kind: "player", label: "Nominated player", required: true },
      },
    },
  },
  /** A Prodigy claim is a claim of the Solar Prodigy or of the Lunar Prodigy. */
  Prodigy: {
    checks: {
      kind: "rows",
      item: "check",
      required: true,
      fields: {
        timing: { kind: "timing", label: "Check timing" },
        chosen: { kind: "player", label: "Chosen player", required: true },
        learned: { kind: "player", label: "Learned player", required: true },
      },
    },
  },
  Puzzlemaster: {
    guesses: {
      kind: "rows",
      item: "guess",
      fields: {
        timing: { kind: "timing", label: "Guess timing", empty: "day_1" },
        player: { kind: "player", label: "Guessed drunk", required: true },
        learnedDemon: { kind: "player", label: "Learned Demon", required: true },
      },
    },
    timing: TIMING,
  },
  Seamstress: {
    among: { kind: "pair", label: "Left", second: "Right", required: true },
    aligned: { kind: "boolean", label: "Same alignment", options: ["same", "different"] },
    timing: TIMING,
  },
  Juggler: {
    correctCount: { kind: "number", label: "Correct count" },
    guesses: { kind: "guesses", label: "Guesses", required: true },
    timing: { kind: "timing", label: "Timing", fallback: "night_2" },
  },
  Dreamer: {
    player: { kind: "player", label: "Player checked" },
    roles: { kind: "roles", label: "Possible roles", aria: "Dreamer possible roles", max: 2, required: true },
    timing: TIMING,
  },
  Shugenja: {
    evilDirection: {
      kind: "enum",
      label: "Evil direction",
      options: ["clockwise", "anticlockwise"],
      empty: "clockwise",
    },
    timing: TIMING,
  },
  Clockmaker: { distance: { kind: "number", label: "Demon-minion distance", min: 1 }, timing: TIMING },
  Courtier: {
    role: { kind: "role", label: "Chosen role", aria: "Courtier chosen role" },
    timing: { kind: "timing", label: "Choice timing", empty: "night_1" },
    drunkTimings: { kind: "timings", label: "Drunk timing", item: "timing", empty: ["night_1"] },
  },
  Mathematician: {
    malfunctions: {
      kind: "rows",
      item: "count",
      fields: {
        timing: { kind: "timing", label: "Timing", required: true, next: 1 },
        count: { kind: "number", label: "Malfunctions", min: 0, required: true },
      },
    },
  },
  "Town Crier": {
    checks: {
      kind: "rows",
      item: "check",
      required: true,
      fields: {
        timing: { kind: "timing", label: "Timing", required: true, next: 2 },
        nominators: { kind: "players", label: "Nominators", required: true },
        minionNominated: { kind: "boolean", label: "Minion nominated", required: true },
      },
    },
  },
  Ravenkeeper: {
    player: { kind: "player", label: "Player seen" },
    role: { kind: "role", label: "Role seen", aria: "Ravenkeeper seen role" },
    timing: { kind: "timing", label: "Timing", fallback: "night_2", empty: "night_2" },
  },
  Sage: { demonAmong: { kind: "players", label: "Demon among", max: 2, empty: [] }, timing: TIMING },
  Slayer: {
    target: { kind: "player", label: "Shot player" },
    timing: { kind: "timing", label: "Shot timing", fallback: "day_1", empty: "day_1" },
    killed: { kind: "boolean", label: "Target died", options: ["yes", "no"], empty: false },
  },
  "Snake Charmer": {
    checks: {
      kind: "rows",
      item: "check",
      required: true,
      fields: {
        player: { kind: "player", label: "Checked player", required: true },
        demon: { kind: "boolean", label: "Is Demon", required: true, options: ["yes", "no"] },
        timing: { kind: "timing", label: "Timing", required: true, next: 1 },
      },
    },
  },
  VillageIdiot: {
    checks: {
      kind: "rows",
      item: "check",
      required: true,
      fields: {
        timing: TIMING,
        player: { kind: "player", label: "Checked player", required: true },
        good: {
          kind: "boolean",
          label: "Registers as",
          required: true,
          options: ["Good", "Evil"],
          tiles: true,
          empty: true,
        },
      },
    },
  },
  Klutz: {
    chosen: { kind: "player", label: "Chosen player" },
    timing: { kind: "timing", label: "Timing", fallback: "day_1" },
  },
  Virgin: {
    nominator: { kind: "player", label: "Nominator" },
    executed: { kind: "boolean", label: "Nominator executed", options: ["yes", "no"] },
    timing: { kind: "timing", label: "Timing", fallback: "day_1", empty: "day_1" },
  },
  Balloonist: {
    differentCharacterTypePairs: { kind: "pairs", required: true },
    timing: { kind: "timing", label: "Timing", fallback: "night_2" },
  },
  Savant: {
    timing: { kind: "timing", label: "Timing", empty: "day_1" },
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
    chosen: { kind: "player", label: "Chosen player" },
    learned: { kind: "boolean", label: "Learned", options: ["yes", "no"] },
    confirmedByChosen: { kind: "boolean", label: "Confirmed by chosen" },
    timing: TIMING,
  },
  Moonchild: {
    chosen: { kind: "player", label: "Chosen player" },
    timing: { kind: "timing", label: "Choice timing", fallback: "day_1", empty: "day_1" },
  },
  Goon: {
    alignments: {
      kind: "rows",
      item: "alignment",
      fields: {
        timing: { kind: "timing", label: "Alignment timing", required: true, next: 1 },
        alignment: {
          kind: "enum",
          label: "Reported alignment",
          options: ["good", "evil"],
          required: true,
          empty: "evil",
        },
      },
    },
  },
} as const satisfies Readonly<Record<string, Fields>>;
