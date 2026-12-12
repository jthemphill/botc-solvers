import type { CharacterName } from "./characters";
import { timingOrder, type Timing } from "./timing";

export type CharacterChange = {
  readonly player: string;
  readonly character: CharacterName;
  readonly timing: Timing;
  readonly rule: string;
};

export type TraceWitness = {
  readonly initial: Readonly<Record<string, CharacterName>>;
  readonly transitions: readonly CharacterChange[];
  readonly snapshots: readonly {
    readonly timing: Timing;
    readonly characters: Readonly<Record<string, CharacterName>>;
  }[];
};

export type ChoiceWitness = {
  readonly rule: string;
  readonly actor: string;
  readonly timing: Timing;
  readonly active: boolean;
  readonly count: number;
  readonly minCount?: number;
  readonly candidates: readonly string[];
  readonly selected: readonly string[];
};

type WorldFields = {
  readonly actual: ReadonlyMap<string, CharacterName>;
  readonly apparent: ReadonlyMap<string, CharacterName>;
  readonly poisonedByTiming: ReadonlyMap<Timing, ReadonlySet<string>>;
  /** The players that are drunk for the full game. */
  readonly drunk: ReadonlySet<string>;
  readonly drunkByTiming: ReadonlyMap<Timing, ReadonlySet<string>>;
  readonly trace: TraceWitness;
  readonly actions: readonly ChoiceWitness[];
};

/** Each solution contains the initial characters and the hidden events that agree with the puzzle. */
export function makeWorld(fields: WorldFields) {
  const { actual, poisonedByTiming, drunk, drunkByTiming } = fields;
  return {
    ...fields,
    holder(role: CharacterName): string | undefined {
      const holders = [...actual].filter(([, character]) => character === role);
      return holders.length === 1 ? holders[0]?.[0] : undefined;
    },
    actualRole(player: string): CharacterName {
      const role = actual.get(player);
      if (role === undefined) throw new Error(`Unknown player: ${player}`);
      return role;
    },
    isPoisoned: (player: string, timing: Timing) => poisonedByTiming.get(timing)?.has(player) === true,
    isDrunk: (player: string, timing?: Timing) =>
      drunk.has(player) || (timing !== undefined && drunkByTiming.get(timing)?.has(player) === true),
  } as const;
}

export type World = ReturnType<typeof makeWorld>;

/** Compare each snapshot with the initial characters and active transitions. */
export function validateTraceWitness(witness: TraceWitness): readonly string[] {
  const errors: string[] = [];
  for (const snapshot of witness.snapshots) {
    const expected: Record<string, CharacterName> = { ...witness.initial };
    const changes = witness.transitions
      .filter((change) => timingOrder(change.timing) <= timingOrder(snapshot.timing))
      .toSorted((a, b) => timingOrder(a.timing) - timingOrder(b.timing));
    const atBoundary = new Map<string, CharacterName>();
    for (const change of changes) {
      const key = JSON.stringify([change.player, change.timing]);
      const prior = atBoundary.get(key);
      if (prior !== undefined && prior !== change.character)
        errors.push(`Conflicting changes for ${change.player} at ${change.timing}.`);
      atBoundary.set(key, change.character);
      if (!(change.player in expected)) errors.push(`Unknown transition player ${change.player}.`);
      expected[change.player] = change.character;
    }
    if (Object.keys(snapshot.characters).length !== Object.keys(expected).length)
      errors.push(`Incomplete snapshot at ${snapshot.timing}.`);
    for (const [player, character] of Object.entries(expected)) {
      if (snapshot.characters[player] !== character)
        errors.push(`Character does not persist for ${player} at ${snapshot.timing}.`);
    }
  }
  return errors;
}

/** The count of selections that the official rule gives to an action. Other actions use their own count. */
const RULE_COUNTS: Readonly<Record<string, number>> = {
  "Shabaloth:targets": 2,
  "Pit-Hag:player": 1,
  "Pit-Hag:character": 1,
  "Cerenovus:player": 1,
  "Cerenovus:character": 1,
};

/** Do a check of the action time, specified count, and selected targets in the witness. Returns the first error. */
export function validateChoiceWitness(action: ChoiceWitness): readonly string[] {
  const { rule, selected } = action;
  const [least, most] = action.active ? [action.minCount ?? action.count, action.count] : [0, 0];
  const afterFirstNight = rule.startsWith("Pit-Hag:") || rule.startsWith("Shabaloth:");
  const checks: readonly (readonly [boolean, string])[] = [
    [action.count !== (RULE_COUNTS[rule] ?? action.count), `Incorrect rule cardinality for ${rule}.`],
    [action.active && action.timing === "night_1" && afterFirstNight, `${rule} cannot act on the first night.`],
    [selected.length < least || selected.length > most, `Wrong choice count for ${rule}.`],
    [new Set(selected).size !== selected.length, `Duplicate choice for ${rule}.`],
    [selected.some((candidate) => !action.candidates.includes(candidate)), `Illegal target for ${rule}.`],
  ];
  return checks
    .filter(([failed]) => failed)
    .map(([, message]) => message)
    .slice(0, 1);
}
