import { type Bool, Formula } from "./formula";
import { CHARACTERS, alignmentOf, type Alignment, type CharacterName, type CharacterType } from "./characters";
import { addMapValue } from "./keys";
import { timingOrder, type Timing } from "./timing";
import type { SatBackend, SatProblem } from "./sat";
import { enumerateWorlds, type SolveReport } from "./solve";
import { makeWorld, type World, type CharacterChange, type ChoiceWitness, type TraceWitness } from "./world";

export { Bool } from "./formula";
export type { World } from "./world";
export type { SolveReport } from "./solve";

type ConditionKey =
  | readonly ["drunk", Timing, string]
  | readonly ["globalDrunk", string]
  | readonly ["wakePrevented", string, Timing]
  | readonly ["conditionalWake", string, CharacterName, Timing];

type OverrideKey = readonly ["goodAt", Timing, string] | readonly ["roleActive", Timing, CharacterName];

type SourceKey =
  | ConditionKey
  | OverrideKey
  | readonly ["poison" | "poisonOverride" | "malfunction", Timing, string]
  | readonly ["puzzlemasterDrunk" | "lleechHost", string]
  | readonly ["pitHagDemon" | "poisonActive", Timing];

type DeferredKey =
  | ConditionKey
  | OverrideKey
  | readonly ["character", string, CharacterName, Timing, boolean]
  | readonly ["ability" | "usedBefore", string, CharacterName, Timing]
  | readonly ["chosen", string, CharacterName | undefined, string, Timing]
  | readonly ["poisoned", Timing, string]
  | readonly ["healthyBeforeOwn", Timing, string, "drunk" | "poison", ...number[]]
  | readonly ["malfunctionCount", Timing, number, string];

/** A change of character that occurs while `active` is true. */
type ActiveChange = CharacterChange & { readonly active: Bool };

/**
 * One selection from a list of candidates.
 * An action with `ability` is a choice of players that the actor makes at night with that character's ability.
 */
export type ChoiceAction = {
  readonly rule: string;
  readonly actor: string;
  readonly timing: Timing;
  readonly active: Bool;
  /** The largest number of selections while the action is active. */
  readonly count: number;
  /** The smallest number of selections while the action is active. The default is `count`. */
  readonly minCount?: number;
  readonly choices: ReadonlyMap<string, Bool>;
  readonly ability?: CharacterName;
};

/** One use, gain, or loss of a character ability that occurs while `active` is true. */
export type AbilityEvent = {
  readonly player: string;
  readonly role: CharacterName;
  readonly timing: Timing;
  readonly active: Bool;
} & ({ readonly kind: "use" | "remove" } | { readonly kind: "gain"; readonly source: CharacterName });

/**
 * The game holds the initial character of each player and the facts that the rules add.
 * A rule adds sources to keyed lists. A deferred variable reads the complete lists in `finalize`.
 */
export class Game extends Formula {
  readonly players: readonly string[];
  readonly script: readonly CharacterName[];
  readonly uniqueCharacters: boolean;
  readonly apparentRoles = new Map<string, CharacterName>();
  private readonly changes: ActiveChange[] = [];
  private readonly changesByPlayer = new Map<string, Map<Timing, ActiveChange[]>>();
  private readonly times = new Set<Timing>();
  readonly choiceActions: ChoiceAction[] = [];
  readonly abilityEvents: AbilityEvent[] = [];

  private readonly backend: SatBackend;
  private readonly actual = new Map<string, Bool>();
  private readonly lists = new Map<string, { key: SourceKey; values: Bool[] }>();
  private readonly named = new Map<string, Bool>();
  private readonly selections = new Map<string, ReadonlyMap<string, Bool>>();
  private readonly pending = new Map<string, () => void>();

  private problem: SatProblem | undefined;
  private finalizeMs = 0;

  constructor(
    players: readonly string[],
    options: { readonly script: readonly CharacterName[]; readonly uniqueCharacters?: boolean; backend: SatBackend },
  ) {
    super();
    if (players.length === 0) throw new Error("At least one player is required.");
    if (new Set(players).size !== players.length) throw new Error("Player names must be unique.");
    if (new Set(options.script).size !== options.script.length) throw new Error("Character names must be unique.");
    this.players = [...players];
    this.script = [...options.script];
    this.uniqueCharacters = options.uniqueCharacters ?? true;
    this.backend = options.backend;
    for (const player of players) {
      this.changesByPlayer.set(player, new Map());
      for (const role of this.script) this.actual.set(player + "\0" + role, this.newBool());
      this.addExactly(
        this.script.map((role) => this.actualIs(player, role)),
        1,
      );
    }
    if (!this.uniqueCharacters) return;
    for (const role of this.script)
      this.addAtMost(
        players.map((player) => this.actualIs(player, role)),
        CHARACTERS[role].maxCopies ?? 1,
      );
  }

  has(role: CharacterName): boolean {
    return this.script.includes(role);
  }

  rolesOfType(type: CharacterType): CharacterName[] {
    return this.script.filter((role) => CHARACTERS[role].type === type);
  }

  rolesAligned(alignment: Alignment): CharacterName[] {
    return this.script.filter((role) => alignmentOf(role) === alignment);
  }

  /** Is true when the player has the character at the start. A character outside the script is never in play. */
  actualIs(player: string, role: CharacterName): Bool {
    if (!this.players.includes(player)) throw new Error(`Unknown player: ${player}`);
    return this.actual.get(player + "\0" + role) ?? this.constantBool(false);
  }

  fixActual(player: string, role: CharacterName): void {
    this.addTruth(this.actualIs(player, role));
  }

  fixNotActual(player: string, role: CharacterName): void {
    this.addFalse(this.actualIs(player, role));
  }

  roleInPlay(role: CharacterName): Bool {
    return this.anyOf(this.players.map((player) => this.actualIs(player, role)));
  }

  isEvil(player: string): Bool {
    return this.anyOf(this.rolesAligned("evil").map((role) => this.actualIs(player, role)));
  }

  isGood(player: string): Bool {
    return this.anyOf(this.rolesAligned("good").map((role) => this.actualIs(player, role)));
  }

  /** Is true when the player has a character of this type. Without a timing, the result is for the start. */
  hasCharacterType(player: string, type: CharacterType, timing?: Timing): Bool {
    return this.anyOf(this.rolesOfType(type).map((role) => this.characterAt(player, role, timing)));
  }

  neighbors(player: string): [string, string] {
    const index = this.players.indexOf(player);
    const count = this.players.length;
    const [next, previous] = [this.players[(index + 1) % count], this.players[(index - 1 + count) % count]];
    if (index === -1 || next === undefined || previous === undefined) throw new Error(`Unknown player: ${player}`);
    return [next, previous];
  }

  /** Adds one source to the list with this key. */
  add(key: SourceKey, source: Bool): void {
    this.assertOpen();
    const id = JSON.stringify(key);
    const list = this.lists.get(id) ?? { key, values: [] };
    list.values.push(source);
    this.lists.set(id, list);
  }

  sources(key: SourceKey): readonly Bool[] {
    return this.lists.get(JSON.stringify(key))?.values ?? [];
  }

  /** Returns the variable with this key. `finalize` makes the variable equal to the result of `define`. */
  defer(key: DeferredKey, define: () => Bool): Bool {
    const id = JSON.stringify(key);
    const known = this.named.get(id);
    if (known) return known;
    const variable = this.newBool();
    this.named.set(id, variable);
    this.pending.set(id, () => this.equate(variable, define()));
    return variable;
  }

  /** Runs `run` in `finalize`. A key registers one time only. */
  atFinalize(key: readonly ["poisonLimit", Timing], run: () => void): void {
    this.assertOpen();
    this.pending.set(JSON.stringify(key), run);
  }

  /** Read all sources of this condition after the rules have added them. */
  anySource(key: ConditionKey): Bool {
    return this.defer(key, () => this.anyOf(this.sources(key)));
  }

  /** Returns the selection with this key. Makes the selection at the first use. */
  selection(
    key: readonly ["redHerring", string] | readonly ["poisonerTargets", Timing],
    make: () => ReadonlyMap<string, Bool>,
  ): ReadonlyMap<string, Bool> {
    const id = JSON.stringify(key);
    let selection = this.selections.get(id);
    if (selection === undefined) this.selections.set(id, (selection = make()));
    return selection;
  }

  /** Is true when the player has the character at the phase boundary. Without a timing, the result is for the start. */
  characterAt(player: string, role: CharacterName, timing?: Timing, before = false): Bool {
    const initial = this.actualIs(player, role);
    if (timing === undefined || !this.has(role)) return initial;
    this.times.add(timing);
    return this.defer(["character", player, role, timing, before], () => {
      const limit = timingOrder(timing) - Number(before);
      let state = initial;
      for (const [when, changes] of this.changesByPlayer.get(player) ?? []) {
        if (timingOrder(when) > limit) break;
        const becomes = this.anyOf(changes.filter((change) => change.character === role).map(activeOf));
        state = this.anyOf([becomes, this.allOf([state, this.anyOf(changes.map(activeOf)).not()])]);
      }
      return state;
    });
  }

  /** Is true when the player has the character immediately before the changes of the phase boundary. */
  characterBefore(player: string, role: CharacterName, timing: Timing): Bool {
    return this.characterAt(player, role, timing, true);
  }

  /** Replaces the character of the player at the phase boundary. The player keeps the alignment. */
  replaceCharacter(
    player: string,
    character: CharacterName,
    timing: Timing,
    active = this.constantBool(true),
    rule = "character-change",
  ): void {
    this.assertOpen();
    this.changes.push({ player, character, timing, active, rule });
  }

  /** Is true when no change gives the player a different character in the interval. */
  retainedThrough(player: string, role: CharacterName, from: Timing, through: Timing): Bool {
    const interruptions = this.changes.filter(
      (change) =>
        change.player === player &&
        change.character !== role &&
        timingOrder(change.timing) >= timingOrder(from) &&
        timingOrder(change.timing) <= timingOrder(through),
    );
    return this.anyOf(interruptions.map(activeOf)).not();
  }

  isGoodAt(player: string, timing: Timing): Bool {
    const key = ["goodAt", timing, player] as const;
    return this.defer(key, () => this.sources(key)[0] ?? this.isGood(player));
  }

  isEvilAt(player: string, timing: Timing): Bool {
    return this.isGoodAt(player, timing).not();
  }

  /** Replaces the alignment of the player at this time. */
  setGoodAt(player: string, timing: Timing, goodIf: Bool): void {
    this.add(["goodAt", timing, player], goodIf);
    this.isGoodAt(player, timing);
  }

  hasAlignmentOverrideAt(player: string, timing: Timing): boolean {
    return this.sources(["goodAt", timing, player]).length > 0;
  }

  /** Records one use, gain, or loss of an ability. */
  addAbilityEvent(event: AbilityEvent): void {
    this.assertOpen();
    this.abilityEvents.push(event);
  }

  registerChoiceAction(action: ChoiceAction): void {
    this.assertOpen();
    this.choiceActions.push(action);
  }

  /** Complete the deferred variables once. Each solver call uses the same fixed set of constraints. */
  finalize(): SatProblem {
    if (this.problem !== undefined) return this.problem;
    const started = performance.now();
    this.prepareChanges();
    this.resolvePending();
    // A deferred rule can add a time. Complete each snapshot before the solver runs.
    for (const timing of this.times)
      for (const player of this.players) for (const role of this.script) this.characterAt(player, role, timing);
    this.resolvePending();
    this.problem = this.seal();
    this.finalizeMs = performance.now() - started;
    return this.problem;
  }

  async solveAll(options: { readonly limit?: number } = {}): Promise<World[]> {
    const result = await this.solve(options);
    if (result.status === "unknown") throw new Error(result.reason);
    return [...result.worlds];
  }

  async solve(options: { readonly limit?: number } = {}): Promise<SolveReport> {
    if (options.limit !== undefined && (!Number.isSafeInteger(options.limit) || options.limit < 1))
      throw new Error("Solution limit must be a positive integer.");
    return enumerateWorlds({
      initial: this.finalize(),
      backend: this.backend,
      variables: [...this.actual.values()].map((variable) => variable.id),
      decode: (model) => this.decode(model),
      finalizeMs: this.finalizeMs,
      limit: options.limit,
    });
  }

  private resolvePending(): void {
    // The iterator also visits rules that another rule adds.
    for (const resolve of this.pending.values()) resolve();
    this.pending.clear();
  }

  /** Group changes at each phase boundary. Each group gives the player at most one character. */
  private prepareChanges(): void {
    for (const change of this.changes.toSorted((a, b) => timingOrder(a.timing) - timingOrder(b.timing))) {
      const groups = this.changesByPlayer.get(change.player);
      if (!groups) throw new Error(`Unknown player: ${change.player}`);
      addMapValue(groups, change.timing, change);
      this.times.add(change.timing);
    }
    for (const groups of this.changesByPlayer.values())
      for (const changes of groups.values()) {
        const roles = new Set(changes.map((change) => change.character));
        this.addAtMost(
          [...roles].map((role) => this.anyOf(changes.filter((c) => c.character === role).map(activeOf))),
          1,
        );
      }
  }

  private decode(model: ReadonlySet<number>): World {
    const holds = (value: Bool): boolean => model.has(Math.abs(value.id)) === value.id > 0;
    const characters = (timing?: Timing): Map<string, CharacterName> =>
      new Map(
        this.players.map((player) => {
          const matching = this.script.filter((role) => holds(this.characterAt(player, role, timing)));
          const [character] = matching;
          if (character === undefined || matching.length !== 1)
            throw new Error(`Expected one character for ${player} at ${timing ?? "the start"}.`);
          return [player, character];
        }),
      );
    const poisonedByTiming = new Map<Timing, Set<string>>();
    const drunkByTiming = new Map<Timing, Set<string>>();
    for (const { key, values } of this.lists.values()) {
      const [kind, timing, player] = key;
      if (kind !== "drunk" && kind !== "poison" && kind !== "poisonOverride") continue;
      const affected = kind === "drunk" ? drunkByTiming : poisonedByTiming;
      const players = affected.get(timing) ?? new Set<string>();
      if (values.some(holds)) players.add(player);
      affected.set(timing, players);
    }
    const actual = characters();
    const times = [...this.times].toSorted((a, b) => timingOrder(a) - timingOrder(b));
    const trace: TraceWitness = {
      initial: Object.fromEntries(actual),
      transitions: this.changes
        .filter((change) => holds(change.active))
        .map(({ player, character, timing, rule }) => ({ player, character, timing, rule })),
      snapshots: times.map((timing) => ({ timing, characters: Object.fromEntries(characters(timing)) })),
    };
    const actions: ChoiceWitness[] = this.choiceActions.map((action) => ({
      rule: action.rule,
      actor: action.actor,
      timing: action.timing,
      count: action.count,
      ...(action.minCount === undefined ? {} : { minCount: action.minCount }),
      active: holds(action.active),
      candidates: [...action.choices.keys()],
      selected: [...action.choices].filter(([, chosen]) => holds(chosen)).map(([candidate]) => candidate),
    }));
    return makeWorld({
      actual,
      apparent: new Map(this.apparentRoles),
      poisonedByTiming,
      drunk: new Set(this.players.filter((player) => this.sources(["globalDrunk", player]).some(holds))),
      drunkByTiming,
      trace,
      actions,
    });
  }
}

function activeOf(change: ActiveChange): Bool {
  return change.active;
}
