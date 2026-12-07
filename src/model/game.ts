import { type Bool, Formula } from "./formula";
import { CHARACTERS, alignmentOf, type Alignment, type CharacterName, type CharacterType } from "./characters";
import { addMapValue } from "./keys";
import { isTiming, timingOrder, type Timing } from "./timing";
import type { SatBackend, SatProblem } from "./sat";
import { enumerateWorlds, type SolveReport } from "./solve";
import { World, type CharacterChange, type ChoiceWitness, type TraceWitness } from "./world";

export { Bool } from "./formula";
export { World } from "./world";
export { day, night, type Timing } from "./timing";
export type { SolveReport } from "./solve";

const KEY_SEPARATOR = "\u0000";

/** One part of the key of a source list or a deferred variable. */
type Key = readonly string[];

/** A change of character that occurs while `active` is true. */
export type ActiveChange = CharacterChange & { readonly active: Bool };

type ChangeGroup = { readonly timing: Timing; readonly changes: readonly ActiveChange[] };

/** Returns the groups of each player. Each group holds the changes of one phase boundary, in time order. */
function groupChanges(changes: readonly ActiveChange[]): Map<string, ChangeGroup[]> {
  const byPlayer = new Map<string, Map<Timing, ActiveChange[]>>();
  for (const change of changes) {
    const groups = byPlayer.get(change.player) ?? new Map<Timing, ActiveChange[]>();
    byPlayer.set(change.player, groups);
    addMapValue(groups, change.timing, change);
  }
  const groupsOf = (groups: Map<Timing, ActiveChange[]>): ChangeGroup[] =>
    [...groups]
      .map(([timing, grouped]) => ({ timing, changes: grouped }))
      .toSorted((left, right) => timingOrder(left.timing) - timingOrder(right.timing));
  return new Map([...byPlayer].map(([player, groups]) => [player, groupsOf(groups)]));
}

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
  readonly kind: "use" | "gain" | "remove";
  readonly player: string;
  readonly role: CharacterName;
  readonly timing: Timing;
  readonly active: Bool;
  /** The player keeps a gained ability while the player has this character. */
  readonly source?: CharacterName;
};

/**
 * The game holds the initial character of each player and the facts that the rules add.
 * A rule adds sources to keyed lists. A deferred variable reads the complete lists in `finalize`.
 */
export class Game extends Formula {
  readonly players: readonly string[];
  readonly script: readonly CharacterName[];
  readonly uniqueCharacters: boolean;
  readonly apparentRoles = new Map<string, CharacterName>();
  readonly changes: ActiveChange[] = [];
  private groups?: { readonly count: number; readonly byPlayer: Map<string, ChangeGroup[]> };
  readonly choiceActions: ChoiceAction[] = [];
  readonly abilityEvents: AbilityEvent[] = [];
  /** The times at which a rule read the poison or drunkenness of a player. */
  readonly healthTimings = new Set<Timing>();

  private readonly backend: SatBackend;
  private readonly actual = new Map<string, Bool>();
  private readonly lists = new Map<string, Bool[]>();
  private readonly named = new Map<string, Bool>();
  private readonly selections = new Map<string, ReadonlyMap<string, Bool>>();
  private readonly hooks = new Set<string>();
  private readonly pending: (() => void)[] = [];
  private resolved = 0;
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
      for (const role of this.script) this.actual.set(player + KEY_SEPARATOR + role, this.newBool());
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
    return this.actual.get(player + KEY_SEPARATOR + role) ?? this.constantBool(false);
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
  add(key: Key, source: Bool): void {
    this.assertOpen();
    const id = key.join(KEY_SEPARATOR);
    const list = this.lists.get(id);
    if (list === undefined) this.lists.set(id, [source]);
    else list.push(source);
  }

  sources(key: Key): readonly Bool[] {
    return this.lists.get(key.join(KEY_SEPARATOR)) ?? [];
  }

  /** Returns each key that starts with `kind` and has a source. */
  keys(kind: string): string[][] {
    return [...this.lists.keys()].map((id) => id.split(KEY_SEPARATOR)).filter((key) => key[0] === kind);
  }

  /** Returns the variable with this key. `finalize` makes the variable equal to the result of `define`. */
  defer(key: Key, define: () => Bool): Bool {
    const id = key.join(KEY_SEPARATOR);
    let variable = this.named.get(id);
    if (variable === undefined) {
      const created = this.newBool();
      this.named.set(id, (variable = created));
      this.pending.push(() => this.equate(created, define()));
    }
    return variable;
  }

  /** Runs `run` in `finalize`. A key registers one time only. */
  atFinalize(key: Key, run: () => void): void {
    const id = key.join(KEY_SEPARATOR);
    if (this.hooks.has(id)) return;
    this.hooks.add(id);
    this.pending.push(run);
  }

  /** Returns the selection with this key. Makes the selection at the first use. */
  selection(key: Key, make: () => ReadonlyMap<string, Bool>): ReadonlyMap<string, Bool> {
    const id = key.join(KEY_SEPARATOR);
    let selection = this.selections.get(id);
    if (selection === undefined) this.selections.set(id, (selection = make()));
    return selection;
  }

  /** Is true when the player has the character at the phase boundary. Without a timing, the result is for the start. */
  characterAt(player: string, role: CharacterName, timing?: Timing, before = false): Bool {
    const initial = this.actualIs(player, role);
    if (timing === undefined || !this.has(role)) return initial;
    return this.defer(["character", player, role, timing, String(before)], () => {
      const limit = timingOrder(timing);
      let state = initial;
      for (const group of this.changeGroups(player)) {
        const order = timingOrder(group.timing);
        if (before ? order >= limit : order > limit) continue;
        const becomes = this.anyOf(group.changes.filter((change) => change.character === role).map(activeOf));
        state = this.anyOf([becomes, this.allOf([state, this.anyOf(group.changes.map(activeOf)).not()])]);
      }
      return state;
    });
  }

  /** Is true when the player has the character immediately before the changes of the phase boundary. */
  characterBefore(player: string, role: CharacterName, timing: Timing): Bool {
    return this.characterAt(player, role, timing, true);
  }

  /** Replaces the character of the player at the phase boundary. The player keeps the alignment. */
  replaceCharacter(player: string, character: CharacterName, timing: Timing, active = this.constantBool(true)): void {
    this.assertOpen();
    this.changes.push({ player, character, timing, active, rule: "character-change" });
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
    const key = ["goodAt", timing, player];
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
    this.resolvePending();
    this.completeTrace();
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
    for (; this.resolved < this.pending.length; this.resolved += 1) this.pending[this.resolved]?.();
  }

  /** Returns the changes of one player. Each group holds the changes of one phase boundary, in time order. */
  private changeGroups(player: string): readonly ChangeGroup[] {
    // A new change makes the stored groups incorrect.
    if (this.groups?.count !== this.changes.length)
      this.groups = { count: this.changes.length, byPlayer: groupChanges(this.changes) };
    return this.groups.byPlayer.get(player) ?? [];
  }

  /** Makes a full snapshot for each phase boundary in use. One boundary gives a player at most one character. */
  private completeTrace(): void {
    for (const timing of this.traceTimings())
      for (const player of this.players) for (const role of this.script) this.characterAt(player, role, timing);
    for (const player of this.players)
      for (const { changes } of this.changeGroups(player)) {
        const characters = [...new Set(changes.map((change) => change.character))];
        this.addAtMost(
          characters.map((role) => this.anyOf(changes.filter((change) => change.character === role).map(activeOf))),
          1,
        );
      }
  }

  private traceTimings(): Timing[] {
    const queried = [...this.named.keys()]
      .map((id) => id.split(KEY_SEPARATOR))
      .flatMap((key) => (key[0] === "character" && key[3] !== undefined ? [key[3]] : []));
    return [...new Set([...queried, ...this.changes.map((change) => change.timing)])]
      .filter(isTiming)
      .toSorted((left, right) => timingOrder(left) - timingOrder(right));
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
    const affected = (kinds: readonly string[]): Map<string, Set<string>> => {
      const byTiming = new Map<string, Set<string>>();
      for (const [, timing = "", player = ""] of kinds.flatMap((kind) => this.keys(kind))) {
        const players = byTiming.get(timing) ?? new Set<string>();
        byTiming.set(timing, players);
        if (kinds.some((kind) => this.sources([kind, timing, player]).some(holds))) players.add(player);
      }
      return byTiming;
    };
    const trace: TraceWitness = {
      initial: Object.fromEntries(characters()),
      transitions: this.changes
        .filter((change) => holds(change.active))
        .map(({ player, character, timing, rule }) => ({ player, character, timing, rule })),
      snapshots: this.traceTimings().map((timing) => ({ timing, characters: Object.fromEntries(characters(timing)) })),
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
    return new World({
      actual: characters(),
      apparent: new Map(this.apparentRoles),
      poisonedByTiming: affected(["poison", "poisonOverride"]),
      drunk: new Set(this.players.filter((player) => this.sources(["globalDrunk", player]).some(holds))),
      drunkByTiming: affected(["drunk"]),
      trace,
      actions,
    });
  }
}

function activeOf(change: ActiveChange): Bool {
  return change.active;
}
