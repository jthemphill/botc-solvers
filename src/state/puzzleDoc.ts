import type { Timing } from "../model/timing";
import type { Field, Fields, Kind } from "../schema/claimField";
import {
  type Claim,
  claimFields,
  type FieldRecord,
  gainedFields,
  isRecord,
  listOf,
  listValue,
  type PuzzleDoc,
  type TimelineEventDoc,
} from "../schema/puzzleDoc";
import type { SerializableWorld, SolveSummary } from "../worker/protocol";
import { scriptWithProtectedRoles, withProtectedScript } from "./scriptRoles";

export type SolverState =
  | { phase: "idle" | "waiting" | "running" }
  | { phase: "done"; worlds: readonly SerializableWorld[]; summary: SolveSummary }
  | { phase: "failed"; message: string };

export type PuzzleState = {
  readonly doc: PuzzleDoc;
  readonly solver: SolverState;
};

/** The data of each document action. */
type DocActions = {
  load: { doc: PuzzleDoc };
  setTitle: { title: string };
  setPlayerCount: { count: number };
  addPlayer: { name: string };
  removePlayer: { index: number };
  renamePlayer: { index: number; name: string };
  movePlayer: { index: number; direction: "up" | "down" };
  movePlayerTo: { fromIndex: number; toIndex: number };
  setSetup: { setup: PuzzleDoc["setup"] };
  setNoKillSinking: { noKillSinking: PuzzleDoc["noKillSinking"] };
  setUniqueCharacters: { uniqueCharacters: PuzzleDoc["uniqueCharacters"] };
  setScript: { script: readonly string[] };
  setConstraints: { constraints: PuzzleDoc["constraints"] };
  setTimeline: { timeline: PuzzleDoc["timeline"] };
  addClaim: { claim: Claim };
  updateClaim: { index: number; claim: Claim };
  removeClaim: { index: number };
};

export type PuzzleDocAction<T extends keyof DocActions = keyof DocActions> = {
  [K in T]: { type: K } & DocActions[K];
}[T];

type SolveAction =
  | { type: "solve"; status: "started"; doc: PuzzleDoc }
  | { type: "solve"; status: "succeeded"; doc: PuzzleDoc; worlds: readonly SerializableWorld[]; summary: SolveSummary }
  | { type: "solve"; status: "failed"; doc: PuzzleDoc; message: string };

export type PuzzleAction = PuzzleDocAction | SolveAction;

export const initialDoc: PuzzleDoc = {
  title: "Untitled puzzle",
  players: ["Player 1", "Player 2", "Player 3", "Player 4", "Player 5", "Player 6", "Player 7"],
  script: [],
  claims: [],
};

export function puzzleState(doc: PuzzleDoc): PuzzleState {
  return { doc, solver: { phase: doc.players.length && doc.script.length ? "waiting" : "idle" } };
}

function defaultPlayerName(existing: readonly string[]): string {
  for (let index = existing.length + 1; ; index += 1) {
    const name = `Player ${index}`;
    if (!existing.includes(name)) return name;
  }
}

/** Returns the new name of a player. The result `undefined` removes the player. */
type Rename = (player: string) => string | undefined;

function renameAll(value: unknown, rename: Rename): string[] {
  return listOf(value).flatMap((player) => (typeof player === "string" ? (rename(player) ?? []) : []));
}

/** Returns the value of one field with new player names. A field kind that has no entry holds no player names. */
const RENAMERS: { readonly [K in Kind]?: (field: Field<K>, value: unknown, rename: Rename) => unknown } = {
  player: (_field, value, rename) => (typeof value === "string" ? rename(value) : value),
  players: (_field, value, rename) => renameAll(value, rename),
  // A pair that loses one player becomes empty.
  pair: (_field, value, rename) => {
    const pair = renameAll(value, rename);
    return pair.length === listOf(value).length ? pair : [];
  },
  pairs: (_field, value, rename) =>
    listOf(value).flatMap((entry) => {
      const pair = renameAll(entry, rename);
      return pair.length === 2 ? [pair] : [];
    }),
  guesses: (_field, value, rename) =>
    Object.fromEntries(
      Object.entries(isRecord(value) ? value : {}).flatMap(([player, role]) => {
        const name = rename(player);
        return name === undefined ? [] : [[name, role]];
      }),
    ),
  rows: (field, value, rename) => {
    const rows = listOf(value);
    const kept = rows.flatMap((row) => (isRecord(row) ? (renameRecord(row, field.fields, rename) ?? []) : []));
    return kept.length === rows.length ? kept : listValue(field, kept);
  },
  gained: (_field, value, rename) => (isRecord(value) ? renameRecord(value, gainedFields(value), rename) : value),
};

function renameField<K extends Kind>(field: Field<K>, value: unknown, rename: Rename): unknown {
  const renamer = RENAMERS[field.kind];
  return renamer === undefined ? value : renamer(field, value, rename);
}

/** Returns the record with new player names. The result is `undefined` when a required player is removed. */
function renameRecord<R extends FieldRecord>(record: R, fields: Fields, rename: Rename): R | undefined {
  const changes: Record<string, unknown> = {};
  for (const [key, field] of Object.entries(fields)) {
    if (record[key] === undefined) continue;
    const value = renameField(field, record[key], rename);
    if (value === undefined && field.required === true) return undefined;
    changes[key] = value;
  }
  return { ...record, ...changes };
}

function renameTimeline(timeline: PuzzleDoc["timeline"], rename: Rename): PuzzleDoc["timeline"] {
  return timeline?.flatMap((event) => {
    const players = event.players.flatMap((player) => rename(player) ?? []);
    if (players.length === 0 && event.players.length > 0) return [];
    return [{ ...event, players, caller: event.caller === undefined ? undefined : rename(event.caller) }];
  });
}

function renamePlayers(state: PuzzleDoc, players: readonly string[], rename: Rename): PuzzleDoc {
  const claims = state.claims.flatMap((claim) => renameRecord(claim, claimFields(claim), rename) ?? []);
  return { ...state, players, claims, timeline: renameTimeline(state.timeline, rename) };
}

function removePlayers(state: PuzzleDoc, removed: readonly string[]): PuzzleDoc {
  const players = state.players.filter((player) => !removed.includes(player));
  return renamePlayers(state, players, (player) => (removed.includes(player) ? undefined : player));
}

function timelineTimingOrder(timing: string): number {
  const match = /^(night|day)_(\d+)$/.exec(timing);
  if (match === null) return Number.MAX_SAFE_INTEGER;
  return Number(match[2]) * 2 + (match[1] === "day" ? 1 : 0);
}

/** Returns the events in the order of their timings. Events with the same timing keep their order. */
export function sortTimelineEvents(timeline: readonly TimelineEventDoc[]): TimelineEventDoc[] {
  return timeline.toSorted((left, right) => timelineTimingOrder(left.timing) - timelineTimingOrder(right.timing));
}

/** Returns the event with the players of the puzzle only. An event that is not a night death has one player. */
function normalizeEvent(event: TimelineEventDoc, players: readonly string[]): TimelineEventDoc {
  const eventPlayers = [...new Set(event.players)].filter((player) => players.includes(player));
  return {
    ...event,
    players: event.type === "nightDeath" ? eventPlayers : eventPlayers.slice(0, 1),
    caller: event.caller === undefined || players.includes(event.caller) ? event.caller : undefined,
  };
}

function normalizeTimeline(timeline: PuzzleDoc["timeline"], players: readonly string[]): PuzzleDoc["timeline"] {
  const normalized = (timeline ?? [])
    .map((event) => normalizeEvent(event, players))
    .filter((event) => event.players.length > 0 || event.type === "nightDeath");
  return normalized.length === 0 ? undefined : sortTimelineEvents(normalized);
}

type SlayerShot = { readonly timing: Timing; readonly target: string };

/** Returns the shot of a Slayer claim that killed its target. */
function slayerShot(claim: Claim | undefined): SlayerShot | undefined {
  if (claim?.type !== "Slayer" || claim.killed !== true || claim.target === undefined || claim.target === "")
    return undefined;
  return { timing: claim.timing ?? "day_1", target: claim.target };
}

function isShotEvent(event: TimelineEventDoc, shot: SlayerShot): boolean {
  return event.type === "slayerShot" && event.timing === shot.timing && event.players.includes(shot.target);
}

function removeSlayerShotEvent(state: PuzzleDoc, claim: Claim | undefined): PuzzleDoc["timeline"] {
  const shot = slayerShot(claim);
  if (shot === undefined) return state.timeline;
  // The normalization removes an event that has no players.
  const timeline = state.timeline?.map((event) =>
    isShotEvent(event, shot) ? { ...event, players: event.players.filter((player) => player !== shot.target) } : event,
  );
  return normalizeTimeline(timeline, state.players);
}

function ensureSlayerShotEvent(state: PuzzleDoc, claim: Claim): PuzzleDoc["timeline"] {
  const shot = slayerShot(claim);
  if (shot === undefined || state.timeline?.some((event) => isShotEvent(event, shot))) return state.timeline;
  const event: TimelineEventDoc = { timing: shot.timing, type: "slayerShot", players: [shot.target] };
  return normalizeTimeline([...(state.timeline ?? []), event], state.players);
}

function movePlayer(state: PuzzleDoc, fromIndex: number, toIndex: number): PuzzleDoc {
  const player = state.players[fromIndex];
  if (player === undefined || fromIndex === toIndex || state.players[toIndex] === undefined) return state;
  const players = state.players.filter((_, index) => index !== fromIndex);
  players.splice(toIndex, 0, player);
  return { ...state, players };
}

const HANDLERS: { readonly [T in keyof DocActions]: (state: PuzzleDoc, action: PuzzleDocAction<T>) => PuzzleDoc } = {
  load: (_state, { doc }) => withProtectedScript({ ...doc, timeline: normalizeTimeline(doc.timeline, doc.players) }),
  setTitle: (state, { title }) => ({ ...state, title }),
  setPlayerCount: (state, { count }) => {
    const target = Math.max(0, Math.floor(count));
    if (target === state.players.length) return state;
    if (target < state.players.length) return removePlayers(state, state.players.slice(target));
    const players = [...state.players];
    while (players.length < target) players.push(defaultPlayerName(players));
    return { ...state, players };
  },
  addPlayer: (state, { name }) =>
    name === "" || state.players.includes(name) ? state : { ...state, players: [...state.players, name] },
  removePlayer: (state, { index }) => {
    const name = state.players[index];
    return name === undefined ? state : removePlayers(state, [name]);
  },
  renamePlayer: (state, { index, name }) => {
    const oldName = state.players[index];
    if (oldName === undefined || name === "" || state.players.includes(name)) return state;
    const players = state.players.map((player) => (player === oldName ? name : player));
    return renamePlayers(state, players, (player) => (player === oldName ? name : player));
  },
  movePlayer: (state, { index, direction }) => movePlayer(state, index, index + (direction === "up" ? -1 : 1)),
  movePlayerTo: (state, { fromIndex, toIndex }) => movePlayer(state, Math.floor(fromIndex), Math.floor(toIndex)),
  setSetup: (state, { setup }) => ({ ...state, setup }),
  setNoKillSinking: (state, { noKillSinking }) => ({ ...state, noKillSinking }),
  setUniqueCharacters: (state, { uniqueCharacters }) => ({ ...state, uniqueCharacters }),
  setScript: (state, { script }) => ({ ...state, script: scriptWithProtectedRoles(script, state) }),
  setConstraints: (state, { constraints }) => withProtectedScript({ ...state, constraints }),
  setTimeline: (state, { timeline }) => ({ ...state, timeline: normalizeTimeline(timeline, state.players) }),
  addClaim: (state, { claim }) =>
    withProtectedScript({
      ...state,
      claims: [...state.claims, claim],
      timeline: ensureSlayerShotEvent(state, claim),
    }),
  updateClaim: (state, { index, claim }) => {
    const timeline = removeSlayerShotEvent(state, state.claims[index]);
    return withProtectedScript({
      ...state,
      claims: state.claims.map((old, i) => (i === index ? claim : old)),
      timeline: ensureSlayerShotEvent({ ...state, timeline }, claim),
    });
  },
  removeClaim: (state, { index }) => ({
    ...state,
    claims: state.claims.filter((_, i) => i !== index),
    timeline: removeSlayerShotEvent(state, state.claims[index]),
  }),
};

export function docReducer<T extends keyof DocActions>(state: PuzzleDoc, action: PuzzleDocAction<T>): PuzzleDoc {
  return HANDLERS[action.type](state, action);
}

export function reducer(state: PuzzleState, action: PuzzleAction): PuzzleState {
  if (action.type !== "solve") {
    const doc = docReducer(state.doc, action);
    return doc === state.doc ? state : puzzleState(doc);
  }
  if (action.doc !== state.doc) return state;
  if (action.status === "started") {
    return state.solver.phase === "waiting" ? { ...state, solver: { phase: "running" } } : state;
  }
  if (state.solver.phase !== "running") return state;
  const solver: SolverState =
    action.status === "succeeded"
      ? { phase: "done", worlds: action.worlds, summary: action.summary }
      : { phase: "failed", message: action.message };
  return { ...state, solver };
}
