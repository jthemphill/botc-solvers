import type { CharacterName, CharacterType } from "../model/characters";
import type { Timing } from "../model/timing";

/** Field values after validation. The claim spec narrows the enum, row and gained ability types. */
export type FieldValues = {
  player: string;
  players: readonly string[];
  pair: readonly string[];
  pairs: readonly (readonly [string, string])[];
  role: CharacterName;
  roles: readonly CharacterName[];
  guesses: Readonly<Record<string, CharacterName>>;
  timing: Timing;
  timings: readonly Timing[];
  text: string;
  expression: string;
  expressions: readonly string[];
  number: number;
  boolean: boolean;
  enum: string;
  rows: readonly FieldRecord[];
  gained: FieldRecord;
};

export type FieldRecord = Readonly<Record<string, unknown>>;
export type Kind = keyof FieldValues;

type Options = {
  player: { readonly notSelf?: true };
  players: { readonly notSelf?: true };
  pair: { readonly second: string };
  role: { readonly only?: CharacterType };
  timing: { readonly fallback?: Timing; readonly next?: number; readonly inherit?: true; readonly blank?: string };
  timings: { readonly item: string };
  expressions: { readonly item: string };
  number: { readonly min?: 0 | 1 };
  boolean: { readonly options?: readonly [string, string]; readonly tiles?: true };
  enum: { readonly options: readonly string[] };
  rows: { readonly fields: Fields; readonly item?: string; readonly add?: string };
};

type Common<K extends Kind> = {
  readonly kind: K;
  readonly label?: string;
  readonly aria?: string;
  readonly required?: true;
  readonly empty?: FieldValues[K];
  readonly max?: number;
  readonly tooMany?: string;
};

export type Field<K extends Kind = Kind> = {
  [P in K]: Common<P> & (P extends keyof Options ? Options[P] : unknown);
}[K];
export type Fields = Readonly<Record<string, Field>>;

export const BLOCK_KINDS: ReadonlySet<Kind> = new Set(["rows", "pairs", "timings", "expressions", "gained"]);
