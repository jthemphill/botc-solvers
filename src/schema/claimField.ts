import type { CharacterType } from "../model/characters";
import type { Timing } from "../model/timing";

/** The properties that all field kinds have. */
type Common = {
  /** The form shows the field with this label. The form shows a field without a label only if it is a block. */
  readonly label?: string;
  /** The accessible name of the control. The default is the label. */
  readonly aria?: string;
  /** The document must contain a value. A required list that is absent is an empty list. */
  readonly required?: true;
  /** A new claim or a new row starts with this value. */
  readonly empty?: unknown;
  /** The form permits this number of entries in a list. */
  readonly max?: number;
  /** The validator rejects a list that has more than `max` entries with this message. */
  readonly tooMany?: string;
};

/** A field kind that adds no properties. */
type NoProps = unknown;

/** The properties that each field kind adds. */
type FieldProps = {
  /** One player name. */
  player: { readonly notSelf?: true };
  /** A list of player names. */
  players: { readonly notSelf?: true };
  /** Two player names, or an empty list. `second` is the label of the second player. */
  pair: { readonly second: string };
  /** A list of pairs of player names. */
  pairs: NoProps;
  /** One character. `only` limits the choice to one character type. */
  role: { readonly only?: CharacterType };
  /** A list of characters. */
  roles: NoProps;
  /** One character for each player. */
  guesses: NoProps;
  /**
   * One night or day. The form shows `fallback` when the value is absent. A new row gets night `next` plus the
   * number of rows, or the timing of the claim when `inherit` is set. `blank` is the label of the absent value.
   */
  timing: {
    readonly fallback?: Timing;
    readonly next?: number;
    readonly inherit?: true;
    readonly blank?: string;
  };
  /** A list of nights and days. `item` names one entry on the buttons. */
  timings: { readonly item: string };
  /** Text that the solver does not read. */
  text: NoProps;
  /** One constraint expression. */
  expression: NoProps;
  /** A list of constraint expressions. `item` names one entry on the buttons. */
  expressions: { readonly item: string };
  /** An integer that is not less than `min`. */
  number: { readonly min?: 0 | 1 };
  /** A checkbox. `options` gives the labels for true and false and makes a select. `tiles` makes radio tiles. */
  boolean: { readonly options?: readonly [string, string]; readonly tiles?: true };
  /** One of the options. */
  enum: { readonly options: readonly string[] };
  /** A list of records. `item` names one row on the buttons. The form shows no row buttons without `item`. */
  rows: { readonly fields: Fields; readonly item?: string; readonly add?: string };
  /** The claim about the ability that a Philosopher gained. */
  gained: NoProps;
};

export type Kind = keyof FieldProps;
export type Field<K extends Kind = Kind> = { [P in K]: { readonly kind: P } & Common & FieldProps[P] }[K];
export type Fields = { readonly [key: string]: Field };

/** The form shows a field of these kinds as a block of the full width. A block needs no label. */
export const BLOCK_KINDS: ReadonlySet<Kind> = new Set(["rows", "pairs", "timings", "expressions", "gained"]);
