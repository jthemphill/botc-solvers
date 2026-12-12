import styles from "./ClaimsEditor.module.css";
import { Fragment, type ReactNode } from "react";
import { alignmentOf, isCharacterName } from "../model/characters";
import { BLOCK_KINDS, type Field, type Fields, type Kind } from "../schema/claimField";
import { SHARED_FIELDS } from "../schema/claimSpec";
import {
  type Claim,
  claimRoleName,
  emptyRecord,
  emptyValue,
  type FieldRecord,
  isRecord,
  listOf,
  listValue,
  positioned,
  type PuzzleDoc,
  reportFields,
  structuredClaimTypeForRole,
  SUPPORTED_CLAIM_TYPES,
  typeOf,
} from "../schema/puzzleDoc";
import {
  BooleanControl,
  type Context,
  type ControlProps,
  EnumSelect,
  ExpressionInput,
  GuessRows,
  NumberInput,
  PairSelects,
  PlayerChecks,
  PlayerSelect,
  RoleList,
  RoleSelect,
  TextInput,
  TimingSelect,
} from "./ClaimControls";
import { RoleTypeahead, sortedRoleNames } from "./RolePicker";

export { makeEmptyClaim } from "../schema/puzzleDoc";

const CLAIMS = new Map<string, Claim["type"]>(
  [...SUPPORTED_CLAIM_TYPES].map((type) => [claimRoleName(type) ?? type, type]),
);
const CLAIM_ROLE_OPTIONS = [...CLAIMS.keys()];

export function ClaimTypeahead({
  ariaLabel = "Claim type",
  value,
  onChange,
}: {
  ariaLabel?: string;
  value: Claim["type"] | undefined;
  onChange: (type: Claim["type"]) => void;
}) {
  return (
    <RoleTypeahead
      value={value === undefined ? undefined : (claimRoleName(value) ?? value)}
      onChange={(role) => {
        const type = CLAIMS.get(role);
        if (type !== undefined) onChange(type);
      }}
      options={CLAIM_ROLE_OPTIONS}
      ariaLabel={ariaLabel}
      placeholder="Choose character…"
    />
  );
}

function newRowTiming(field: Field<"timing">, count: number, claim: FieldRecord): unknown {
  if (field.inherit === true) return claim["timing"] ?? field.empty;
  return field.next === undefined ? field.empty : `night_${count + field.next}`;
}

/** Returns the value of a field in a new row. A required player or role gets the first choice of the control. */
function newRowValue(field: Field, fields: Fields, count: number, { doc, claim }: Context): unknown {
  if (field.kind === "timing") return newRowTiming(field, count, claim);
  if (field.required !== true || field.empty !== undefined) return field.empty;
  if (field.kind === "role") return sortedRoleNames(doc.script)[0];
  if (field.kind !== "player") return emptyValue(field);
  const required = Object.values(fields).filter((other) => other.kind === "player" && other.required === true);
  return doc.players[required.indexOf(field)] ?? "";
}

type ListField = Field<"rows" | "timings" | "expressions" | "pairs">;

/** Each list uses the same add, replace and remove operations. */
function newEntry(field: ListField, context: Context, count: number): unknown {
  if (field.kind === "pairs") {
    const [first = "", second = ""] = context.doc.players;
    return [first, second];
  }
  if (field.kind === "timings") return `night_${count + 1}`;
  if (field.kind === "expressions") return "";
  return Object.fromEntries(
    Object.entries(field.fields).map(([key, entry]) => [key, newRowValue(entry, field.fields, count, context)]),
  );
}

function ListEntry({ field, value, onChange, context }: ControlProps<ListField["kind"]>) {
  if (field.kind === "rows")
    return isRecord(value) && <FieldRows fields={field.fields} record={value} onChange={onChange} context={context} />;
  if (field.kind === "pairs")
    return <PairSelects field={{ kind: "pair", second: "→" }} value={value} onChange={onChange} context={context} />;
  const kind = field.kind === "timings" ? "timing" : "expression";
  return (
    <>
      <span>{field.label}</span>
      <FieldControl field={{ kind, label: field.label }} value={value} onChange={onChange} context={context} />
    </>
  );
}

function EntryList({ field, value, onChange, context }: ControlProps<ListField["kind"]>) {
  const pair = field.kind === "pairs";
  const item = pair ? "pair" : field.item;
  const add = "add" in field ? field.add : item;
  const stored = listOf(value);
  const rows = stored.length || item ? stored : listOf(field.empty);
  const set = (next: readonly unknown[]) => onChange(listValue(field, next));
  return (
    <>
      {field.kind === "rows" && field.label && <strong>{field.label}</strong>}
      {positioned(rows).map(({ key, index, entry }) => (
        <div className={pair ? "row" : "field-grid"} key={key}>
          <ListEntry field={field} value={entry} context={context} onChange={(next) => set(rows.with(index, next))} />
          {item && (
            <>
              {!pair && <span />}
              <button type="button" onClick={() => set(rows.toSpliced(index, 1))}>
                {pair ? "×" : `Remove ${item}`}
              </button>
            </>
          )}
        </div>
      ))}
      {item && rows.length < (field.max ?? Infinity) && (
        <button type="button" onClick={() => set([...rows, newEntry(field, context, rows.length)])}>
          + Add {add}
        </button>
      )}
    </>
  );
}

/** Shows the reports of the ability that a Philosopher gained. The ability belongs to the chosen role. */
function GainedAbility({ value, onChange, context }: ControlProps<"gained">) {
  const { doc, claim } = context;
  if (isRecord(value)) {
    return (
      <div className="gained-ability" role="group" aria-label="Gained ability">
        <div className="field-grid">
          <FieldRows
            fields={reportFields(typeOf(value))}
            record={value}
            onChange={onChange}
            context={{ doc, claim: { ...value, name: claim["name"] } }}
          />
        </div>
        <button type="button" onClick={() => onChange(undefined)}>
          Remove gained ability report
        </button>
      </div>
    );
  }
  const role = claim["role"];
  const type = typeof role === "string" && isCharacterName(role) ? structuredClaimTypeForRole(role) : undefined;
  if (type === undefined || type === "Philosopher") return null;
  return (
    <button type="button" onClick={() => onChange({ type, ...emptyRecord(reportFields(type)) })}>
      + Add gained ability report
    </button>
  );
}

/** The control of each field kind. */
const CONTROLS: { readonly [K in Kind]: (props: ControlProps<K>) => ReactNode } = {
  player: PlayerSelect,
  players: PlayerChecks,
  pair: PairSelects,
  pairs: EntryList,
  role: RoleSelect,
  roles: RoleList,
  guesses: GuessRows,
  timing: TimingSelect,
  timings: EntryList,
  text: TextInput,
  expression: ExpressionInput,
  expressions: EntryList,
  number: NumberInput,
  boolean: BooleanControl,
  enum: EnumSelect,
  rows: EntryList,
  gained: GainedAbility,
};

function FieldControl<K extends Kind>(props: ControlProps<K>): ReactNode {
  return CONTROLS[props.field.kind](props);
}

/** Shows each field that has a label or that is a block, as children of a field grid. */
function FieldRows<R extends FieldRecord>({
  fields,
  record,
  onChange,
  context,
}: {
  readonly fields: Fields;
  readonly record: R;
  readonly onChange: (record: R) => void;
  readonly context: Context;
}) {
  return Object.entries(fields).map(([key, field]) => {
    const block = BLOCK_KINDS.has(field.kind);
    if (field.label === undefined && !block) return null;
    const control = (
      <FieldControl
        field={field}
        value={record[key]}
        onChange={(value) => onChange({ ...record, [key]: value })}
        context={context}
      />
    );
    return block ? (
      <div key={key} className={styles.block} data-field={key}>
        {control}
      </div>
    ) : (
      <Fragment key={key}>
        <span>{field.label}</span>
        {control}
      </Fragment>
    );
  });
}

const { nightwatchmanPings, source, roleTiming, alignment, possibleActualRoles, heardWidowCall, knownEvilTwin } =
  SHARED_FIELDS;

/** Returns the fields about hidden roles that the script makes relevant for the claim. */
function hiddenRoleFields(doc: PuzzleDoc, claim: Claim): Fields {
  const role = claimRoleName(claim.type);
  const good = role !== undefined && alignmentOf(role) === "good";
  return {
    ...(doc.script.includes("Widow") && good ? { heardWidowCall } : {}),
    ...(doc.script.includes("Evil Twin") ? { knownEvilTwin } : {}),
  };
}

export function ClaimBody({
  doc,
  claim,
  onChange,
}: {
  readonly doc: PuzzleDoc;
  readonly claim: Claim;
  readonly onChange: (claim: Claim) => void;
}) {
  const change = (next: Claim) => {
    // The gained ability belongs to the chosen role. A new role removes it.
    const stale = next.type === "Philosopher" && claim.type === "Philosopher" && next.role !== claim.role;
    onChange(stale ? { ...next, gained: undefined } : next);
  };
  const grid = (fields: Fields) =>
    Object.keys(fields).length > 0 && (
      <div className="field-grid">
        <FieldRows fields={fields} record={claim} onChange={change} context={{ doc, claim }} />
      </div>
    );
  return (
    <div className={styles.root}>
      {grid(reportFields(claim.type))}
      {doc.script.includes("Nightwatchman") && grid({ nightwatchmanPings })}
      <details
        className="advanced-claim-fields"
        open={
          (claim.possibleActualRoles ?? []).length > 0 || claim.alignment !== undefined || claim.source !== undefined
        }
      >
        <summary>Advanced</summary>
        {grid({ source, roleTiming, alignment, possibleActualRoles })}
      </details>
      {grid(hiddenRoleFields(doc, claim))}
    </div>
  );
}
