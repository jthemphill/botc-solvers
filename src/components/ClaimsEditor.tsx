import styles from "./ClaimsEditor.module.css";
import { Fragment, type ReactNode } from "react";
import { alignmentOf, isCharacterName } from "../model/characters";
import { BLOCK_KINDS, type Field, type Fields, type Kind } from "../schema/claimField";
import { SHARED_FIELDS } from "../schema/claimSpec";
import {
  type Claim,
  claimFromRecord,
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
  strings,
  TextInput,
  TimingSelect,
} from "./ClaimControls";
import { RoleTypeahead, sortedRoleNames } from "./RolePicker";

export { makeEmptyClaim } from "../schema/puzzleDoc";

const CLAIM_TYPES = [...SUPPORTED_CLAIM_TYPES];
const CLAIM_ROLE_OPTIONS = sortedRoleNames(CLAIM_TYPES.map((type) => claimRoleName(type) ?? type));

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
        const type = CLAIM_TYPES.find((candidate) => (claimRoleName(candidate) ?? candidate) === role);
        if (type !== undefined) onChange(type);
      }}
      options={CLAIM_ROLE_OPTIONS}
      ariaLabel={ariaLabel}
      placeholder="Choose character…"
    />
  );
}

function PairRows({ value, onChange, context }: ControlProps<"pairs">) {
  const pairs = listOf(value).map(strings);
  const [first = "", second = ""] = context.doc.players;
  const set = (index: number, pair: readonly unknown[]) => onChange(pairs.map((old, i) => (i === index ? pair : old)));
  return (
    <>
      {positioned(pairs).map(({ key, index, entry: [left = "", right = ""] }) => (
        <div key={key} className="row">
          <PlayerSelect
            field={{ kind: "player", required: true }}
            value={left}
            onChange={(player) => set(index, [player, right])}
            context={context}
          />
          <span>→</span>
          <PlayerSelect
            field={{ kind: "player", aria: "→", required: true }}
            value={right}
            onChange={(player) => set(index, [left, player])}
            context={context}
          />
          <button type="button" onClick={() => onChange(pairs.filter((_, i) => i !== index))}>
            ×
          </button>
        </div>
      ))}
      <button type="button" onClick={() => onChange([...pairs, [first, second]])}>
        + Add pair
      </button>
    </>
  );
}

/** Shows a list of timings or of expressions. Each entry has the control of `entry`. */
function EntryList({
  field,
  value,
  onChange,
  context,
  entry,
  fresh,
}: ControlProps<"timings" | "expressions"> & { readonly entry: Field; readonly fresh: (count: number) => unknown }) {
  const entries = listOf(value);
  const set = (next: readonly unknown[]) => onChange(listValue(field, next));
  return (
    <>
      {positioned(entries).map(({ key, index, entry: current }) => (
        <div className="field-grid" key={key}>
          <span>{entry.label}</span>
          <FieldControl
            field={entry}
            value={current}
            onChange={(next) => set(entries.map((old, i) => (i === index ? next : old)))}
            context={context}
          />
          <span />
          <button type="button" onClick={() => set(entries.filter((_, i) => i !== index))}>
            Remove {field.item}
          </button>
        </div>
      ))}
      <button type="button" onClick={() => set([...entries, fresh(entries.length)])}>
        + Add {field.item}
      </button>
    </>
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

function Rows({ field, value, onChange, context }: ControlProps<"rows">) {
  const stored = listOf(value).filter(isRecord);
  // A list without row buttons always shows the rows of a new claim.
  const rows = stored.length === 0 && field.item === undefined ? listOf(field.empty).filter(isRecord) : stored;
  const set = (next: readonly FieldRecord[]) => onChange(listValue(field, next));
  const add = () => {
    const entries = Object.entries(field.fields).map(([key, entry]): [string, unknown] => [
      key,
      newRowValue(entry, field.fields, rows.length, context),
    ]);
    set([...rows, Object.fromEntries(entries)]);
  };
  return (
    <>
      {field.label !== undefined && <strong>{field.label}</strong>}
      {positioned(rows).map(({ key, index, entry }) => (
        <div className="field-grid" key={key}>
          <FieldRows
            fields={field.fields}
            record={entry}
            onChange={(row) => set(rows.map((old, i) => (i === index ? row : old)))}
            context={context}
          />
          {field.item !== undefined && <span />}
          {field.item !== undefined && (
            <button type="button" onClick={() => set(rows.filter((_, i) => i !== index))}>
              Remove {field.item}
            </button>
          )}
        </div>
      ))}
      {field.item !== undefined && rows.length < (field.max ?? Infinity) && (
        <button type="button" onClick={add}>
          + Add {field.add ?? field.item}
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
  pairs: PairRows,
  role: RoleSelect,
  roles: RoleList,
  guesses: GuessRows,
  timing: TimingSelect,
  timings: (props) => (
    <EntryList
      {...props}
      entry={{ kind: "timing", label: props.field.label }}
      fresh={(count) => `night_${count + 1}`}
    />
  ),
  text: TextInput,
  expression: ExpressionInput,
  expressions: (props) => (
    <EntryList {...props} entry={{ kind: "expression", label: props.field.label }} fresh={() => ""} />
  ),
  number: NumberInput,
  boolean: BooleanControl,
  enum: EnumSelect,
  rows: Rows,
  gained: GainedAbility,
};

function FieldControl<K extends Kind>(props: ControlProps<K>): ReactNode {
  return CONTROLS[props.field.kind](props);
}

/** Shows each field that has a label or that is a block, as children of a field grid. */
function FieldRows({
  fields,
  record,
  onChange,
  context,
}: {
  readonly fields: Fields;
  readonly record: FieldRecord;
  readonly onChange: (record: FieldRecord) => void;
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
  const change = (record: FieldRecord) => {
    const next = claimFromRecord(record);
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
