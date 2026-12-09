import { Fragment, useId } from "react";
import { DslError, lex } from "../dsl/lex";
import { parse } from "../dsl/parse";
import { CHARACTERS, isCharacterName } from "../model/characters";
import type { Field, Kind } from "../schema/claimField";
import { isTiming } from "../model/timing";
import { type FieldRecord, isRecord, listOf, listValue, type PuzzleDoc } from "../schema/puzzleDoc";
import { jugglerGuessRoleOptions } from "../state/scriptRoles";
import { RoleListEditor, RoleTypeahead, sortedRoleNames } from "./RolePicker";
import { timingLabel } from "./summaryFormat";

const TIMINGS = Array.from({ length: 10 }, (_, index) => [`night_${index + 1}`, `day_${index + 1}`]).flat();

/** The puzzle and the claim or gained ability that contains the field. */
export type Context = { readonly doc: PuzzleDoc; readonly claim: FieldRecord };

export type ControlProps<K extends Kind> = {
  readonly field: Field<K>;
  readonly value: unknown;
  readonly onChange: (value: unknown) => void;
  readonly context: Context;
};

export function strings(value: unknown): string[] {
  return listOf(value).filter((entry) => typeof entry === "string");
}

function expressionError(source: string): string | undefined {
  if (source.trim() === "") return undefined;
  try {
    parse(lex(source));
    return undefined;
  } catch (error) {
    if (error instanceof DslError) return `${error.message} (col ${error.span.start + 1})`;
    return error instanceof Error ? error.message : String(error);
  }
}

export function PlayerSelect({ field, value, onChange, context }: ControlProps<"player">) {
  const { doc, claim } = context;
  const players = field.notSelf === true ? doc.players.filter((player) => player !== claim["name"]) : doc.players;
  const absent = field.required === true ? "" : undefined;
  return (
    <select
      aria-label={field.aria ?? field.label ?? "Player"}
      value={typeof value === "string" ? value : ""}
      onChange={(event) => onChange(event.target.value === "" ? absent : event.target.value)}
    >
      <option value="">—</option>
      {players.map((player) => (
        <option key={player} value={player}>
          {player}
        </option>
      ))}
    </select>
  );
}

export function PlayerChecks({ field, value, onChange, context }: ControlProps<"players">) {
  const { doc, claim } = context;
  const players = field.notSelf === true ? doc.players.filter((player) => player !== claim["name"]) : doc.players;
  const selected = strings(value);
  const full = field.max !== undefined && selected.length >= field.max;
  return (
    <div className="row">
      {players.map((player) => {
        const checked = selected.includes(player);
        const next = checked ? selected.filter((other) => other !== player) : [...selected, player];
        return (
          <label key={player}>
            <input
              type="checkbox"
              checked={checked}
              disabled={!checked && full}
              onChange={() => onChange(listValue(field, next))}
            />
            {player}
          </label>
        );
      })}
    </div>
  );
}

/** Shows the two players of a pair as two fields of the grid. */
export function PairSelects({ field, value, onChange, context }: ControlProps<"pair">) {
  const [left = "", right = ""] = strings(value);
  return (
    <>
      <PlayerSelect
        field={{ kind: "player", label: field.label, required: true }}
        value={left}
        onChange={(player) => onChange([player, right])}
        context={context}
      />
      <span>{field.second}</span>
      <PlayerSelect
        field={{ kind: "player", label: field.second, required: true }}
        value={right}
        onChange={(player) => onChange([left, player])}
        context={context}
      />
    </>
  );
}

export function RoleSelect({ field, value, onChange, context }: ControlProps<"role">) {
  const { script } = context.doc;
  const roles = field.only === undefined ? script : script.filter((role) => CHARACTERS[role].type === field.only);
  return (
    <RoleTypeahead
      value={typeof value === "string" ? value : undefined}
      onChange={(role) => {
        if (isCharacterName(role)) onChange(role);
        else if (field.required !== true) onChange(undefined);
      }}
      allowEmpty={field.required !== true}
      options={sortedRoleNames(roles)}
      ariaLabel={field.aria ?? field.label}
    />
  );
}

export function RoleList({ field, value, onChange, context }: ControlProps<"roles">) {
  return (
    <RoleListEditor
      value={strings(value)}
      onChange={(roles) => onChange(listValue(field, roles.filter(isCharacterName)))}
      options={sortedRoleNames(context.doc.script)}
      label={field.aria ?? field.label ?? "Roles"}
      maxSelections={field.max}
    />
  );
}

export function GuessRows({ value, onChange, context }: ControlProps<"guesses">) {
  const guesses = isRecord(value) ? value : {};
  const set = (player: string, role: string) => {
    const { [player]: _old, ...rest } = guesses;
    onChange(isCharacterName(role) ? { ...rest, [player]: role } : rest);
  };
  return (
    <div className="juggler-guesses">
      {context.doc.players.map((player) => {
        const role = guesses[player];
        return (
          <Fragment key={player}>
            <span className="juggler-guess-player">{player}</span>
            <RoleTypeahead
              value={typeof role === "string" ? role : undefined}
              onChange={(next) => set(player, next)}
              allowEmpty
              options={sortedRoleNames(jugglerGuessRoleOptions(context.doc, player))}
              ariaLabel={`${player} Juggler guessed role`}
            />
          </Fragment>
        );
      })}
    </div>
  );
}

export function TimingSelect({ field, value, onChange }: ControlProps<"timing">) {
  const absent = field.blank === undefined ? (field.fallback ?? "night_1") : "";
  return (
    <select
      aria-label={field.aria ?? field.label}
      value={typeof value === "string" ? value : absent}
      onChange={(event) => onChange(isTiming(event.target.value) ? event.target.value : undefined)}
    >
      {field.blank !== undefined && <option value="">{field.blank}</option>}
      {TIMINGS.map((timing) => (
        <option key={timing} value={timing}>
          {timingLabel(timing)}
        </option>
      ))}
    </select>
  );
}

export function ExpressionInput({ field, value, onChange }: ControlProps<"expression">) {
  const source = typeof value === "string" ? value : "";
  const error = expressionError(source);
  return (
    <div>
      <textarea aria-label={field.label} value={source} onChange={(event) => onChange(event.target.value)} />
      {error !== undefined && <div className="error">{error}</div>}
    </div>
  );
}

export function NumberInput({ field, value, onChange }: ControlProps<"number">) {
  const absent = field.required === true ? 0 : undefined;
  return (
    <input
      aria-label={field.label}
      type="number"
      min={field.min}
      value={typeof value === "number" ? value : ""}
      onChange={(event) => onChange(event.target.value === "" ? absent : Number(event.target.value))}
    />
  );
}

function RadioTiles({ field, value, onChange }: ControlProps<"boolean">) {
  const name = useId();
  return (
    <div className="radio-tile-group" role="radiogroup" aria-label={field.label}>
      {[true, false].map((option) => {
        const text = field.options?.[option ? 0 : 1] ?? String(option);
        return (
          <label key={text} className={`radio-tile ${text.toLowerCase()}`}>
            <input type="radio" name={name} checked={value === option} onChange={() => onChange(option)} />
            <span>{text}</span>
          </label>
        );
      })}
    </div>
  );
}

export function BooleanControl(props: ControlProps<"boolean">) {
  const { field, value, onChange } = props;
  if (field.tiles === true) return <RadioTiles {...props} />;
  if (field.options === undefined) {
    const off = field.required === true ? false : undefined;
    return (
      <input
        type="checkbox"
        aria-label={field.label}
        checked={value === true}
        onChange={(event) => onChange(event.target.checked ? true : off)}
      />
    );
  }
  return (
    <select
      aria-label={field.label}
      value={typeof value === "boolean" ? String(value) : ""}
      onChange={(event) => onChange(event.target.value === "" ? undefined : event.target.value === "true")}
    >
      {field.required !== true && <option value="">-</option>}
      <option value="true">{field.options[0]}</option>
      <option value="false">{field.options[1]}</option>
    </select>
  );
}

export function EnumSelect({ field, value, onChange }: ControlProps<"enum">) {
  return (
    <select
      aria-label={field.label}
      value={typeof value === "string" ? value : ""}
      onChange={(event) => onChange(event.target.value === "" ? undefined : event.target.value)}
    >
      {field.required !== true && <option value="">-</option>}
      {field.options.map((option) => (
        <option key={option} value={option}>
          {option}
        </option>
      ))}
    </select>
  );
}

export function TextInput({ field, value, onChange }: ControlProps<"text">) {
  return (
    <input
      aria-label={field.aria ?? field.label}
      value={typeof value === "string" ? value : ""}
      onChange={(event) => onChange(event.target.value === "" ? undefined : event.target.value)}
    />
  );
}
