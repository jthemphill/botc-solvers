import styles from "./RolePicker.module.css";
import { useId, useLayoutEffect, useState, type KeyboardEvent } from "react";
import { CharacterArt, characterColor } from "./CharacterArt";
import { canonicalRoleName, normalizeRoleName } from "../state/scriptRoles";

export function sortedRoleNames(roles: readonly string[]): string[] {
  const names = [...new Set(roles)];
  names.sort((left, right) => left.localeCompare(right));
  return names;
}

type TypeaheadProps = {
  value: string | undefined;
  onChange: (value: string) => void;
  options: readonly string[];
  allowEmpty?: boolean;
  ariaLabel?: string;
  placeholder?: string;
};

/** The open list of suggestions. `typed` is the text that the user typed. `index` is the active suggestion. */
type Suggesting = { typed?: string; above: boolean; index: number };

/** Tells if the list must open above the control because there is no room below. */
function opensAbove(input: HTMLInputElement): boolean {
  const box = input.getBoundingClientRect();
  return box.top > 240 && window.innerHeight - box.bottom < 180;
}

function useTypeahead({ value, onChange, options, allowEmpty = false }: TypeaheadProps) {
  const current = value ?? "";
  const canonical = canonicalRoleName(value);
  const roles = sortedRoleNames(canonical === undefined ? options : [canonical, ...options]);
  const [list, setList] = useState<Suggesting>();
  // The control shows the value when the user does not type.
  const draft = list?.typed ?? current;
  const query = draft === current ? "" : normalizeRoleName(draft);
  const matches = query ? roles.filter((role) => normalizeRoleName(role).includes(query)) : roles;
  const active = list && matches[list.index];

  const resolve = (raw: string) =>
    canonicalRoleName(raw) ?? roles.find((role) => role.toLowerCase() === raw.trim().toLowerCase()) ?? raw.trim();
  const open = (input: HTMLInputElement, typed?: string) => {
    const index = typed === undefined ? Math.max(0, roles.indexOf(current)) : 0;
    setList({ typed, above: opensAbove(input), index });
  };
  const commit = (raw: string) => {
    const role = resolve(raw);
    setList(undefined);
    if (role !== current && ((allowEmpty && !role) || roles.includes(role))) onChange(role);
  };
  const type = (input: HTMLInputElement) => {
    const role = resolve(input.value);
    // A complete name selects the character if the name is not the start of a different name.
    if (roles.includes(role) && !roles.some((other) => other !== role && other.startsWith(role))) commit(role);
    else {
      open(input, input.value);
      if (allowEmpty && !input.value && value) onChange("");
    }
  };
  const move = (input: HTMLInputElement, step: number) => {
    if (!list) open(input);
    else if (matches.length) setList({ ...list, index: (list.index + step + matches.length) % matches.length });
  };
  return { draft, list, matches, active, open, commit, type, move, close: () => setList(undefined) };
}

type SuggestionsProps = {
  id: string;
  roles: readonly string[];
  list: Suggesting;
  /** Gives the element identifier of a suggestion. */
  optionId: (role: string) => string;
  onPick: (role: string) => void;
};

function Suggestions({ id, roles, list, optionId, onPick }: SuggestionsProps) {
  const active = roles[list.index];
  const activeId = active === undefined ? undefined : optionId(active);
  // Scrolls the list to show the active suggestion.
  useLayoutEffect(() => {
    const option = activeId === undefined ? null : document.getElementById(activeId);
    const box = option?.parentElement;
    if (!option || !box) return;
    const bottom = option.offsetTop + option.offsetHeight - box.clientHeight;
    box.scrollTop = Math.min(option.offsetTop, Math.max(box.scrollTop, bottom));
  }, [activeId]);
  return (
    <ul
      id={id}
      role="listbox"
      aria-label="Character suggestions"
      data-above={list.above}
      onMouseDown={(event) => event.preventDefault()}
    >
      {roles.map((role) => (
        <li
          role="option"
          data-ability={role}
          aria-selected={role === active}
          key={role}
          id={optionId(role)}
          onClick={(event) => {
            // A label that contains the list must not open the list again.
            event.preventDefault();
            onPick(role);
          }}
          data-color={characterColor(role)}
        >
          <CharacterArt role={role} />
          {role}
        </li>
      ))}
      {roles.length === 0 && <li role="presentation">No matching character</li>}
    </ul>
  );
}

export function RoleTypeahead(props: TypeaheadProps) {
  const listId = useId();
  const optionId = (role: string) => `${listId}-${normalizeRoleName(role)}`;
  const { draft, list, matches, active, open, commit, type, move, close } = useTypeahead(props);
  const keyDown = (event: KeyboardEvent<HTMLInputElement>) => {
    switch (event.key) {
      case "ArrowDown":
      case "ArrowUp":
        move(event.currentTarget, event.key === "ArrowDown" ? 1 : -1);
        break;
      case "Enter":
        commit(active ?? draft);
        break;
      case "Escape":
        // A closed list lets the key close the panel that contains the control.
        if (!list) return;
        close();
        break;
      default:
        return;
    }
    event.preventDefault();
  };
  return (
    <div className={styles.picker}>
      <input
        type="text"
        role="combobox"
        autoComplete="off"
        value={draft}
        aria-label={props.ariaLabel ?? "Role"}
        placeholder={props.placeholder ?? "Role"}
        aria-autocomplete="list"
        aria-expanded={list !== undefined}
        aria-controls={list && listId}
        aria-activedescendant={active === undefined ? undefined : optionId(active)}
        onFocus={(event) => open(event.currentTarget)}
        onClick={(event) => {
          if (!list) open(event.currentTarget);
        }}
        onChange={(event) => type(event.target)}
        onBlur={() => commit(draft)}
        onKeyDown={keyDown}
      />
      {list && <Suggestions id={listId} roles={matches} list={list} optionId={optionId} onPick={commit} />}
    </div>
  );
}

type ListProps = {
  value: readonly string[];
  onChange: (value: readonly string[]) => void;
  options: readonly string[];
  label: string;
  maxSelections?: number;
};

export function RoleListEditor({ value, onChange, options, label, maxSelections = Infinity }: ListProps) {
  const selected = sortedRoleNames(value);
  return (
    <div className={`${styles.root} role-list-editor`}>
      <div className="role-chip-list" aria-label={label}>
        {selected.map((role) => (
          <button
            key={role}
            type="button"
            className="role-chip"
            onClick={() => onChange(selected.filter((entry) => entry !== role))}
          >
            <CharacterArt role={role} />
            {role}
            <span aria-hidden="true">×</span>
          </button>
        ))}
        {selected.length === 0 && <span className="role-chip-empty">No roles selected.</span>}
      </div>
      {selected.length < maxSelections && (
        <RoleTypeahead
          value=""
          onChange={(role) => {
            if (role) onChange([...selected, role]);
          }}
          options={options.filter((role) => !selected.includes(role))}
          allowEmpty
          ariaLabel={`Add ${label}`}
          placeholder="Add role"
        />
      )}
    </div>
  );
}
