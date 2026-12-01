import styles from "./RolePicker.module.css";
import { useEffect, useId, useLayoutEffect, useMemo, useState, type KeyboardEvent } from "react";
import { CharacterArt, characterColor } from "./CharacterArt";
import { canonicalRoleName, normalizeRoleName } from "../state/scriptRoles";

export function sortedRoleNames(roles: readonly string[]): string[] {
  return [...new Set(roles)].sort((left, right) => left.localeCompare(right));
}

function roleOptionsWithValue(options: readonly string[], value: string | undefined): string[] {
  const canonicalValue = canonicalRoleName(value);
  return sortedRoleNames(canonicalValue === undefined ? options : [canonicalValue, ...options]);
}

export function RoleTypeahead({
  value,
  onChange,
  options,
  allowEmpty = false,
  ariaLabel = "Role",
  placeholder = "Role",
}: {
  value: string | undefined;
  onChange: (value: string) => void;
  options: readonly string[];
  allowEmpty?: boolean;
  ariaLabel?: string;
  placeholder?: string;
}) {
  const listId = useId();
  const roleOptions = useMemo(() => roleOptionsWithValue(options, value), [options, value]);
  const [draft, setDraft] = useState(value ?? "");
  const [open, setOpen] = useState(false);
  const [above, setAbove] = useState(false);
  const [index, setIndex] = useState(0);
  const query = draft === value ? "" : normalizeRoleName(draft);
  const matches = open && query ? roleOptions.filter((role) => normalizeRoleName(role).includes(query)) : roleOptions;
  const resolve = (raw: string) =>
    canonicalRoleName(raw) ?? roleOptions.find((role) => role.toLowerCase() === raw.trim().toLowerCase()) ?? raw.trim();
  const active = open ? matches[index] : undefined;
  const activeId = active ? `${listId}-${index}` : undefined;

  useEffect(() => setDraft(value ?? ""), [value]);
  useLayoutEffect(() => {
    if (!activeId) return;
    const option = document.getElementById(activeId);
    const list = option?.parentElement;
    if (option && list) {
      if (option.offsetTop < list.scrollTop) list.scrollTop = option.offsetTop;
      else if (option.offsetTop + option.offsetHeight > list.scrollTop + list.clientHeight)
        list.scrollTop = option.offsetTop + option.offsetHeight - list.clientHeight;
    }
  }, [activeId, active]);

  const reveal = (input: HTMLInputElement) => {
    const rect = input.getBoundingClientRect();
    setAbove(rect.top > 240 && window.innerHeight - rect.bottom < 180);
    setOpen(true);
    setIndex(Math.max(0, roleOptions.indexOf(value ?? "")));
  };

  const commit = (raw = draft) => {
    const role = resolve(raw);
    const valid = (allowEmpty && !role) || roleOptions.includes(role);
    setOpen(false);
    setDraft(valid ? role : (value ?? ""));
    if (valid && role !== (value ?? "")) onChange(role);
  };

  const handleKeyDown = (event: KeyboardEvent<HTMLInputElement>) => {
    switch (event.key) {
      case "ArrowDown":
      case "ArrowUp":
        event.preventDefault();
        if (!open) reveal(event.currentTarget);
        else if (matches.length) {
          const move = event.key === "ArrowDown" ? 1 : -1;
          setIndex((index + move + matches.length) % matches.length);
        }
        break;
      case "Enter":
        event.preventDefault();
        commit(active ?? draft);
        break;
      case "Escape":
        if (!open) return;
        event.preventDefault();
        setDraft(value ?? "");
        setOpen(false);
    }
  };

  return (
    <div className={styles.picker}>
      <input
        type="text"
        role="combobox"
        autoComplete="off"
        value={draft}
        aria-label={ariaLabel}
        placeholder={placeholder}
        aria-autocomplete="list"
        aria-expanded={open}
        aria-controls={open ? listId : undefined}
        aria-activedescendant={activeId}
        onFocus={(event) => reveal(event.currentTarget)}
        onClick={(event) => {
          if (!open) reveal(event.currentTarget);
        }}
        onChange={(event) => {
          const input = event.target.value;
          setDraft(input);
          setOpen(true);
          setIndex(0);
          const role = resolve(input);
          if (
            role &&
            roleOptions.includes(role) &&
            !roleOptions.some((candidate) => candidate !== role && candidate.startsWith(role))
          )
            commit(role);
          else if (allowEmpty && !input && value) onChange("");
        }}
        onBlur={() => commit()}
        onKeyDown={handleKeyDown}
      />
      {open && (
        <ul
          id={listId}
          role="listbox"
          aria-label="Character suggestions"
          data-above={above}
          onMouseDown={(event) => event.preventDefault()}
        >
          {matches.map((role, i) => (
            <li
              role="option"
              data-ability={role}
              aria-selected={i === index}
              key={role}
              id={`${listId}-${i}`}
              onClick={(event) => {
                event.preventDefault();
                commit(role);
              }}
              data-color={characterColor(role)}
            >
              <CharacterArt role={role} />
              {role}
            </li>
          ))}
          {!matches.length && <li role="presentation">No matching character</li>}
        </ul>
      )}
    </div>
  );
}

export function RoleListEditor({
  value,
  onChange,
  options,
  label,
  maxSelections,
}: {
  value: readonly string[];
  onChange: (value: readonly string[]) => void;
  options: readonly string[];
  label: string;
  maxSelections?: number;
}) {
  const [addKey, setAddKey] = useState(0);
  const selected = sortedRoleNames(value);
  const selectedSet = new Set(selected);
  const availableOptions = sortedRoleNames(options.filter((role) => !selectedSet.has(role)));
  const atLimit = maxSelections !== undefined && selected.length >= maxSelections;

  const addRole = (role: string) => {
    if (role === "" || selectedSet.has(role) || atLimit) return;
    onChange([...selected, role]);
    setAddKey((key) => key + 1);
  };

  const removeRole = (role: string) => {
    onChange(selected.filter((entry) => entry !== role));
  };

  return (
    <div className={`${styles.root} role-list-editor`}>
      <div className="role-chip-list" aria-label={label}>
        {selected.map((role) => (
          <button key={role} type="button" className="role-chip" onClick={() => removeRole(role)}>
            <CharacterArt role={role} />
            {role}
            <span aria-hidden="true">×</span>
          </button>
        ))}
        {selected.length === 0 && <span className="role-chip-empty">No roles selected.</span>}
      </div>
      {!atLimit && (
        <RoleTypeahead
          key={addKey}
          value=""
          onChange={addRole}
          options={availableOptions}
          allowEmpty
          ariaLabel={`Add ${label}`}
          placeholder="Add role"
        />
      )}
    </div>
  );
}
