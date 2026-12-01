import styles from "./HiddenRolesEditor.module.css";
import { useEffect, useMemo, useRef, useState, type Dispatch } from "react";
import { ROLE_CLASSES } from "../model/roleRegistry";
import { LockKeyhole, Plus, X } from "lucide-react";
import { CharacterArt, CharacterTag, characterColor } from "./CharacterArt";
import { CharacterType } from "../model/core";
import { STANDARD_SETUP_COUNTS } from "../model/setup";
import type { PuzzleDoc } from "../schema/puzzleDoc";
import type { PuzzleAction } from "../state/puzzleDoc";
import { ALL_ROLE_NAMES, canonicalRoleName, protectedScriptRoles } from "../state/scriptRoles";
import { RoleTypeahead, sortedRoleNames } from "./RolePicker";

interface Props {
  doc: PuzzleDoc;
  dispatch: Dispatch<PuzzleAction>;
}

export function claimedRoles(doc: PuzzleDoc): string[] {
  return sortedRoleNames(
    doc.claims.flatMap((claim) => {
      const role = canonicalRoleName(claim.type);
      return role === undefined ? [] : [role];
    }),
  );
}

export function hiddenRoles(doc: PuzzleDoc): string[] {
  const publicRoles = new Set(claimedRoles(doc));
  return sortedRoleNames(doc.script.filter((role) => !publicRoles.has(role)));
}

export function baseSetup(doc: PuzzleDoc) {
  return doc.setup === "none" || doc.setup === "atheist" ? undefined : STANDARD_SETUP_COUNTS.get(doc.players.length);
}

export function HiddenRolesEditor({ doc, dispatch }: Props) {
  const baseCounts = baseSetup(doc);
  const [addKey, setAddKey] = useState(0);
  const [pickerOpen, setPickerOpen] = useState(false);
  const [query, setQuery] = useState("");
  const [category, setCategory] = useState("");
  const dialog = useRef<HTMLDialogElement>(null);
  useEffect(() => {
    if (pickerOpen) dialog.current?.showModal();
    else dialog.current?.close();
  }, [pickerOpen]);
  const publicRoles = useMemo(() => claimedRoles(doc), [doc]);
  const publicRoleSet = useMemo(() => new Set(publicRoles), [publicRoles]);
  const roles = useMemo(() => hiddenRoles(doc), [doc]);
  const roleSet = useMemo(() => new Set(roles), [roles]);
  const lockedRoleSet = useMemo(
    () => new Set(protectedScriptRoles(doc).filter((role) => !publicRoleSet.has(role))),
    [doc, publicRoleSet],
  );
  const availableRoles = useMemo(
    () => ALL_ROLE_NAMES.filter((role) => !publicRoleSet.has(role) && !roleSet.has(role)),
    [publicRoleSet, roleSet],
  );

  const addRole = (role: string) => {
    if (!role || roleSet.has(role) || publicRoleSet.has(role)) return;
    dispatch({ type: "setScript", script: [...doc.script, role] });
    setAddKey((key) => key + 1);
  };

  const removeRole = (role: string) => {
    if (lockedRoleSet.has(role)) return;
    dispatch({ type: "setScript", script: doc.script.filter((entry) => entry !== role) });
  };

  return (
    <section id="hidden-roles" className={`${styles.root} paper-card hidden-roles-editor`}>
      <header className="section-heading">
        <div>
          <span className="eyebrow">Character pool</span>
          <h2>Character script</h2>
        </div>
        <button type="button" aria-label="Choose hidden roles" onClick={() => setPickerOpen(true)}>
          <Plus size={14} aria-hidden="true" />
          Choose roles
        </button>
      </header>
      <p className="lede">Include every character that could be in play.</p>
      <h3>Claimed characters</h3>
      <p>These characters are included automatically.</p>
      <div className="hidden-role-chips">
        {publicRoles.map((role) => (
          <CharacterTag key={role} role={role} help />
        ))}
        {!publicRoles.length && <p className="palette-empty">Add a claim in the player roster.</p>}
      </div>

      <h3>Potential hidden roles</h3>
      <div className="hidden-role-chips" aria-label="Potential hidden roles">
        {roles.map((role) => {
          const locked = lockedRoleSet.has(role);
          return (
            <button
              key={role}
              data-color={characterColor(role)}
              type="button"
              className={`hidden-role-chip${locked ? " locked" : ""}`}
              onClick={() => removeRole(role)}
              disabled={locked}
              data-ability={role}
              data-hint={locked ? "Used by a report or constraint." : "Select to remove this character."}
            >
              <CharacterArt role={role} />
              <span>{role}</span>
              {locked ? <LockKeyhole size={12} aria-hidden="true" /> : <X size={13} aria-hidden="true" />}
            </button>
          );
        })}
        {roles.length === 0 && <p className="palette-empty">No hidden roles selected.</p>}
      </div>

      <label className="hidden-role-add">
        <span>Add hidden role</span>
        <RoleTypeahead
          key={addKey}
          value=""
          onChange={addRole}
          options={availableRoles}
          allowEmpty
          ariaLabel="Add hidden role"
          placeholder="Search roles"
        />
      </label>
      <h3>{baseCounts ? "Base setup" : "Characters on the script"}</h3>
      <SetupCountSummary setupCounts={baseCounts ?? countScriptRoles(doc.script)} />
      <dialog
        className="hidden-roles-dialog"
        ref={dialog}
        aria-label="Choose hidden roles"
        onCancel={() => setPickerOpen(false)}
        onClose={() => setPickerOpen(false)}
      >
        <header>
          <div>
            <h2>Hidden roles</h2>
            <p>Choose every character that could be in play.</p>
          </div>
          <button type="button" aria-label="Close hidden role picker" onClick={() => setPickerOpen(false)}>
            Done
          </button>
        </header>
        <input
          type="search"
          aria-label="Search hidden roles"
          placeholder="Search all characters…"
          value={query}
          onChange={(event) => setQuery(event.target.value)}
        />
        <div className="hidden-role-categories" aria-label="Character types">
          {[
            ["", "All"],
            ["outsider", "Outsiders"],
            ["minion", "Minions"],
            ["demon", "Demons"],
            ["townsfolk", "Townsfolk"],
          ].map(([value, label]) => (
            <button
              type="button"
              key={value}
              aria-pressed={category === value && !query}
              onClick={() => {
                setCategory(value!);
                setQuery("");
              }}
            >
              {label}
            </button>
          ))}
        </div>
        <div className="hidden-role-options">
          {sortedRoleNames(ALL_ROLE_NAMES)
            .filter(
              (role) =>
                !publicRoleSet.has(role) &&
                (query
                  ? role.toLowerCase().includes(query.toLowerCase())
                  : !category || ROLE_CLASSES.get(role)?.characterType === category),
            )
            .map((role) => (
              <label key={role} data-ability={role} className={roleSet.has(role) ? "chosen" : ""}>
                <input
                  type="checkbox"
                  aria-label={role}
                  checked={roleSet.has(role)}
                  disabled={lockedRoleSet.has(role)}
                  onChange={(event) => (event.target.checked ? addRole(role) : removeRole(role))}
                />
                <span>
                  <CharacterArt role={role} /> {role}
                </span>
                {lockedRoleSet.has(role) && <small>Used in a report</small>}
              </label>
            ))}
        </div>
        <footer>{roles.length} hidden roles selected · claimed roles are included automatically.</footer>
      </dialog>
    </section>
  );
}

export function SetupCountSummary({ setupCounts }: { setupCounts: Record<CharacterType, number> }) {
  return (
    <div className="setup-counts" aria-label="Setup role counts">
      <SetupCountPill label="Townsfolk" count={setupCounts.townsfolk} />
      <SetupCountPill label="Outsider" count={setupCounts.outsider} />
      <SetupCountPill label="Minion" count={setupCounts.minion} tone="evil" />
      <SetupCountPill label="Demon" count={setupCounts.demon} tone="evil" />
    </div>
  );
}

function SetupCountPill({ label, count, tone = "good" }: { label: string; count: number; tone?: "good" | "evil" }) {
  return (
    <span className={`setup-count-pill ${tone}`} aria-label={`${count} ${label}`}>
      <strong>{count}</strong>
      {label}
      {count !== 1 && label !== "Townsfolk" && "s"}
    </span>
  );
}

function countScriptRoles(script: readonly string[]): Record<CharacterType, number> {
  const counts: Record<CharacterType, number> = {
    [CharacterType.Townsfolk]: 0,
    [CharacterType.Outsider]: 0,
    [CharacterType.Minion]: 0,
    [CharacterType.Demon]: 0,
  };
  for (const role of script) {
    const characterType = ROLE_CLASSES.get(role)?.characterType;
    if (characterType !== undefined) counts[characterType] += 1;
  }
  return counts;
}
