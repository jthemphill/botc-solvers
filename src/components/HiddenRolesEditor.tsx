import styles from "./HiddenRolesEditor.module.css";
import { useState, type Dispatch } from "react";
import { LockKeyhole, Plus, X } from "lucide-react";
import { CharacterArt, CharacterTag, characterColor } from "./CharacterArt";
import { CHARACTERS, isCharacterName, type CharacterType } from "../model/characters";
import { STANDARD_SETUP_COUNTS } from "../model/setup";
import type { PuzzleDoc } from "../schema/puzzleDoc";
import type { PuzzleAction } from "../state/puzzleDoc";
import { ALL_ROLE_NAMES, canonicalRoleName, protectedScriptRoles } from "../state/scriptRoles";
import { Modal } from "./Modal";
import { RoleTypeahead, sortedRoleNames } from "./RolePicker";

type Props = {
  doc: PuzzleDoc;
  dispatch: Dispatch<PuzzleAction>;
};
type Counts = Readonly<Record<CharacterType, number>>;

const TYPES = [
  { type: "townsfolk", label: "Townsfolk", plural: "Townsfolk", tone: "good" },
  { type: "outsider", label: "Outsider", plural: "Outsiders", tone: "good" },
  { type: "minion", label: "Minion", plural: "Minions", tone: "evil" },
  { type: "demon", label: "Demon", plural: "Demons", tone: "evil" },
] as const;

/** The filters of the picker. The filter with no type shows all characters. */
const CATEGORIES: readonly { type?: CharacterType; label: string }[] = [
  { label: "All" },
  { type: "outsider", label: "Outsiders" },
  { type: "minion", label: "Minions" },
  { type: "demon", label: "Demons" },
  { type: "townsfolk", label: "Townsfolk" },
];

function typeOf(role: string): CharacterType | undefined {
  return isCharacterName(role) ? CHARACTERS[role].type : undefined;
}

function claimedRoles(doc: PuzzleDoc): string[] {
  return sortedRoleNames(
    doc.claims.flatMap((claim) => {
      const role = canonicalRoleName(claim.type);
      return role === undefined ? [] : [role];
    }),
  );
}

export function hiddenRoles(doc: PuzzleDoc): string[] {
  const claimed = claimedRoles(doc);
  return sortedRoleNames(doc.script.filter((role) => !claimed.includes(role)));
}

export function baseSetup(doc: PuzzleDoc): Counts | undefined {
  return doc.setup === "none" || doc.setup === "atheist" ? undefined : STANDARD_SETUP_COUNTS.get(doc.players.length);
}

function countScriptRoles(script: readonly string[]): Counts {
  const counts = { townsfolk: 0, outsider: 0, minion: 0, demon: 0 };
  for (const role of script) {
    const type = typeOf(role);
    if (type) counts[type] += 1;
  }
  return counts;
}

export function SetupCountSummary({ setupCounts }: { setupCounts: Counts }) {
  return (
    <div className="setup-counts" aria-label="Setup role counts">
      {TYPES.map(({ type, label, plural, tone }) => (
        <span key={type} className={`setup-count-pill ${tone}`} aria-label={`${setupCounts[type]} ${label}`}>
          <strong>{setupCounts[type]}</strong>
          {setupCounts[type] === 1 ? label : plural}
        </span>
      ))}
    </div>
  );
}

type ScriptProps = {
  /** The hidden roles of the script. */
  hidden: readonly string[];
  /** The hidden roles that a report or a constraint uses. The user cannot remove them. */
  locked: readonly string[];
  /** Adds the role to the script or removes it. */
  onToggle: (role: string, include: boolean) => void;
};

function HiddenRoleChips({ hidden, locked, onToggle }: ScriptProps) {
  return (
    <div className="hidden-role-chips" aria-label="Potential hidden roles">
      {hidden.map((role) => {
        const fixed = locked.includes(role);
        return (
          <button
            key={role}
            data-color={characterColor(role)}
            type="button"
            className={`hidden-role-chip${fixed ? " locked" : ""}`}
            onClick={() => onToggle(role, false)}
            disabled={fixed}
            data-ability={role}
            data-hint={fixed ? "Used by a report or constraint." : "Select to remove this character."}
          >
            <CharacterArt role={role} />
            <span>{role}</span>
            {fixed ? <LockKeyhole size={12} aria-hidden="true" /> : <X size={13} aria-hidden="true" />}
          </button>
        );
      })}
      {hidden.length === 0 && <p className="palette-empty">No hidden roles selected.</p>}
    </div>
  );
}

function RoleOption({ role, hidden, locked, onToggle }: ScriptProps & { role: string }) {
  const chosen = hidden.includes(role);
  return (
    <label data-ability={role} className={chosen ? "chosen" : ""}>
      <input
        type="checkbox"
        aria-label={role}
        checked={chosen}
        disabled={locked.includes(role)}
        onChange={(event) => onToggle(role, event.target.checked)}
      />
      <span>
        <CharacterArt role={role} /> {role}
      </span>
      {locked.includes(role) && <small>Used in a report</small>}
    </label>
  );
}

type PickerProps = ScriptProps & { claimed: readonly string[]; onClose: () => void };

function RolePickerDialog({ hidden, locked, claimed, onToggle, onClose }: PickerProps) {
  const [query, setQuery] = useState("");
  const [category, setCategory] = useState<CharacterType>();
  const shown = ALL_ROLE_NAMES.filter((role) => {
    if (claimed.includes(role)) return false;
    return query ? role.toLowerCase().includes(query.toLowerCase()) : !category || typeOf(role) === category;
  });
  return (
    <Modal className="hidden-roles-dialog" aria-label="Choose hidden roles" onClose={onClose}>
      <header>
        <div>
          <h2>Hidden roles</h2>
          <p>Choose every character that could be in play.</p>
        </div>
        <button type="button" aria-label="Close hidden role picker" onClick={onClose}>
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
        {CATEGORIES.map(({ type, label }) => (
          <button
            type="button"
            key={label}
            aria-pressed={category === type && !query}
            onClick={() => {
              setCategory(type);
              setQuery("");
            }}
          >
            {label}
          </button>
        ))}
      </div>
      <div className="hidden-role-options">
        {shown.map((role) => (
          <RoleOption key={role} role={role} hidden={hidden} locked={locked} onToggle={onToggle} />
        ))}
      </div>
      <footer>{hidden.length} hidden roles selected · claimed roles are included automatically.</footer>
    </Modal>
  );
}

export function HiddenRolesEditor({ doc, dispatch }: Props) {
  const [picking, setPicking] = useState(false);
  const counts = baseSetup(doc);
  const claimed = claimedRoles(doc);
  const hidden = hiddenRoles(doc);
  const locked = protectedScriptRoles(doc).filter((role) => !claimed.includes(role));
  const toggle = (role: string, include: boolean) => {
    const script = include ? [...doc.script, role] : doc.script.filter((entry) => entry !== role);
    dispatch({ type: "setScript", script });
  };
  return (
    <section id="hidden-roles" className={`${styles.root} paper-card hidden-roles-editor`}>
      <header className="section-heading">
        <div>
          <span className="eyebrow">Character pool</span>
          <h2>Character script</h2>
        </div>
        <button type="button" aria-label="Choose hidden roles" onClick={() => setPicking(true)}>
          <Plus size={14} aria-hidden="true" />
          Choose roles
        </button>
      </header>
      <p className="lede">Include every character that could be in play.</p>
      <h3>Claimed characters</h3>
      <p>These characters are included automatically.</p>
      <div className="hidden-role-chips">
        {claimed.map((role) => (
          <CharacterTag key={role} role={role} help />
        ))}
        {claimed.length === 0 && <p className="palette-empty">Add a claim in the player roster.</p>}
      </div>
      <h3>Potential hidden roles</h3>
      <HiddenRoleChips hidden={hidden} locked={locked} onToggle={toggle} />
      <label className="hidden-role-add">
        <span>Add hidden role</span>
        <RoleTypeahead
          value=""
          onChange={(role) => {
            if (role) toggle(role, true);
          }}
          options={ALL_ROLE_NAMES.filter((role) => !hidden.includes(role) && !claimed.includes(role))}
          allowEmpty
          ariaLabel="Add hidden role"
          placeholder="Search roles"
        />
      </label>
      <h3>{counts ? "Base setup" : "Characters on the script"}</h3>
      <SetupCountSummary setupCounts={counts ?? countScriptRoles(doc.script)} />
      {picking && (
        <RolePickerDialog
          hidden={hidden}
          locked={locked}
          claimed={claimed}
          onToggle={toggle}
          onClose={() => setPicking(false)}
        />
      )}
    </section>
  );
}
