import { useLayoutEffect, useRef, useState, type Dispatch } from "react";
import { ArrowLeft, ArrowRight, Check } from "lucide-react";
import { CharacterTag } from "./CharacterArt";
import type { Claim, PuzzleDoc } from "../schema/puzzleDoc";
import type { PuzzleAction } from "../state/puzzleDoc";
import { ClaimBody, ClaimTypeahead, makeEmptyClaim } from "./ClaimsEditor";
import { DOUBLE_TAP_WINDOW_MS } from "./TownSquare";

type Props = {
  doc: PuzzleDoc;
  dispatch: Dispatch<PuzzleAction>;
  /** The index and the name of the player. */
  index: number;
  name: string;
  onSelect: (index: number) => void;
  onClose: () => void;
};

function Reports({ doc, dispatch, name }: Pick<Props, "doc" | "dispatch"> & { name: string }) {
  const [newType, setNewType] = useState<Claim["type"]>();
  const claims = doc.claims.flatMap((claim, index) => (claim.name === name ? [{ claim, index }] : []));
  const add = (type: Claim["type"]) => dispatch({ type: "addClaim", claim: makeEmptyClaim(type, name) });
  return (
    <>
      {claims.length === 0 && (
        <label className="first-claim">
          Claimed character
          <ClaimTypeahead value={undefined} onChange={add} />
        </label>
      )}
      <div className="selected-claims">
        {claims.map(({ claim, index }) => (
          <div key={index} className="claim-block">
            <header>
              <CharacterTag role={claim.type} help />
              <button type="button" onClick={() => dispatch({ type: "removeClaim", index })}>
                Remove
              </button>
            </header>
            <ClaimBody
              doc={doc}
              claim={claim}
              onChange={(next) => dispatch({ type: "updateClaim", index, claim: next })}
            />
          </div>
        ))}
      </div>
      {claims.length > 0 && (
        <details className="inline-add-report">
          <summary>Add another report</summary>
          <div className="claim-add-row">
            <ClaimTypeahead value={newType} onChange={setNewType} />
            <button
              type="button"
              disabled={!newType}
              onClick={() => {
                if (newType) add(newType);
              }}
            >
              + Add claim
            </button>
          </div>
        </details>
      )}
    </>
  );
}

/** Shows the panel. Gives the panel the focus if the focus is not in an editor control. */
function useReveal() {
  const panel = useRef<HTMLElement>(null);
  useLayoutEffect(() => {
    const element = panel.current;
    const reveal = () => {
      const top = element?.getBoundingClientRect().top ?? 0;
      if (top < 60 || top > window.innerHeight - 190) element?.parentElement?.scrollIntoView({ block: "start" });
    };
    const active = document.activeElement;
    if (active?.matches(".seat-button, .mobile-player-main") && !active.matches(":focus-visible")) {
      // Keep the seat below the pointer until the user can click it again to rename the player.
      const timer = window.setTimeout(reveal, DOUBLE_TAP_WINDOW_MS);
      return () => window.clearTimeout(timer);
    }
    if (active === document.body || active?.closest(".town-square")) element?.focus({ preventScroll: true });
    reveal();
    return undefined;
  }, []);
  return panel;
}

/** Edits the reports of one player. The roster shows this panel in the row of the player. */
export function PlayerClaims({ doc, dispatch, index, name, onSelect, onClose }: Props) {
  const panel = useReveal();
  const last = doc.players.length - 1;
  const move = (toIndex: number) => {
    dispatch({ type: "movePlayerTo", fromIndex: index, toIndex });
    onSelect(toIndex);
  };
  return (
    <section
      ref={panel}
      tabIndex={-1}
      className="claims-panel"
      id="claims-panel"
      aria-label="Puzzle workbench"
      onKeyDown={(event) => {
        if (event.key === "Escape" && !event.defaultPrevented) onClose();
      }}
    >
      <header className="section-heading">
        <div>
          <span className="eyebrow">Seat {index + 1} · Claim details</span>
          <h3>{name}</h3>
        </div>
        <button type="button" aria-label="Close claim editor" onClick={onClose}>
          <Check size={14} aria-hidden="true" />
          Done
        </button>
      </header>
      <Reports doc={doc} dispatch={dispatch} name={name} />
      <details className="seat-options">
        <summary>Seat options</summary>
        <div className="row">
          <button type="button" disabled={index === 0} onClick={() => move(index - 1)}>
            Move earlier
          </button>
          <button type="button" disabled={index === last} onClick={() => move(index + 1)}>
            Move later
          </button>
          <button
            type="button"
            onClick={() => {
              onClose();
              dispatch({ type: "removePlayer", index });
            }}
          >
            Remove player
          </button>
        </div>
      </details>
      <footer className="inline-player-navigation">
        <button type="button" aria-label="Previous player" disabled={index === 0} onClick={() => onSelect(index - 1)}>
          <ArrowLeft size={14} aria-hidden="true" /> Previous
        </button>
        <button type="button" aria-label="Next player" disabled={index === last} onClick={() => onSelect(index + 1)}>
          Next player <ArrowRight size={14} aria-hidden="true" />
        </button>
      </footer>
    </section>
  );
}
