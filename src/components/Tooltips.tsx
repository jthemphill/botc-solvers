import { useEffect, useLayoutEffect, useRef, useState, type RefObject } from "react";
import { createPortal } from "react-dom";
import { CHARACTERS, isCharacterName } from "../model/characters";
import type { Claim, PuzzleDoc } from "../schema/puzzleDoc";
import { canonicalRoleName } from "../state/scriptRoles";
import { CharacterArt, characterColor } from "./CharacterArt";
import { PlayerReports } from "./PuzzlePreview";
import { timelineEventAction } from "./timelineEvents";
import { timingLabel } from "./claimSummary";
import abilityText from "./abilityText.json";
import styles from "./Tooltips.module.css";

const abilities = new Map<string, string>(Object.entries(abilityText));
const PRODIGIES = ["Solar Prodigy", "Lunar Prodigy"];
const HOMEBREW = new Set([...PRODIGIES, "Legionary"]);

function trigger(node: EventTarget | null) {
  return node instanceof Element ? node.closest<HTMLElement>("[data-hint], [data-ability], [data-info]") : null;
}

/**
 * Listens for the pointer, the focus and the keys that show or hide a tooltip.
 * A click pins the tooltip of an element with `data-info`. Gives the function that stops the listeners.
 */
function watchTriggers(bubble: RefObject<HTMLElement | null>, show: (anchor: HTMLElement | null) => void) {
  const controller = new AbortController();
  const { signal } = controller;
  let timer: number | undefined;
  let pinned: HTMLElement | null = null;
  const close = () => {
    clearTimeout(timer);
    pinned = null;
    show(null);
  };
  const inside = (node: EventTarget | null) => node instanceof Node && bubble.current?.contains(node);
  const listen = <K extends keyof DocumentEventMap>(name: K, handler: (event: DocumentEventMap[K]) => void) =>
    document.addEventListener(name, handler, { signal, capture: name === "keydown" });
  listen("pointerover", (event) => {
    if (event.pointerType === "touch" || event.buttons) return;
    if (inside(event.target)) return clearTimeout(timer);
    const next = trigger(event.target);
    if (!next || next === trigger(event.relatedTarget)) return;
    clearTimeout(timer);
    timer = window.setTimeout(() => show(next), 320);
  });
  listen("pointerout", (event) => {
    if (event.pointerType === "touch") return;
    const previous = trigger(event.target);
    if (!inside(event.target) && (!previous || previous === trigger(event.relatedTarget))) return;
    clearTimeout(timer);
    if (!previous?.matches(":focus-visible")) timer = window.setTimeout(close, 150);
  });
  listen("focusin", (event) => {
    if (!(event.target instanceof HTMLElement) || !event.target.matches(":focus-visible")) return;
    close();
    show(trigger(event.target));
  });
  listen("focusout", close);
  listen("pointerdown", (event) => {
    if (!inside(event.target) && (!pinned || trigger(event.target) !== pinned)) close();
  });
  listen("click", (event) => {
    if (inside(event.target)) return;
    const next = trigger(event.target);
    if (!next?.hasAttribute("data-info") || pinned === next) return close();
    pinned = next;
    show(next);
  });
  listen("keydown", (event) => {
    if (event.key !== "Escape" || !bubble.current) return;
    event.preventDefault();
    close();
  });
  window.addEventListener("blur", close, { signal });
  return () => {
    controller.abort();
    clearTimeout(timer);
  };
}

/** Finds the seat of a report, or the report of a seat. */
function linkedElement(anchor: HTMLElement): Element | null {
  const { report, seatIndex } = anchor.dataset;
  if (report !== undefined) return document.querySelector(`[data-seat-index="${report}"]`);
  if (seatIndex !== undefined) return document.querySelector(`[data-report="${seatIndex}"]`);
  return null;
}

/** Puts the tooltip above or below the anchor. Tells if the anchor is in the window. */
function place(tip: HTMLElement, anchor: HTMLElement): boolean {
  const box = anchor.getBoundingClientRect();
  if (!box.width || box.bottom < 0 || box.top > innerHeight) return false;
  const roomBelow = innerHeight - box.bottom;
  const left = box.left + (box.width - tip.offsetWidth) / 2;
  tip.style.left = `${Math.max(8, Math.min(document.documentElement.clientWidth - tip.offsetWidth - 8, left))}px`;
  const above = box.top >= tip.scrollHeight + 22 || box.top > roomBelow;
  tip.style.maxHeight = `${Math.max(80, (above ? box.top : roomBelow) - 20)}px`;
  tip.style.top = `${above ? box.top - tip.offsetHeight - 10 : box.bottom + 10}px`;
  return true;
}

/** Gives the characters whose abilities the tooltip shows for a claim type. */
function abilityRoles(type: string | undefined): string[] {
  if (!type) return [];
  return type === "Prodigy" ? PRODIGIES : [canonicalRoleName(type) ?? type];
}

function Ability({ role }: { role: string }) {
  const text = abilities.get(role);
  return (
    <div>
      <header data-color={characterColor(role)}>
        <CharacterArt role={role} />
        <strong>{role}</strong>
        <span>
          {HOMEBREW.has(role) && "Homebrew "}
          {isCharacterName(role) && CHARACTERS[role].type}
        </span>
      </header>
      <p>{text}</p>
      {text?.includes("night*") && <small>* Not the first night.</small>}
    </div>
  );
}

type PlayerProps = {
  doc: PuzzleDoc;
  player: string;
  claims: readonly Claim[];
  /** The tooltip lists the reports of the player. */
  reports: boolean;
};

function PlayerSummary({ doc, player, claims, reports }: PlayerProps) {
  const events = doc.timeline?.filter((event) => event.players.includes(player)) ?? [];
  return (
    <div>
      <b>{player}</b>
      {claims.length === 0 && " · No claim"}
      {reports && claims.length > 0 && <PlayerReports claims={claims} />}
      {/* The position in the list identifies an event. */}
      {Array.from(events.entries(), ([index, event]) => (
        <p key={index}>
          {timingLabel(event.timing)} · {timelineEventAction(event)}
        </p>
      ))}
    </div>
  );
}

export function Tooltips({ doc }: { doc: PuzzleDoc }) {
  const [anchor, setAnchor] = useState<HTMLElement | null>(null);
  const bubble = useRef<HTMLDivElement>(null);
  useEffect(() => watchTriggers(bubble, setAnchor), []);

  // Each render can change the size of the tooltip, so each render positions the tooltip.
  useLayoutEffect(() => {
    const tip = bubble.current;
    if (!tip || !anchor) return undefined;
    const related = linkedElement(anchor);
    related?.setAttribute("data-linked", "");
    const control = anchor instanceof HTMLLabelElement ? anchor.control : anchor;
    control?.setAttribute("aria-describedby", tip.id);
    const position = () => {
      if (!place(tip, anchor)) setAnchor(null);
    };
    position();
    const controller = new AbortController();
    window.addEventListener("scroll", position, { capture: true, signal: controller.signal });
    window.addEventListener("resize", position, { signal: controller.signal });
    return () => {
      controller.abort();
      control?.removeAttribute("aria-describedby");
      related?.removeAttribute("data-linked");
    };
  });

  if (!anchor?.isConnected) return null;
  const { ability, hint, player } = anchor.dataset;
  const claims = doc.claims.filter((claim) => claim.name === player);
  const types = player ? claims.map((claim) => claim.type) : [ability];
  return createPortal(
    <div ref={bubble} id="studio-help" role="tooltip" className={styles.tooltip}>
      {[...new Set(types.flatMap(abilityRoles))].map((role) => (
        <Ability key={role} role={role} />
      ))}
      {player && !anchor.hasAttribute("data-report") && (
        <PlayerSummary doc={doc} player={player} claims={claims} reports={!anchor.hasAttribute("data-info")} />
      )}
      {hint && <div>{hint}</div>}
    </div>,
    anchor.closest("dialog") ?? document.body,
  );
}
