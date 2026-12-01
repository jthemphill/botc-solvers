import { useEffect, useLayoutEffect, useRef, useState } from "react";
import { createPortal } from "react-dom";
import { ROLE_CLASSES } from "../model/roleRegistry";
import type { PuzzleDoc } from "../schema/puzzleDoc";
import { canonicalRoleName } from "../state/scriptRoles";
import { CharacterArt, characterColor } from "./CharacterArt";
import { PlayerReports } from "./PuzzlePreview";
import { timelineEventAction, timingLabel } from "./claimSummary";
import abilityText from "./abilityText.json";
import styles from "./Tooltips.module.css";

const abilities = new Map<string, string>(Object.entries(abilityText));
const prodigies = ["Solar Prodigy", "Lunar Prodigy"];

function trigger(node: EventTarget | null) {
  return node instanceof Element ? node.closest<HTMLElement>("[data-hint], [data-ability], [data-info]") : null;
}

export function Tooltips({ doc }: { doc: PuzzleDoc }) {
  const [anchor, setAnchor] = useState<HTMLElement | null>(null);
  const bubble = useRef<HTMLDivElement>(null);

  useEffect(() => {
    const controller = new AbortController();
    const options = { signal: controller.signal };
    let timer: number;
    let pinned: HTMLElement | null = null;
    function close() {
      clearTimeout(timer);
      pinned = null;
      setAnchor(null);
    }
    function inside(node: EventTarget | null) {
      return node instanceof Node && bubble.current?.contains(node);
    }
    function listen<K extends keyof DocumentEventMap>(name: K, handler: (event: DocumentEventMap[K]) => void) {
      document.addEventListener(name, handler, { ...options, capture: name === "keydown" });
    }
    listen("pointerover", (e) => {
      if (e.pointerType === "touch" || e.buttons) return;
      if (inside(e.target)) return clearTimeout(timer);
      const next = trigger(e.target);
      if (!next || next === trigger(e.relatedTarget)) return;
      clearTimeout(timer);
      timer = window.setTimeout(() => setAnchor(next), 320);
    });
    listen("pointerout", (e) => {
      if (e.pointerType === "touch") return;
      const prev = trigger(e.target);
      if (!inside(e.target) && (!prev || prev === trigger(e.relatedTarget))) return;
      clearTimeout(timer);
      if (!prev?.matches(":focus-visible")) timer = window.setTimeout(close, 150);
    });
    listen("focusin", (e) => {
      if (e.target instanceof HTMLElement && e.target.matches(":focus-visible")) {
        close();
        setAnchor(trigger(e.target));
      }
    });
    listen("focusout", close);
    listen("pointerdown", (e) => {
      if (!inside(e.target) && (!pinned || trigger(e.target) !== pinned)) close();
    });
    listen("click", (e) => {
      if (inside(e.target)) return;
      const next = trigger(e.target);
      if (!next?.hasAttribute("data-info") || pinned === next) return close();
      pinned = next;
      setAnchor(next);
    });
    listen("keydown", (e) => {
      if (e.key === "Escape" && bubble.current) {
        e.preventDefault();
        close();
      }
    });
    window.addEventListener("blur", close, options);
    return () => {
      controller.abort();
      clearTimeout(timer);
    };
  }, []);

  useLayoutEffect(() => {
    const tip = bubble.current;
    if (!tip || !anchor) return;
    const { report, seatIndex } = anchor.dataset;
    const related =
      report !== undefined
        ? document.querySelector(`[data-seat-index="${report}"]`)
        : seatIndex !== undefined
          ? document.querySelector(`[data-report="${seatIndex}"]`)
          : null;
    related?.setAttribute("data-linked", "");
    const control = anchor instanceof HTMLLabelElement ? anchor.control : anchor;
    control?.setAttribute("aria-describedby", tip.id);
    const position = () => {
      const box = anchor.getBoundingClientRect();
      if (!box.width || box.bottom < 0 || box.top > innerHeight) return setAnchor(null);
      const roomBelow = innerHeight - box.bottom;
      const width = document.documentElement.clientWidth;
      tip.style.left = `${Math.max(8, Math.min(width - tip.offsetWidth - 8, box.left + (box.width - tip.offsetWidth) / 2))}px`;
      const above = box.top >= tip.scrollHeight + 22 || box.top > roomBelow;
      tip.style.maxHeight = `${Math.max(80, (above ? box.top : roomBelow) - 20)}px`;
      tip.style.top = `${above ? box.top - tip.offsetHeight - 10 : box.bottom + 10}px`;
    };
    position();
    window.addEventListener("scroll", position, true);
    window.addEventListener("resize", position);
    return () => {
      control?.removeAttribute("aria-describedby");
      related?.removeAttribute("data-linked");
      window.removeEventListener("scroll", position, true);
      window.removeEventListener("resize", position);
    };
  }, [anchor, doc]);

  if (!anchor?.isConnected) return null;
  const { ability, hint, player } = anchor.dataset;
  const claims = player ? doc.claims.filter((claim) => claim.name === player) : [];
  const types = player ? claims.map((claim) => claim.type) : ability ? [ability] : [];
  const roles = [
    ...new Set(types.flatMap((type) => (type === "Prodigy" ? prodigies : (canonicalRoleName(type) ?? type)))),
  ];
  return createPortal(
    <div ref={bubble} id="studio-help" role="tooltip" className={styles.tooltip}>
      {roles.map((role) => {
        const text = abilities.get(role);
        return (
          <div key={role}>
            <header data-color={characterColor(role)}>
              <CharacterArt role={role} />
              <strong>{role}</strong>
              <span>
                {(prodigies.includes(role) || role === "Legionary") && "Homebrew "}
                {ROLE_CLASSES.get(role)?.characterType}
              </span>
            </header>
            <p>{text}</p>
            {text?.includes("night*") && <small>* Not the first night.</small>}
          </div>
        );
      })}
      {player && !anchor.hasAttribute("data-report") && (
        <div>
          <b>{player}</b>
          {!roles.length && " · No claim"}
          {!!roles.length && !anchor.hasAttribute("data-info") && <PlayerReports claims={claims} />}
          {doc.timeline
            ?.filter((e) => e.players.includes(player))
            .map((e, i) => (
              <p key={i}>
                {timingLabel(e.timing)} · {timelineEventAction(e)}
              </p>
            ))}
        </div>
      )}
      {hint && <div>{hint}</div>}
    </div>,
    anchor.closest("dialog") ?? document.body,
  );
}
