import { useState } from "react";
import { ChevronRight, Moon, Plus, Sun } from "lucide-react";
import { isTiming } from "../model/timing";
import type { TimelineEventDoc } from "../schema/puzzleDoc";
import { formatAndList, TIMELINE_EVENT_TYPE_OPTIONS, timelineEventAction, timingLabel } from "./claimSummary";
import { Modal } from "./Modal";
import { EVENT_KINDS, nextTiming, timingForType, timingOptions } from "./timelineEvents";

type Cause = Pick<TimelineEventDoc, "type" | "timing">;

/** Edits the cause and the timing of an event. A new cause keeps the timing if the cause can occur then. */
function CauseFields({ event, onChange }: { event: Cause; onChange: (cause: Cause) => void }) {
  return (
    <>
      <label>
        Cause
        <select
          value={event.type}
          onChange={(change) => {
            const type = TIMELINE_EVENT_TYPE_OPTIONS.find((option) => option.type === change.target.value)?.type;
            if (type) onChange({ type, timing: timingForType(type, event.timing) });
          }}
        >
          {TIMELINE_EVENT_TYPE_OPTIONS.map((option) => (
            <option key={option.type} value={option.type}>
              {option.label}
            </option>
          ))}
        </select>
      </label>
      <label>
        Timing
        <select
          value={event.timing}
          onChange={(change) => {
            if (isTiming(change.target.value)) onChange({ type: event.type, timing: change.target.value });
          }}
        >
          {timingOptions(event.type, event.timing).map((timing) => (
            <option key={timing} value={timing}>
              {timingLabel(timing)}
            </option>
          ))}
        </select>
      </label>
    </>
  );
}

type ComposerProps = {
  player: string;
  timeline: readonly TimelineEventDoc[];
  onAdd: (event: TimelineEventDoc) => void;
  onClose: () => void;
};

/** Adds an event for one player from the seat list. */
export function EventComposer({ player, timeline, onAdd, onClose }: ComposerProps) {
  const [cause, setCause] = useState<Cause>({ type: "execution", timing: nextTiming(timeline, "day") });
  const shortcuts: readonly (Cause & { glyph: string; label: string })[] = [
    { type: "execution", timing: nextTiming(timeline, "day"), glyph: "X", label: "Executed" },
    { type: "nightDeath", timing: nextTiming(timeline, "night"), glyph: "N", label: "Killed at night" },
    { type: "witchCurse", timing: timingForType("witchCurse", cause.timing), glyph: "…", label: "Other event" },
  ];
  const active = cause.type === "execution" || cause.type === "nightDeath" ? cause.type : "witchCurse";
  return (
    <Modal className="event-composer-sheet" aria-labelledby="event-composer-title" onClose={onClose}>
      <header>
        <h3 id="event-composer-title">Add event for {player}</h3>
        <button type="button" aria-label="Close event editor" onClick={onClose}>
          ×
        </button>
      </header>
      <div className="event-quick-actions">
        {shortcuts.map(({ type, timing, glyph, label }) => (
          <button
            type="button"
            key={type}
            className={type === active ? "active" : undefined}
            onClick={() => setCause({ type, timing })}
          >
            <span aria-hidden="true">{glyph}</span>
            {label}
          </button>
        ))}
      </div>
      <CauseFields event={cause} onChange={setCause} />
      <button type="button" className="primary-action" onClick={() => onAdd({ ...cause, players: [player] })}>
        Add event
      </button>
    </Modal>
  );
}

type DetailsProps = {
  event: TimelineEventDoc;
  players: readonly string[];
  onChange: (event: TimelineEventDoc) => void;
  onRemove: () => void;
};

/** Selects the players of an event. Only a night death can have more than one player. */
function PlayerPicker({ event, players, onChange }: Omit<DetailsProps, "onRemove">) {
  const many = event.type === "nightDeath";
  const choose = (player: string, chosen: boolean) => {
    if (!many) return [player];
    return chosen ? [...event.players, player] : event.players.filter((name) => name !== player);
  };
  return (
    <div className="timeline-detail-players">
      <span>Players</span>
      <div className="timeline-player-picker">
        {players.map((player) => (
          <label key={player}>
            <input
              type={many ? "checkbox" : "radio"}
              name={many ? undefined : "timeline-event-player"}
              checked={event.players.includes(player)}
              onChange={(change) => onChange({ ...event, players: choose(player, change.target.checked) })}
            />
            {player}
          </label>
        ))}
      </div>
    </div>
  );
}

function EventDetails({ event, players, onChange, onRemove }: DetailsProps) {
  const setCause = ({ type, timing }: Cause) =>
    onChange({
      ...event,
      type,
      timing,
      caller: EVENT_KINDS[type].caller && event.caller,
      sourceActedBeforeDeath: type === "witchCurse" ? event.sourceActedBeforeDeath : undefined,
    });
  return (
    <div className="timeline-event-details">
      <CauseFields event={event} onChange={setCause} />
      <PlayerPicker event={event} players={players} onChange={onChange} />
      {EVENT_KINDS[event.type].caller && (
        <label>
          Caller
          <select
            value={event.caller ?? ""}
            onChange={(change) => onChange({ ...event, caller: change.target.value || undefined })}
          >
            <option value="">-</option>
            {players.map((player) => (
              <option key={player} value={player}>
                {player}
              </option>
            ))}
          </select>
        </label>
      )}
      {event.type === "witchCurse" && (
        <label>
          <input
            type="checkbox"
            checked={event.sourceActedBeforeDeath ?? false}
            onChange={(change) => onChange({ ...event, sourceActedBeforeDeath: change.target.checked || undefined })}
          />
          Curse set before Witch died
        </label>
      )}
      <button type="button" onClick={onRemove}>
        Remove Event
      </button>
    </div>
  );
}

function EventButton({
  event,
  selected,
  onSelect,
}: {
  event: TimelineEventDoc;
  selected: boolean;
  onSelect: () => void;
}) {
  const day = event.timing.startsWith("day");
  const timing = timingLabel(event.timing);
  const action = timelineEventAction(event);
  const names = formatAndList(event.players, "Nobody");
  return (
    <button
      type="button"
      className={selected ? "selected" : undefined}
      aria-pressed={selected}
      aria-label={`${timing} ${action}: ${names}`}
      onClick={onSelect}
    >
      <span className={`timeline-node ${day ? "day" : "night"}`} aria-hidden="true">
        {day ? <Sun size={18} /> : <Moon size={18} />}
      </span>
      <span className="timeline-event-card">
        <small>{timing}</small>
        <strong>{action}</strong>
      </span>
      <span className="event-players">{names}</span>
      <ChevronRight size={14} aria-hidden="true" />
    </button>
  );
}

type StripProps = {
  timeline: readonly TimelineEventDoc[];
  players: readonly string[];
  /** The player of a new event. */
  player: string | undefined;
  selectedIndex: number | undefined;
  onSelect: (index: number | undefined) => void;
  /** Stores the events. Selects the given event. */
  onSave: (timeline: readonly TimelineEventDoc[], selected?: TimelineEventDoc) => void;
};

export function TimelineStrip({ timeline, players, player, selectedIndex, onSelect, onSave }: StripProps) {
  const selected = selectedIndex === undefined ? undefined : timeline[selectedIndex];
  const add = () => {
    if (player === undefined) return;
    const event: TimelineEventDoc = { timing: nextTiming(timeline, "day"), type: "execution", players: [player] };
    onSave([...timeline, event], event);
  };
  return (
    <section id="event-history" className="paper-card timeline-strip" aria-label="Puzzle timeline">
      <div className="timeline-main">
        <header className="section-heading">
          <div>
            <span className="eyebrow">Public events</span>
            <h2>Game timeline</h2>
          </div>
          <button type="button" onClick={add} disabled={player === undefined}>
            <Plus size={15} aria-hidden="true" />
            Add event
          </button>
        </header>
        <p className="lede">Record what the town observed, in day and night order.</p>
        {timeline.length === 0 ? (
          <p className="timeline-empty">Add an execution, night death, or other public event.</p>
        ) : (
          <ol className="timeline-event-list">
            {/* The position in the timeline identifies an event. */}
            {Array.from(timeline.entries(), ([index, event]) => (
              <li key={index} className={`timeline-event ${EVENT_KINDS[event.type].mark}`}>
                <EventButton
                  event={event}
                  selected={index === selectedIndex}
                  onSelect={() => onSelect(index === selectedIndex ? undefined : index)}
                />
              </li>
            ))}
          </ol>
        )}
        {selected && (
          <EventDetails
            event={selected}
            players={players}
            onChange={(event) =>
              onSave(
                timeline.map((entry) => (entry === selected ? event : entry)),
                event,
              )
            }
            onRemove={() => onSave(timeline.filter((entry) => entry !== selected))}
          />
        )}
      </div>
    </section>
  );
}
