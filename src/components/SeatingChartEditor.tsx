import styles from "./SeatingChartEditor.module.css";
import { useLayoutEffect, useRef, useState, type Dispatch, type ReactNode } from "react";
import { RosterEditor } from "./RosterEditor";
import { ConstraintsEditor } from "./ConstraintsEditor";
import { HiddenRolesEditor } from "./HiddenRolesEditor";
import type { PuzzleDoc, TimelineEventDoc } from "../schema/puzzleDoc";
import { sortTimelineEvents } from "../schema/claimEvents";
import { type PuzzleAction } from "../state/puzzleDoc";
import { PlayerClaims } from "./PlayerClaims";
import { SheetNotes } from "./PuzzlePreview";
import { EventComposer, TimelineStrip } from "./TimelineEditor";
import { TownSquare } from "./TownSquare";

export type EditorSection = "players" | "script" | "timeline" | "rules" | "sheet";

/** A report page shows the players section with the reports of one player open. */
export type WorkspacePage = EditorSection | "sheetReport" | "rosterReport";

export function editorSection(page: WorkspacePage): EditorSection {
  return page === "sheetReport" || page === "rosterReport" ? "players" : page;
}

type Props = {
  doc: PuzzleDoc;
  dispatch: Dispatch<PuzzleAction>;
  page: WorkspacePage;
  onPage: (page: WorkspacePage) => void;
};

/** Tracks the player whose reports are open. */
function useReports(count: number, page: WorkspacePage, onPage: Props["onPage"]) {
  const open = page === "sheetReport" || page === "rosterReport";
  const [index, setIndex] = useState(0);
  // The element that opened the reports gets the focus when the reports close.
  const opener = useRef<Element | null>(null);
  // The index must refer to a seat that exists.
  const lastSeat = Math.max(0, count - 1);
  if (index > lastSeat) setIndex(lastSeat);
  useLayoutEffect(() => {
    if (open && count === 0) onPage("players");
  }, [onPage, count, open]);

  const select = (next: number, from: Element | null = null) => {
    opener.current = from;
    setIndex(next);
  };
  return {
    index,
    /** The index of the player whose reports are open. */
    selected: open ? index : undefined,
    select,
    show: (next: number) => {
      select(next);
      onPage("rosterReport");
    },
    /** Opens the reports of the player. Closes the reports if they are open. */
    edit: (next: number, report?: HTMLButtonElement) => {
      if (open && next === index) onPage("players");
      else {
        select(next, report ?? document.activeElement);
        onPage(report ? "sheetReport" : "rosterReport");
      }
    },
    close: () => {
      if (page === "sheetReport") {
        onPage("sheet");
        requestAnimationFrame(() => document.querySelector<HTMLElement>(`[data-report="${index}"]`)?.focus());
      } else {
        onPage("players");
        const from = opener.current;
        if (from instanceof HTMLElement && from.isConnected) from.focus();
        else document.querySelector<HTMLElement>(".roster-row.selected .roster-report")?.focus();
      }
    },
  };
}

/** Tracks the event that the timeline editor shows. Stores the events in time order. */
function useEvents(timeline: readonly TimelineEventDoc[], dispatch: Dispatch<PuzzleAction>) {
  const [selected, select] = useState<number>();
  // The index must refer to an event that exists.
  if (selected !== undefined && selected >= timeline.length) {
    select(timeline.length === 0 ? undefined : timeline.length - 1);
  }
  const save = (events: readonly TimelineEventDoc[], event?: TimelineEventDoc) => {
    const sorted = sortTimelineEvents(events);
    dispatch({ type: "setTimeline", timeline: sorted });
    select(event && sorted.indexOf(event));
  };
  return { timeline, selected, select, save };
}

type EditorProps = Pick<Props, "doc" | "dispatch"> & {
  section: EditorSection;
  reports: ReturnType<typeof useReports>;
  events: ReturnType<typeof useEvents>;
};

function SectionEditor({ section, doc, dispatch, reports, events }: EditorProps) {
  const player = doc.players[reports.index];
  const editors: Record<EditorSection, ReactNode> = {
    players: (
      <RosterEditor
        doc={doc}
        dispatch={dispatch}
        selected={reports.selected}
        onSelect={reports.show}
        onEdit={reports.edit}
        details={
          player !== undefined && (
            <PlayerClaims
              doc={doc}
              dispatch={dispatch}
              index={reports.index}
              name={player}
              onSelect={reports.select}
              onClose={reports.close}
            />
          )
        }
      />
    ),
    sheet: <SheetNotes doc={doc} />,
    script: <HiddenRolesEditor doc={doc} dispatch={dispatch} />,
    rules: <ConstraintsEditor doc={doc} dispatch={dispatch} />,
    timeline: (
      <TimelineStrip
        timeline={events.timeline}
        players={doc.players}
        player={player}
        selectedIndex={events.selected}
        onSelect={events.select}
        onSave={events.save}
      />
    ),
  };
  return editors[section];
}

export function PuzzleWorkspace({ doc, dispatch, page, onPage }: Props) {
  const section = editorSection(page);
  const reports = useReports(doc.players.length, page, onPage);
  const events = useEvents(doc.timeline ?? [], dispatch);
  const [composing, setComposing] = useState(false);
  const editor = useRef<HTMLDivElement>(null);
  const player = doc.players[reports.index];
  const showTimeline = () => {
    onPage("timeline");
    requestAnimationFrame(() => editor.current?.focus());
  };
  return (
    <div className={`${styles.root} workspace-grid`} data-section={section}>
      <TownSquare
        doc={doc}
        dispatch={dispatch}
        sheet={section === "sheet"}
        selected={reports.selected}
        onSelect={reports.select}
        onEdit={reports.edit}
        onRename={(index) => {
          reports.select(index);
          if (reports.selected !== undefined) onPage("players");
        }}
        onEvent={(index) => {
          if (index === undefined) setComposing(true);
          else {
            events.select(index);
            showTimeline();
          }
        }}
      />
      <div ref={editor} tabIndex={-1} className="editor-area">
        <SectionEditor section={section} doc={doc} dispatch={dispatch} reports={reports} events={events} />
      </div>
      {composing && player !== undefined && (
        <EventComposer
          player={player}
          timeline={events.timeline}
          onClose={() => setComposing(false)}
          onAdd={(event) => {
            events.save([...events.timeline, event], event);
            setComposing(false);
            showTimeline();
          }}
        />
      )}
    </div>
  );
}
