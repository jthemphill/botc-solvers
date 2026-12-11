import styles from "./ResultsView.module.css";
import { CharacterArt, characterColor } from "./CharacterArt";
import type { SolverState } from "../state/puzzleDoc";

type Props = {
  solver: SolverState;
  players: readonly string[];
  limit: number;
};
type Done = Extract<SolverState, { phase: "done" }>;
type World = Done["worlds"][number];

function roleOf(roles: World["actual"], player: string): string | undefined {
  return roles.find(([name]) => name === player)?.[1];
}

function Token({ world, player }: { world: World; player: string }) {
  const actual = roleOf(world.actual, player);
  const apparent = roleOf(world.apparent, player);
  // The player claims a character that is not the actual character.
  const claimed = actual !== undefined && apparent !== actual ? apparent : undefined;
  const label = actual ?? "Unknown";
  return (
    <button
      type="button"
      className={`solution-token${claimed ? " differs" : ""}`}
      data-info
      data-ability={actual}
      data-hint={claimed ? `${player} claimed ${claimed}.` : player}
      aria-label={`${player}: ${label}${claimed ? `, claimed ${claimed}` : ""}`}
    >
      <span className="solution-role" data-color={characterColor(actual)} aria-hidden="true">
        <CharacterArt role={actual} />
      </span>
      <strong>{player}</strong>
      <small>{label}</small>
      <span className="solution-flags">{world.drunk.includes(player) && <span>Drunk</span>}</span>
    </button>
  );
}

/** Lists the character changes and the hidden choices of a world. The position in a list identifies a line. */
function Trace({ world }: { world: World }) {
  if (!world.trace) return null;
  const { transitions } = world.trace;
  const choices = world.actions?.filter((action) => action.active) ?? [];
  return (
    <details>
      <summary>Character changes and hidden choices</summary>
      {transitions.length === 0 ? (
        <p>No character changes.</p>
      ) : (
        <ul>
          {Array.from(transitions.entries(), ([index, change]) => (
            <li key={index}>
              {change.timing}: {change.player} becomes {change.character} ({change.rule})
            </li>
          ))}
        </ul>
      )}
      <ul>
        {Array.from(choices.entries(), ([index, choice]) => (
          <li key={index}>
            {choice.timing}: {choice.actor}, {choice.rule} — {choice.selected.join(", ")}
          </li>
        ))}
      </ul>
    </details>
  );
}

function Summary({ worlds, summary, limit }: Pick<Done, "worlds" | "summary"> & { limit: number }) {
  const { metrics } = summary;
  return (
    <>
      <div className="results-count">
        Satisfying worlds: <strong>{worlds.length}</strong>
      </div>
      {summary.stopped === "limit" && (
        <p className="results-limit">Showing the first {limit} solutions. The puzzle may have more.</p>
      )}
      {summary.status === "unknown" && <p role="status">Search incomplete: {summary.reason}</p>}
      {worlds.length === 0 && summary.status !== "unknown" && (
        <p>No worlds — the encoded constraints are unsatisfiable.</p>
      )}
      <p className="coverage-notice">
        Rule coverage is incomplete. Night action order, life state, and victory rules have partial support.
      </p>
      <p>{summary.complete ? "All initial character assignments enumerated." : "Enumeration incomplete."}</p>
      <details>
        <summary>Search details</summary>
        <p>
          {metrics.variables.toLocaleString()} variables · {metrics.clauses.toLocaleString()} clauses ·{" "}
          {Math.round(summary.buildMs + metrics.finalizeMs + metrics.solveMs)} ms
        </p>
      </details>
    </>
  );
}

function Failure({ message }: { message: string }) {
  return (
    <div className={`${styles.root} results-view`}>
      <p className="error" role="alert">
        {message.split("\n")[0]}
      </p>
      {message.includes("\n") && (
        <details>
          <summary>Error details</summary>
          <pre className="error" style={{ whiteSpace: "pre-wrap" }}>
            {message}
          </pre>
        </details>
      )}
    </div>
  );
}

export function ResultsView({ solver, players, limit }: Props) {
  if (solver.phase === "failed") return <Failure message={solver.message} />;
  if (solver.phase !== "done") {
    return (
      <div className={`${styles.root} results-view empty-results`}>
        <p>
          {solver.phase === "idle"
            ? "Add a claimed or hidden role to generate solutions."
            : "Finding satisfying worlds…"}
        </p>
      </div>
    );
  }
  return (
    <div className={`${styles.root} results-view`}>
      <Summary worlds={solver.worlds} summary={solver.summary} limit={limit} />
      {/* The position in the list identifies a solution. */}
      {Array.from(solver.worlds.entries(), ([index, world]) => (
        <article key={index} className="solution-card">
          <header>
            <strong>Solution {index + 1}</strong>
          </header>
          <div className="solution-strip">
            {players.map((player) => (
              <Token key={player} world={world} player={player} />
            ))}
          </div>
          <Trace world={world} />
        </article>
      ))}
    </div>
  );
}
