# Puzzle Studio UI state machines

These four TLA+ models check the transitions that control seat movement, report navigation, file import, and solver feedback. Each model has a TLC configuration. `Fixed = TRUE` selects the implemented behavior. `Fixed = FALSE` reproduces the relevant transitions from `cf18adf`.

| Model            | Implementation                                                                                     | Finite inputs                                                                        | Checked properties                                                                                                                                         | Reachable states |
| ---------------- | -------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------ | ---------------------------------------------------------------------------------------------------------------------------------------------------------- | ---------------: |
| SeatGesture      | `src/components/useSeatGesture.tsx`                                                                | Two seats, two pointers, circle or list                                              | A single pointer owns a gesture. Only its release can commit a reorder or removal. Capture loss clears the preview. The preview references existing seats. |               74 |
| ReportNavigation | `WorkspacePage` in `src/components/SeatingChartEditor.tsx` and section navigation in `src/App.tsx` | Two players, an empty roster, sheet, roster and one other section                    | An open report requires a player and the players section. Paging preserves where Done returns.                                                             |               20 |
| PuzzleFiles      | `FileAction` in `src/components/ImportExportBar.tsx`                                               | Two file reads with independently scheduled success or failure                       | Only the current read can open a puzzle or report an error. Opening the library or replacing the workspace supersedes earlier reads.                       |               15 |
| LiveSolver       | `SolverState` in `src/state/puzzleDoc.ts`, the worker client, and the two result views             | Up to three document revisions, late replies, success, failure, and panel visibility | The displayed result belongs to the current document. The heading and details agree while waiting. Worker startup failure reaches an error state.          |               70 |

TLC exhausted each independent state graph. Pointer coordinates are reduced to seat and trash targets. Report navigation groups script, timeline and rules into one destination. A document revision represents document identity in the reducer. Solver replies can arrive after an edit. The models check safety under these interleavings. Browser tests exercise DOM focus, real capture loss, the debounce timer, and the worker error path. Solver execution time, SAT correctness, and cross-workflow interleavings are outside the models.

## Reproduce the checks

Use Java and the `tla2tools.jar` from the [TLA+ tools v1.7.4 release](https://github.com/tlaplus/tlaplus/releases/tag/v1.7.4). Run from the repository root with `TLA_JAR` set to the absolute path of the jar.

```sh
cd specs/ui
for model in SeatGesture ReportNavigation PuzzleFiles LiveSolver; do
  java -XX:+UseParallelGC -jar "$TLA_JAR" -metadir "$(mktemp -d)" "$model.tla" || exit 1
done
```

From `specs/ui`, replay a counterexample by setting `Fixed = FALSE` in a temporary configuration and selecting one invariant. For example, the following run stops when a second pointer changes the seat order.

```sh
scratch=$(mktemp -d)
cfg="$scratch/SeatGesture.cfg"
sed -e 's/Fixed = TRUE/Fixed = FALSE/' -e 's/^INVARIANTS .*/INVARIANT OnlyOwnerEditsSeats/' SeatGesture.cfg > "$cfg"
java -XX:+UseParallelGC -jar "$TLA_JAR" -metadir "$(mktemp -d)" -config "$cfg" SeatGesture.tla
```

## Counterexamples reproduced in Chromium

| Baseline action sequence                                              | Visible failure                                                  | TLC invariant            |
| --------------------------------------------------------------------- | ---------------------------------------------------------------- | ------------------------ |
| Drag a circle seat, then release another pointer over the trash       | The other pointer deletes the seat.                              | `OnlyOwnerEditsSeats`    |
| Start a list drag, then release pointer capture                       | The list keeps its drag preview.                                 | `CaptureMatchesGesture`  |
| Open a sheet report, go to the next player, then select Done          | The roster stays open and the sheet report loses keyboard focus. | `CloseReturnsToOrigin`   |
| Open a report, select Timeline, then select Players & claims          | The previous report reopens.                                     | `ReportOnlyInPlayers`    |
| Open a report, empty the roster, then add a player                    | The new player inherits the open editor.                         | `ReportHasPlayer`        |
| Start reading a file, open the library, then finish the read          | The imported puzzle replaces the library.                        | `OnlyCurrentReadApplies` |
| Expand solutions and edit a solvable document before debounce expires | The heading reports a search while the details ask for a role.   | `ConsistentFeedback`     |
| Start a solve when the browser rejects worker construction            | The search remains pending indefinitely.                         | `NoStrandedSearch`       |

The browser regressions are in `tests/e2e/ui-transitions.spec.ts` and `tests/e2e/import-navigation.spec.ts`. Run them with `bun run test:e2e tests/e2e/ui-transitions.spec.ts tests/e2e/import-navigation.spec.ts`.
