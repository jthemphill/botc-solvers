# Puzzle editor evaluation

Examples open on **Puzzle sheet**. Reports surround the seating circle. Public events, setup counts, potential hidden roles, and puzzle conventions appear below it. Character tooltips open on hover, keyboard focus, or tap. Select a report to edit it and **Done** to return to the sheet. The print view omits solutions.

New puzzles and saved drafts open in **Players & claims**. On desktop, the circle stays visible while the author edits the roster, script, timeline, or rules.

The roster supports direct name editing, character completion, and keyboard navigation. **Paste roster** accepts clockwise names, optionally paired with characters using `=` or spreadsheet tabs. It previews the player and claim counts before applying the input. Existing observations are preserved when new players are appended.

## Creation evaluations

`tests/e2e/manual-puzzle-entry.spec.ts` uses compact examples to exercise every structured claim form, repeated reports, later character claims, public events, expressions, and advanced fields. Complete desktop and phone workflows create a puzzle, solve it through the worker, change a report to make it unsatisfiable, correct it, and export/import it. The shared helpers use the roster and inline mobile report editor. Exhaustive puzzle solution coverage stays in the unit suite.

`tests/e2e/library-workflow.spec.ts` finds an example by a character on its script, uses its setup, and adds a new report. It also edits a complete example, reloads an unfinished report, opens the original example again, and completes the report from **My drafts**.

`tests/e2e/roster-workflow.spec.ts` checks the faster combined path: seven named characters, matching the reference puzzle's roster, require one multiline entry and two clicks. This creates the roster and claim forms; ability information, events, and remaining possible characters still need to be entered. The test also checks keyboard completion, invalid input, preservation of existing observations, phone layout, and opening and closing claim details.

These are UI action counts and automated correctness checks, not measurements of human completion time.

## Mobile creation

At phone width, a new puzzle opens with the roster first. Selecting a player from the roster, circle, or list opens the same report editor. **Next player** brings the next player's fields into view. **Done** collapses the fields and returns focus to the player's summary.

Mobile form controls have 44-pixel minimum heights, text fields use 16-pixel type, and player choices have large labeled targets. Reports use the page's scroll area. The hidden-role picker supports multiple selections, character-type filters, and search. Roles required by existing observations remain locked. Its controls remain available in a short viewport.

`tests/e2e/mobile-workflow.spec.ts` recreates the seven-player reference puzzle using a prepared roster, the inline editor, and the script picker. The Slayer's report supplies its public event. The test compares the exported puzzle with the source.

The mobile checks cover later reports, renaming, focus after closing, 320 × 480 and 390 × 480 viewports, and preserving observations when switching between phone and desktop layouts. These are Chromium viewport and touch-emulation checks; they do not measure physical phone keyboard behavior or human completion time.

## Overview evaluations

`tests/e2e/circle-layout.spec.ts` checks the spacing of reports, tokens, player names, and public events on four puzzle sheets at 1440 × 1100. The examples cover small circles, long reports, and dense seating. Circles with more than ten seats use numbered tokens that correspond to the named reports.

The reference seven-player puzzle has an additional viewport check for its continuation convention. Mobile tests cover complete report text, long titles, seat reordering, and entry without horizontal scrolling.

## Reproduction

Each editor imports a CSS Module beside its React file. `App.module.css` owns the page layout. `styles.css` contains shared tokens, resets, and form and panel primitives; it loads before the component modules.

Component styles belong in the owning module. Existing DOM class names remain available to drag handlers and browser evaluations.

```sh
bun run test:unit
bun run typecheck
bun run build
CATALOG_ENTRY=1 bun run test:e2e
```

The solver's declared limitations remain visible in the results. Passing these UI checks establishes entry and display behavior; it does not establish complete character or interaction support in the engine.
