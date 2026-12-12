# TypeScript BOTC Solver

Bun-based TypeScript port of the Python BOTC puzzle SAT solver.

## Build a puzzle

```sh
bun install
bun run dev
```

Open the local address printed by Vite. The studio opens **The Vortox Conjecture** on your first visit. In **Puzzle library**, search the supplied examples by title, number, or character. Edit an example to create a personal draft, or select **Use setup only** before opening it to keep its seating, script, and setup rules and write fresh clues.

To start from scratch, select **New puzzle** and **Paste roster**. Enter one name per line in clockwise order. Include a character with `=` or paste two columns from a spreadsheet.

```text
Ada = Chef
Ben = Empath
Cara = Soldier
Drew = Chef
Eve = Chef
```

Select **Use roster** and set Ada's Chef count to **1**. Leave the other counts at **0**. In **Character script**, add **Imp** and **Scarlet Woman** as potential hidden roles. **View solutions** shows two assignments that satisfy the modeled rules. In both, Ada is the Chef, Ben is the Empath, and Cara is the Soldier. Drew and Eve exchange the evil characters.

Examples open on **Puzzle sheet**. Read the seats clockwise. Hover, focus, or tap a token to read the character's ability. Select a report to edit it, then select **Done** to return to the sheet. Record public events in **Timeline** and extra assumptions in **Rules & constraints**. **Print sheet** includes the clues and omits the solutions.

The studio saves drafts in your browser at the current site address. Reopen them under **Puzzle library → My drafts**. Use **Export** and **Import** to share a puzzle as JSON.

## Character text

The tooltips reproduce the English abilities in [The Pandemonium Institute's character data](https://github.com/ThePandemoniumInstitute/botc-release/blob/f10cd02e3401af227ce406287eaae7bb99a06a42/resources/data/roles.json) verbatim. The official text belongs to The Pandemonium Institute. The homebrew text comes from [puzzle 27 (Legionary)](https://www.reddit.com/r/BloodOnTheClocktower/comments/1in214z/) and [puzzle 44 (Solar and Lunar Prodigies)](https://www.reddit.com/r/BloodOnTheClocktower/comments/1lamap3/). The repository license does not cover these texts. The solver implements only part of the rules.

## Solver conventions

Every puzzle describes an ongoing game. The solver always applies continuation constraints through the end of the supplied timeline.

All puzzles use the same claim convention: good players report honestly, and evil players claim a different character. Game rules account for false beliefs and false information. The solver infers the final modeled phase from the supplied events and reports.

## Tests

The [UI state models](specs/ui/README.md) include TLC configurations and browser reproductions for each counterexample.

```sh
bun run playwright:install
bun run test
bun run typecheck
```

`bun test` (or `bun run test:unit`) runs the unit tests in `src`, as configured in `bunfig.toml`.
`bun run test:e2e` runs the browser tests with Playwright and starts the Vite server automatically.
Run `bun run playwright:install` once to install Chromium before running browser tests.
`bun run test` runs both suites. The `run` keyword selects the package script instead of Bun's built-in test runner.

Browser tests cover editor behavior and complete user workflows:

- `manual-puzzle-entry.spec.ts` enters the compact examples of `src/examples/editorCases.ts` through the UI and checks their exported data. The claim cases cover every structured claim form, plus expressions and advanced fields. Separate desktop and mobile workflows create a puzzle, solve it with the real worker, change a report to make it unsatisfiable, correct it, and export/import it.
- `puzzle-display.spec.ts` checks example loading, result updates, claim summaries, death markers, mobile layout, and coverage notices.
- `library-workflow.spec.ts` checks building from a setup and resuming an unfinished draft across reloads and library visits.
- `seat-reorder.spec.ts` checks dragging, renaming, player counts, and timeline interaction.

Claim form cases test data entry; they are not assertions of legal game histories. The complete workflow uses a five-player puzzle with Chef, Empath, Soldier, Imp, and Scarlet Woman. Ben and Cara have the only Empath and Soldier claims. Ben's zero makes Ada the Chef, leaving Drew and Eve to exchange the two evil roles. No Drunk or Poisoner can invalidate those reports.

`src/examples/editorCoverage.test.ts` is a unit test that runs always. It makes sure that each claim shape of the catalog (a claim type with a field, and a list with two or more entries) is in `src/examples/editorCases.ts`, which the browser suite enters in the editor. It does not cover the timeline or the puzzle settings.

`catalog-entry.spec.ts` builds each catalog puzzle in the editor and compares the export with its document. It runs only with `CATALOG_ENTRY=1`, because it is slow. Run it after a change to the editor, the schema, or a puzzle document.

The catalog lists each document in `src/examples`. To add a puzzle, add its JSON file and its `.solutions.json` file. New puzzles get catalog and solution coverage in the Bun suite. Add browser cases when a change introduces editor behavior or a new user workflow. Do not add a browser test for each puzzle. For a focused run, use `bun run test:e2e -- tests/e2e/manual-puzzle-entry.spec.ts` or select a test with `--grep`.

[Rules-first architecture, compatibility migration, tested scope, and remaining work](docs/rules-first-engine.md).

Results distinguish incomplete enumeration and incomplete game-rule coverage. Listed characters are not necessarily fully implemented.

```sh
bun run benchmark --runs 7
bun run benchmark --filter puzzle-82
```

The catalog benchmark fully enumerates all existing puzzles, including the intro. It prints JSON with the number of
worlds and the median build, solve, and total time of each puzzle. Build time includes document validation,
constraint construction, and finalization. Solve time includes simplification, the Kissat calls, witness checks, and
decoding. `--runs` sets the number of passes (the default is 3). Run benchmarks without concurrent tests or builds.
The solution fixtures in the unit tests, not the benchmark, check the assignments. Coverage limitations still apply
to the enumerated worlds.

## Code map

- `src/model` is the engine. `formula.ts` makes clauses and gates. `game.ts` holds the players, the script, and the
  character changes. Each other module is a set of functions for one group of rules, such as `health.ts`,
  `registration.ts`, and `info.ts`. `characters.ts` is the one table of characters.
- `src/dsl` compiles a constraint expression to one Boolean value: `lex`, `parse`, then `compile`.
- `src/builders` applies a puzzle document to a game. `buildFromDoc.ts` gives the order of the steps. A table gives
  the rule of each claim type and of each timeline event type.
- `src/schema/claimSpec.ts` is the one table of claim fields. The claim types, the validator, the claim form, the
  claim summaries, and the browser test helpers read it.
- `src/components`, `src/state`, and `src/worker` are the studio, its document updates, and the solver worker.

`bun run lint` checks types, function size, complexity and unused suppressions. Oxlint
[checks exhaustive switches](https://oxc.rs/docs/guide/usage/linter/rules/typescript/switch-exhaustiveness-check)
and [restricts imports](https://oxc.rs/docs/guide/usage/linter/rules/eslint/no-restricted-imports) so the model,
DSL, builders and schema stay independent of the UI, worker and puzzle fixtures. These checks follow
[OpenAI’s guidance on enforcing architectural boundaries](https://openai.com/index/harness-engineering/).
`bun run knip` finds unused files, exports and dependencies.

[SAT optimization benchmark and per-puzzle results](docs/sat-benchmark.md).
