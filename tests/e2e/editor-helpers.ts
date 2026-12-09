import { expect, type Locator, type Page } from "@playwright/test";
import { readFileSync } from "node:fs";
import { BLOCK_KINDS, type Field, type Fields, type Kind } from "../../src/schema/claimField";
import { SHARED_FIELDS } from "../../src/schema/claimSpec";
import {
  type Claim,
  type FieldRecord,
  isRecord,
  listOf,
  type PuzzleDoc,
  reportFields,
  type TimelineEventDoc,
  typeOf,
} from "../../src/schema/puzzleDoc";

export async function openBlank(page: Page) {
  await page.goto("/");
  await page.getByRole("button", { name: "New puzzle", exact: true }).click();
}

export async function loadExample(page: Page, id: string) {
  await page.getByRole("button", { name: "Puzzle library" }).click();
  const library = page.getByRole("dialog", { name: "Puzzle library" });
  await library.getByLabel("Search puzzles").fill(id);
  await library.getByRole("listitem").getByRole("button").click();
}

export async function renamePuzzle(page: Page, title: string) {
  await page.getByRole("button", { name: /Rename puzzle/ }).click();
  const input = page.getByRole("textbox", { name: "Title", exact: true });
  await input.fill(title);
  await input.press("Enter");
}

export async function showSection(page: Page, name: string) {
  const section = page.getByRole("navigation", { name: "Puzzle sections" }).getByRole("button", { name, exact: true });
  if (!(await section.getAttribute("aria-current"))) await section.click();
}

export async function showSolutions(page: Page) {
  await page.getByRole("button", { name: "View solutions" }).click();
}

export async function enterPuzzle(page: Page, doc: PuzzleDoc) {
  await openBlank(page);
  await setTitleAndPlayers(page, doc);
  await setRoleUniverseAndRules(page, doc);
  await setTimeline(page, doc.timeline ?? [], doc.players);
  await addAndFillClaims(page, doc.claims);
  await setCustomConstraints(page, doc);
}

export function comparableDoc(doc: PuzzleDoc) {
  return {
    ...doc,
    script: doc.script.toSorted(),
    claims: doc.claims.map((claim) =>
      claim.possibleActualRoles === undefined
        ? claim
        : { ...claim, possibleActualRoles: claim.possibleActualRoles.toSorted() },
    ),
    timeline: doc.timeline?.map((event) => ({ ...event, players: event.players.toSorted() })),
  };
}

export async function selectPlayerClaims(page: Page, player: string) {
  await showSection(page, "Players & claims");
  const editor = claimsPanel(page).getByRole("heading", { name: player, exact: true });
  if (!(await editor.isVisible())) {
    await page.getByRole("button", { name: `Edit claims for ${player}`, exact: true }).click();
  }
  await expect(editor).toBeVisible();
}

async function setTitleAndPlayers(page: Page, doc: PuzzleDoc) {
  if (doc.title !== undefined) await renamePuzzle(page, doc.title);
  await page.getByRole("button", { name: "Paste roster", exact: true }).click();
  await page.getByLabel("Players and claimed characters").fill(doc.players.join("\n"));
  await page.getByRole("button", { name: "Use roster", exact: true }).click();
  await expect(page.locator(".roster-row")).toHaveCount(doc.players.length);
}

export async function setTimeline(page: Page, timeline: readonly TimelineEventDoc[], players: readonly string[]) {
  if (timeline.length === 0) return;
  await showSection(page, "Timeline");

  for (const event of timeline) {
    await page.getByRole("button", { name: "Add event", exact: true }).click();

    const details = page.locator(".timeline-event-details");
    await details.getByLabel("Cause").selectOption(event.type);
    await details.getByLabel("Timing").selectOption(event.timing);
    // A night death lists each player that died. Each other event has one player.
    const dead = event.type === "nightDeath" ? event.players : event.players.slice(0, 1);
    const alive = event.type === "nightDeath" ? players.filter((player) => !dead.includes(player)) : [];
    const playerPicker = details.locator(".timeline-detail-players");
    for (const player of dead) await playerPicker.getByLabel(player, { exact: true }).check();
    for (const player of alive) await playerPicker.getByLabel(player, { exact: true }).uncheck();
    if (event.caller !== undefined) {
      await details.getByLabel("Caller").selectOption(event.caller);
    }
    if (event.sourceActedBeforeDeath === true) {
      await details.getByLabel("Curse set before Witch died").check();
    }
  }
}

async function setScript(page: Page, script: readonly string[]) {
  if (script.length === 0) return;
  await showSection(page, "Character script");
  await page.getByRole("button", { name: "Choose hidden roles" }).click();
  const picker = page.getByRole("dialog", { name: "Choose hidden roles" });
  for (const role of script) await picker.getByRole("checkbox", { name: role, exact: true }).check();
  await picker.getByRole("button", { name: "Close hidden role picker" }).click();
}

async function setRules(page: Page, doc: PuzzleDoc) {
  const changes = [
    { label: "Use standard setup counts", checked: false, needed: doc.setup === "none" },
    { label: "Atheist puzzle rules", checked: true, needed: doc.setup === "atheist" },
    { label: "Unique actual characters", checked: false, needed: doc.uniqueCharacters === false },
    { label: "Abilities never target dead players to kill", checked: true, needed: doc.noKillSinking === true },
  ].filter((change) => change.needed);
  if (changes.length === 0) return;
  await showSection(page, "Rules & constraints");
  const advanced = page.locator("details.advanced-puzzle-rules");
  await advanced.locator("summary").click();
  for (const { label, checked } of changes) await advanced.getByLabel(label).setChecked(checked);
}

async function setRoleUniverseAndRules(page: Page, doc: PuzzleDoc) {
  await setScript(page, doc.script);
  await setRules(page, doc);
}

/** Runs the action for each item, one item at a time. Actions on one page cannot run at the same time. */
async function inSequence<T>(items: readonly T[], action: (item: T, index: number) => Promise<void>) {
  for (const [index, item] of items.entries()) await action(item, index);
}

async function openDetails(details: Locator) {
  if (!(await details.evaluate((element) => element.hasAttribute("open")))) await details.locator("summary").click();
}

export async function addAndFillClaims(page: Page, claims: readonly Claim[]) {
  if (claims.length === 0) return;
  await showSection(page, "Players & claims");
  await inSequence(claims, (claim) => addAndFillClaim(page, claim));
}

async function addAndFillClaim(page: Page, claim: Claim) {
  const panel = claimsPanel(page);
  const firstClaim = page.getByLabel(`Claim for ${claim.name}`, { exact: true });
  if ((await firstClaim.count()) > 0) {
    await firstClaim.fill(claim.type);
    if ((await firstClaim.count()) > 0) await firstClaim.press("Enter");
  } else {
    await selectPlayerClaims(page, claim.name);
    await openDetails(panel.locator(".inline-add-report"));
    await panel.getByLabel("Claim type", { exact: true }).fill(claim.type);
    await panel.getByLabel("Claim type", { exact: true }).press("Enter");
    await panel.getByRole("button", { name: "+ Add claim" }).click();
  }
  await fillClaim(panel.locator(":scope .selected-claims > .claim-block").last(), claim);
}

const { source, roleTiming, alignment, possibleActualRoles, nightwatchmanPings, heardWidowCall, knownEvilTwin } =
  SHARED_FIELDS;
/** The shared fields that the form shows in the advanced part of a claim. */
const ADVANCED_FIELDS = { roleTiming, alignment, source, possibleActualRoles };

async function fillClaim(block: Locator, claim: Claim) {
  const record: FieldRecord = claim;
  if (Object.keys(ADVANCED_FIELDS).some((key) => record[key] !== undefined))
    await openDetails(block.locator("details.advanced-claim-fields"));
  await fillRecord(block, ADVANCED_FIELDS, claim);
  await fillRecord(block, reportFields(claim.type), claim);
  await fillRecord(block, { nightwatchmanPings, heardWidowCall, knownEvilTwin }, claim);
}

/** The control of one field: the part of the form, the key and the spec of the field, and the row number. */
type Target<K extends Kind> = {
  readonly scope: Locator;
  readonly key: string;
  readonly field: Field<K>;
  readonly index: number;
};

function text(value: unknown): string {
  return typeof value === "string" ? value : JSON.stringify(value);
}

function strings(value: unknown): string[] {
  return listOf(value).filter((entry) => typeof entry === "string");
}

/** Returns the block of a field that the form shows without a label. */
function blockOf({ scope, key, index }: Target<Kind>): Locator {
  return scope.locator(`[data-field="${key}"]`).nth(index);
}

function selectValue({ scope, field, index }: Target<Kind>, value: unknown) {
  return selectField(scope, field.label ?? "", text(value), index);
}

function fillValue({ scope, field, index }: Target<Kind>, value: unknown) {
  return fillField(scope, field.label ?? "", text(value), index);
}

async function fillPair({ scope, field, index }: Target<"pair">, value: unknown) {
  const [left, right] = strings(value);
  if (left === undefined || right === undefined) return;
  await selectField(scope, field.label ?? "", left, index);
  await selectField(scope, field.second, right, index);
}

async function fillPairs(target: Target<"pairs">, value: unknown) {
  const block = blockOf(target);
  await inSequence(listOf(value).map(strings), async ([left = "", right = ""], row) => {
    await block.getByRole("button", { name: "+ Add pair", exact: true }).click();
    const selects = block.locator(".row").nth(row).locator("select");
    await selects.nth(0).selectOption(left);
    await selects.nth(1).selectOption(right);
  });
}

async function fillBoolean({ scope, field, index }: Target<"boolean">, value: unknown) {
  if (field.tiles === true) {
    const option = field.options?.[value === true ? 0 : 1] ?? text(value);
    await scope.getByLabel(option, { exact: true }).nth(index).check();
  } else if (field.options !== undefined) {
    await selectField(scope, field.label ?? "", text(value), index);
  } else if (value === true) {
    await checkboxField(scope, field.label ?? "", index).check();
  }
}

/** Fills a list of timings or of expressions. The form can show entries before the first click on the add button. */
async function fillEntries(target: Target<"timings" | "expressions">, value: unknown, fillEntry: typeof fillField) {
  const block = blockOf(target);
  const entries = strings(value);
  const missing = entries.length - (await block.locator(":scope > .field-grid").count());
  const add = block.getByRole("button", { name: `+ Add ${target.field.item}`, exact: true });
  await inSequence(Array.from({ length: Math.max(missing, 0) }), () => add.click());
  await inSequence(entries, (entry, entryIndex) => fillEntry(block, target.field.label ?? "", entry, entryIndex));
}

async function fillRows(target: Target<"rows">, value: unknown) {
  const block = blockOf(target);
  const { fields, item, add } = target.field;
  await inSequence(listOf(value).filter(isRecord), async (row, rowIndex) => {
    if (item !== undefined) await block.getByRole("button", { name: `+ Add ${add ?? item}`, exact: true }).click();
    await fillRecord(block, fields, row, rowIndex);
  });
}

async function fillGained({ scope }: Target<"gained">, value: unknown) {
  if (!isRecord(value)) return;
  await scope.getByRole("button", { name: "+ Add gained ability report" }).click();
  await fillRecord(scope.getByRole("group", { name: "Gained ability" }), reportFields(typeOf(value)), value);
}

/** Enters the value of a field of each kind in the control of the field. */
const FILL: { readonly [K in Kind]: (target: Target<K>, value: unknown) => Promise<void> } = {
  player: selectValue,
  players: ({ scope, field, index }, value) => checkPlayers(scope, field.label ?? "", strings(value), index),
  pair: fillPair,
  pairs: fillPairs,
  role: ({ scope, field, index }, value) => fillRoleField(scope, field.label ?? "", text(value), index),
  roles: ({ scope, field }, value) =>
    inSequence(strings(value), (role) => addRoleToList(scope, field.aria ?? field.label ?? "", role)),
  guesses: ({ scope }, value) =>
    inSequence(Object.entries(isRecord(value) ? value : {}), ([player, role]) =>
      fillRoleInput(scope.getByLabel(`${player} Juggler guessed role`), text(role)),
    ),
  timing: selectValue,
  timings: (target, value) => fillEntries(target, value, selectField),
  text: fillValue,
  expression: fillValue,
  expressions: (target, value) => fillEntries(target, value, fillField),
  number: fillValue,
  boolean: fillBoolean,
  enum: selectValue,
  rows: fillRows,
  gained: fillGained,
};

function fillTarget<K extends Kind>(target: Target<K>, value: unknown): Promise<void> {
  return FILL[target.field.kind](target, value);
}

/** Enters each value of the record that has a control. `index` is the row number of the record in `scope`. */
async function fillRecord(scope: Locator, fields: Fields, record: FieldRecord, index = 0) {
  await inSequence(Object.entries(fields), async ([key, field]) => {
    const shown = field.label !== undefined || BLOCK_KINDS.has(field.kind);
    if (shown && record[key] !== undefined) await fillTarget({ scope, key, field, index }, record[key]);
  });
}

export async function setCustomConstraints(page: Page, doc: PuzzleDoc) {
  if ((doc.constraints ?? []).length === 0) return;
  await showSection(page, "Rules & constraints");
  const panel = page.locator("section.panel", { hasText: "Custom constraints" });

  for (const constraint of doc.constraints ?? []) {
    await panel.getByRole("button", { name: "+ Add custom constraint" }).click();
    const block = panel.locator(":scope > .claim-block").last();
    await fillField(block, "Expression", constraint.expression);
    if (constraint.source !== undefined) await fillField(block, "Source", constraint.source);
    if (constraint.kind !== undefined) await selectField(block, "Kind", constraint.kind);
  }
}

export async function exportPuzzleDoc(page: Page): Promise<PuzzleDoc> {
  const downloadPromise = page.waitForEvent("download");
  await page.getByRole("button", { name: "Export JSON" }).click();
  const download = await downloadPromise;
  return JSON.parse(readFileSync(await download.path(), "utf8")) as PuzzleDoc;
}

export function claimsPanel(page: Page): Locator {
  return page.locator("#claims-panel");
}

function fieldRoot(scope: Locator, label: string, index = 0): Locator {
  return scope
    .locator(
      `xpath=.//*[contains(concat(" ", normalize-space(@class), " "), " field-grid ")]/*[self::span and normalize-space(.)=${xpathLiteral(
        label,
      )}]`,
    )
    .nth(index)
    .locator("xpath=following-sibling::*[1]");
}

export async function fillField(scope: Locator, label: string, value: string, index = 0) {
  const root = fieldRoot(scope, label, index);
  await fillControl(root, value);
}

export async function fillRoleField(scope: Locator, label: string, value: string, index = 0) {
  const root = fieldRoot(scope, label, index);
  const input = await control(root, "input");
  await fillRoleInput(input, value);
}

async function fillRoleInput(input: Locator, value: string) {
  await input.fill(value);
  await input.press("Enter");
  await expect(input).toHaveValue(value);
}

export async function selectField(scope: Locator, label: string, value: string, index = 0) {
  const root = fieldRoot(scope, label, index);
  const select = await control(root, "select");
  await select.selectOption(value);
}

function checkboxField(scope: Locator, label: string, index = 0): Locator {
  return fieldRoot(scope, label, index).locator("xpath=self::input[@type='checkbox'] | .//input[@type='checkbox']");
}

export async function checkPlayers(scope: Locator, label: string, players: readonly string[], index = 0) {
  const root = fieldRoot(scope, label, index);
  await inSequence(players, (player) => root.getByLabel(player, { exact: true }).check());
}

export async function addRoleToList(scope: Locator, label: string, role: string) {
  const input = scope.getByLabel(`Add ${label}`).last();
  await input.fill(role);
  if (await scope.getByRole("listbox").isVisible()) await input.press("Enter");
  await expect(scope.getByRole("button", { name: new RegExp(escapeRegExp(role)) }).last()).toBeVisible();
}

async function control(root: Locator, selector: string): Promise<Locator> {
  if (await root.evaluate((element, css) => element.matches(css), selector)) return root;
  return root.locator(selector).first();
}

async function fillControl(root: Locator, value: string) {
  const target = await control(root, "input, textarea");
  await target.fill(value);
}

function escapeRegExp(value: string): string {
  return value.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
}

function xpathLiteral(value: string): string {
  if (!value.includes("'")) return `'${value}'`;
  if (!value.includes('"')) return `"${value}"`;
  return `concat('${value.replace(/'/g, `', "'", '`)}')`;
}
