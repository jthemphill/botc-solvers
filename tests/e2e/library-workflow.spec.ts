import { expect, test } from "@playwright/test";
import {
  claimsPanel,
  exportPuzzleDoc,
  loadExample,
  renamePuzzle,
  selectPlayerClaims,
  showSection,
} from "./editor-helpers";

const example = "puzzle-92-half-moon-rising";

test("starts from a matching script and replaces the example’s clues with a new report", async ({ page }) => {
  await page.goto("/");
  await loadExample(page, example);
  const source = await exportPuzzleDoc(page);

  await page.getByRole("button", { name: "Puzzle library" }).click();
  const library = page.getByRole("dialog", { name: "Puzzle library" });
  await library.getByLabel("Search puzzles").fill("Zombuul");
  await library.getByLabel("Use setup only").check();
  await library.getByRole("button", { name: /Half Moon Rising/ }).click();
  const setup = await exportPuzzleDoc(page);
  expect(setup).toMatchObject({ players: source.players, script: source.script, noKillSinking: true, claims: [] });
  expect(setup.timeline ?? []).toEqual([]);

  await page.getByRole("combobox", { name: "Claim for Fraser" }).pressSequentially("Po");
  const poisoner = page.getByRole("option", { name: "Poisoner", exact: true });
  await expect(poisoner).toBeVisible();
  await poisoner.click();
  expect((await exportPuzzleDoc(page)).claims).toMatchObject([{ name: "Fraser", type: "Poisoner" }]);
});

test("resumes an unfinished report after reloading and visiting the original puzzle", async ({ page }) => {
  await page.goto("/");
  await loadExample(page, example);
  const source = await exportPuzzleDoc(page);
  await renamePuzzle(page, "Second moon");
  await showSection(page, "Players & claims");
  await page.getByRole("button", { name: "Add player", exact: true }).click();
  await page.getByLabel("Claim for Player 9", { exact: true }).fill("Seamstress");
  await claimsPanel(page).getByLabel("Same alignment").selectOption("same");

  const unfinished = await exportPuzzleDoc(page);
  await expect(page.getByText("Saved locally")).toBeVisible();
  await page.reload();
  expect(await exportPuzzleDoc(page)).toEqual(unfinished);
  await loadExample(page, example);
  expect(await exportPuzzleDoc(page)).toEqual(source);

  await page.getByRole("button", { name: "Puzzle library" }).click();
  await page.getByRole("button", { name: /My drafts/ }).click();
  await page.getByRole("button", { name: /^Second moon/ }).click();
  await selectPlayerClaims(page, "Player 9");
  await claimsPanel(page).getByLabel("Left").selectOption("Fraser");
  await claimsPanel(page).getByLabel("Right").selectOption("Matthew");
  expect((await exportPuzzleDoc(page)).claims.at(-1)).toMatchObject({
    type: "Seamstress",
    aligned: true,
    among: ["Fraser", "Matthew"],
  });
});
