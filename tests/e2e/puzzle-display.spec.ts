import { expect, test, type Page } from "@playwright/test";
import { loadExample, selectPlayerClaims, showSection, showSolutions } from "./editor-helpers";

async function showSheet(page: Page, id: string) {
  await loadExample(page, id);
  await showSection(page, "Puzzle sheet");
}

test.describe("Puzzle sheet", () => {
  test.use({ viewport: { width: 1366, height: 768 }, hasTouch: true });

  test("keeps a published puzzle together and shows exact abilities on demand", async ({ page }) => {
    await page.goto("/");
    await loadExample(page, "puzzle-88-lucky-saint");
    const reports = page.getByLabel("Player claim summaries");
    await expect(reports).toBeInViewport({ ratio: 1 });
    await expect(page.getByLabel("Potential hidden roles")).toBeInViewport({ ratio: 1 });
    await expect(page.getByText("You must start as the Recluse.")).toBeInViewport();

    const saint = page.getByRole("button", { name: /Seat 8: Oscar/ });
    const tip = page.getByRole("tooltip");
    const ability = tip.getByText("If you die by execution, your team loses.", { exact: true });
    await saint.hover();
    await expect(ability).toBeVisible();
    await expect(tip).toContainText("Night 3");
    await page.keyboard.press("Escape");
    await expect(tip).toBeHidden();
    const baron = page.getByRole("button", { name: "Baron", exact: true });
    await baron.focus();
    await expect(baron).toHaveAccessibleDescription(/There are extra Outsiders in play\. \[\+2 Outsiders\]/);

    const empath = reports.getByRole("button", { name: /evil neighbor/ });
    await empath.click();
    await page.getByRole("spinbutton", { name: "Count", exact: true }).first().fill("1");
    await page.getByRole("button", { name: "Close claim editor" }).click();
    await expect(empath).toBeFocused();
    await expect(empath).toContainText("N1: 1 evil neighbor");

    await page.setViewportSize({ width: 390, height: 844 });
    await saint.tap();
    await expect(ability).toBeInViewport({ ratio: 1 });
    await saint.tap();
    await expect(tip).toBeHidden();
  });
});

test("renders claim details and distinct timeline death markers", async ({ page }) => {
  await page.goto("/");

  await showSheet(page, "puzzle-34-the-vortox-conjecture");

  await expect(page.getByRole("heading", { level: 1 })).toContainText("The Vortox Conjecture");
  await expect(page.getByLabel("Puzzle setup summary")).toHaveCount(0);
  const timeline = page.getByLabel("Puzzle timeline");
  await expect(timeline).toContainText("Day 1 Witch Curse");
  await expect(timeline).toContainText("Steph");
  await expect(timeline).toContainText("Day 1 Execution");
  await expect(timeline).toContainText("Aoife");
  await expect(timeline).toContainText("Night 2 Death");
  await expect(timeline).toContainText("Fraser");
  const stephSeat = page.getByRole("button", { name: /Seat 7: Steph, died to a Witch curse/ });
  await expect(stephSeat.locator(".seat-death-badge.witch-curse")).toHaveText("✦");
  const aoifeSeat = page.getByRole("button", { name: /Seat 4: Aoife, executed/ });
  await expect(aoifeSeat.locator(".seat-death-badge.execution")).toHaveText("X");
  const fraserSeat = page.getByRole("button", { name: /Seat 6: Fraser, killed at night/ });
  await expect(fraserSeat.locator(".seat-death-badge.night-kill")).toHaveText("☾");
  await expect(page.getByRole("button", { name: /Demon 3 steps from nearest Minion/ })).toBeVisible();
  await expect(page.getByRole("button", { name: /Steph and Aoife have the same alignment/ })).toBeVisible();
  await expect(
    page.getByRole("button", { name: /1 malfunction \(Night 1\); 0 malfunctions \(Night 2\)/ }),
  ).toBeVisible();

  const claimsPanel = page.locator(".claims-panel");
  await page.getByRole("button", { name: /Demon 3 steps from nearest Minion/ }).click();
  await expect(claimsPanel.getByText("Demon-minion distance").first()).toBeVisible();
  await selectPlayerClaims(page, "You");
  await expect(claimsPanel.getByText("Malfunctions").first()).toBeVisible();
  await selectPlayerClaims(page, "Steph");
  await expect(claimsPanel.getByText("Aoife.initial_role == `No Dashii`").first()).toBeVisible();
  await expect(page.getByText("false info under Vortox")).toHaveCount(0);

  await showSolutions(page);
  await expect(page.getByText("Satisfying worlds:")).toBeVisible();
  await expect(page.getByText("Satisfying worlds:").locator("strong")).toHaveText("1");
  await expect(page.locator(".solve-panel").getByText("100%")).toHaveCount(0);
  const sula = page.getByLabel("Sula: Vortox, claimed Clockmaker");
  await expect(sula).toBeVisible();
  await expect(sula).toContainText("Vortox");
  await expect(sula).not.toContainText("Clockmaker");
  await sula.hover();
  await expect(page.getByRole("tooltip")).toContainText("Sula claimed Clockmaker.");
});

test("renders Slayer shot death markers", async ({ page }) => {
  await page.goto("/");

  await showSheet(page, "puzzle-19-he-could-be-you-he-could-be-me");

  const timeline = page.getByLabel("Puzzle timeline");
  await expect(timeline).toContainText("Day 2 Slayer Shot");
  await expect(timeline).toContainText("Oscar");
  const oscarSeat = page.getByRole("button", { name: /Seat 7: Oscar, died to a Slayer shot/ });
  await expect(oscarSeat.locator(".seat-death-badge.slayer-shot")).toHaveText("➶");
});

test("refreshes automatic solve results when loading another puzzle", async ({ page }) => {
  await page.goto("/");

  await loadExample(page, "puzzle-87-freaky-friday");
  await showSolutions(page);
  const solvePanel = page.locator(".solve-panel");

  await expect(solvePanel.getByText("Satisfying worlds:")).toBeVisible();
  await expect(solvePanel.getByText("Satisfying worlds:").locator("strong")).toHaveText("1");
  await expect(solvePanel.getByText("Solution 1")).toBeVisible();
  await expect(solvePanel.getByLabel("Sarah: No Dashii, claimed Juggler")).toBeVisible();
  await expect(solvePanel.getByLabel("Aoife: Witch, claimed Seamstress")).toBeVisible();
  await solvePanel.getByText("Character changes and hidden choices", { exact: true }).click();
  await expect(solvePanel.getByText("Barber", { exact: false }).first()).toBeVisible();

  await loadExample(page, "puzzle-88-lucky-saint");
  await showSolutions(page);

  await expect(page.getByRole("heading", { level: 1 })).toContainText("Lucky Saint");
  await expect(solvePanel.getByText("Satisfying worlds:")).toBeVisible();
  await expect(solvePanel.getByText("Satisfying worlds:").locator("strong")).toHaveText("1");
  await expect(solvePanel.getByLabel("Charlotte: Imp, claimed Butler")).toBeVisible();
  await expect(solvePanel.getByLabel("Josh: Poisoner, claimed Artist")).toBeVisible();

  await loadExample(page, "puzzle-89-the-bigger-picture");
  await showSolutions(page);
  await expect(page.getByRole("heading", { level: 1 })).toContainText("The Bigger Picture");
  await expect(solvePanel.getByText("Satisfying worlds:").locator("strong")).toHaveText("1");
  await expect(solvePanel.getByLabel("Tim: Vortox, claimed Juggler")).toBeVisible();
  await expect(solvePanel.getByLabel("Josh: Witch, claimed Seamstress")).toBeVisible();
});

test("shows structured summaries without inventing hidden death causes", async ({ page }) => {
  await page.goto("/");

  await showSheet(page, "puzzle-09-the-new-acrobat");

  const timeline = page.getByLabel("Puzzle timeline");
  await expect(timeline).toContainText("Night 3 Deaths");
  await expect(timeline).not.toContainText("Ability Death");

  const claims = page.getByLabel("Player claim summaries");
  await expect(claims).toContainText("Neither Fraser nor Oscar is the Demon.");
  await expect(claims).not.toContainText("Fraser or Oscar not Demon");
  await expect(claims).toContainText("N2: Sula=Goblin; N3: You=Drunk");
  await expect(claims).not.toContainText("I am the Gambler");
  await expect(claims).toContainText("N2: chose Fraser, survived; N3: chose Josh, died");
  await expect(claims).not.toContainText("I am the Acrobat");
  await expect(claims).toContainText("D1 · Fraser started as a Demon. D2 · Anna started as a Demon.");
  await expect(claims).not.toContainText("I am the Gossip");

  await selectPlayerClaims(page, "Josh");
  await expect(page.locator("#claims-panel").getByText("Knight", { exact: true })).toBeVisible();
});

test("shows player and role details in pair and guess summaries", async ({ page }) => {
  await page.goto("/");

  await showSheet(page, "puzzle-02-come-fly-with-me");

  const claims = page.getByLabel("Player claim summaries");
  await expect(claims).toContainText(
    "D1 · Steph as Knight, Sarah as Leviathan, Anna as Goblin, Sula as Goblin, You as Seamstress N2 · 2 correct",
  );
  await expect(claims).toContainText("Different types: Tim/Matthew; Matthew/Steph.");
  await expect(claims).not.toContainText("5 guesses, 2 correct");
  await expect(claims).not.toContainText("2 different-type pairs");
});

test("renders repeated, timed, and role-choice summaries", async ({ page }) => {
  await page.goto("/");

  await showSheet(page, "puzzle-12a-thunderstruck");
  await expect(page.getByLabel("Player claim summaries")).toContainText("Chose Vortox on N1; drunk N1.");

  await showSheet(page, "puzzle-16-who-watches-the-watchmen");
  await expect(page.getByLabel("Player claim summaries")).toContainText("Tim did not learn Nightwatchman.");

  await showSheet(page, "puzzle-27-is-this-a-legion-game");
  await expect(page.getByLabel("Player claim summaries")).toContainText("N1: 1 living evil; N2: 2 living evil");

  await showSheet(page, "puzzle-28-a-study-in-scarlet");
  const studyClaims = page.getByLabel("Player claim summaries");
  await expect(studyClaims).toContainText("1 dead evil");
  await expect(studyClaims).toContainText("N1: Adam + Sarah, 1 woke");

  await showSheet(page, "puzzle-31-no-your-other-left");
  await expect(
    page.getByRole("button", {
      name: /N1: 0 evil neighbors; N2: 1 evil neighbor; N3: 1 evil neighbor/,
    }),
  ).toBeVisible();
  await expect(page.getByRole("button", { name: /N1: Aoife \+ Tim -> no; N2: Aoife \+ Olivia -> no/ })).toBeVisible();
  await selectPlayerClaims(page, "Olivia");
  // This document has two Fortune Teller claims for Olivia. Each claim shows its checks as a list.
  await expect(page.locator("#claims-panel").getByText("Fortune Teller", { exact: true })).toHaveCount(2);
  await expect(page.getByText("+ Add check")).toHaveCount(2);

  await showSheet(page, "puzzle-11-false-is-the-new-black");
  await expect(page.getByLabel("Player claim summaries")).toContainText(
    "Chose Snake Charmer; N2: Sarah is not the Demon",
  );

  await showSheet(page, "puzzle-24-the-ultimate-blunder");
  await expect(page.getByLabel("Player claim summaries")).toContainText("Chose Adam.");
});

test("renders Savant expressions in claim summaries", async ({ page }) => {
  await page.goto("/");

  await showSheet(page, "puzzle-01-sober-savant");

  const claims = page.getByLabel("Player claim summaries");
  await expect(claims).toContainText(
    "“someone started as the Investigator.” / “some p: You.neighbors | p.alignment == Evil”",
  );
  await expect(claims).not.toContainText("2 Savant statements");
});

test("keeps long titles and claim summaries visible on mobile", async ({ page }) => {
  await page.setViewportSize({ width: 390, height: 900 });
  await page.goto("/");

  await loadExample(page, "puzzle-20-the-three-wise-men");
  await showSection(page, "Players & claims");
  await page.getByRole("button", { name: "Report list" }).click();

  await expect(page.getByRole("heading", { level: 1 })).toContainText("The Three Wise Men");
  await expect
    .poll(() =>
      page.getByRole("heading", { level: 1 }).evaluate((heading) => heading.scrollWidth <= heading.clientWidth + 1),
    )
    .toBe(true);

  const roster = page.getByLabel("Players in seating order");
  const balthazarRow = page.getByRole("button", { name: /Player 3: Balthazar/ });
  await expect(balthazarRow.getByText("Balthazar", { exact: true })).toBeVisible();

  await expect(roster).toBeVisible();
  await expect(roster).toContainText("Balthazar nominated me on day 1 and nothing happened.");
  await expect(roster).toContainText("I checked: Balthazar -> evil, Mary -> evil.");
  await expect(roster).toContainText("I checked: Joseph -> evil, Caspar -> evil.");
  await expect(roster).toContainText("I checked: Mary -> evil, Joseph -> evil.");

  await expect
    .poll(() =>
      roster
        .locator(".mobile-player-copy small")
        .evaluateAll((summaries) => summaries.every((summary) => summary.scrollHeight <= summary.clientHeight + 1)),
    )
    .toBe(true);
});

test("shows incomplete coverage and a trace witness", async ({ page }) => {
  await page.goto("/");
  await loadExample(page, "puzzle-11-false-is-the-new-black");
  await showSolutions(page);
  const solvePanel = page.locator(".solve-panel");
  await expect(solvePanel.getByText("Satisfying worlds:").locator("strong")).toHaveText("1");
  await expect(solvePanel.getByText("Rule coverage is incomplete.", { exact: false })).toBeVisible();
  await expect(solvePanel.getByText("All initial character assignments enumerated.")).toBeVisible();
  await solvePanel.getByText("Character changes and hidden choices", { exact: true }).click();
  await expect(solvePanel.getByText("Sarah, Cerenovus:player", { exact: false }).first()).toBeVisible();
});
