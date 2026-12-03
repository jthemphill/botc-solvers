import { expect, test } from "@playwright/test";
import { openBlank, renamePuzzle, showSection, showSolutions } from "./editor-helpers";

test("closing a paged report returns to the puzzle sheet", async ({ page }) => {
  await page.goto("/");
  await page.locator('[data-report="0"]').click();
  await page.getByRole("button", { name: "Next player" }).click();
  await page.getByRole("button", { name: "Close claim editor" }).click();
  await expect(page.locator('[data-report="1"]')).toBeFocused();
});

test("selecting a section ends the sheet report visit", async ({ page }) => {
  await page.goto("/");
  await page.locator('[data-report="0"]').click();
  await showSection(page, "Timeline");
  await showSection(page, "Players & claims");
  await expect(page.getByRole("button", { name: "Close claim editor" })).toHaveCount(0);
});

test("emptying the roster ends the report before adding a new player", async ({ page }) => {
  await openBlank(page);
  await page.getByRole("button", { name: "Edit claims for Player 1", exact: true }).click();
  await page.getByLabel("Player count").selectOption("0");
  await page.getByRole("button", { name: "Add player", exact: true }).click();
  await expect(page.getByLabel("Player 1 name")).toBeVisible();
  await expect(page.getByRole("button", { name: "Close claim editor" })).toHaveCount(0);
});

test("the expanded solution panel shows the pending search after an edit", async ({ page }) => {
  await page.goto("/");
  await showSolutions(page);
  await expect(page.locator(".results-count")).toBeVisible();
  await page.clock.install({ time: new Date("2025-01-01T12:00:00Z") });
  await page.clock.pauseAt(new Date("2025-01-01T12:01:00Z"));
  await renamePuzzle(page, "Edited while viewing solutions");
  const panel = page.getByRole("region", { name: "Solutions" });
  await expect(panel.getByRole("heading")).toHaveText("Finding solutions…");
  await expect(panel.locator(".results-view")).toContainText("Finding satisfying worlds…");
  await page.clock.runFor(260);
  await expect(panel.locator(".results-count")).toBeVisible();
});

test("worker startup failure leaves a visible error", async ({ page }) => {
  await page.addInitScript(() => {
    window.Worker = new Proxy(Worker, {
      construct() {
        throw new Error("Worker unavailable");
      },
    });
  });
  await page.goto("/");
  await showSolutions(page);
  await expect(page.getByRole("alert")).toContainText("Worker unavailable");
});

test("another pointer cannot drop a seat during a drag", async ({ page }) => {
  await openBlank(page);
  const seat = page.locator('[data-player="Player 1"].seat-button');
  await seat.scrollIntoViewIfNeeded();
  const box = (await seat.boundingBox())!;
  await page.mouse.move(box.x + box.width / 2, box.y + box.height / 2);
  await page.mouse.down();
  await page.mouse.move(box.x + box.width / 2 + 20, box.y + box.height / 2, { steps: 4 });
  await expect(seat).toHaveClass(/dragging/);
  const trash = (await page.locator(".seat-trash-zone").boundingBox())!;
  await seat.dispatchEvent("pointerup", {
    pointerId: 99,
    pointerType: "touch",
    clientX: trash.x + trash.width / 2,
    clientY: trash.y + trash.height / 2,
  });
  await expect(seat).toHaveClass(/dragging/);
  await page.mouse.up();
  await expect(seat).toBeVisible();
  await expect(page.locator(".seat-trash-zone")).toHaveCount(0);
});

test("losing capture clears a list drag before the next gesture", async ({ page }) => {
  await openBlank(page);
  await page.getByRole("button", { name: "Report list", exact: true }).click();
  const handle = page.getByRole("button", { name: "Reorder Player 1" });
  await handle.scrollIntoViewIfNeeded();
  const box = (await handle.boundingBox())!;
  const x = box.x + box.width / 2;
  const y = box.y + box.height / 2;
  await handle.evaluate((el) =>
    el.addEventListener(
      "gotpointercapture",
      (e) => {
        const id = (e as PointerEvent).pointerId;
        el.releasePointerCapture(id);
      },
      { once: true },
    ),
  );
  await page.mouse.move(x, y);
  await page.mouse.down();
  await page.mouse.move(x, y + 2);
  await page.mouse.move(x, y + 4);
  await expect(page.locator(".mobile-player-list")).not.toHaveClass(/drag-active/);
  await page.mouse.up();
  await showSection(page, "Players & claims");
  await expect(page.getByLabel("Player 1 name")).toHaveValue("Player 1");
});
