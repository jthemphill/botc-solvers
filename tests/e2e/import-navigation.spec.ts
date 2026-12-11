import { expect, test } from "@playwright/test";

test("opening the library supersedes a slow file import", async ({ page }) => {
  await page.addInitScript(() => {
    // A File gets its text function from Blob. The replacement on File leaves the Blob function as it is.
    File.prototype.text = async function () {
      await new Promise<void>((resolve) => window.addEventListener("finish-read", () => resolve(), { once: true }));
      return Blob.prototype.text.call(this);
    };
  });
  await page.goto("/");
  await page.locator('input[type="file"]').setInputFiles({
    name: "late.json",
    mimeType: "application/json",
    buffer: Buffer.from(JSON.stringify({ title: "Late import", players: ["A"], claims: [], script: [] })),
  });
  await page.getByRole("button", { name: "Puzzle library" }).click();
  const library = page.getByRole("dialog", { name: "Puzzle library" });
  await expect(library).toBeVisible();
  await page.evaluate(() => window.dispatchEvent(new Event("finish-read")));
  await library.getByLabel("Search puzzles").fill("Half Moon Rising");
  await library.getByRole("button", { name: /Half Moon Rising/ }).click();
  await expect(page.getByRole("heading", { level: 1 })).toContainText("Half Moon Rising");
});
