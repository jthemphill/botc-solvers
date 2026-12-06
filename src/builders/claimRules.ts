import { hasAbilityAt } from "../model/abilities";
import { soberAndHealthyBeforeCharacterChange } from "../model/health";
import { addInfoClaim } from "../model/info";
import { type BuildClaim } from "./philosopher";
import { timingOrder } from "../model/timing";
import { choose } from "../model/actions";
import { CHARACTERS, alignmentOf } from "../model/characters";
import { type Bool, type Game, type Timing } from "../model/game";
import { type PuzzleDoc } from "../schema/puzzleDoc";
import { claimRole } from "./claims";
import { type BuildDoc, roleAtBeforeEvent } from "./doc";

export interface CharacterActions {
  readonly madness: ReadonlyMap<string, readonly Bool[]>;
}

export function applyCharacterActions(game: Game, doc: BuildDoc): CharacterActions {
  const madness = new Map<string, Bool[]>();
  for (const timing of doc.facts.nights) {
    for (const role of ["Pit-Hag", "Cerenovus"] as const) {
      if (!doc.script.includes(role) || (role === "Pit-Hag" && timing === "night_1")) continue;
      for (const actor of doc.facts.livingAt(timing)) {
        const active = game.characterBefore(actor, role, timing);
        const target = choose(
          game,
          { rule: `${role}:player`, actor, timing, count: 1, active, ability: role },
          doc.players,
        );
        const roles = doc.script.filter((candidate) => role === "Pit-Hag" || alignmentOf(candidate) === "good");
        const character = choose(game, { rule: `${role}:character`, actor, timing, count: 1, active }, roles);
        const healthy = soberAndHealthyBeforeCharacterChange(game, actor, timing);
        for (const [player, selectedPlayer] of target.choices)
          for (const chosenRole of roles) {
            const selectedRole = character.choices.get(chosenRole) ?? game.constantBool(false);
            const selected = game.allOf([healthy, selectedPlayer, selectedRole]);
            if (role === "Cerenovus") {
              const dayTiming = timing.replace("night_", "day_") as Timing;
              for (const when of [timing, dayTiming]) {
                const key = JSON.stringify([player, chosenRole, when]);
                madness.set(key, [...(madness.get(key) ?? []), selected]);
              }
            } else {
              const inPlay = game.anyOf(
                doc.players.map((candidate) => game.characterBefore(candidate, chosenRole, timing)),
              );
              const changes = game.allOf([selected, inPlay.not()]);
              game.changes.push({ player, character: chosenRole, timing, active: changes, rule: "Pit-Hag" });
              if (CHARACTERS[chosenRole].type === "demon") game.add(["pitHagDemon", timing], changes);
            }
          }
      }
    }
  }
  return { madness };
}

/**
 * Applies the shared claim convention to the Goon: a good player reports honestly.
 * A Goon that claims a different character is evil at the last phase of the timeline.
 * A Goon that is good at the last phase reports its alignments correctly.
 */
export function applyGoonClaimConvention(game: Game, doc: BuildDoc): void {
  if (!doc.script.includes("Goon")) return;
  const lastTiming = doc.facts.timings.at(-1) ?? "night_1";
  for (const claim of doc.claims) {
    const isGoon = game.actualIs(claim.name, "Goon");
    if (claim.type !== "Goon") {
      if (claim.roleTiming === undefined) game.addImplication(isGoon, game.isEvilAt(claim.name, lastTiming));
      continue;
    }
    const honest = game.allOf([isGoon, game.isGoodAt(claim.name, lastTiming)]);
    for (const report of claim.alignments ?? []) {
      const good = game.isGoodAt(claim.name, report.timing as Timing);
      game.addImplication(honest, report.alignment === "good" ? good : game.not(good));
    }
  }
}

export function applyChangedRoleClaimExplanations(game: Game, doc: BuildDoc, actions: CharacterActions): void {
  for (const claim of doc.claims) {
    const claimTiming = claim.roleTiming as Timing | undefined;
    if (claimTiming === undefined || timingOrder(claimTiming) <= timingOrder("night_1")) continue;
    // A Prodigy claimant does not claim one character.
    if (claim.type === "Prodigy") continue;
    const claimedRole = claimRole(claim.type);
    const claimedRoleAtTiming = hasAbilityAt(game, claim.name, claimedRole, claimTiming);
    const claimantEvil = game.hasAlignmentOverrideAt(claim.name, claimTiming)
      ? game.isEvilAt(claim.name, claimTiming)
      : game.isEvil(claim.name);
    const claimantGood = game.hasAlignmentOverrideAt(claim.name, claimTiming)
      ? game.isGoodAt(claim.name, claimTiming)
      : game.isGood(claim.name);
    const claimedAlignmentMatches =
      claim.alignment === undefined ? undefined : claim.alignment === "good" ? claimantGood : claimantEvil;
    const truthfulClaim =
      claimedAlignmentMatches === undefined
        ? claimedRoleAtTiming
        : game.allOf([claimedRoleAtTiming, claimedAlignmentMatches]);
    const explanations: Bool[] = [truthfulClaim, claimantEvil];

    explanations.push(...(actions.madness.get(JSON.stringify([claim.name, claimedRole, claimTiming])) ?? []));
    for (const hiddenRole of ["Drunk", "Marionette"] as const) {
      if (doc.script.includes(hiddenRole) && CHARACTERS[claimedRole].type === "townsfolk")
        explanations.push(game.characterAt(claim.name, hiddenRole, claimTiming));
    }
    const repeatsStartingBluff =
      doc.script.includes("Mutant") &&
      doc.claims.some(
        (earlier) => earlier.name === claim.name && earlier.type === claim.type && earlier.roleTiming === undefined,
      );
    if (repeatsStartingBluff && doc.facts.livingAt(claimTiming).includes(claim.name))
      explanations.push(
        game.allOf([game.actualIs(claim.name, "Mutant"), game.characterAt(claim.name, "Mutant", claimTiming)]),
      );

    game.addTruth(game.anyOf(explanations));
  }
}

export function applyPreNightDeathSnakeCharmerChecks(game: Game, doc: BuildDoc): ReadonlySet<string> {
  const handled = new Set<string>();
  const nightDeathEventByTiming = new Map<Timing, NonNullable<PuzzleDoc["timeline"]>[number]>();
  for (const event of doc.timeline ?? []) {
    if (event.type === "nightDeath") nightDeathEventByTiming.set(event.timing as Timing, event);
  }
  if (nightDeathEventByTiming.size === 0) return handled;

  const demonRoles = doc.script.filter((role) => CHARACTERS[role].type === "demon");
  if (demonRoles.length === 0) return handled;

  for (const [claimIndex, claim] of doc.claims.entries()) {
    if (claim.type !== "Snake Charmer") continue;
    for (const [checkIndex, check] of claim.checks.entries()) {
      if (check.timing === undefined) continue;
      const timing = check.timing as Timing;
      const event = nightDeathEventByTiming.get(timing);
      if (event === undefined) continue;

      const checkedIsDemonBeforeDeath = game.anyOf(
        demonRoles.map((role) => roleAtBeforeEvent(game, doc, check.player, role, event)),
      );
      addInfoClaim(game, {
        player: claim.name,
        role: "Snake Charmer",
        timing,
        learned: check.demon ? checkedIsDemonBeforeDeath : game.not(checkedIsDemonBeforeDeath),
      });
      handled.add(preNightDeathSnakeCharmerCheckKey(claimIndex, checkIndex));
    }
  }
  return handled;
}

export function removePreNightDeathSnakeCharmerChecks(
  claim: BuildClaim,
  claimIndex: number,
  handled: ReadonlySet<string>,
): BuildClaim {
  if (claim.type !== "Snake Charmer") return claim;
  const checks = claim.checks.filter(
    (_, checkIndex) => !handled.has(preNightDeathSnakeCharmerCheckKey(claimIndex, checkIndex)),
  );
  return checks.length === claim.checks.length ? claim : { ...claim, checks };
}

export function preNightDeathSnakeCharmerCheckKey(claimIndex: number, checkIndex: number): string {
  return `${claimIndex}:${checkIndex}`;
}

/**
 * A game with the Atheist has no evil characters.
 * https://wiki.bloodontheclocktower.com/Atheist
 */
export function applyAtheistRule(game: Game, doc: BuildDoc): void {
  if (!doc.script.includes("Atheist")) return;
  const atheistInPlay = game.roleInPlay("Atheist");
  const evilRoles = doc.script.filter((role) => alignmentOf(role) === "evil");
  for (const player of doc.players)
    for (const role of evilRoles) game.addImplication(atheistInPlay, game.actualIs(player, role).not());
}

export function applyAtheistSetup(game: Game, doc: BuildDoc): void {
  const evilRoles = doc.script.filter((role) => alignmentOf(role) === "evil");
  for (const player of doc.players) {
    for (const role of evilRoles) game.fixNotActual(player, role);
  }
  if (doc.script.includes("Atheist")) game.addTruth(game.roleInPlay("Atheist"));
}

export function applyWidowCallClaims(game: Game, doc: BuildDoc): void {
  const heardCallClaims = doc.claims.filter((claim) => claim.heardWidowCall === true);
  for (const claim of doc.claims) {
    if (claim.heardWidowCall !== true) continue;
    const widowInPlay = doc.script.includes("Widow") ? game.roleInPlay("Widow") : game.constantBool(false);
    game.addImplication(claimantIsGoodWhenClaimed(game, claim), widowInPlay);
  }
  if (!doc.script.includes("Widow")) return;
  game.addImplication(
    game.roleInPlay("Widow"),
    game.anyOf(heardCallClaims.map((claim) => claimantIsGoodWhenClaimed(game, claim))),
  );
}

export function applyEvilTwinKnowledgeClaims(game: Game, doc: BuildDoc): void {
  const knowledgeClaims = doc.claims.filter(
    (claim): claim is typeof claim & { readonly knownEvilTwin: string } => claim.knownEvilTwin !== undefined,
  );
  for (const claim of knowledgeClaims) {
    const knownPlayerIsEvilTwin = doc.script.includes("Evil Twin")
      ? game.actualIs(claim.knownEvilTwin, "Evil Twin")
      : game.constantBool(false);
    game.addImplication(claimantIsGoodWhenClaimed(game, claim), knownPlayerIsEvilTwin);
  }
  if (!doc.script.includes("Evil Twin")) return;
  game.addImplication(
    game.roleInPlay("Evil Twin"),
    game.anyOf(
      knowledgeClaims.map((claim) =>
        game.allOf([claimantIsGoodWhenClaimed(game, claim), game.actualIs(claim.knownEvilTwin, "Evil Twin")]),
      ),
    ),
  );
}

export function claimantIsGoodWhenClaimed(game: Game, claim: PuzzleDoc["claims"][number]): Bool {
  if (claim.timing === undefined) return game.isGood(claim.name);
  const timing = claim.timing as Timing;
  return game.hasAlignmentOverrideAt(claim.name, timing) ? game.isGoodAt(claim.name, timing) : game.isGood(claim.name);
}
