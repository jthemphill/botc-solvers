import { hasAbilityAt } from "../model/abilities";
import { choose } from "../model/actions";
import { CHARACTERS, alignmentOf, type Alignment, type CharacterName } from "../model/characters";
import type { Bool, Game } from "../model/game";
import { soberAndHealthyBeforeCharacterChange } from "../model/health";
import { addInfoClaim } from "../model/info";
import { addMapValue } from "../model/keys";
import { day, night, phaseOf, type Timing } from "../model/timing";
import { claimRole } from "./claimContext";
import { characterTypeBeforeEvent, type BuildDoc } from "./doc";
import type { BuildClaim } from "./philosopher";

/** The players that a Cerenovus can make mad. The key is the player, the character, and the time. */
export type Madness = ReadonlyMap<string, readonly Bool[]>;

type Selection = { readonly player: string; readonly character: CharacterName; readonly selected: Bool };

/** The actor chooses one player and one character. Returns each pair that a healthy actor can select. */
function playerAndCharacter(game: Game, role: "Pit-Hag" | "Cerenovus", actor: string, timing: Timing): Selection[] {
  const active = game.characterBefore(actor, role, timing);
  const players = choose(
    game,
    { rule: `${role}:player`, actor, timing, count: 1, active, ability: role },
    game.players,
  );
  // A Cerenovus chooses a good character.
  const roles = game.script.filter((candidate) => role === "Pit-Hag" || alignmentOf(candidate) === "good");
  const characters = choose(game, { rule: `${role}:character`, actor, timing, count: 1, active }, roles);
  const healthy = soberAndHealthyBeforeCharacterChange(game, actor, timing);
  return [...players.choices].flatMap(([player, selectedPlayer]) =>
    roles.map((character) => {
      const selectedCharacter = characters.choices.get(character) ?? game.constantBool(false);
      return { player, character, selected: game.allOf([healthy, selectedPlayer, selectedCharacter]) };
    }),
  );
}

/** A Pit-Hag changes the character of the chosen player. A character that is in play prevents the change. */
function applyPitHag(game: Game, actor: string, timing: Timing): void {
  for (const { player, character, selected } of playerAndCharacter(game, "Pit-Hag", actor, timing)) {
    const inPlay = game.anyOf(game.players.map((holder) => game.characterBefore(holder, character, timing)));
    const active = game.allOf([selected, inPlay.not()]);
    game.changes.push({ player, character, timing, active, rule: "Pit-Hag" });
    if (CHARACTERS[character].type === "demon") game.add(["pitHagDemon", timing], active);
  }
}

/** Makes the Pit-Hag and Cerenovus choices of each night. Claims do not make these actions. */
export function applyCharacterActions(game: Game, doc: BuildDoc): Madness {
  const madness = new Map<string, Bool[]>();
  for (const timing of doc.facts.nights) {
    const living = doc.facts.livingAt(timing);
    if (game.has("Pit-Hag") && timing !== night(1)) for (const actor of living) applyPitHag(game, actor, timing);
    if (!game.has("Cerenovus")) continue;
    // The chosen player is mad about the character in the night and on the next day.
    const selections = living.flatMap((actor) => playerAndCharacter(game, "Cerenovus", actor, timing));
    for (const { player, character, selected } of selections)
      for (const when of [timing, day(phaseOf(timing).round)])
        addMapValue(madness, JSON.stringify([player, character, when]), selected);
  }
  return madness;
}

/** Is true when the player has the alignment at the time of a claim. A changed alignment applies from its time. */
function alignedAt(game: Game, player: string, alignment: Alignment, timing: Timing | undefined): Bool {
  const changed = timing !== undefined && game.hasAlignmentOverrideAt(player, timing);
  if (alignment === "good") return changed ? game.isGoodAt(player, timing) : game.isGood(player);
  return changed ? game.isEvilAt(player, timing) : game.isEvil(player);
}

/**
 * Applies the shared claim convention to the Goon: a good player reports honestly.
 * A Goon that claims a different character is evil at the last phase of the timeline.
 * A Goon that is good at the last phase reports its alignments correctly.
 */
export function applyGoonClaimConvention(game: Game, doc: BuildDoc): void {
  if (!game.has("Goon")) return;
  const last = doc.facts.timings.at(-1) ?? night(1);
  for (const claim of doc.claims) {
    const isGoon = game.actualIs(claim.name, "Goon");
    if (claim.type !== "Goon" && claim.roleTiming === undefined)
      game.addImplication(isGoon, game.isEvilAt(claim.name, last));
    if (claim.type !== "Goon") continue;
    const honest = game.allOf([isGoon, game.isGoodAt(claim.name, last)]);
    for (const { timing, alignment } of claim.alignments ?? []) {
      const good = game.isGoodAt(claim.name, timing);
      game.addImplication(honest, alignment === "good" ? good : good.not());
    }
  }
}

/** A living Mutant can repeat the bluff of its starting claim. */
function repeatedMutantBluff(game: Game, doc: BuildDoc, claim: BuildClaim, timing: Timing): Bool[] {
  const repeats = doc.claims.some(
    (earlier) => earlier.name === claim.name && earlier.type === claim.type && earlier.roleTiming === undefined,
  );
  if (!game.has("Mutant") || !repeats || !doc.facts.livingAt(timing).includes(claim.name)) return [];
  return [game.allOf([game.actualIs(claim.name, "Mutant"), game.characterAt(claim.name, "Mutant", timing)])];
}

/**
 * A claim of a character after the first night has one of these explanations: the claim is true,
 * the claimant is evil, a Cerenovus made the claimant mad, or the claimant does not know its character.
 */
export function applyChangedRoleClaimExplanations(game: Game, doc: BuildDoc, madness: Madness): void {
  for (const claim of doc.claims) {
    const timing = claim.roleTiming;
    // A Prodigy claimant does not claim one character.
    if (timing === undefined || timing === night(1) || claim.type === "Prodigy") continue;
    const role = claimRole(claim.type);
    const holds = hasAbilityAt(game, claim.name, role, timing);
    const aligned = claim.alignment === undefined ? [] : [alignedAt(game, claim.name, claim.alignment, timing)];
    const hidden = (["Drunk", "Marionette"] as const)
      .filter((other) => game.has(other) && CHARACTERS[role].type === "townsfolk")
      .map((other) => game.characterAt(claim.name, other, timing));
    game.addTruth(
      game.anyOf([
        game.allOf([holds, ...aligned]),
        alignedAt(game, claim.name, "evil", timing),
        ...(madness.get(JSON.stringify([claim.name, role, timing])) ?? []),
        ...hidden,
        ...repeatedMutantBluff(game, doc, claim, timing),
      ]),
    );
  }
}

/**
 * A Snake Charmer check in a night with a death report reads the characters before the deaths.
 * Returns the claims without these checks.
 */
export function applySnakeCharmerChecksBeforeDeaths(game: Game, doc: BuildDoc): readonly BuildClaim[] {
  const reports = (doc.timeline ?? []).filter((event) => event.type === "nightDeath");
  const deaths = new Map(reports.map((event) => [event.timing, event]));
  if (game.rolesOfType("demon").length === 0) return doc.claims;
  return doc.claims.map((claim) => {
    if (claim.type !== "Snake Charmer") return claim;
    for (const { player, demon, timing } of claim.checks) {
      const event = deaths.get(timing);
      if (event === undefined) continue;
      const demonBefore = characterTypeBeforeEvent(game, doc, player, "demon", event);
      const learned = demon ? demonBefore : demonBefore.not();
      addInfoClaim(game, { player: claim.name, role: "Snake Charmer", timing, learned });
    }
    const later = claim.checks.filter((check) => !deaths.has(check.timing));
    return later.length === claim.checks.length ? claim : { ...claim, checks: later };
  });
}

/**
 * A game with the Atheist has no evil characters.
 * https://wiki.bloodontheclocktower.com/Atheist
 */
export function applyAtheistRule(game: Game): void {
  if (!game.has("Atheist")) return;
  const inPlay = game.roleInPlay("Atheist");
  for (const player of game.players)
    for (const role of game.rolesAligned("evil")) game.addImplication(inPlay, game.actualIs(player, role).not());
}

/** The puzzle states that the Atheist is in play. */
export function applyAtheistSetup(game: Game): void {
  for (const player of game.players) for (const role of game.rolesAligned("evil")) game.fixNotActual(player, role);
  if (game.has("Atheist")) game.addTruth(game.roleInPlay("Atheist"));
}

/** A good player that heard the Widow call tells the truth. A Widow in play has a good player that heard the call. */
export function applyWidowCallClaims(game: Game, doc: BuildDoc): void {
  const heard = doc.claims
    .filter((claim) => claim.heardWidowCall === true)
    .map((claim) => alignedAt(game, claim.name, "good", claim.timing));
  const inPlay = game.roleInPlay("Widow");
  for (const good of heard) game.addImplication(good, inPlay);
  if (game.has("Widow")) game.addImplication(inPlay, game.anyOf(heard));
}

/** A good player knows its Evil Twin. An Evil Twin in play has a good player that knows it. */
export function applyEvilTwinKnowledgeClaims(game: Game, doc: BuildDoc): void {
  const known = doc.claims.flatMap((claim) => {
    if (claim.knownEvilTwin === undefined) return [];
    const good = alignedAt(game, claim.name, "good", claim.timing);
    const twin = game.actualIs(claim.knownEvilTwin, "Evil Twin");
    game.addImplication(good, twin);
    return [game.allOf([good, twin])];
  });
  if (game.has("Evil Twin")) game.addImplication(game.roleInPlay("Evil Twin"), game.anyOf(known));
}
