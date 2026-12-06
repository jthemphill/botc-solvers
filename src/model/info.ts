import { CHARACTERS, alignmentOf, type Alignment, type CharacterName } from "./characters";
import type { Bool, Game } from "./game";
import { timingOrder, type Timing } from "./timing";
import { hasAbilityAt } from "./abilities";
import { isDroisonedAt, noDashiiPoisonedAt, roleSoberAndHealthyAt, soberAndHealthy } from "./health";

export type RoleClaim = {
  readonly player: string;
  readonly apparentRole: CharacterName;
  /** The alignment that the player claims. The default is the alignment of the claimed character. */
  readonly alignment?: Alignment;
  /** The complete list of characters that the player can have. It replaces the claim convention. */
  readonly possibleActualRoles?: readonly CharacterName[];
  /** The claimant can be a Mutant that claims a Townsfolk character. */
  readonly mutantBluff?: boolean;
  /** The time at which the player has the claimed character. The default is the first night. */
  readonly timing?: Timing;
};

/**
 * Applies the claim convention: a good player reports honestly, and an evil player claims a different character.
 * A player that does not know its character claims the character that it sees.
 */
export function addRoleClaim(game: Game, claim: RoleClaim): void {
  const claimed = claim.apparentRole;
  if (!game.has(claimed)) throw new Error(`Unknown character: ${claimed}`);
  game.apparentRoles.set(claim.player, claimed);
  // The document builder compares a later claim with the character changes.
  const later = claim.timing !== undefined && timingOrder(claim.timing) > timingOrder("night_1");
  if (later && claim.possibleActualRoles === undefined) return;
  setPossibleActualRoles(game, claim.player, claim.possibleActualRoles ?? conventionRoles(game, claim));
  if (later || CHARACTERS[claimed].type !== "townsfolk" || !game.uniqueCharacters) return;
  // A player that sees a Townsfolk token of a character out of play does not have that character.
  for (const hidden of [...drunkCharacters(game), "Marionette"] as const)
    game.addImplication(game.actualIs(claim.player, hidden), game.roleInPlay(claimed).not());
}

/** The Hermit has the Drunk ability while the script has the Drunk. */
function drunkCharacters(game: Game): CharacterName[] {
  return game.has("Drunk") ? ["Drunk", "Hermit"] : [];
}

/** Returns the characters that a player with this claim can have at the start. */
function conventionRoles(game: Game, claim: RoleClaim): CharacterName[] {
  const claimed = claim.apparentRole;
  const alignment = claim.alignment ?? alignmentOf(claimed);
  const truthful = alignment === alignmentOf(claimed) ? [claimed] : game.rolesAligned(alignment);
  const roles: CharacterName[] = [
    ...(alignment === "evil" ? [] : truthful),
    ...game.rolesAligned("evil").filter((role) => alignment === "good" || role !== claimed),
    // A Lunatic believes that it is the Demon, so it claims a different character as an evil player does.
    // A Politician wants its team to lose, so it can claim a different character also.
    ...(["Lunatic", "Politician"] as const).filter((liar) => liar !== claimed),
  ];
  if (CHARACTERS[claimed].type !== "townsfolk") return roles;
  return [...roles, ...drunkCharacters(game), "Goon", ...(claim.mutantBluff === true ? (["Mutant"] as const) : [])];
}

/** The player has one of these characters at the start. */
export function setPossibleActualRoles(game: Game, player: string, roles: readonly CharacterName[]): void {
  for (const role of game.script) if (!roles.includes(role)) game.fixNotActual(player, role);
}

export type InfoClaim = {
  readonly player: string;
  /** The character whose ability gives the report. */
  readonly role: CharacterName;
  readonly timing: Timing;
  /** Is true when the report agrees with the game state as it registers. */
  readonly learned: Bool;
  /** Is true when the report agrees with the game state without registration effects. The default is `learned`. */
  readonly malfunctionLearned?: Bool;
  /** Is true when the report is false information for a Vortox. The default is the negation of `learned`. */
  readonly vortoxFalse?: Bool;
};

/** A sober and healthy player with the ability gets a true report. A Vortox makes each Townsfolk report false. */
export function addInfoClaim(game: Game, claim: InfoClaim): void {
  const { player, role, timing, learned } = claim;
  const active = hasAbilityAt(game, player, role, timing);
  game.addImplication(
    game.allOf([game.actualIs(player, role), game.isGoodAt(player, timing)]),
    game.anyOf([active, game.characterAt(player, "Drunk", timing), game.characterAt(player, "Marionette", timing)]),
  );
  // A player whose alignment changed reports honestly only while the player is good.
  const honest = game.hasAlignmentOverrideAt(player, timing) ? [game.isGoodAt(player, timing)] : [];
  const working = game.allOf([active, ...honest]);
  const vortox =
    game.has("Vortox") && CHARACTERS[role].type === "townsfolk" && role !== "Snake Charmer"
      ? roleSoberAndHealthyAt(game, "Vortox", timing)
      : game.constantBool(false);
  const falseInfo = (claim.malfunctionLearned ?? learned).not();
  // A Mathematician counts the Drunk that uses the ability of the character that it sees.
  const drunkWithClaimedAbility = game.has("Mathematician") ? game.actualIs(player, "Drunk") : game.constantBool(false);
  game.add(
    ["malfunction", timing, player],
    game.anyOf([
      game.allOf([working, isDroisonedAt(game, player, timing), falseInfo]),
      game.allOf([working, noDashiiPoisonedAt(game, player, timing), falseInfo]),
      game.allOf([...honest, drunkWithClaimedAbility, falseInfo]),
      game.allOf([working, learned, falseInfo]),
      game.allOf([working, vortox, falseInfo]),
    ]),
  );
  game.addImplication(game.allOf([working, soberAndHealthy(game, player, timing), vortox.not()]), learned);
  game.addImplication(game.allOf([working, vortox]), claim.vortoxFalse ?? learned.not());
}

/** Returns one value for each player except the observer. A value is true when an ability of the player malfunctioned. */
function infoMalfunctions(game: Game, timing: Timing, observer: string): Bool[] {
  const round = Number(timing.split("_")[1]);
  const interval: Timing[] = timing.startsWith("night_") && round > 1 ? [`day_${round - 1}`, timing] : [timing];
  return game.players
    .filter((player) => player !== observer)
    .map((player) => game.anyOf(interval.flatMap((when) => game.sources(["malfunction", when, player]))));
}

/** Is true when exactly `count` players had an ability malfunction since the last dawn. */
export function malfunctionCountAt(game: Game, timing: Timing, count: number, observer = ""): Bool {
  return game.defer(["malfunctionCount", timing, String(count), observer], () =>
    game.boolSumEquals(infoMalfunctions(game, timing, observer), count),
  );
}

/** Returns the red herring choice of a Fortune Teller. Exactly one good player is the red herring. */
export function fortuneTellerRedHerrings(game: Game, fortuneTeller: string): ReadonlyMap<string, Bool> {
  return game.selection(["redHerring", fortuneTeller], () => {
    const herrings = new Map(game.players.map((player) => [player, game.newBool()]));
    game.addExactly([...herrings.values()], 1, game.actualIs(fortuneTeller, "Fortune Teller"));
    for (const [player, herring] of herrings) game.addImplication(herring, game.isGood(player));
    return herrings;
  });
}
