import { withGolemNominations } from "../schema/claimEvents";
import { TimelineFacts } from "./timeline";
import { applyBarberSwaps } from "./barber";
import { applyNightwatchmanActions } from "./nightwatchman";
import { GoonRule } from "./goon";
import { expandPhilosopherClaims } from "./philosopher";
import { generateNightChoices } from "./playerChoices";
import { type Game } from "../model/game";
import { type SatBackend } from "../model/sat";
import { buildPuzzleModel } from "../model/setup";
import { type PuzzleDoc } from "../schema/puzzleDoc";
import { compile } from "../dsl/compile";
import { applyClaims } from "./claims";
import type { BuildDoc } from "./doc";
import { deathsBeforeInfo, type NightDeaths } from "./nightDeaths";
import {
  applyLleechHost,
  applyMinstrelSources,
  applyPhilosopherDrunking,
  applyPoisonerSources,
  applyPuzzlemasterSources,
  applySailorChoiceLegality,
  applySweetheartSources,
  applyVigormortisPoisonSources,
  applyVillageIdiotSources,
  applyWidowSources,
  applyXaanActivity,
} from "./statusEffects";
import {
  applyConditionalWakeSources,
  applyGodfatherChoices,
  applyShabalothChoiceConstraints,
  registerDemonChoices,
  registerDevilsAdvocateTargets,
  registerShabalothChoices,
} from "./choices";
import { applyPukkaPoisonChoices } from "./pukka";
import {
  applyAtheistRule,
  applyChangedRoleClaimExplanations,
  applyCharacterActions,
  applyEvilTwinKnowledgeClaims,
  applyGoonClaimConvention,
  applyWidowCallClaims,
  type Madness,
} from "./claimRules";
import { applyResurrectionConstraints, applyRiotTransformations, applyTimelineConstraints } from "./timelineRules";
import { applyFinalDemonPathConstraint } from "./demonPath";
import { applyNightDeathSourceConstraints } from "./nightDeathRules";

/** Applies the rules of the night kills. An Atheist game does not use them. */
function applyNightRules(game: Game, doc: BuildDoc, goon: GoonRule): NightDeaths {
  applyMinstrelSources(game, doc);
  applySailorChoiceLegality(game, doc);
  const pukka = applyPukkaPoisonChoices(game, doc);
  registerDevilsAdvocateTargets(game, doc);
  const godfather = applyGodfatherChoices(game, doc);
  const shabaloth = registerShabalothChoices(game, doc);
  applyShabalothChoiceConstraints(game, doc, shabaloth);
  const deaths = applyNightDeathSourceConstraints(game, doc, { pukka, godfather, shabaloth, goon });
  applyResurrectionConstraints(game, doc, deaths);
  applyPuzzlemasterSources(game, doc);
  applySweetheartSources(game, doc);
  return deaths;
}

type Results = { readonly deaths: NightDeaths; readonly goon: GoonRule; readonly madness: Madness };

/** Applies the rules of drunkenness, poison, and the claim convention. An Atheist game does not use them. */
function applyStatusRules(game: Game, doc: BuildDoc, { deaths, goon, madness }: Results): void {
  applyPhilosopherDrunking(game, doc);
  applyNightwatchmanActions(game, doc);
  applyChangedRoleClaimExplanations(game, doc, madness);
  applyGoonClaimConvention(game, doc);
  applyXaanActivity(game, doc, deaths);
  applyVigormortisPoisonSources(game, doc, deaths);
  applyPoisonerSources(game, doc, deaths, goon);
  applyWidowSources(game, doc, goon);
  applyWidowCallClaims(game, doc);
  applyEvilTwinKnowledgeClaims(game, doc);
  applyVillageIdiotSources(game);
  registerDemonChoices(game, doc, deaths, goon.inPlay);
}

/** Makes the game of a puzzle: the setup, the reported events, and the claims of the players. */
export function buildFromDoc(input: PuzzleDoc, backend: SatBackend): Game {
  // A repeated claim adds no fact.
  const claims = [...new Map(input.claims.map((claim) => [JSON.stringify(claim), claim])).values()];
  const puzzle = withGolemNominations({ ...input, claims });
  const doc: BuildDoc = { ...puzzle, claims: expandPhilosopherClaims(puzzle.claims), facts: new TimelineFacts(puzzle) };
  const atheist = doc.setup === "atheist";
  const game = buildPuzzleModel(doc, backend);
  applyLleechHost(game, doc);
  for (const { expression } of doc.constraints ?? [])
    if (expression.trim() !== "") game.addTruth(compile(expression, game));
  applyAtheistRule(game, atheist);
  const madness = applyCharacterActions(game, doc);
  applyBarberSwaps(game, doc);
  applyTimelineConstraints(game, doc);
  applyConditionalWakeSources(game, doc);
  applyRiotTransformations(game, doc);
  const goon = new GoonRule(game, doc);
  const deaths = atheist ? { kills: [], demonKills: [] } : applyNightRules(game, doc, goon);
  applyFinalDemonPathConstraint(game, doc);
  applyClaims(game, doc, deaths);
  if (!atheist) applyStatusRules(game, doc, { deaths, goon, madness });
  // The Goon is the only rule that reads unknown choices. Without a Goon, the builder does not make them.
  if (goon.inPlay) {
    const never = game.constantBool(false);
    generateNightChoices(game, doc, (player, timing) => deathsBeforeInfo(game, deaths, timing).get(player) ?? never);
    goon.resolve();
  }
  return game;
}
