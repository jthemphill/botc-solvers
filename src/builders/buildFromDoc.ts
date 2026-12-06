import { enforceAbilityUseLimit } from "../model/abilities";
import { lleechHost } from "../model/effects";
import { TimelineFacts } from "./timeline";
import { applyBarberSwaps } from "./barber";
import { applyNightwatchmanActions } from "./nightwatchman";
import { GoonRule } from "./goon";
import { expandPhilosopherClaims } from "./philosopher";
import { generateNightChoices } from "./playerChoices";
import { type Game } from "../model/game";
import { type SatBackend } from "../model/sat";
import { buildPuzzleModel, type PuzzleSpec } from "../model/setup";
import { type PuzzleDoc } from "../schema/puzzleDoc";
import { compile, type CompileCtx } from "../dsl/compile";
import { applyClaim } from "./claims";
import { type BuildDoc, emptyNightDeathTimingContext, emptyPukkaContext } from "./doc";
import {
  applyLleechHostChoice,
  applyLleechHostPoisoning,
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
  registerRoleChoices,
  registerShabalothChoices,
} from "./choices";
import { applyPukkaPoisonChoices } from "./pukka";
import {
  applyAtheistRule,
  applyAtheistSetup,
  applyChangedRoleClaimExplanations,
  applyCharacterActions,
  applyEvilTwinKnowledgeClaims,
  applyGoonClaimConvention,
  applyPreNightDeathSnakeCharmerChecks,
  applyWidowCallClaims,
  removePreNightDeathSnakeCharmerChecks,
} from "./claimRules";
import { applyResurrectionConstraints, applyRiotTransformations, applyTimelineConstraints } from "./timelineRules";
import { applyFinalDemonPathConstraint } from "./demonPath";
import { applyNightDeathSourceConstraints, infoLifeOptions } from "./nightDeathRules";

export function buildFromDoc(input: PuzzleDoc, backend: SatBackend): Game {
  input = { ...input, claims: [...new Map(input.claims.map((claim) => [JSON.stringify(claim), claim])).values()] };
  const doc: BuildDoc = { ...input, claims: expandPhilosopherClaims(input.claims), facts: new TimelineFacts(input) };
  const spec: PuzzleSpec = {
    players: doc.players,
    script: doc.script,
    uniqueCharacters: doc.uniqueCharacters,
    setup: doc.setup === "none" || doc.setup === "atheist" ? false : "standard",
  };
  const game = buildPuzzleModel(spec, backend);
  const ctx = { players: doc.players, script: doc.script };
  applyLleechHostChoice(game, doc);
  applyGlobalConstraints(game, doc, ctx);
  applyAtheistRule(game, doc);
  if (doc.setup === "atheist") applyAtheistSetup(game, doc);
  const characterActions = applyCharacterActions(game, doc);
  applyBarberSwaps(game, doc, doc.facts);
  applyTimelineConstraints(game, doc);
  if (doc.setup !== "atheist") applyMinstrelSources(game, doc);
  if (doc.setup !== "atheist") applySailorChoiceLegality(game, doc);
  applyConditionalWakeSources(game, doc);
  applyRiotTransformations(game, doc);
  const pukkaContext = doc.setup === "atheist" ? emptyPukkaContext() : applyPukkaPoisonChoices(game, doc);
  let nightDeathTiming = emptyNightDeathTimingContext();
  const goon = new GoonRule(game, doc);
  if (doc.setup !== "atheist") {
    registerDevilsAdvocateTargets(game, doc);
    const godfatherContext = applyGodfatherChoices(game, doc);
    const shabalothContext = registerShabalothChoices(game, doc);
    applyShabalothChoiceConstraints(game, doc, shabalothContext);
    nightDeathTiming = applyNightDeathSourceConstraints(
      game,
      doc,
      ctx,
      pukkaContext,
      godfatherContext,
      goon,
      shabalothContext,
    );
    applyResurrectionConstraints(game, doc, nightDeathTiming);
  }
  applyFinalDemonPathConstraint(game, doc);
  const preNightDeathSnakeCharmerChecks = applyPreNightDeathSnakeCharmerChecks(game, doc);
  const claims = doc.claims.map((claim, index) =>
    removePreNightDeathSnakeCharmerChecks(claim, index, preNightDeathSnakeCharmerChecks),
  );
  if (doc.setup !== "atheist") {
    applyPuzzlemasterSources(game, doc);
    applySweetheartSources(game, doc);
  }
  for (const claim of claims)
    applyClaim(game, claim, {
      facts: doc.facts,
      lifeOptions: (timing) => infoLifeOptions(game, doc, timing, nightDeathTiming),
      ignoreReports: doc.setup === "atheist",
      // A Mutant that is alive at the last phase claims a Townsfolk character. A dead Mutant claims the Mutant.
      mutantBluff: doc.facts.finalLiving.includes(claim.name),
      infoOnly: claim.gainedByPhilosopher !== undefined,
    });
  applyLleechHostPoisoning(game, doc);
  if (doc.script.includes("Assassin")) enforceAbilityUseLimit(game, "Assassin", 1);
  if (doc.setup !== "atheist") {
    applyPhilosopherDrunking(game, doc);
    applyNightwatchmanActions(game, doc, doc.facts);
    applyChangedRoleClaimExplanations(game, doc, characterActions);
    applyGoonClaimConvention(game, doc);
    applyXaanActivity(game, doc, nightDeathTiming);
    applyVigormortisPoisonSources(game, doc, nightDeathTiming);
    applyPoisonerSources(game, doc, nightDeathTiming, goon);
    applyWidowSources(game, doc, goon);
    applyWidowCallClaims(game, doc);
    applyEvilTwinKnowledgeClaims(game, doc);
    applyVillageIdiotSources(game, doc);
  }
  if (doc.script.includes("Lleech")) {
    const hosts = new Map(doc.players.map((player) => [player, lleechHost(game, player)]));
    registerRoleChoices(game, doc, "Lleech", "night_1", hosts);
  }
  // The Goon is the only rule that reads unknown choices. Without a Goon, the builder does not make them.
  if (doc.setup !== "atheist") registerDemonChoices(game, doc, nightDeathTiming, goon.inPlay);
  if (goon.inPlay) {
    generateNightChoices(
      game,
      doc,
      (player, timing) =>
        nightDeathTiming.beforeInfoDeathsByTiming.get(timing)?.get(player) ?? game.constantBool(false),
    );
    goon.resolve();
  }
  return game;
}

export function applyGlobalConstraints(game: Game, doc: BuildDoc, ctx: CompileCtx): void {
  for (const constraint of doc.constraints ?? []) {
    const expression = constraint.expression.trim();
    if (expression === "") continue;
    game.addTruth(compile(expression, game, ctx));
  }
}
