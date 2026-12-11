import { hasAbilityAt, preventWakeAt } from "../model/abilities";
import { constrainSelection } from "../model/actions";
import { addPersistentDrunking, addRoleDrunking, puzzlemasterDrunk } from "../model/effects";
import type { Bool, Game } from "../model/game";
import {
  addDrunkSource,
  isDroisonedAt,
  noDashiiPoisonedAt,
  soberAndHealthy,
  soberAndHealthyBeforeOwn,
} from "../model/health";
import { addInfoClaim } from "../model/info";
import { registerDifferently, registersAsCharacterType } from "../model/registration";
import { healthTimingForDayAbility, night, type Timing } from "../model/timing";
import { agrees, nightAndDay, timingOf, recordAbilityUse, working, type Rules } from "./claimContext";

/** The Sailor chooses one of the candidates. The chosen player is drunk at each of the affected times. */
function sailorDrunking(game: Game, sailor: string, timing: Timing, candidates: readonly string[]): void {
  const active = game.newBool();
  const targets = [...new Set(candidates)].map((player) => ({ player, target: game.newBool() }));
  const ownSources: Bool[] = [];
  for (const affected of nightAndDay(timing))
    for (const { player, target } of targets) {
      const source = game.allOf([active, target]);
      addDrunkSource(game, player, [affected], source);
      if (affected === timing) ownSources.push(source);
    }
  const healthy = soberAndHealthyBeforeOwn(game, sailor, timing, { kind: "drunk", sources: ownSources });
  game.equate(active, game.allOf([hasAbilityAt(game, sailor, "Sailor", timing), healthy]));
  constrainSelection(
    game,
    targets.map(({ target }) => target),
    1,
    active,
  );
}

/** The rules for claims about an action of the claimant. */
export const ACTION_RULES: Rules = {
  Assassin(game, claim) {
    if (claim.target !== undefined) recordAbilityUse(game, claim, timingOf(claim));
  },
  Philosopher(game, claim) {
    if (claim.role === undefined) return;
    const timing = timingOf(claim);
    recordAbilityUse(game, claim, timing);
    const active = game.allOf([game.actualIs(claim.name, "Philosopher"), soberAndHealthy(game, claim.name, timing)]);
    game.addAbilityEvent({ kind: "gain", player: claim.name, role: claim.role, timing, active, source: "Philosopher" });
  },
  Courtier(game, claim) {
    const timings = claim.drunkTimings ?? [];
    if (claim.role === undefined || timings.length === 0) return;
    const timing = timingOf(claim);
    recordAbilityUse(game, claim, timing);
    addRoleDrunking(game, claim.role, timings, { activeIf: working(game, claim, timing) });
  },
  Klutz(game, claim) {
    if (claim.chosen !== undefined)
      game.addImplication(working(game, claim, timingOf(claim)), game.isGood(claim.chosen));
  },
  Puzzlemaster(game, claim) {
    for (const [index, guess] of (claim.guesses ?? []).entries()) {
      const timing = timingOf(claim, index, guess.timing);
      const active = working(game, claim, timing, healthTimingForDayAbility(timing));
      const correct = puzzlemasterDrunk(game, guess.player);
      const demon = game.hasCharacterType(guess.learnedDemon, "demon");
      game.addImplication(game.allOf([active, correct]), demon);
      game.addImplication(game.allOf([active, correct.not()]), demon.not());
    }
  },
  Slayer(game, claim, ctx) {
    const { target, killed } = claim;
    if (target === undefined || killed === undefined) return;
    const timing = timingOf(claim);
    const active = working(game, claim, timing, healthTimingForDayAbility(timing));
    if (killed) game.addTruth(active);
    game.addImplication(active, agrees(registersAsCharacterType(game, target, "demon", timing), killed));
    if (!killed) return;
    // The game continues after the shot. Thus a Scarlet Woman became the Demon (Scarlet Woman oldid=1807).
    const catches =
      ctx.facts.livingAt(timing).length >= 5 ? game.roleInPlay("Scarlet Woman") : game.constantBool(false);
    game.addImplication(game.hasCharacterType(target, "demon"), catches);
  },
  Virgin(game, claim) {
    const { nominator, executed } = claim;
    if (nominator === undefined || executed === undefined) return;
    const timing = timingOf(claim);
    const active = working(game, claim, timing, healthTimingForDayAbility(timing));
    if (executed) game.addTruth(active);
    game.addImplication(active, agrees(registersAsCharacterType(game, nominator, "townsfolk", night(1)), executed));
  },
  Prodigy(game, claim) {
    for (const [index, check] of claim.checks.entries()) {
      const timing = timingOf(claim, index, check.timing);
      const different = (): Bool => registerDifferently(game, check.chosen, check.learned, night(1));
      addInfoClaim(game, { player: claim.name, role: "Solar Prodigy", timing, learned: different().not() });
      addInfoClaim(game, { player: claim.name, role: "Lunar Prodigy", timing, learned: different() });
    }
  },
  Acrobat(game, claim) {
    for (const [index, choice] of (claim.choices ?? []).entries()) {
      const timing = timingOf(claim, index, choice.timing);
      const active = working(game, claim, timing);
      const droisoned = game.anyOf([
        isDroisonedAt(game, choice.player, timing),
        noDashiiPoisonedAt(game, choice.player, timing),
      ]);
      if (choice.died) game.addTruth(active);
      game.addImplication(active, agrees(droisoned, choice.died));
    }
  },
  Sailor(game, claim) {
    for (const [index, choice] of (claim.choices ?? []).entries())
      sailorDrunking(game, claim.name, timingOf(claim, index, choice.timing), [claim.name, choice.player]);
  },
  Innkeeper(game, claim) {
    for (const [index, { players, timing: explicit }] of (claim.choices ?? []).entries()) {
      if (players.length !== 2 || new Set(players).size !== 2 || players.includes(claim.name)) continue;
      const timing = timingOf(claim, index, explicit);
      addPersistentDrunking(game, nightAndDay(timing), {
        activeIf: working(game, claim, timing),
        excludedPlayers: game.players.filter((player) => !players.includes(player)),
      });
    }
  },
  Exorcist(game, claim) {
    for (const [index, choice] of (claim.choices ?? []).entries()) {
      const timing = timingOf(claim, index, choice.timing);
      preventWakeAt(game, choice.player, timing, working(game, claim, timing));
    }
  },
};
