import { enforceAbilityUseLimit, hasAbilityAt } from "../model/abilities";
import { choose } from "../model/actions";
import type { Bool, ChoiceAction, Game } from "../model/game";
import { roleSoberAndHealthyAt, soberAndHealthy } from "../model/health";
import { night, timingOrder, type Timing } from "../model/timing";
import type { BuildDoc } from "./doc";
import type { BuildClaim } from "./philosopher";

type Signal = { readonly target: ChoiceAction; readonly shown: ChoiceAction };
type Signals = ReadonlyMap<Timing, ReadonlyMap<string, Signal>>;
type NightwatchmanClaim = Extract<BuildClaim, { readonly type: "Nightwatchman" }>;

// A healthy Nightwatchman sends information to the chosen player.
// A Vortox changes the information, but does not change the recipient.
// https://wiki.bloodontheclocktower.com/index.php?title=Nightwatchman&oldid=2827
// https://wiki.bloodontheclocktower.com/index.php?title=Vortox&oldid=3017

/** Makes the choices of each living player that can be the Nightwatchman on this night. */
function signalsAt(game: Game, doc: BuildDoc, timing: Timing): ReadonlyMap<string, Signal> {
  const vortox = game.has("Vortox") ? roleSoberAndHealthyAt(game, "Vortox", timing) : game.constantBool(false);
  const signals = new Map<string, Signal>();
  for (const actor of doc.facts.livingAt(timing)) {
    const used = game.newBool();
    game.addImplication(used, hasAbilityAt(game, actor, "Nightwatchman", timing));
    const target = choose(
      game,
      { rule: "Nightwatchman:target", actor, timing, active: used, count: 1, ability: "Nightwatchman" },
      game.players,
    );
    game.addAbilityEvent({ kind: "use", player: actor, role: "Nightwatchman", timing, active: used });
    const sends = game.allOf([used, soberAndHealthy(game, actor, timing)]);
    const shown = choose(game, { rule: "Nightwatchman:shown", actor, timing, active: sends, count: 1 }, game.players);
    const self = shown.choices.get(actor) ?? game.constantBool(false);
    game.addImplication(game.allOf([sends, vortox.not()]), self);
    game.addImplication(game.allOf([sends, vortox]), self.not());
    signals.set(actor, { target, shown });
  }
  return signals;
}

/** Is true when a Nightwatchman showed `shown` to the recipient on this night. */
function received(game: Game, signals: Signals, [recipient, shown]: readonly [string, string], timing: Timing): Bool {
  if (!game.players.includes(recipient) || !game.players.includes(shown))
    throw new Error("Unknown player in Nightwatchman report.");
  const never = game.constantBool(false);
  return game.anyOf(
    [...(signals.get(timing)?.values() ?? [])].map((signal) =>
      game.allOf([signal.target.choices.get(recipient) ?? never, signal.shown.choices.get(shown) ?? never]),
    ),
  );
}

type Reports = { readonly game: Game; readonly signals: Signals; readonly honest: (player: string) => Bool };

/** A Philosopher must gain the ability before it uses the ability (Philosopher oldid=2421). */
function requireGainBeforeUse({ game, honest }: Reports, claim: NightwatchmanClaim, timing: Timing): void {
  const gained = claim.gainedByPhilosopher;
  if (gained === undefined) return;
  const inOrder = timingOrder(timing) >= timingOrder(gained.timing ?? night(1));
  const philosopher = game.allOf([honest(claim.name), game.actualIs(claim.name, "Philosopher")]);
  game.addImplication(philosopher, game.constantBool(inOrder));
}

/** Applies the choice that a Nightwatchman claim reports, and the reply of the chosen player. */
function applyChoiceClaim(reports: Reports, claim: NightwatchmanClaim, chosen: string): void {
  const { game, signals, honest } = reports;
  const timing = claim.timing ?? night(1);
  requireGainBeforeUse(reports, claim, timing);
  const never = game.constantBool(false);
  const signal = signals.get(timing)?.get(claim.name);
  const possesses = hasAbilityAt(game, claim.name, "Nightwatchman", timing);
  const choseTarget = signal?.target.choices.get(chosen) ?? never;
  game.addImplication(game.allOf([honest(claim.name), possesses]), choseTarget);
  if (claim.learned === false) {
    const shownSelf = signal?.shown.choices.get(claim.name) ?? never;
    game.addImplication(possesses, game.allOf([choseTarget, shownSelf]).not());
  }
  if (claim.learned === true && claim.confirmedByChosen === true)
    game.addImplication(honest(chosen), received(game, signals, [chosen, claim.name], timing));
}

export function applyNightwatchmanActions(game: Game, doc: BuildDoc): void {
  const signals = new Map<Timing, ReadonlyMap<string, Signal>>();
  if (game.has("Nightwatchman")) {
    for (const timing of doc.facts.nights) signals.set(timing, signalsAt(game, doc, timing));
    enforceAbilityUseLimit(game, "Nightwatchman", 1);
  }
  const last = doc.facts.timings.at(-1) ?? night(1);
  // A good player reports honestly. A living Mutant claims a Townsfolk character with any information.
  const honest = (player: string): Bool => {
    const bluffs = game.has("Mutant") && doc.facts.finalLiving.includes(player);
    return game.allOf([
      game.isGoodAt(player, last),
      ...(bluffs ? [game.characterAt(player, "Mutant", last).not()] : []),
    ]);
  };
  for (const claim of doc.claims) {
    if (claim.type === "Nightwatchman" && claim.chosen !== undefined && claim.chosen !== "")
      applyChoiceClaim({ game, signals, honest }, claim, claim.chosen);
    for (const ping of claim.nightwatchmanPings ?? [])
      game.addImplication(honest(claim.name), received(game, signals, [claim.name, ping.player], ping.timing));
  }
}
