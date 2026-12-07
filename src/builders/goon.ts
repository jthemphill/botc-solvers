import { abilityChoices, hasAbilityAt } from "../model/abilities";
import type { CharacterName } from "../model/characters";
import type { Bool, Game } from "../model/game";
import { addDrunkSource } from "../model/health";
import { nightActionOrder } from "../model/nightOrder";
import { day, phaseOf, previousNight, type Timing } from "../model/timing";
import type { BuildDoc } from "./doc";

function dayOf(night: Timing): Timing {
  return day(phaseOf(night).round);
}

/**
 * Applies the Goon ability to the choice actions in which an ability chooses players.
 * Each night, the first player that chooses the Goon is drunk until dusk.
 * The Goon gets the alignment of that player.
 *
 * Other rules can ask questions before all choices are registered.
 * `resolve` gives the answers their values.
 */
export class GoonRule {
  readonly inPlay: boolean;
  /** Is true when the actor is the first player that chooses the Goon. The keys are the night and the actor. */
  private readonly firstChoices = new Map<Timing, Map<string, Bool>>();
  /** Is true when the player is good after the choices of the night. The keys are the night and the player. */
  private readonly good = new Map<Timing, Map<string, Bool>>();

  constructor(
    private readonly game: Game,
    private readonly doc: BuildDoc,
  ) {
    this.inPlay = game.has("Goon") && doc.setup !== "atheist";
    if (!this.inPlay) return;
    for (const night of doc.facts.nights) {
      const good = new Map(doc.players.map((player) => [player, game.newBool()]));
      this.good.set(night, good);
      for (const [player, value] of good) {
        game.setGoodAt(player, night, value);
        game.setGoodAt(player, dayOf(night), value);
      }
    }
  }

  /** Is true when the actor is the first player that chooses the Goon on this night. */
  firstChoiceBy(actor: string, night: Timing): Bool {
    if (!this.inPlay) return this.game.constantBool(false);
    const byActor = this.firstChoices.get(night) ?? new Map<string, Bool>();
    this.firstChoices.set(night, byActor);
    const known = byActor.get(actor);
    if (known !== undefined) return known;
    const first = this.game.newBool();
    byActor.set(actor, first);
    addDrunkSource(this.game, actor, [night, dayOf(night)], first);
    return first;
  }

  /** Is true when a holder of the role is the first player that chooses the Goon on this night. */
  firstChoiceByRole(role: CharacterName, night: Timing): Bool {
    const { game } = this;
    if (!this.inPlay) return game.constantBool(false);
    return game.anyOf(
      this.doc.facts
        .livingAt(night)
        .map((actor) => game.allOf([this.firstChoiceBy(actor, night), hasAbilityAt(game, actor, role, night)])),
    );
  }

  /** Reads all choice actions. Call this after the last action is registered. */
  resolve(): void {
    if (this.inPlay) for (const night of this.doc.facts.nights) this.resolveNight(night);
  }

  /** Returns the choices of living players on this night, in the night order. */
  private firstGoonChoices(night: Timing): { actor: string; goon: string; first: Bool }[] {
    const { game } = this;
    const living = new Set(this.doc.facts.livingAt(night));
    const actions = abilityChoices(game)
      .filter((action) => action.timing === night)
      .toSorted((left, right) => nightActionOrder(left.ability, night) - nightActionOrder(right.ability, night));
    let chosenEarlier = game.constantBool(false);
    return actions.flatMap(({ actor, choices }) =>
      [...choices]
        .filter(([target]) => living.has(target))
        .map(([goon, chosen]) => {
          const choosesGoon = game.allOf([chosen, hasAbilityAt(game, goon, "Goon", night)]);
          const first = game.allOf([choosesGoon, chosenEarlier.not()]);
          chosenEarlier = game.anyOf([chosenEarlier, choosesGoon]);
          return { actor, goon, first };
        }),
    );
  }

  private resolveNight(night: Timing): void {
    const { game } = this;
    const firsts = this.firstGoonChoices(night);
    for (const { actor } of firsts) this.firstChoiceBy(actor, night);
    for (const [actor, first] of this.firstChoices.get(night) ?? [])
      game.equate(first, game.anyOf(firsts.filter((entry) => entry.actor === actor).map((entry) => entry.first)));

    const priorNight = previousNight(night);
    const wasGood = (player: string): Bool =>
      priorNight === undefined ? game.isGood(player) : game.isGoodAt(player, priorNight);
    for (const [player, good] of this.good.get(night) ?? []) {
      const choosers = firsts.filter((entry) => entry.goon === player);
      const turnsGood = game.anyOf(choosers.map(({ actor, first }) => game.allOf([first, wasGood(actor)])));
      const turnsEvil = game.anyOf(choosers.map(({ actor, first }) => game.allOf([first, wasGood(actor).not()])));
      game.equate(good, game.anyOf([turnsGood, game.allOf([wasGood(player), turnsEvil.not()])]));
    }
  }
}
