import { abilityChoices, hasAbilityAt } from "../model/abilities";
import type { CharacterName } from "../model/characters";
import { addDrunkSource } from "../model/health";
import type { Bool, Game, Timing } from "../model/game";
import { nightActionOrder } from "../model/nightOrder";
import { previousNight } from "../model/timing";
import type { PuzzleDoc } from "../schema/puzzleDoc";
import type { TimelineFacts } from "./timeline";

interface GoonDoc extends PuzzleDoc {
  readonly facts: TimelineFacts;
}

function dayOf(night: Timing): Timing {
  return night.replace("night_", "day_") as Timing;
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
  private readonly firstChoices = new Map<string, Bool>();
  private readonly goodAt = new Map<string, Bool>();

  constructor(
    private readonly game: Game,
    private readonly doc: GoonDoc,
  ) {
    this.inPlay = doc.script.includes("Goon") && doc.setup !== "atheist";
    if (!this.inPlay) return;
    for (const night of doc.facts.nights)
      for (const player of doc.players) {
        const good = game.newBool();
        this.goodAt.set(`${player}\u0000${night}`, good);
        game.setGoodAt(player, night, good);
        game.setGoodAt(player, dayOf(night), good);
      }
  }

  /** Is true when the actor is the first player that chooses the Goon on this night. */
  firstChoiceBy(actor: string, night: Timing): Bool {
    if (!this.inPlay) return this.game.constantBool(false);
    const key = `${actor}\u0000${night}`;
    let first = this.firstChoices.get(key);
    if (first === undefined) {
      first = this.game.newBool();
      this.firstChoices.set(key, first);
      addDrunkSource(this.game, actor, [night, dayOf(night)], first);
    }
    return first;
  }

  /** Is true when a holder of the role is the first player that chooses the Goon on this night. */
  firstChoiceByRole(role: CharacterName, night: Timing): Bool {
    if (!this.inPlay) return this.game.constantBool(false);
    return this.game.anyOf(
      this.doc.facts
        .livingAt(night)
        .map((actor) =>
          this.game.allOf([this.firstChoiceBy(actor, night), hasAbilityAt(this.game, actor, role, night)]),
        ),
    );
  }

  /** Reads all choice actions. Call this after the last action is registered. */
  resolve(): void {
    if (!this.inPlay) return;
    const { game, doc } = this;
    for (const night of doc.facts.nights) {
      const living = new Set(doc.facts.livingAt(night));
      const choices = abilityChoices(game)
        .filter((action) => action.timing === night)
        .map((action) => ({ action, order: nightActionOrder(action.ability, night) }))
        .sort((left, right) => left.order - right.order)
        .flatMap(({ action }) =>
          [...action.choices]
            .filter(([target]) => living.has(target))
            .map(([target, chosen]) => ({ actor: action.actor, target, chosen })),
        );

      const firstByActor = new Map<string, Bool[]>();
      const firstByGoon = new Map<string, { actor: string; first: Bool }[]>();
      let chosenEarlier: Bool = game.constantBool(false);
      for (const choice of choices) {
        const choosesGoon = game.allOf([choice.chosen, hasAbilityAt(game, choice.target, "Goon", night)]);
        const first = game.allOf([choosesGoon, game.not(chosenEarlier)]);
        chosenEarlier = game.anyOf([chosenEarlier, choosesGoon]);
        firstByActor.set(choice.actor, [...(firstByActor.get(choice.actor) ?? []), first]);
        firstByGoon.set(choice.target, [...(firstByGoon.get(choice.target) ?? []), { actor: choice.actor, first }]);
      }

      for (const actor of firstByActor.keys()) this.firstChoiceBy(actor, night);
      for (const [key, first] of this.firstChoices) {
        const [actor, timing] = key.split("\u0000") as [string, Timing];
        if (timing === night) game.equate(first, game.anyOf(firstByActor.get(actor) ?? []));
      }

      const priorNight = previousNight(night);
      const wasGood = (player: string): Bool =>
        priorNight === undefined ? game.isGood(player) : game.isGoodAt(player, priorNight);
      for (const player of doc.players) {
        const firstChoices = firstByGoon.get(player) ?? [];
        const turnsGood = game.anyOf(firstChoices.map(({ actor, first }) => game.allOf([first, wasGood(actor)])));
        const turnsEvil = game.anyOf(
          firstChoices.map(({ actor, first }) => game.allOf([first, game.not(wasGood(actor))])),
        );
        game.equate(
          this.goodAt.get(`${player}\u0000${night}`) as Bool,
          game.anyOf([turnsGood, game.allOf([wasGood(player), game.not(turnsEvil)])]),
        );
      }
    }
  }
}
