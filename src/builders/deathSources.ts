import { abilityUsedBefore, hasAbilityAt } from "../model/abilities";
import { isDroisonedAt, noDashiiPoisonedAt, soberAndHealthy, soberAndHealthyBeforeOwn } from "../model/health";
import { registersAsRole } from "../model/registration";
import { type NightDeathSource } from "./nightDeaths";
import { slug } from "../model/keys";
import { GoonRule } from "./goon";
import { nightActionOrder } from "../model/nightOrder";
import { followingNight } from "../model/timing";
import { type Bool, type Game, type Timing } from "../model/game";
import { isTimelineDeathEvent, type PuzzleDoc } from "../schema/puzzleDoc";
import { compile, type CompileCtx } from "../dsl/compile";
import { type BuildDoc, type GodfatherContext, type PukkaContext, type ShabalothContext } from "./doc";
import { deathProtectionAt } from "./protection";
import { constrainDemonKillVictim, demonKillDeathSources } from "./demonKill";

export function nightDeathSources(
  game: Game,
  doc: BuildDoc,
  event: NonNullable<PuzzleDoc["timeline"]>[number],
  ctx: CompileCtx,
  poCharged: Bool,
  pukkaContext: PukkaContext,
  godfatherContext: GodfatherContext,
  goon: GoonRule,
  shabalothContext: ShabalothContext,
): readonly NightDeathSource[] {
  const timing = event.timing as Timing;
  return [
    ...(doc.script.includes("Pit-Hag")
      ? [
          {
            id: `${timing}_pit_hag_arbitrary_death`,
            available: game.anyOf(game.sources(["pitHagDemon", timing])),
            maxAssignments: doc.players.length,
            requiredWhenAvailable: false,
            deathTiming: "beforeInfo" as const,
          },
        ]
      : []),
    ...atNightResolutionOrder(
      demonKillDeathSources(game, doc, event, poCharged, shabalothContext),
      nightActionOrder("Po"),
    ),
    ...atNightResolutionOrder(pukkaDeathSources(game, doc, event, pukkaContext), nightActionOrder("Pukka")),
    ...atNightResolutionOrder(assassinDeathSources(game, doc, timing, goon), nightActionOrder("Assassin")),
    ...atNightResolutionOrder(godfatherDeathSources(timing, godfatherContext), nightActionOrder("Godfather")),
    ...atNightResolutionOrder(grandmotherDeathSources(game, doc, event), nightActionOrder("Godfather") + 1),
    ...atNightResolutionOrder(gossipDeathSources(game, doc, event, ctx), nightActionOrder("Gossip")),
    ...atNightResolutionOrder(tinkerDeathSources(game, doc, timing), nightActionOrder("Tinker")),
    ...atNightResolutionOrder(moonchildDeathSources(game, doc, timing), nightActionOrder("Moonchild")),
    ...atNightResolutionOrder(acrobatDeathSources(game, doc, timing), nightActionOrder("Gossip") + 1),
    ...atNightResolutionOrder(gamblerDeathSources(game, doc, timing), nightActionOrder("Gambler")),
  ];
}

export function atNightResolutionOrder(
  sources: readonly NightDeathSource[],
  resolutionOrder: number,
): readonly NightDeathSource[] {
  return sources.map((source) => ({ ...source, resolutionOrder }));
}

export function assassinDeathSources(
  game: Game,
  doc: BuildDoc,
  timing: Timing,
  goon: GoonRule,
): readonly NightDeathSource[] {
  if (!doc.script.includes("Assassin")) return [];
  return doc.facts.livingAt(timing).flatMap((actor): NightDeathSource[] => {
    const declaredClaim = doc.claims.find(
      (
        claim,
      ): claim is Extract<PuzzleDoc["claims"][number], { readonly type: "Assassin" }> & {
        readonly target: string;
      } => claim.type === "Assassin" && claim.name === actor && claim.target !== undefined && claim.timing === timing,
    );
    const canBeHiddenAssassin = doc.claims.some((claim) => claim.name === actor);
    if (declaredClaim === undefined && !canBeHiddenAssassin) return [];
    const preGoonHealthy = soberAndHealthyBeforeOwn(game, actor, timing, {
      kind: "drunk",
      sources: goon.inPlay ? [goon.firstChoiceBy(actor, timing)] : [],
    });
    const activeHealthy = game.allOf([
      hasAbilityAt(game, actor, "Assassin", timing),
      preGoonHealthy,
      game.not(abilityUsedBefore(game, actor, "Assassin", timing)),
    ]);
    if (declaredClaim !== undefined && !doc.facts.nightDeaths(timing).has(declaredClaim.target))
      game.addFalse(activeHealthy);
    // The Assassin can keep the ability for a later night, so the action can select nobody.
    const victims = new Map<string, Bool>();
    game.registerChoiceAction({
      rule: "Assassin:target",
      actor,
      timing,
      active: activeHealthy,
      count: 1,
      minCount: 0,
      choices: victims,
      ability: "Assassin",
    });
    if (declaredClaim !== undefined) {
      return [
        {
          id: `${timing}_${slug(actor)}_assassin_declared`,
          players: [declaredClaim.target],
          available: activeHealthy,
          bypassesProtection: true,
          deathTiming: "beforeInfo",
          constrainAssignment: (target, assignment) => victims.set(target, assignment),
        },
      ];
    }
    return [
      {
        id: `${timing}_${slug(actor)}_assassin`,
        available: activeHealthy,
        requiredWhenAvailable: false,
        bypassesProtection: true,
        deathTiming: "beforeInfo",
        constrainAssignment: (target, assignment) => {
          game.addAbilityEvent({ kind: "use", player: actor, role: "Assassin", timing: timing, active: assignment });
          victims.set(target, assignment);
        },
      },
    ];
  });
}

export function godfatherDeathSources(timing: Timing, context: GodfatherContext): readonly NightDeathSource[] {
  return context.choices.flatMap((choice): NightDeathSource[] => {
    if (choice.timing !== timing) return [];
    return [...choice.targets].map(([target, selected]) => ({
      id: `${timing}_${slug(choice.actor)}_godfather_kills_${slug(target)}`,
      players: [target],
      available: selected,
      requiredWhenAvailable: false,
      deathTiming: "beforeInfo",
    }));
  });
}

export function grandmotherDeathSources(
  game: Game,
  doc: BuildDoc,
  event: NonNullable<PuzzleDoc["timeline"]>[number],
): readonly NightDeathSource[] {
  if (!doc.script.includes("Grandmother")) return [];
  const timing = event.timing as Timing;
  return doc.claims.flatMap((claim, index): NightDeathSource[] => {
    if (claim.type !== "Grandmother" || claim.grandchild === undefined || !event.players.includes(claim.grandchild))
      return [];
    const activeHealthy = game.allOf([
      hasAbilityAt(game, claim.name, "Grandmother", timing),
      soberAndHealthy(game, claim.name, timing),
    ]);
    if (!event.players.includes(claim.name)) return [];
    return [
      {
        id: `${timing}_${slug(claim.name)}_grandmother_${index + 1}`,
        players: [claim.name],
        available: activeHealthy,
        requiresDemonKillOf: claim.grandchild,
        deathTiming: "beforeInfo",
      },
    ];
  });
}

export function applyRequiredGrandmotherDeaths(
  game: Game,
  doc: BuildDoc,
  event: NonNullable<PuzzleDoc["timeline"]>[number],
  demonAssignmentsByPlayer: ReadonlyMap<string, readonly Bool[]>,
): void {
  if (!doc.script.includes("Grandmother")) return;
  const timing = event.timing as Timing;
  for (const claim of doc.claims) {
    if (claim.type !== "Grandmother" || claim.grandchild === undefined) continue;
    const demonKilledGrandchild = game.anyOf(demonAssignmentsByPlayer.get(claim.grandchild) ?? []);
    const trigger = game.allOf([
      hasAbilityAt(game, claim.name, "Grandmother", timing),
      soberAndHealthy(game, claim.name, timing),
      demonKilledGrandchild,
    ]);
    if (!event.players.includes(claim.name)) game.addFalse(trigger);
  }
}

export function moonchildDeathSources(game: Game, doc: BuildDoc, timing: Timing): readonly NightDeathSource[] {
  if (!doc.script.includes("Moonchild")) return [];
  return doc.claims.flatMap((claim, index): NightDeathSource[] => {
    if (claim.type !== "Moonchild" || claim.chosen === undefined || claim.timing === undefined) return [];
    if (followingNight(claim.timing as Timing) !== timing) return [];
    const moonchildDead =
      doc.facts.deadBefore(claim.timing as Timing).has(claim.name) ||
      (doc.timeline ?? []).some(
        (event) => event.timing === claim.timing && isTimelineDeathEvent(event) && event.players.includes(claim.name),
      );
    if (!moonchildDead || !doc.facts.livingAt(claim.timing as Timing).includes(claim.chosen)) return [];
    const activeHealthyGoodTarget = game.allOf([
      game.actualIs(claim.name, "Moonchild"),
      soberAndHealthy(game, claim.name, timing),
      game.isGoodAt(claim.chosen, claim.timing as Timing),
    ]);
    if (!doc.facts.nightDeaths(timing).has(claim.chosen)) {
      game.addImplication(activeHealthyGoodTarget, deathProtectionAt(game, doc, claim.chosen, timing));
      return [];
    }
    return [
      {
        id: `${timing}_${slug(claim.name)}_moonchild_${index + 1}`,
        players: [claim.chosen],
        available: activeHealthyGoodTarget,
        deathTiming: "beforeInfo",
      },
    ];
  });
}

export function tinkerDeathSources(game: Game, doc: BuildDoc, timing: Timing): readonly NightDeathSource[] {
  if (!doc.script.includes("Tinker")) return [];
  return [
    {
      id: `${timing}_tinker_death`,
      available: game.roleInPlay("Tinker"),
      requiredWhenAvailable: false,
      deathTiming: "beforeInfo",
      constrainAssignment: (player, assignment) =>
        game.addImplication(
          assignment,
          game.allOf([hasAbilityAt(game, player, "Tinker", timing), soberAndHealthy(game, player, timing)]),
        ),
    },
  ];
}

export function pukkaDeathSources(
  game: Game,
  doc: BuildDoc,
  event: NonNullable<PuzzleDoc["timeline"]>[number],
  pukkaContext: PukkaContext,
): readonly NightDeathSource[] {
  const timing = event.timing as Timing;
  const poisonedPlayers = pukkaContext.poisonedBeforeResolutionByTiming.get(timing);
  const resolves = pukkaContext.resolvesByTiming.get(timing);
  if (poisonedPlayers === undefined || resolves === undefined) return [];
  return doc.players.map((player): NightDeathSource => ({
    id: `${timing}_pukka_kills_${slug(player)}`,
    players: [player],
    available: game.allOf([resolves, poisonedPlayers.get(player) ?? game.constantBool(false)]),
    kind: "demon",
    deathTiming: "beforeInfo",
    constrainAssignment: (victim, assignment) => constrainDemonKillVictim(game, doc, timing, victim, assignment),
  }));
}

export function gossipDeathSources(
  game: Game,
  doc: BuildDoc,
  event: NonNullable<PuzzleDoc["timeline"]>[number],
  ctx: CompileCtx,
): readonly NightDeathSource[] {
  const timing = event.timing as Timing;
  return doc.claims.flatMap((claim) => {
    if (claim.type !== "Gossip") return [];
    return (claim.statements ?? []).flatMap((statement, index): NightDeathSource[] => {
      const statementTiming = statement.timing as Timing | undefined;
      if (statementTiming === undefined || followingNight(statementTiming) !== event.timing) return [];
      const learned = compile(statement.expression, game, { ...ctx, timing: statementTiming });
      return [
        {
          id: `${event.timing}_${slug(claim.name)}_gossip_${index + 1}`,
          deathTiming: "beforeInfo",
          requiresAliveAtResolution: claim.name,
          available: game.allOf([
            hasAbilityAt(game, claim.name, "Gossip", statementTiming),
            hasAbilityAt(game, claim.name, "Gossip", timing),
            soberAndHealthy(game, claim.name, timing),
            learned,
          ]),
        },
      ];
    });
  });
}

export function acrobatDeathSources(game: Game, doc: BuildDoc, timing: Timing): readonly NightDeathSource[] {
  return doc.claims.flatMap((claim) => {
    if (claim.type !== "Acrobat") return [];
    return (claim.choices ?? []).flatMap((choice, index): NightDeathSource[] => {
      if (!choice.died || choice.timing !== timing) return [];
      const targetDrunkOrPoisoned = game.anyOf([
        isDroisonedAt(game, choice.player, timing),
        noDashiiPoisonedAt(game, choice.player, timing),
      ]);
      return [
        {
          id: `${timing}_${slug(claim.name)}_acrobat_${index + 1}`,
          players: [claim.name],
          available: game.allOf([
            hasAbilityAt(game, claim.name, "Acrobat", timing),
            soberAndHealthy(game, claim.name, timing),
            targetDrunkOrPoisoned,
          ]),
        },
      ];
    });
  });
}

export function gamblerDeathSources(game: Game, doc: BuildDoc, timing: Timing): readonly NightDeathSource[] {
  return doc.claims.flatMap((claim) => {
    if (claim.type !== "Gambler") return [];
    return (claim.guesses ?? []).flatMap((guess, index): NightDeathSource[] => {
      if (guess.timing !== timing) return [];
      const correct = registersAsRole(game, guess.player, guess.role, "night_1");
      return [
        {
          id: `${timing}_${slug(claim.name)}_gambler_${index + 1}`,
          players: [claim.name],
          available: game.allOf([
            hasAbilityAt(game, claim.name, "Gambler", timing),
            soberAndHealthy(game, claim.name, timing),
            game.not(correct),
          ]),
        },
      ];
    });
  });
}
