import { hasAbilityAt, isDemonAt } from "../model/abilities";
import { soberAndHealthy } from "../model/health";
import { type NightDeathSource } from "./nightDeaths";
import { followingNight } from "../model/timing";
import { CHARACTERS } from "../model/characters";
import { type Bool, type Game, type Timing } from "../model/game";
import { isTimelineDeathEvent, type PuzzleDoc } from "../schema/puzzleDoc";
import { type BuildDoc, type ShabalothContext, characterTypeBeforeEvent } from "./doc";
import { deathProtectionAt, innkeeperProtectionAt } from "./protection";
import { fangGuJumpedBeforeDeathEvent, livingDemonPathBeforeDeathEvent } from "./demonPath";

export function shabalothTargetedAt(game: Game, context: ShabalothContext, player: string, timing: Timing): Bool {
  return game.anyOf(
    context.choices.flatMap((choice) =>
      choice.timing === timing && choice.targets.has(player) ? [choice.targets.get(player) as Bool] : [],
    ),
  );
}

export function demonKillDeathSources(
  game: Game,
  doc: BuildDoc,
  event: NonNullable<PuzzleDoc["timeline"]>[number],
  poCharged: Bool,
  shabalothContext: ShabalothContext,
): readonly NightDeathSource[] {
  const timing = event.timing as Timing;
  const unblockedDemonKill = game.not(demonKillBlockedAt(game, doc, timing));
  const demonRoleNames = doc.script.filter((role) => CHARACTERS[role].type === "demon");
  const sourceSpecs: readonly {
    readonly id: string;
    readonly roles: readonly string[];
    readonly activeIf?: Bool;
    readonly demonPath?: Bool;
    readonly maxAssignments: number;
    readonly requiredWhenAvailable: boolean;
    readonly targetCountWhenAvailable?: number;
  }[] = [
    {
      id: "demon_kill",
      roles: demonRoleNames.filter(
        (role) =>
          role !== "Leviathan" && role !== "Po" && role !== "Pukka" && role !== "Shabaloth" && role !== "Zombuul",
      ),
      maxAssignments: 1,
      requiredWhenAvailable: false,
      targetCountWhenAvailable: 1,
    },
    {
      id: "shabaloth_kill",
      roles: demonRoleNames.filter((role) => role === "Shabaloth"),
      maxAssignments: 2,
      requiredWhenAvailable: false,
      targetCountWhenAvailable: 2,
    },
    {
      id: "zombuul_kill",
      roles: demonRoleNames.filter((role) => role === "Zombuul"),
      activeIf: nobodyDiedDuringPreviousDay(game, doc, timing),
      demonPath: doc.script.includes("Zombuul")
        ? game.anyOf(
            doc.players.map((player) =>
              game.allOf([game.actualIs(player, "Zombuul"), soberAndHealthy(game, player, timing)]),
            ),
          )
        : game.constantBool(false),
      maxAssignments: 1,
      requiredWhenAvailable: false,
      targetCountWhenAvailable: 1,
    },
    {
      id: "po_regular_kill",
      roles: demonRoleNames.filter((role) => role === "Po"),
      activeIf: game.not(poCharged),
      maxAssignments: 1,
      requiredWhenAvailable: false,
    },
    {
      id: "po_charged_kill",
      roles: demonRoleNames.filter((role) => role === "Po"),
      activeIf: poCharged,
      maxAssignments: 3,
      requiredWhenAvailable: false,
      targetCountWhenAvailable: 3,
    },
  ].filter((source) => source.roles.length > 0);

  return sourceSpecs.map((source): NightDeathSource => ({
    id: `${timing}_${source.id}`,
    available: game.allOf([
      source.demonPath ??
        livingDemonPathBeforeDeathEvent(game, doc, event, new Set(source.roles), (player) =>
          soberAndHealthy(game, player, timing),
        ),
      unblockedDemonKill,
      ...(source.activeIf === undefined ? [] : [source.activeIf]),
    ]),
    maxAssignments: source.maxAssignments,
    targetCountWhenAvailable: source.targetCountWhenAvailable,
    requiredWhenAvailable: source.requiredWhenAvailable,
    kind: source.roles.includes("Po") ? "po" : "demon",
    roles: source.roles,
    succession: source.roles.filter((role): role is "Imp" | "Fang Gu" => role === "Imp" || role === "Fang Gu"),
    deathTiming: "beforeInfo",
    constrainAssignment: (player, assignment) => {
      if (source.roles.includes("Fang Gu")) {
        game.addImplication(assignment, fangGuDemonKillVictimAllowed(game, doc, event, player));
      }
      if (source.roles.includes("Shabaloth") && shabalothContext.choices.length > 0) {
        game.addImplication(assignment, shabalothTargetedAt(game, shabalothContext, player, timing));
      }
      constrainDemonKillVictim(game, doc, timing, player, assignment);
    },
  }));
}

export function constrainDemonKillVictim(
  game: Game,
  doc: BuildDoc,
  timing: Timing,
  player: string,
  assignment: Bool,
): void {
  const innkeeperProtected = innkeeperProtectionAt(game, doc, player, timing);
  game.addImplication(assignment, game.not(innkeeperProtected));
  if (!doc.script.includes("Soldier")) return;
  const soberHealthySoldier = game.allOf([
    hasAbilityAt(game, player, "Soldier", timing),
    soberAndHealthy(game, player, timing),
  ]);
  game.addImplication(assignment, game.not(soberHealthySoldier));
}

export function demonKillProtectionAt(game: Game, doc: BuildDoc, player: string, timing: Timing): Bool {
  const soberHealthySoldier = doc.script.includes("Soldier")
    ? game.allOf([hasAbilityAt(game, player, "Soldier", timing), soberAndHealthy(game, player, timing)])
    : game.constantBool(false);
  return game.anyOf([
    deathProtectionAt(game, doc, player, timing),
    soberHealthySoldier,
    game.anyOf(game.sources(["pitHagDemon", timing])),
  ]);
}

export function nobodyDiedDuringPreviousDay(game: Game, doc: BuildDoc, timing: Timing): Bool {
  const match = /^night_(\d+)$/.exec(timing);
  if (match === null || Number(match[1]) <= 1) {
    return game.constantBool(false);
  }
  const dayTiming = `day_${Number(match[1]) - 1}`;
  const someoneDied = (doc.timeline ?? []).some(
    (event) => event.timing === dayTiming && isTimelineDeathEvent(event) && event.players.length > 0,
  );
  return game.constantBool(!someoneDied);
}

export function fangGuDemonKillVictimAllowed(
  game: Game,
  doc: BuildDoc,
  event: NonNullable<PuzzleDoc["timeline"]>[number],
  player: string,
): Bool {
  const outsiderBeforeEvent = characterTypeBeforeEvent(game, doc, player, "outsider", event);
  return game.anyOf([
    game.not(outsiderBeforeEvent),
    fangGuJumpedBeforeDeathEvent(game, doc, event),
    livingDemonPathBeforeDeathEvent(game, doc, event, new Set(doc.script.filter((role) => role !== "Fang Gu")), () =>
      game.constantBool(true),
    ),
  ]);
}

export type HealthAt = (player: string, timing: Timing) => Bool;

export function demonKillBlockedAt(
  game: Game,
  doc: BuildDoc,
  timing: Timing,
  healthAt: HealthAt = (player, healthTiming) => soberAndHealthy(game, player, healthTiming),
): Bool {
  return game.anyOf([
    ...princessDemonKillBlockers(game, doc, timing, healthAt),
    ...exorcistDemonKillBlockers(game, doc, timing, healthAt),
  ]);
}

export function princessDemonKillBlockers(
  game: Game,
  doc: BuildDoc,
  timing: Timing,
  healthAt: HealthAt,
): readonly Bool[] {
  if (!doc.script.includes("Princess")) return [];
  const deadPlayers = doc.facts.deadBefore(timing);
  return doc.claims.flatMap((claim) => {
    if (claim.type !== "Princess" || deadPlayers.has(claim.name)) return [];
    return (claim.nominations ?? []).flatMap((nomination): Bool[] => {
      const nominationTiming = nomination.timing as Timing | undefined;
      if (nominationTiming === undefined || followingNight(nominationTiming) !== timing) return [];
      if (!doc.facts.executions(nominationTiming).has(nomination.player)) return [];
      return [game.allOf([hasAbilityAt(game, claim.name, "Princess", timing), healthAt(claim.name, timing)])];
    });
  });
}

export function exorcistDemonKillBlockers(
  game: Game,
  doc: BuildDoc,
  timing: Timing,
  healthAt: HealthAt,
): readonly Bool[] {
  if (!doc.script.includes("Exorcist")) return [];
  const deadPlayers = doc.facts.deadBefore(timing);
  return doc.claims.flatMap((claim) => {
    if (claim.type !== "Exorcist" || deadPlayers.has(claim.name)) return [];
    return (claim.choices ?? []).flatMap((choice): Bool[] => {
      if (choice.timing !== timing) return [];
      return [
        game.allOf([
          hasAbilityAt(game, claim.name, "Exorcist", timing),
          healthAt(claim.name, timing),
          isDemonAt(game, choice.player, timing),
        ]),
      ];
    });
  });
}
