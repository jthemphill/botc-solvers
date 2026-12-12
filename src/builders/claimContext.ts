import type { CharacterName } from "../model/characters";
import { hasAbilityAt } from "../model/abilities";
import type { Bool, Game } from "../model/game";
import { soberAndHealthy } from "../model/health";
import { addInfoClaim, type InfoClaim } from "../model/info";
import { day, night, phaseOf, type Timing } from "../model/timing";
import { claimRoleName, type Claim, type ClaimOf } from "../schema/puzzleDoc";
import type { BuildDoc } from "./doc";
import type { NightDeaths } from "./nightDeaths";

export type ClaimContext = BuildDoc & { readonly deaths: NightDeaths };
export type Rules = {
  readonly [T in Claim["type"]]?: (game: Game, claim: ClaimOf<T>, ctx: ClaimContext) => void;
};

/** Returns the character of a claim. A Prodigy claim uses the Solar Prodigy for its custom reports. */
export function claimRole(type: Claim["type"]): CharacterName {
  return claimRoleName(type) ?? "Solar Prodigy";
}

/** Nightly reports start on the first night. A time on the entry overrides the claim. */
export function reportNight(claim: Claim, round = 1, explicit?: Timing): Timing {
  return explicit ?? claim.timing ?? night(round);
}

/** A report that has no default time needs a time on the entry or the claim. */
export function timingOf(claim: Claim, explicit?: Timing): Timing {
  const timing = explicit ?? claim.timing;
  if (timing === undefined)
    throw new Error(`${claim.name}'s ${claimRole(claim.type)} info claim needs an explicit night or day.`);
  return timing;
}

export function agrees(value: Bool, expected: boolean): Bool {
  return expected ? value : value.not();
}

/** Is true when the claimant has the claimed ability and is sober and healthy. */
export function working(game: Game, claim: Claim, timing: Timing, healthTiming = timing): Bool {
  return game.allOf([
    hasAbilityAt(game, claim.name, claimRole(claim.type), timing),
    soberAndHealthy(game, claim.name, healthTiming),
  ]);
}

export function report(game: Game, claim: Claim, ctx: ClaimContext, info: Omit<InfoClaim, "player" | "role">): void {
  if (ctx.setup !== "atheist") addInfoClaim(game, { ...info, player: claim.name, role: claimRole(claim.type) });
}

/** The claimant uses the ability one time. */
export function recordAbilityUse(game: Game, claim: Claim, timing: Timing): void {
  const role = claimRole(claim.type);
  const active = hasAbilityAt(game, claim.name, role, timing);
  game.addAbilityEvent({ kind: "use", player: claim.name, role, timing, active });
}

/** Returns a night and the day of the same round. */
export function nightAndDay(timing: Timing): Timing[] {
  const { phase, round } = phaseOf(timing);
  return phase === "night" ? [timing, day(round)] : [timing];
}
