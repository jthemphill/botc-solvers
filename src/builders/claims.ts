import type { CharacterName } from "../model/characters";
import type { Game } from "../model/game";
import { addRoleClaim, setPossibleActualRoles } from "../model/info";
import { enforceAbilityUseLimit } from "../model/abilities";
import type { BuildDoc } from "./doc";
import type { NightDeaths } from "./nightDeaths";
import type { Claim, ClaimOf } from "../schema/puzzleDoc";
import { ACTION_RULES } from "./claimActions";
import { REPORT_RULES } from "./claimReports";
import { claimRole, type ClaimContext, type Rules } from "./claimContext";

const RULES: Rules = { ...ACTION_RULES, ...REPORT_RULES };

function runRule<T extends Claim["type"]>(game: Game, claim: ClaimOf<T>, ctx: ClaimContext): void {
  RULES[claim.type]?.(game, claim, ctx);
}

/** A Prodigy claimant does not know which Prodigy it is. An evil player or the Drunk can make the claim also. */
function prodigyRoles(game: Game): CharacterName[] {
  return ["Solar Prodigy", "Lunar Prodigy", ...game.rolesAligned("evil"), "Drunk"];
}

/** Apply the convention to character claims. A gained ability adds reports only. */
export function applyClaims(game: Game, doc: BuildDoc, deaths: NightDeaths): void {
  const ctx = { ...doc, deaths };
  for (const claim of doc.claims) {
    if (claim.type === "Prodigy")
      setPossibleActualRoles(game, claim.name, claim.possibleActualRoles ?? prodigyRoles(game));
    else if (claim.gainedByPhilosopher === undefined)
      addRoleClaim(game, {
        player: claim.name,
        apparentRole: claimRole(claim.type),
        alignment: claim.alignment,
        possibleActualRoles: claim.possibleActualRoles,
        mutantBluff: doc.facts.finalLiving.includes(claim.name),
        timing: claim.roleTiming,
      });
    runRule(game, claim, ctx);
  }
  enforceAbilityUseLimit(game, "Assassin", 1);
}
