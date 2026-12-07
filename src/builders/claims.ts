import { compile } from "../dsl/compile";
import type { CharacterName } from "../model/characters";
import type { Game } from "../model/game";
import { addRoleClaim, setPossibleActualRoles } from "../model/info";
import { night } from "../model/timing";
import type { Claim } from "../schema/puzzleDoc";
import { ACTION_RULES } from "./claimActions";
import { REPORT_RULES } from "./claimReports";
import {
  claimRole,
  report,
  timingOf,
  type ClaimContext,
  type ClaimOf,
  type ClaimType,
  type Rules,
} from "./claimContext";

const RULES: Rules = { ...ACTION_RULES, ...REPORT_RULES };

function runRule<T extends ClaimType>(type: T, claim: ClaimOf<T>, game: Game, ctx: ClaimContext): void {
  RULES[type]?.(game, claim, ctx);
}

/** A Prodigy claimant does not know which Prodigy it is. An evil player or the Drunk can make the claim also. */
function prodigyRoles(game: Game): CharacterName[] {
  return ["Solar Prodigy", "Lunar Prodigy", ...game.rolesAligned("evil"), "Drunk"];
}

/** Applies the claim of one player: the claimed character, the reports of its ability, and the custom reports. */
export function applyClaim(game: Game, claim: Claim, ctx: ClaimContext): void {
  if (claim.type === "Prodigy")
    setPossibleActualRoles(game, claim.name, claim.possibleActualRoles ?? prodigyRoles(game));
  else if (!ctx.infoOnly)
    addRoleClaim(game, {
      player: claim.name,
      apparentRole: claimRole(claim.type),
      alignment: claim.alignment,
      possibleActualRoles: claim.possibleActualRoles,
      mutantBluff: ctx.mutantBluff,
      timing: claim.roleTiming ?? night(1),
    });
  runRule(claim.type, claim, game, ctx);
  for (const info of claim.info ?? []) {
    const expression = info.expression?.trim() ?? "";
    if (expression === "") continue;
    const learned = compile(expression, game, { players: game.players, script: game.script });
    report(game, claim, ctx, { timing: timingOf(claim, 0, info.timing), learned });
  }
}
