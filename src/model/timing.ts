export type Timing = `night_${number}` | `day_${number}`;

const PATTERN = /^(night|day)_([1-9]\d*)$/;

export function isTiming(value: string): value is Timing {
  return PATTERN.test(value);
}

export function night(number: number): Timing {
  if (!Number.isInteger(number) || number <= 0) throw new Error(`Night must be a positive integer: ${number}.`);
  return `night_${number}`;
}

export function day(number: number): Timing {
  if (!Number.isInteger(number) || number <= 0) throw new Error(`Day must be a positive integer: ${number}.`);
  return `day_${number}`;
}

/** Returns the phase and the round of a time. Round 1 has the first night and the first day. */
export function phaseOf(timing: Timing): { readonly phase: "night" | "day"; readonly round: number } {
  const match = PATTERN.exec(timing);
  if (match === null) throw new Error(`Invalid timing '${timing}'.`);
  return { phase: match[1] === "day" ? "day" : "night", round: Number(match[2]) };
}

export function timingOrder(timing: Timing): number {
  const { phase, round } = phaseOf(timing);
  return round * 2 + (phase === "day" ? 1 : 0);
}

/** Returns the night after a day. */
export function followingNight(timing: Timing): Timing | undefined {
  const { phase, round } = phaseOf(timing);
  return phase === "day" ? night(round + 1) : undefined;
}

/** Returns the night before a night. */
export function previousNight(timing: Timing): Timing | undefined {
  const { phase, round } = phaseOf(timing);
  return phase === "night" && round > 1 ? night(round - 1) : undefined;
}

/** Returns the day before a night. */
export function previousDayForNight(timing: Timing): Timing | undefined {
  const { phase, round } = phaseOf(timing);
  return phase === "night" && round > 1 ? day(round - 1) : undefined;
}

/** A day ability uses the health of the night before it. */
export function healthTimingForDayAbility(timing: Timing): Timing {
  const { phase, round } = phaseOf(timing);
  return phase === "day" ? night(round) : timing;
}
