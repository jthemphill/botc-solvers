export type CharacterType = "townsfolk" | "outsider" | "minion" | "demon";
export type Alignment = "good" | "evil";

/** Tells how a character chooses players at night. */
export type NightChoice = {
  /** The number of players that the character chooses in one use. */
  readonly count: number;
  readonly nights: "every" | "exceptFirst" | "whenKilledAtNight";
  /** The character uses the ability one time, on a night that it selects. */
  readonly once?: true;
};

export type Character = {
  readonly type: CharacterType;
  /** The nights on which the character wakes. A character without this field does not wake. */
  readonly wake?: "first" | "second" | "every" | "exceptFirst";
  /** The character stops waking after it uses its ability. */
  readonly untilUsed?: true;
  /** A rule can wake the character on a night that is not in its schedule. */
  readonly onCondition?: true;
  readonly choice?: NightChoice;
  /** The largest number of players with this character. The default is 1. */
  readonly maxCopies?: number;
};

const TABLE = {
  Acrobat: { type: "townsfolk", wake: "exceptFirst", choice: { count: 1, nights: "exceptFirst" } },
  Alsaahir: { type: "townsfolk" },
  Artist: { type: "townsfolk" },
  Assassin: { type: "minion", wake: "exceptFirst", untilUsed: true },
  Atheist: { type: "townsfolk" },
  Balloonist: { type: "townsfolk", wake: "every" },
  Barber: { type: "outsider" },
  Baron: { type: "minion" },
  Boffin: { type: "minion", wake: "first" },
  Butler: { type: "outsider", wake: "every", choice: { count: 1, nights: "every" } },
  Cerenovus: { type: "minion", wake: "exceptFirst" },
  Chambermaid: { type: "townsfolk", wake: "every", choice: { count: 2, nights: "every" } },
  Chef: { type: "townsfolk", wake: "first" },
  Clockmaker: { type: "townsfolk", wake: "first" },
  Courtier: { type: "townsfolk", wake: "every", untilUsed: true },
  Damsel: { type: "outsider" },
  "Devil's Advocate": { type: "minion", wake: "every" },
  Dreamer: { type: "townsfolk", wake: "every", choice: { count: 1, nights: "every" } },
  Drunk: { type: "outsider" },
  Empath: { type: "townsfolk", wake: "every" },
  "Evil Twin": { type: "minion", wake: "first" },
  Exorcist: { type: "townsfolk", wake: "exceptFirst", choice: { count: 1, nights: "exceptFirst" } },
  "Fang Gu": { type: "demon", wake: "exceptFirst" },
  Flowergirl: { type: "townsfolk", wake: "exceptFirst" },
  Fool: { type: "townsfolk" },
  "Fortune Teller": { type: "townsfolk", wake: "every", choice: { count: 2, nights: "every" } },
  Gambler: { type: "townsfolk", wake: "exceptFirst", choice: { count: 1, nights: "exceptFirst" } },
  Goblin: { type: "minion" },
  Godfather: { type: "minion", wake: "first", onCondition: true },
  Golem: { type: "outsider" },
  Goon: { type: "outsider" },
  Gossip: { type: "townsfolk" },
  Grandmother: { type: "townsfolk", wake: "first" },
  Hermit: { type: "outsider" },
  Imp: { type: "demon", wake: "exceptFirst" },
  Innkeeper: { type: "townsfolk", wake: "exceptFirst", choice: { count: 2, nights: "exceptFirst" } },
  Investigator: { type: "townsfolk", wake: "first" },
  Juggler: { type: "townsfolk", wake: "second" },
  Kazali: { type: "demon", wake: "every" },
  Klutz: { type: "outsider" },
  Knight: { type: "townsfolk", wake: "first" },
  Legion: { type: "demon", maxCopies: 6 },
  Legionary: { type: "townsfolk", wake: "every", maxCopies: 3 },
  Leviathan: { type: "demon" },
  Librarian: { type: "townsfolk", wake: "first" },
  Lleech: { type: "demon", wake: "every" },
  "Lord of Typhon": { type: "demon", wake: "exceptFirst" },
  "Lunar Prodigy": { type: "townsfolk", wake: "every" },
  Lunatic: { type: "outsider", wake: "exceptFirst" },
  Marionette: { type: "minion" },
  Mastermind: { type: "minion" },
  Mathematician: { type: "townsfolk", wake: "every" },
  Mayor: { type: "townsfolk" },
  Minstrel: { type: "townsfolk" },
  Monk: { type: "townsfolk", wake: "exceptFirst", choice: { count: 1, nights: "exceptFirst" } },
  Moonchild: { type: "outsider" },
  Mutant: { type: "outsider" },
  Nightwatchman: { type: "townsfolk", wake: "every", untilUsed: true },
  "No Dashii": { type: "demon", wake: "exceptFirst" },
  Noble: { type: "townsfolk", wake: "first" },
  Oracle: { type: "townsfolk", wake: "exceptFirst" },
  Pacifist: { type: "townsfolk" },
  Philosopher: { type: "townsfolk", wake: "every", untilUsed: true },
  "Pit-Hag": { type: "minion", wake: "exceptFirst" },
  Po: { type: "demon", wake: "exceptFirst" },
  Poisoner: { type: "minion", wake: "every" },
  Politician: { type: "outsider" },
  "Poppy Grower": { type: "townsfolk" },
  Princess: { type: "townsfolk" },
  Professor: {
    type: "townsfolk",
    wake: "exceptFirst",
    untilUsed: true,
    choice: { count: 1, nights: "exceptFirst", once: true },
  },
  Pukka: { type: "demon", wake: "every" },
  Puzzlemaster: { type: "outsider" },
  Ravenkeeper: { type: "townsfolk", choice: { count: 1, nights: "whenKilledAtNight" } },
  Recluse: { type: "outsider" },
  Riot: { type: "demon" },
  Sage: { type: "townsfolk" },
  Sailor: { type: "townsfolk", wake: "every", choice: { count: 1, nights: "every" } },
  Saint: { type: "outsider" },
  Savant: { type: "townsfolk" },
  "Scarlet Woman": { type: "minion" },
  Seamstress: { type: "townsfolk", wake: "every", untilUsed: true, choice: { count: 2, nights: "every", once: true } },
  Shabaloth: { type: "demon", wake: "exceptFirst" },
  Shugenja: { type: "townsfolk", wake: "first" },
  Slayer: { type: "townsfolk" },
  "Snake Charmer": { type: "townsfolk", wake: "every", choice: { count: 1, nights: "every" } },
  "Solar Prodigy": { type: "townsfolk", wake: "every" },
  Soldier: { type: "townsfolk" },
  Spy: { type: "minion", wake: "every" },
  Steward: { type: "townsfolk", wake: "first" },
  Sweetheart: { type: "outsider" },
  "Tea Lady": { type: "townsfolk" },
  Tinker: { type: "outsider" },
  "Town Crier": { type: "townsfolk", wake: "exceptFirst" },
  Undertaker: { type: "townsfolk", wake: "exceptFirst" },
  Vigormortis: { type: "demon", wake: "exceptFirst" },
  "Village Idiot": { type: "townsfolk", wake: "every", choice: { count: 1, nights: "every" }, maxCopies: 3 },
  Virgin: { type: "townsfolk" },
  Vortox: { type: "demon", wake: "exceptFirst" },
  Washerwoman: { type: "townsfolk", wake: "first" },
  Widow: { type: "minion", wake: "first" },
  Witch: { type: "minion", wake: "every", choice: { count: 1, nights: "every" } },
  Xaan: { type: "minion" },
  Zombuul: { type: "demon", wake: "exceptFirst" },
} as const satisfies Record<string, Character>;

export type CharacterName = keyof typeof TABLE;
export const CHARACTERS: Readonly<Record<CharacterName, Character>> = TABLE;

export function isCharacterName(name: string): name is CharacterName {
  return Object.hasOwn(TABLE, name);
}

export const CHARACTER_NAMES: readonly CharacterName[] = Object.keys(TABLE).filter(isCharacterName);

export function alignmentOf(role: CharacterName): Alignment {
  const { type } = CHARACTERS[role];
  return type === "minion" || type === "demon" ? "evil" : "good";
}

export function rolesOfType(script: readonly CharacterName[], type: CharacterType): CharacterName[] {
  return script.filter((role) => CHARACTERS[role].type === type);
}

export function rolesAligned(script: readonly CharacterName[], alignment: Alignment): CharacterName[] {
  return script.filter((role) => alignmentOf(role) === alignment);
}
