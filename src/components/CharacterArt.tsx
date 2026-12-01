import { canonicalRoleName } from "../state/scriptRoles";

const rows = [
  ["Clockmaker", "Seamstress", "Juggler", "Snake Charmer", "Mathematician", "Sage"],
  ["Artist", "Chef", "Empath", "Fortune Teller", "Knight", "Steward"],
  ["Investigator", "Washerwoman", "Librarian", "Slayer", "Ravenkeeper", "Soldier"],
  ["Undertaker", "Virgin", "Mayor", "Monk", "Recluse", "Saint"],
  ["Butler", "Drunk", "Poisoner", "Scarlet Woman", "Spy", "Baron"],
  ["Imp", "Vortox", "No Dashii", "Witch", "Savant", "Philosopher"],
  ["Acrobat", "Alsaahir", "Assassin", "Atheist", "Balloonist", "Barber"],
  ["Boffin", "Cerenovus", "Chambermaid", "Courtier", "Damsel", "Devil's Advocate"],
  ["Dreamer", "Exorcist", "Evil Twin", "Fang Gu", "Flowergirl", "Fool"],
  ["Gambler", "Golem", "Goblin", "Godfather", "Gossip", "Goon"],
  ["Grandmother", "Hermit", "Innkeeper", "Kazali", "Klutz", "Legionary"],
  ["Legion", "Leviathan", "Lleech", "Lord of Typhon", "Lunar Prodigy", "Lunatic"],
  ["Marionette", "Mastermind", "Minstrel", "Moonchild", "Mutant", "Nightwatchman"],
  ["Noble", "Oracle", "Pacifist", "Pit-Hag", "Po", "Politician"],
  ["Poppy Grower", "Professor", "Princess", "Prodigy", "Pukka", "Puzzlemaster"],
  ["Riot", "Sailor", "Shugenja", "Shabaloth", "Solar Prodigy", "Sweetheart"],
  ["Tea Lady", "Tinker", "Town Crier", "Village Idiot", "Vigormortis", "Widow"],
  ["Xaan", "Zombuul", "seat", "tower"],
];
const positions = new Map(rows.flat().map((name, index) => [name, index]));
const colors = ["lilac", "sage", "apricot", "rose", "sky", "mint", "peach"];

export function characterColor(role?: string) {
  const index = positions.get(canonicalRoleName(role) ?? role ?? "");
  return index === undefined ? "paper" : colors[index % colors.length];
}

export function CharacterArt({ role }: { role?: string }) {
  const index = positions.get(canonicalRoleName(role) ?? role ?? "") ?? positions.get("seat")!;
  const maskPosition = `${((index % 6) * 100) / 5}% ${(Math.floor(index / 6) * 100) / (rows.length - 1)}%`;
  return <span className="character-art" style={{ maskPosition }} aria-hidden="true" />;
}

export function CharacterTag({ role, help }: { role: string; help?: boolean }) {
  const Tag = help ? "button" : "span";
  return (
    <Tag
      className="character-tag"
      data-color={characterColor(role)}
      {...(help ? { type: "button" as const, "data-info": true, "data-ability": role } : {})}
    >
      <CharacterArt role={role} />
      {canonicalRoleName(role) ?? role}
    </Tag>
  );
}
