export type Span = { readonly start: number; readonly end: number };

const KEYWORDS = ["some", "all", "no", "one", "lone", "in", "and", "or", "not", "implies", "true", "false"] as const;

const SYMBOLS = {
  "(": "lparen",
  ")": "rparen",
  "{": "lbrace",
  "}": "rbrace",
  ",": "comma",
  ":": "colon",
  ".": "dot",
  "~": "tilde",
  "|": "pipe",
  "+": "plus",
  "-": "minus",
  "&": "amp",
  "#": "hash",
  "!": "bang",
  "&&": "and",
  "||": "or",
  "==": "eq",
  "=": "eq",
  "!=": "neq",
  "=>": "implies",
} as const;

export type TokenKind = "ident" | "number" | "eof" | (typeof KEYWORDS)[number] | (typeof SYMBOLS)[keyof typeof SYMBOLS];

export type Token = { readonly kind: TokenKind; readonly text: string; readonly span: Span };

export class DslError extends Error {
  constructor(
    message: string,
    readonly span: Span,
  ) {
    super(message);
  }
}

/** Gives the kind of each keyword and of each symbol. */
const FIXED: ReadonlyMap<string, TokenKind> = new Map([
  ...KEYWORDS.map((word): [string, TokenKind] => [word, word]),
  ...Object.entries(SYMBOLS),
]);

// The alternatives are: white space or a comment, a backtick identifier, a number, and a word or a symbol.
const TOKEN = /(?:\s+|\/\/[^\n]*)|`([^`]*)`|(\d+)|([A-Za-z_]\w*|&&|\|\||==|!=|=>|[(){},:.~|+\-&#=!])/y;

export function lex(src: string): Token[] {
  const tokens: Token[] = [];
  let start = 0;
  while (start < src.length) {
    TOKEN.lastIndex = start;
    const match = TOKEN.exec(src);
    if (match === null) {
      if (src[start] === "`") throw new DslError("Unterminated backtick identifier", { start, end: src.length });
      throw new DslError(`Unexpected character ${JSON.stringify(src[start])}`, { start, end: start + 1 });
    }
    const [, quoted, digits, text] = match;
    const span = { start, end: TOKEN.lastIndex };
    // White space and comments give no token.
    if (quoted !== undefined) tokens.push({ kind: "ident", text: quoted, span });
    else if (digits !== undefined) tokens.push({ kind: "number", text: digits, span });
    else if (text !== undefined) tokens.push({ kind: FIXED.get(text) ?? "ident", text, span });
    start = TOKEN.lastIndex;
  }
  tokens.push({ kind: "eof", text: "", span: { start: src.length, end: src.length } });
  return tokens;
}
