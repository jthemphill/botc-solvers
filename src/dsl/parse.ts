import type { AstNode, BinaryOp, Binder, Quantifier } from "./ast";
import { DslError, type Token, type TokenKind } from "./lex";

const QUANTIFIERS: readonly Quantifier[] = ["some", "all", "no", "one", "lone"];

/** Each row holds the binary operators of one level. The first level binds most loosely. */
const LEVELS: readonly (readonly BinaryOp[])[] = [
  ["implies"],
  ["or"],
  ["and"],
  ["eq", "neq", "in"],
  ["plus", "minus"],
  ["amp"],
];
/** A formula starts at this level. An implication takes one implication as its right operand. */
const IMPLIES = 0;
/** The prefix operators and the quantifiers bind more tightly than `and`. Their operand starts at this level. */
const COMPARE = 3;
/** A set expression starts at this level. */
const SET = 4;

const END: Token = { kind: "eof", text: "", span: { start: 0, end: 0 } };

class Parser {
  private pos = 0;
  constructor(private readonly tokens: readonly Token[]) {}

  parseTop(): AstNode {
    const node = this.binary(IMPLIES);
    const rest = this.peek();
    if (rest.kind !== "eof") throw new DslError(`Unexpected ${rest.text}`, rest.span);
    return node;
  }

  private peek(offset = 0): Token {
    return this.tokens[this.pos + offset] ?? END;
  }

  private match(kind: TokenKind): boolean {
    if (this.peek().kind !== kind) return false;
    this.pos += 1;
    return true;
  }

  private expect(kind: TokenKind, label: string = kind): Token {
    const token = this.peek();
    if (!this.match(kind))
      throw new DslError(`Expected ${label} but got ${token.kind === "eof" ? "end of input" : token.text}`, token.span);
    return token;
  }

  /** Parses the operators of this level and the operands of the subsequent level. */
  private binary(level: number): AstNode {
    const ops = LEVELS[level];
    if (ops === undefined) return this.join();
    const operand = (): AstNode => (level + 1 === COMPARE ? this.prefix() : this.binary(level + 1));
    let left = operand();
    for (;;) {
      const token = this.peek();
      const op = ops.find((candidate) => candidate === token.kind);
      if (op === undefined) return left;
      this.pos += 1;
      const right = level === IMPLIES ? this.binary(IMPLIES) : operand();
      left = { kind: "binop", op, left, right, span: { start: left.span.start, end: right.span.end } };
      // An implication and a comparison do not continue to the left.
      if (level === IMPLIES || level === COMPARE) return left;
    }
  }

  private prefix(): AstNode {
    const token = this.peek();
    const { start } = token.span;
    if (this.match("bang") || this.match("not")) {
      const inner = this.prefix();
      return { kind: "not", inner, span: { start, end: inner.span.end } };
    }
    const quantifier = QUANTIFIERS.find((candidate) => candidate === token.kind);
    if (quantifier === undefined) return this.binary(COMPARE);
    if (this.peek(1).kind === "ident" && this.peek(2).kind === "colon") {
      this.pos += 1;
      const binder = this.binder();
      return { kind: "quant", quantifier, ...binder, span: { start, end: binder.body.span.end } };
    }
    // The word `all` without a variable is not an expression.
    if (quantifier === "all") return this.binary(COMPARE);
    this.pos += 1;
    const set = this.prefix();
    return { kind: "multiplicity", quantifier, set, span: { start, end: set.span.end } };
  }

  /** Parses `variable : set | body`. */
  private binder(): Binder {
    const variable = this.expect("ident", "quantifier variable").text;
    this.expect("colon");
    const set = this.binary(SET);
    this.expect("pipe");
    return { variable, set, body: this.binary(IMPLIES) };
  }

  private join(): AstNode {
    let left = this.primary();
    while (this.match("dot")) {
      const inverse = this.match("tilde");
      const field = this.expect("ident", "field name");
      const span = { start: left.span.start, end: field.span.end };
      left = { kind: "join", left, field: field.text, inverse, fieldSpan: field.span, span };
    }
    return left;
  }

  private primary(): AstNode {
    const token = this.peek();
    const { span } = token;
    this.pos += 1;
    if (token.kind === "lparen") {
      const inner = this.binary(IMPLIES);
      this.expect("rparen");
      return inner;
    }
    if (token.kind === "lbrace") return this.braces(span.start);
    if (token.kind === "hash") {
      const set = this.join();
      return { kind: "cardinality", set, span: { start: span.start, end: set.span.end } };
    }
    if (token.kind === "number") return { kind: "number", value: Number(token.text), span };
    if (token.kind === "true" || token.kind === "false") return { kind: "boollit", value: token.kind === "true", span };
    if (token.kind === "ident") return this.identifier(token);
    throw new DslError(`Unexpected ${token.text || token.kind}`, span);
  }

  /** Parses a set comprehension or a set literal. The opening brace is before this position. */
  private braces(start: number): AstNode {
    if (this.peek().kind === "ident" && this.peek(1).kind === "colon") {
      const binder = this.binder();
      return { kind: "comprehension", ...binder, span: { start, end: this.expect("rbrace").span.end } };
    }
    const { items, end } = this.list("rbrace");
    return { kind: "setlit", elements: items, span: { start, end } };
  }

  private identifier(name: Token): AstNode {
    if (!this.match("lparen")) return { kind: "path", root: name.text, fields: [], span: name.span };
    const { items, end } = this.list("rparen");
    const args = items.map((value) => ({ value }));
    return { kind: "call", name: name.text, nameSpan: name.span, args, span: { start: name.span.start, end } };
  }

  /** Parses the set expressions before the closing token. A comma divides two expressions. */
  private list(close: TokenKind): { readonly items: AstNode[]; readonly end: number } {
    const items: AstNode[] = [];
    if (this.peek().kind !== close) {
      do items.push(this.binary(SET));
      while (this.match("comma"));
    }
    return { items, end: this.expect(close).span.end };
  }
}

export function parse(tokens: readonly Token[]): AstNode {
  return new Parser(tokens).parseTop();
}
