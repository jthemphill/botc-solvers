import type { Span } from "./lex";

export type Quantifier = "some" | "all" | "no" | "one" | "lone";

export type BinaryOp = "and" | "or" | "implies" | "eq" | "neq" | "in" | "plus" | "minus" | "amp";

/** A variable, a set of its values, and a formula for each value. */
export type Binder = { readonly variable: string; readonly set: AstNode; readonly body: AstNode };

export type AstNode = { readonly span: Span } & (
  | { readonly kind: "boollit"; readonly value: boolean }
  | { readonly kind: "number"; readonly value: number }
  // The list of fields is always empty. A join node holds each field.
  | { readonly kind: "path"; readonly root: string; readonly fields: readonly never[] }
  | {
      readonly kind: "join";
      readonly left: AstNode;
      readonly field: string;
      readonly inverse: boolean;
      readonly fieldSpan: Span;
    }
  | { readonly kind: "setlit"; readonly elements: readonly AstNode[] }
  | ({ readonly kind: "comprehension" } & Binder)
  | { readonly kind: "cardinality"; readonly set: AstNode }
  | {
      readonly kind: "call";
      readonly name: string;
      readonly nameSpan: Span;
      readonly args: readonly { readonly value: AstNode }[];
    }
  | { readonly kind: "not"; readonly inner: AstNode }
  | ({ readonly kind: "quant"; readonly quantifier: Quantifier } & Binder)
  | { readonly kind: "multiplicity"; readonly quantifier: Exclude<Quantifier, "all">; readonly set: AstNode }
  | { readonly kind: "binop"; readonly op: BinaryOp; readonly left: AstNode; readonly right: AstNode }
);
