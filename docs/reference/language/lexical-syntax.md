Lexical Syntax
==============

This chapter describes how source text inside a Lace code block is decomposed into a sequence of non-overlapping *lexemes*.

The Lace lexer classifies every code point of source text into exactly one lexeme.
No code points are silently discarded.
Each lexeme falls into one of two categories:

* **Tokens** are the meaningful units of syntax---identifiers, keywords, literals, operators, and punctuation.
* **Trivia** are elements that do not directly affect the meaning of a program but are necessary for formatting and readability---whitespace, line breaks, and comments.

Encoding
--------

Lace source text is UTF-8 encoded.
A Lace implementation should diagnose an error if source text contains byte sequences that are not valid UTF-8.

After decoding, source text is treated as a sequence of Unicode *scalar values* (that is, Unicode code points that are not surrogate code points).
For simplicity, the remainder of this chapter uses the term "code point" to mean Unicode scalar value.

Line Structure
--------------

Source text is divided into lines by *line breaks*.
A line break is one of:

* A newline (U+000A)
* A carriage return (U+000D) not followed by a newline
* A carriage-return--newline pair (U+000D U+000A), treated as a single line break

Trivia
------

### Whitespace

*Horizontal whitespace* consists of sequences of spaces (U+0020) and horizontal tabs (U+0009).
Horizontal whitespace is significant in Lace for classifying operators (see below), but is otherwise not semantically meaningful.

### Line Breaks

Line breaks are trivia.
They do not affect the meaning of a program; Lace uses explicit delimiters and semicolons rather than line breaks to determine program structure.

### Comments

Lace supports two forms of comments:

* **Line comments** begin with `//` and extend to the end of the line. The `//` and all subsequent code points up to (but not including) the next line break are treated as a single trivia element.

* **Block comments** begin with `/*` and end with the matching `*/`. Block comments nest: a `/*` inside a block comment must be matched by a corresponding `*/` before the outer comment is closed. An unterminated block comment is an error.

Identifiers and Keywords
------------------------

An *identifier* is a sequence of code points that begins with a Unicode letter or underscore (`_`), followed by zero or more Unicode letters, Unicode digits, or underscores.

The identifier consisting of a single underscore (`_`) is reserved as a wildcard or placeholder.
It may not be used as a user-defined name.

### Keywords

Certain identifiers serve as *keywords* when they appear in specific syntactic positions.
Many keywords in Lace are *contextual*: they have special meaning only in the grammatical contexts where they introduce or modify a construct, and may be used as ordinary identifiers elsewhere.

This reference documents keywords as they arise in the chapters on [declarations](./declarations.md), [statements](./statements.md), and [expressions](./expressions.md), rather than enumerating them in a single list here.

### Built-In Literal Tokens

The identifiers `true`, `false`, and `null` are reserved as built-in literal tokens.
They produce values of type `Bool` (`true`, `false`) and `Null` (`null`), respectively.
These are literal tokens, not named constants, and may not be used as user-defined names.
See [Built-In Literals](./expressions.md#built-in-literals).

### Built-In Operator Keywords

The identifiers `and` and `or` are reserved short-circuit expression forms,
and `not` is a reserved logical-negation expression form. They are dedicated
keyword syntax rather than symbolic operator tokens: user declarations cannot
define them, and symbolic operator lookup does not give them meaning. See
[Operator Expressions](./expressions.md#operator-expressions).

### Identifier-Shaped Words in Label Positions

An *identifier-shaped word* is any spelling that has the lexical shape of an
identifier, whether the spelling would ordinarily be interpreted as an
identifier, contextual keyword, built-in literal token, word-form operator, or
semi-keyword. Every identifier-shaped word except exactly `_` may be an
external argument label. This includes contextual words such as `in`, all
built-in literal words (`true`, `false`, and `null`), all word-form operators
(`not`, `and`, and `or`), and future keywords.

Label position is classified before the word's ordinary keyword, literal, or
operator meaning in all three places that write an external label:

* The first word of a two-name function parameter
* The word before `:` in a call argument
* The word before `:` in a function-type parameter

For example, `in`, `true`, and `not` are labels in these contexts:

```
func classify(in value: Int32, true flag: Bool, not predicate: Bool) { ... }
classify(in: 1, true: true, not: false)
Func (in: Int32, true: Bool, not: Bool) -> Unit
```

They do not introduce ordinary bindings or denote their otherwise-special
language constructs there. This contextual classification means that adding a
keyword to a future version of Lace cannot invalidate an existing API label.
It does not make these spellings available as internal parameter names or
other user-defined names where their ordinary restrictions still apply. For
example, the single-name parameter in `func invalid(true: Bool) { ... }` is an
internal name rather than a label, so the built-in literal restriction makes
that declaration invalid.

The single underscore is neither a label nor label-suppression syntax. A
function parameter with one internal name is the syntax for an unlabeled
parameter. Symbolic operators and punctuation are not identifier-shaped words
and cannot be labels. Thus all of the following label uses are invalid:

```
func hidden(_ value: Int32) { ... }       // `_` is not an external label
hidden(_: 1)                              // `_` is not a call label
Func (_: Int32) -> Unit                   // `_` is not a type parameter label
func symbolic(+ value: Int32) { ... }     // `+` is not a word label
```

### Semi-Keywords

The identifiers `Func` and `Array` are *semi-keywords*: they trigger special parsing behavior when followed by specific tokens (a parenthesized parameter list for `Func`, or a square bracket for `Array`), but may otherwise appear as ordinary identifiers in contexts where the special syntax is not triggered.

`Array` followed by `[` triggers the bracket type syntax rather than subscript
expressions. Fixed `Array [N] T` is normative; unknown-count forms such as
`Array [] T` are reserved syntax whose semantics remain deferred.
See [Bracket Syntax for Arrays](./types.md#bracket-syntax-for-arrays).

> Note:
>
> The compiler detects common keywords from other languages (such as `throw`, `switch`, `fn`, `nil`, `let mut`, etc.) and produces clear diagnostics directing the user to the Lace equivalent, rather than silently accepting foreign syntax.

Literals
--------

### Numeric Literals

#### Integer Literals

An integer literal is a sequence of digits, optionally prefixed to indicate a non-decimal radix:

* **Decimal** (radix 10): one or more decimal digits (`0`--`9`), e.g. `42`, `1000`
* **Hexadecimal** (radix 16): the prefix `0x` or `0X` followed by one or more hexadecimal digits (`0`--`9`, `a`--`f`, `A`--`F`), e.g. `0xFF`, `0x1A3`
* **Binary** (radix 2): the prefix `0b` or `0B` followed by one or more binary digits (`0` or `1`), e.g. `0b1010`

Octal literals are not supported.
The Lace compiler will diagnose an error when a token starts with `0o` or `0O`.

Underscores (`_`) may be used as visual separators between digits for readability (e.g. `1_000_000`, `0xFF_FF`).
An underscore may not appear at the very beginning or end of the digit sequence, and consecutive underscores are not allowed.

#### Floating-Point Literals

A floating-point literal consists of a decimal digit sequence, a decimal point (`.`), and a fractional digit sequence.
An optional exponent part (`e` or `E`, optionally followed by `+` or `-`, followed by one or more decimal digits) may follow.

Examples: `3.14`, `1.0e10`, `2.5E-3`

As with integer literals, underscores may be used as visual separators within digit sequences.

### Textual Literals

#### String Literals

A string literal is delimited by double quotation marks (`"`).
The content of a string literal may include:

* Ordinary code points (any code point except `\`, `"`, and unescaped line breaks)
* Escape sequences, introduced by a backslash (`\`):
  * `\\` --- backslash
  * `\"` --- double quote
  * `\'` --- single quote
  * `\n` --- newline
  * `\r` --- carriage return
  * `\t` --- horizontal tab
  * `\0` --- null (U+0000)
  * `\u{`*hex digits*`}` --- Unicode scalar value; the braces contain one
    through six hexadecimal digits, whose value must be at most U+10FFFF and
    must not lie in the surrogate range U+D800 through U+DFFF
* String interpolations, written as `\(`*expression*`)`, where the expression is evaluated and its string representation is inserted into the string

A string literal must be closed on the same line it was opened.
For multi-line strings, see below.

The scalar denoted by a Unicode escape is independent of the escape's spelling
and letter case. An empty digit sequence, more than six digits, an out-of-range
value, or a surrogate value is a lexical diagnostic. Literal decoding preserves
the resulting scalar sequence and does not normalize Unicode text.

#### Multi-Line String Literals

A multi-line string literal is delimited by triple double quotation marks (`"""`).
The opening `"""` must be followed by a line break; content begins on the next line.
The closing `"""` must appear on its own line, and its indentation determines the baseline indentation that is stripped from all content lines.

Multi-line string literals support the same escape sequences and interpolations as single-line string literals.

#### Character Literals

A character literal is delimited by single quotation marks (`'`) and must contain exactly one extended grapheme cluster or a single escape sequence.

> Note:
>
> In Lace, the term "character" always refers to a Unicode extended grapheme cluster, which is what the built-in `Character` type represents.
> For working with individual ASCII code points, the type `ASCII.Character` is available.

Punctuation
-----------

Lace recognizes the following punctuation tokens:

| Token | Spelling |
|-------|----------|
| Left parenthesis | `(` |
| Right parenthesis | `)` |
| Left curly brace | `{` |
| Right curly brace | `}` |
| Left square bracket | `[` |
| Right square bracket | `]` |
| Comma | `,` |
| Colon | `:` |
| Semicolon | `;` |
| Dot | `.` |
| Arrow | `->` |
| At sign | `@` |

Some of these spellings overlap with sequences that would otherwise be recognized as operators.
For example, `->` is punctuation rather than an operator, even though `-` and `>` are both valid operator code points.
In such cases, punctuation takes priority.

### Angle Brackets

The code points `<` and `>` serve dual roles as both operators and as delimiters for generic parameter lists and generic argument lists.
The lexer does not distinguish these roles and continues to form operator
tokens by maximal munch. Disambiguation is performed during parsing based on
context.

When parsing commits a `<` to a generic parameter or argument list, a
corresponding closing delimiter is found by looking for a `>` that balances the
nesting. Only after a generic-application candidate is committable may the
parser consume leading angle fragments from operator tokens. A speculative
candidate that falls back to operator grammar does not fragment the token.
Each consumed delimiter retains its exact source subspan, and any operator or
punctuation suffix remains available to the enclosing parse. Thus the two
closers in `Array<3, Array<5, Int32>>` need no separating whitespace even though
the lexer formed one `>>` token. Outside a committed contextual delimiter
operation, `>>` remains one operator token.

If a surviving suffix is subsequently used as an operator occurrence, its
fixity is classified at the fragment's actual edges. The last consumed
delimiter is its immediately preceding neighbor and follows the ordinary
directional rule: an opening `<` makes the suffix's left side space-like, while
a closing `>` is token-like there. The right side uses the raw lexeme following
the original maximal-munch token. Consequently `Foo<+value>` contains a prefix
`+`, while the `+` in `Foo<T >+value` is unspaced infix even though trivia
precedes the original `>+` token.

Operators
---------

An *operator* is a token formed from a sequence of operator code points, analogous to how an identifier is formed from a sequence of identifier code points.

An operator begins with a *starting operator code point*, followed by zero or more *continuation operator code points*.
The set of starting and continuation code points need not be the same, but both include at least the usual ASCII operator code points such as `+`, `-`, `*`, `/`, `%`, `&`, `|`, `^`, `~`, `!`, `?`, `<`, and `>`.

The precise sets of starting and continuation code points will be specified as the language design is finalized.

Forming an operator token establishes only its spelling and, later, its
whitespace-based fixity classification. It does not declare the operator,
assign precedence, or give the spelling any built-in meaning. Semantic use of
a symbolic operator requires visible declaration metadata for the exact
classified fixity and spelling. For example, lexing `**` does not make `a ** b`
valid unless an `infix operator **` declaration is visible there.

### Special Cases

Certain sequences of operator code points are recognized as punctuation rather than operators, as described in the Punctuation section above.
In addition, the following special rules apply:

* A single `=` is punctuation, not an operator. An operator that starts with `=` must consist entirely of `=` code points (e.g., `==` is a valid operator, but `=+` is not).

* A single `.` is punctuation. However, an operator may start with *two or more* `.` code points (e.g., `..=` and `..<` are valid operators). The `.` code point is not otherwise allowed in operators.

* A `//` or `/*` comment opener takes priority over continuing a preceding
  operator token. Thus `value+/* note */other` contains the operator `+`
  followed by block-comment trivia; it does not contain an operator spelled
  `+/*`.

### Operator Classification

Lace classifies each operator token as prefix, postfix, or infix based on the lexemes immediately surrounding it, following a model similar to Swift.

The classification is a property of each operator-token occurrence, not of its
spelling. It examines the lexeme directly to the left and right of that
occurrence and determines whether each side is *space-like* or *token-like*:

* All trivia (whitespace, line breaks, comments) is space-like.
* The beginning and end of the lexed code extent are space-like. For a
  literate source file, prose outside that code block does not participate.
* An immediately preceding opening delimiter (`(`, `[`, `{`) or separator
  (`,`, `;`, `:`) makes the operator's left side space-like.
* An immediately following closing delimiter (`)`, `]`, `}`) or separator
  makes the operator's right side space-like.
* A delimiter facing the other direction remains token-like: an opening
  delimiter immediately after an operator is token-like on the right, and a
  closing delimiter immediately before an operator is token-like on the left.
  All other immediately adjacent tokens are likewise token-like.

Given this, the classification is:

* **Prefix operator**: space-like on the left, token-like on the right.
* **Postfix operator**: token-like on the left, space-like on the right.
* **Spaced infix operator**: space-like on both sides.
* **Unspaced infix operator**: token-like on both sides.

Spaced and unspaced infix occurrences have the same `infix` fixity for
declaration lookup and all later semantic work. The distinction only explains
how the lexical classification was reached.

Some examples:

```
a + b       // + is a spaced infix operator
a+b         // + is an unspaced infix operator
(+a)        // + is a prefix operator (( is space-like on its right)
(a*)        // * is a postfix operator () is space-like on its left)
-x          // - is a prefix operator (beginning of text is space-like)
```

The intent of these rules is that an operator's classification always matches how a reader would naturally interpret it from the surrounding context.

> Note:
>
> The valid operator tokens include typical C-family spellings such as `+`,
> `==`, `&&`, and `+=`, but also allow user-defined spellings. Except for the
> dedicated keyword and punctuation forms documented above, familiar spelling
> confers no authority: the visible operator declaration and selected ordinary
> function determine meaning.

Scrap Tokens
------------

Within code blocks, the lexer recognizes two additional token forms related to the literate programming model.

A *scrap name* is the text `<<`*name*`>>`, where:

* The opening `<<` must either be preceded by whitespace (or other trivia) or appear at the start of a line.
* The *name* must begin with a Unicode letter code point (not whitespace, a digit, punctuation, or any other kind of code point).
* The *name* must not contain the sequence `>>` or any line breaks.

The content of *name* is treated as Markdown.
It may include inline Markdown formatting such as emphasis, code spans, and links.

Using these rules, the lexer recognizes two kinds of scrap tokens:

* **Scrap reference**: a scrap name not immediately followed by `=` or `+=`.

* **Scrap definition introduction**: a scrap name immediately followed by `=` or `+=` (that is, `<<`*name*`>>=` or `<<`*name*`>>+=`).

> Note:
>
> The requirement that `<<` be preceded by whitespace (or appear at line start) and that the name begin with a letter ensures that uses of `<<` as an infix left-shift operator are never ambiguous with scrap tokens.
> An infix operator must have whitespace on both sides (spaced) or neither side (unspaced).
> In the spaced case, the space after `<<` means the next code point cannot be a letter (it would be whitespace).
> In the unspaced case, there is no whitespace before `<<`, but the preceding token is not whitespace or start-of-line either, so the scrap-token rule does not apply.

> Note:
>
> Lace tooling treats the content of comments and scrap names as Markdown, and will format them accordingly for display.

The purpose and usage of scraps---how scrap references and definitions work together as part of the literate programming model---is described in the [Scraps](../literate/scraps.md) chapter.
