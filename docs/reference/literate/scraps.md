Scraps
======

Code blocks in a Lace document may use **scraps** to decompose code into named pieces that can be defined separately from where they are referenced.
Scraps are the key mechanism by which Lace supports literate programming: they allow the order of *presentation* (how code is explained to a reader) to differ from the order imposed by the language's grammar and compilation rules.

Scraps are not macros or a metaprogramming facility.
They do not support parameterization, conditional inclusion, or code reuse.
Their purpose is strictly to give authors control over how they *present* their code, while the language's own abstraction facilities (functions, types, modules) remain the correct tools for *reusing* code.

The Lace model takes inspiration from the fragment system used by the Mjolnir
BETA implementation, and differs deliberately from traditional Knuth-inspired
systems that treat scraps as textual fragments.
Lace scraps are not pasted into a source stream as text or tokens.
Each scrap definition must correspond to a complete sentential form in the
underlying Lace grammar, and the parser chooses the grammar rule for a
definition from the syntactic context of the matching reference.
This lets a document move code around for presentation without allowing
arbitrary preprocessing tricks.

A Minimal Example
-----------------

```
func main()
{
    <<print a friendly greeting>>
}

<<print a friendly greeting>>=
    print("Hello, World!")
```

In this example, `<<print a friendly greeting>>` inside the body of `main` is a **scrap reference**: a placeholder describing what that part of the code should do.
The block beginning with `<<print a friendly greeting>>=` is a **scrap definition**: it provides the code that fills in the placeholder.

Processing Code Blocks
-----------------------

The Lace toolset processes code blocks through a series of steps that transform literate Lace source---Markdown documents containing code blocks with scrap references and definitions---into an ordinary abstract syntax tree (AST).
Once this transformation is complete, subsequent compilation stages can proceed without knowledge of the literate structure.

### Tokenization

The code block is tokenized according to the rules of the Lace language.
Scrap names (the `<<...>>` syntax) are built-in token types, recognized by the Lace lexer alongside all other tokens.

> **Note**
>
> Scrap tokens are never recognized inside comments or string literals.
> This is a natural consequence of scrap names being ordinary tokens in the Lace grammar, subject to the same lexical rules as any other token, rather than the product of a separate textual preprocessing pass.
>
> Unlike many literate programming systems---going back to Knuth's WEB---Lace does not implement its literate features as textual preprocessing or transpilation.
> Scrap references and scrap definitions are first-class constructs in the Lace abstract syntax tree, and the Lace compiler understands their meaning directly.
>
> This is a deliberate trade-off.
> While text-based literate programming tools can offer powerful preprocessing and metaprogramming capabilities, that flexibility can ultimately make the structure of a literate program harder to follow rather than easier.
> Lace's literate programming model is, in comparison, strict and inflexible---but as a result, it is also highly *structured*, and that structure helps support developers in reading and understanding a codebase.
>
> (For those who wish to place Lace in a broader context, its approach can be seen as a synthesis of the original work on literate programming as pioneered by Knuth, with ideas from the "fragment system" used in the programming environment for the BETA language.)

### Chunking

The tokenized content of a code block is split into a sequence of **chunks**:

* An optional **top-level chunk** comprising tokens that may include scrap references but no scrap definitions
* Zero or more **scrap definitions**, each comprising a scrap-definition introduction (like `<<name>>=`) followed by content that may include nested scrap references but no nested scrap definitions

> **Note**
>
> Although the Lace toolset permits multiple chunks in a single code block, developers are encouraged to limit each code block to one chunk.
> Keeping one top-level chunk or one scrap definition per code block makes it easier to surround each piece of code with the prose that motivates and explains it---which is, after all, the point of literate programming.

### Resolution

Once chunks have been identified across all code blocks in a document (and, where applicable, other documents in the same module), the Lace toolset matches each scrap definition to its corresponding scrap reference.

The rule is straightforward: a scrap definition resolves to a scrap reference if they are in the same module and have matching names (after [normalization](#name-matching)).
Because scrap reference names must be [unique](#uniqueness) within a module, there is at most one candidate reference for any definition.
It is an error if a definition has no matching reference, or if a reference has no definitions.

Beyond this basic matching, the Lace toolset enforces additional [structural constraints](#structural-constraints) on where definitions and references may appear relative to one another.

### Parsing

After resolution, the Lace compiler parses the code.
Top-level chunks are parsed using the standard Lace grammar.

When the parser encounters a scrap reference, it already knows the syntactic context in which the reference appears---for example, whether statements, declarations, or match arms are expected at that point in the grammar.
The parser uses that context to parse all of the scrap definitions associated with the reference, applying the same grammar rule.
The parsed content of each definition replaces the reference in the AST.

Resolution therefore produces a graph linking references to definitions; it
does not produce an expanded source string or an expanded token stream.
Token-level pasting would give the wrong semantics.
For example, if `<<thing>>` appears in `<<thing>> * 5` and is defined as
`a + b`, the definition is parsed as a complete expression and the resulting
tree is used as the referenced subexpression.
The result behaves like `(a + b) * 5`, not like `a + b * 5`.

Likewise, a pair of definitions such as `<<foo>>=(do` and
`<<bar>>=things)` cannot be combined to form `(do things)`.
Neither definition is a valid sentential form of the underlying grammar by
itself, so neither can be a valid Lace scrap definition.
This restriction is intentional: scraps control presentation order, not the
grammar of the language.

This process repeats transitively: if a scrap definition itself contains scrap references, those are resolved and parsed in turn.
The result is a complete AST in which the syntactic nesting and effective order
are the same as if each definition had appeared at its reference. That analogy
does not erase document boundaries: every parsed node retains its original
source and document provenance for diagnostics and declaration visibility.

> **Note**
>
> Because the parser infers the grammar rule for each scrap definition from the syntactic context of its reference, scrap definitions do not need to be annotated with their syntactic category.
> A definition that fills a reference inside a function body is automatically parsed as statements; one that fills a reference inside a type body is parsed as declarations; and so on.
>
> This is a key difference from some other systems that integrate fragments or scraps into a language, where the programmer must manually label each fragment with its syntactic role.

Because the reference site supplies the grammar context for parsing, every
scrap definition must have a matching reference.
An unreferenced definition is not merely dead text; the compiler has no
well-defined grammar rule with which to parse or validate its body.

To illustrate concretely, consider the following code block:

```
func four() -> Int
{
    return <<two>> * 2
}

<<two>>=
    1 + 1
```

After parsing, the body of `four()` has an AST corresponding to `return (1 + 1) * 2`---**not** `return 1 + 1 * 2`.
Because `<<two>>` appears in an expression context, its definition is parsed as a complete expression and spliced into the AST as a single node.
A system that simply pasted text or tokens into place would produce a different (and incorrect) result.

### Compilation

Once parsing is complete, the compiler has an ordinary AST whose nodes retain
source spans and original-document provenance from the Markdown syntax that
formed them. In particular, every expanded statement continues to identify
the definition document and source span where it was written. Diagnostics
therefore point to the original syntax rather than to a synthesized expansion.

Semantic checking of an expanded node has two independent lookup inputs:

* Its active **lexical environment** comes from the effective expansion
  position. A statement definition used inside a function can therefore read
  an active parameter or local at the reference, and bindings introduced by
  the definition can remain active in following statements.
* Its set of visible **module declarations** comes from the document containing
  that node's original syntax. A declaration visible from a definition
  document may be used even when it is not visible from the reference
  document, while a declaration visible only from the reference document is
  not thereby exposed to the definition.

Ordinary lookup applies those inputs in that order: an active lexical binding
shadows the same spelling in the originating document's declaration set. For a
nested reference, syntax supplied by the nested definition uses that nested
definition's document provenance, while retaining the lexical environment of
its recursively computed expansion position.

For example, suppose a function in a public parent document defines an active
local and then references a statement scrap. A definition in a private part
may use both that local and a private module declaration visible from the part.
The code after the reference may use a local introduced by the definition, but
it cannot directly name that private module declaration merely because an
expanded statement used it. More generally, a declaration is not imported into
a definition merely because it is visible at the reference. In each case
lexical scope follows the reference position, while declaration visibility
follows the document containing each identifier use.

Subsequent stages---type checking, optimization, and code generation---otherwise
proceed as they would for the corresponding ordinary AST.

The visibility rules that govern this behavior are described in the [Packages](./packages.md) chapter.

Top-Level Chunks
----------------

The top-level chunks in a document contribute code directly to the module being defined.
A top-level chunk may contain ordinary code, scrap references, or a mixture of both.

Each top-level chunk must be parseable in isolation---it must represent one or more complete syntactic constructs (declarations, statements, etc.).
It is not valid to split a single syntactic construct across multiple code blocks without using a scrap.

Scrap Names
-----------

A **scrap name** is written as `<<` followed by non-empty span-level Markdown content (starting with a non-whitespace character and not containing `>>`), followed by `>>`.

A scrap name must be preceded by whitespace or appear at the start of a line.
This ensures that the `<<` used in scrap names is never ambiguous with `<<` used as an infix operator in code.

> **Note**
>
> To use `<<` as an operator without ambiguity, write either `a<<b` (no spaces) or `a << b` (spaces on both sides).
> A line-break before `<<` in an expression should be accompanied by leading whitespace.

### Name Matching

When comparing two scrap names, the Lace toolset normalizes the text between `<<` and `>>` using the following steps:

1. Remove all Markdown formatting, leaving only bare text
2. Remove all apostrophes and quotation marks
3. Replace all remaining punctuation with single spaces
4. Remove leading and trailing whitespace
5. Normalize internal whitespace to single spaces
6. Fold to lower case (at least for ASCII characters)

This normalization means that minor differences in formatting, punctuation, and capitalization do not prevent a definition from matching its reference.

Scrap References
----------------

A **scrap reference** is a scrap name that is *not* immediately followed by `=` or `+=`.

### Placement

A scrap reference stands in for a complete syntactic construct---not an arbitrary sequence of tokens.
The reference must appear in a position corresponding to one of a specific set of grammar rules that Lace permits:

* A declaration or sequence of declarations (at module scope, inside a type body, etc.)
* A statement or sequence of statements
* A sequence of arms in a `match` construct
* A single expression (limited usage; this form may be deprecated)

A scrap reference may not appear at arbitrary positions in code.
This deliberate restriction keeps the structure of a literate program predictable: a reader always knows that a scrap reference represents a well-defined piece of the program, not a fragment that could splice into the middle of an expression or span half a declaration.

As described under [Parsing](#parsing), the compiler infers the appropriate grammar rule for each scrap definition from the syntactic context of its corresponding reference.

A reference in statement-sequence position and the definitions that replace it
do not add implicit braces or a lexical scope. The contributed statements
belong directly to the surrounding sequence at the reference position. A
definition may itself contain a `do` block, closure, or other construct that
introduces a scope in the ordinary way; the absence of an implicit scrap scope
does not suppress scopes explicitly present in the parsed syntax.

### Uniqueness

It is an error for two scrap references with matching names to appear within the same module (the set of `.lace.md` files in a single directory).

This restriction serves two purposes:

* **Unambiguous resolution.** When a scrap definition names a scrap, there is exactly one reference it could correspond to. Neither the programmer nor the toolset needs to guess which of several identically-named references is intended.

* **Scraps are for presentation, not code generation.** In many traditional literate programming systems, a scrap name acts as a text macro that can be referenced any number of times, which invites using the literate layer as a metaprogramming or code-duplication facility. Requiring uniqueness rules this out by design: there is no point in defining a "macro" that can only be used once. Scraps in Lace exist solely to let authors split code into pieces that can be presented and explained separately, and the language's own abstraction facilities (functions, types, modules) remain the correct tools for reusing code.

Scrap Definitions
-----------------

A **scrap definition** consists of:

* A scrap-definition introduction---a scrap name immediately followed by `=` or `+=`---appearing as the first non-whitespace content on a line
* The content of the definition: the remaining tokens in the code block following the introduction

```
<<do things>>=
    do_a()
    do_b()
```

> **Note**
>
> Indentation of a scrap definition's content relative to its introduction is
> not semantically required. The standard formatting convention indents the
> content for visual clarity, making scrap definitions easy to distinguish from
> surrounding top-level code.

### Single vs. Appending Definitions

* `<<name>>=` indicates that this definition is intended to be the **sole** definition for the named scrap reference.
* `<<name>>+=` indicates that this definition is one of **possibly many** definitions for the named scrap reference; their contents are concatenated in **definition order** (see below).

It is an error to have multiple definitions for a scrap reference if any of them uses `=` instead of `+=`.

### Definition Order

When multiple appending definitions contribute to the same scrap reference,
they are combined in a durable **definition order**. The compiler traverses the
document hierarchy in depth-first preorder, starting at the document containing
the scrap reference:

1. Definitions within a document are collected top-to-bottom.
2. After a document's own definitions are collected, each of its parts (from the **Parts** list) is visited in the order listed, recursively.

This means a parent document's definitions always precede those of its parts, and parts are visited in their declared order.

For a statement scrap, **effective statement order** is computed recursively.
At each reference position, replace the reference with its definitions in the
definition order above, concatenating their statement sequences. Within each
definition, replace nested statement references at their own positions by the
same rule. Direct statements retain their relative positions throughout this
recursive expansion.

Lexical flow and same-scope duplicate or use-before-binding checks use this
effective order, crossing boundaries between direct code and definitions. For
example, a local written immediately before a reference is active in every
definition expanded there; a local in the first `+=` definition is active in
the next definition and after the reference; and a same-named local in either
location is a duplicate. Runtime reachability does not reorder definitions or
change when their bindings enter the semantic environment.

Here the first appending definition sees `before`, the nested definition
introduces `between`, and the second appending definition introduces `after`.
All three names are active after the reference:

```
func assembled()
{
    let before = 1
    <<middle>>
    consume(before)
    consume(between)
    consume(after)
}

<<middle>>+=
    consume(before)
    <<nested middle>>

<<middle>>+=
    consume(between)
    let after = 3

<<nested middle>>=
    let between = 2
```

The same effective order makes these appending definitions invalid; the scrap
adds no nested scope in which the second `value` could shadow the first:

```
func duplicate_across_appends()
{
    <<duplicate value>>
}

<<duplicate value>>+=
    let value = 1

<<duplicate value>>+=
    let value = 2 // error: duplicate across appended definitions
```

Direct statements and expanded definitions share that same scope as well:

```
func duplicate_at_expansion()
{
    let value = 1
    <<rebind value>>
}

<<rebind value>>=
    let value = 2 // error: duplicate of the directly written local
```

> **Evaluation concern**
>
> Appending definitions should be used with care in contexts where order affects semantics (e.g., statements, struct fields).
> Ideally, all `+=` definitions for a given scrap should be close together in the same document, so that the combination order is obvious to a reader.
> Spreading order-dependent appending definitions across multiple documents is typically a code smell.

Structural Constraints
----------------------

Once a scrap definition has been matched to its corresponding reference (by name, within the same module), the Lace toolset checks that the pairing satisfies additional structural constraints.
These constraints ensure that scraps support a clear, top-down presentational style.

### Within a Document

When a definition and its reference appear in the same document, one of the following must hold:

* The definition and reference are in code blocks belonging to the same section, and the reference **textually precedes** the definition.
* The definition is in a code block in some section S, and the reference is in a code block in a strict ancestor of S (parent, grandparent, etc.).

If neither condition holds, it is an error.

> **Note**
>
> The requirement that references precede definitions (within the same section) supports a "top-down" style of presentation.
> An author introduces the high-level structure first, using scrap references as placeholders, and then fills in the details in subsequent subsections.
>
> When a "bottom-up" presentation order is more natural, the language's own facilities (defining a function before calling it, etc.) should be used instead of scraps.

### Between Documents

When a definition in document A targets a reference in a different document B, the following must hold:

* B is an ancestor of A in the document hierarchy (reachable by following **Parent** links from A).
* The path from A to B does not pass through a `(tests)` edge.

> **Note**
>
> The `(tests)` constraint means that test documents cannot author scrap definitions for the documents they test.
> This is intentional: including or excluding test code should never change the meaning of the code being tested.

The relationships between documents are declared via structured metadata, as described in the [Packages](./packages.md) chapter.
