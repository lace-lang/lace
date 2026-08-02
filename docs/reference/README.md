Lace Reference
==============

This is the reference documentation for the Lace programming system.
Lace combines a literate programming model---in which software systems are authored as collections of Markdown documents interleaving prose and code---with a statically typed code language designed for clarity, correctness, and productive collaboration between humans and AI agents.

This reference is normative for the programming system Lace intends to
provide, including surface that the current compiler has not implemented.
Present compiler capability is separate from intended language behavior and is
summarized by the [current prototype](../../README.md#current-prototype).

Reference Authority And Callouts
--------------------------------

Unmarked declarative text states intended language behavior.
An implementation limitation does not weaken that behavior, and an
implementation experiment does not establish precedent for it.

Callouts qualify the status or purpose of the text they contain.
They use a plain Markdown block quote with a bold label so the qualification is
visible in both source and rendered views:

> **Note**
>
> This sentence shows the rendered editorial-callout form.

The labels have distinct meanings:

* **Open design question** identifies a question for which the reference has
  selected no rule. Code and implementation choices must not silently answer
  it.
* **Provisional rule** states the normative rule to use now while explicitly
  recording that evidence may justify reevaluating it.
* **Evaluation concern** leaves the surrounding rule normative but identifies
  a risk, usability question, or empirical concern that should be tested.
* **Deferred design** marks intentionally unspecified future surface. Current
  implementation behavior does not create precedent for the eventual design.
* **Note** gives enduring, non-normative explanation or rationale for already
  documented behavior.
* **Example** gives an enduring, non-normative illustration of already
  documented behavior.

`Note` and `Example` are ordinary parts of a complete reference, not design
debt to eliminate.
The other four labels make unresolved maturity visible so later work can find
and assess it deliberately.
None of these labels records whether the current compiler implements the
surrounding feature; implementation status belongs in the maintained
capability inventory rather than the normative reference.

How to Read This Reference
--------------------------

This reference is organized into two major parts:

* **Part I: The Lace Language** covers the code language that appears inside code blocks in Lace documents. This is the language that developers write when implementing the logic of a software system.

* **Part II: The Literate Programming Model** covers the structures and conventions that allow Markdown documents to serve as the organizational backbone of a Lace codebase, including how code is embedded, how it is decomposed and reassembled via scraps, and how packages and tests are structured.

These two parts are largely independent and can be read in either order, though readers new to Lace may benefit from starting with the [Introduction](./introduction.md), which provides a high-level overview of both aspects of the system.
The [Language Design Principles](./design-principles.md) explain the programmer-facing goals that guide decisions where the detailed reference is not yet complete.

Contents
--------

### [Introduction](./introduction.md)

A high-level overview of the Lace system: its goals, the relationship between the code language and the literate programming model, and a brief walkthrough of a small example.

### [Language Design Principles](./design-principles.md)

The principles used to evaluate programmer-facing language, library, diagnostic, and tooling choices, with an emphasis on readable meaning and the path of least resistance.

### [Language And Build Environments](./environment.md)

The terminology and dependency contracts that distinguish compiler-trusted
kernel facilities, the prelude, core and platform modules, runtime providers,
environment profiles, and explicit native inputs.

### Part I: The Lace Language

* [Lexical Syntax](./language/lexical-syntax.md) --- Lexemes (tokens and trivia) and the rules for how source text is decomposed into them.

* [Declarations](./language/declarations.md) --- The forms of declaration syntax: functions, types, implement blocks, aliases, constants, imports, and more.

* [Statements](./language/statements.md) --- The forms of statement syntax: variable bindings, control flow, loops, and pattern matching.

* [Expressions](./language/expressions.md) --- The forms of expression syntax: literals, operators, calls, member access, and collection constructors.

* [Patterns](./language/patterns.md) --- The forms of pattern syntax: binding, destructuring, and matching patterns used in variable bindings, loops, match arms, and conditions.

* [Types and Values](./language/types.md) --- What constitutes a value in Lace, the taxonomy of types, generics, optional types, and the key properties of the type system.

* [Foreign Interoperation](./language/foreign-interoperation.md) --- Explicit
  unsafe foreign declarations, target-owned C and POSIX types, Unit/`void`
  normalization, and native-link dependency boundaries.

* [Naming Conventions](./language/naming-conventions.md) --- The standard naming conventions for types, functions, variables, constants, and other declarations in Lace code.

* [Automatic Differentiation](./language/autodiff.md) --- Planned support for first-class automatic differentiation: key language touchpoints and design direction.

### Part II: The Literate Programming Model

* [Documents](./literate/documents.md) --- How Markdown documents are structured and interpreted by the Lace toolset: sections, callouts, code blocks, and metadata.

* [Structured Metadata](./literate/structured-metadata.md) --- The format and conventions for encoding machine-readable data in Markdown: records, arrays, tags, and metadata sections.

* [Scraps](./literate/scraps.md) --- The scrap mechanism for decomposing and reassembling code across a document: references, definitions, name matching, and resolution rules.

* [Packages](./literate/packages.md) --- How Lace discovers and organizes the documents, modules, and build artifacts that make up a package.

* [Testing](./literate/testing.md) --- How testable examples, test cases, and behavior-driven scenarios are authored and discovered within a Lace codebase.
