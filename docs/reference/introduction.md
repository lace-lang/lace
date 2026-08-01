Introduction
============

Lace is a programming system built around two complementary ideas:

* **A literate programming model** in which software is authored as collections of Markdown documents that combine prose---describing the architecture, design, and rationale of a system---with code that implements it.

* **A statically typed code language** designed so that code does what it looks like it does: clear syntax, value semantics by default, and static types that make contracts visible to both humans and AI agents.

These two aspects of Lace are tightly integrated.
The literate programming model provides the organizational structure---packages, modules, documents, and scraps---while the code language provides the computational substance that lives inside code blocks.
Together, they aim to make codebases that are genuinely readable, where the "why" is as accessible as the "what."

The [Lace Project Vision](../vision.md) explains the human-governance value and
empirical research question that motivate this intended programming system.
This reference describes the language and literate model Lace aspires to
provide; it does not claim that the current compiler implements every rule or
that the project's research hypotheses have been demonstrated.

Goals
-----

Lace's design is guided by two complementary goals, in this order:

* **Ensure that Lace codebases are easy---even pleasant---for humans to read, review, and comprehend.** Code should be understandable at a glance. Architecture and design rationale should live alongside the code they describe rather than in disconnected documents that can drift out of sync. A well-written program should help a new contributor understand its domain and behavior with little unreferenced external context.

* **Enable humans and LLM-based agents to write high-quality, functionally correct code.** Static checking is intended to give authors actionable feedback. The literate structure is intended to keep relevant intent and architecture available during development. Straightforward semantics are intended to limit the opportunities for subtle mistakes. Whether the integrated system achieves those outcomes is an empirical question, as the project vision explains.

Both goals push toward the same design principle: *code should do what it looks like it does.*
The [Language Design Principles](./design-principles.md) develop that rule into a decision framework for the language and its programmer-facing environment.

Key Design Choices
------------------

Several high-level choices follow from these goals:

* **Statically typed.** Explicit types make signature contracts visible, and type errors provide early feedback.

* **Delimiter-based syntax.** Curly braces, parentheses, and brackets make structure explicit to parsers, readers, and code-generating agents. The intended standard formatter keeps visual layout consistent with that syntactic structure.

* **Value semantics by default.** All fundamental types---strings, arrays, dictionaries, and user-defined structures---are value types. Aliasing of mutable state is a common source of bugs that is difficult for both humans and agents to reason about when reading code.

* **Procedural.** Lace uses a procedural core so ordered actions and control flow can be presented directly.

* **Memory-safe by default.** Lace does not allow developers to easily write code with memory safety issues.

* **Avoids undefined behavior.** Operations that would be undefined behavior in some languages trap or panic in Lace.

* **Simplicity over absolute performance.** Lace supports ahead-of-time compilation to native code, but prioritizes developer productivity and code clarity over squeezing out every last cycle. We aim for performance somewhere in the range between C#/Swift and C/Rust.

A Brief Example
---------------

When using Lace, software is authored as *documents*---Markdown files with a `.lace.md` extension.
Lace documents contain prose interleaved with code blocks, but for this brief example we show just the code to introduce basic language syntax:

```
func greeting(for name: String) -> String
{
    return "Hello, \(name)!"
}

func main()
{
    let message = greeting(for: "World")
    print(message)
}
```

Even in this small example, several Lace conventions are visible:

* Functions are declared with `func`. A function that computes and returns a value is typically named with a noun phrase describing what it returns (`greeting`), while a procedure that performs an action is named as an imperative verb.
* Parameters may have explicit labels (`for`) that make call sites read naturally: `greeting(for: "World")`. Labels are most useful when they clarify the role of an argument---often as prepositions like `for`, `from`, or `with`.
* `let` introduces an immutable binding.
* String interpolation uses `\(...)` syntax.

In a full Lace document, this code would appear inside fenced code blocks, surrounded by prose explaining what the code does and why.
Parts of the code could be decomposed using *scraps*---named placeholders that allow a function body, a type's fields, or a set of match arms to be defined in a later section of the document, or even in a separate document within the same package.

What This Reference Covers
---------------------------

The remainder of this reference is divided into two parts:

**Part I: The Lace Language** covers the syntax and semantics of the code that goes inside code blocks:

* [Lexical Syntax](./language/lexical-syntax.md) describes how source text is broken into tokens.
* [Declarations](./language/declarations.md) describes the forms for defining functions, types, and other named entities.
* [Statements](./language/statements.md) describes the control flow and binding constructs used inside function bodies.
* [Expressions](./language/expressions.md) describes the forms for computing values.
* [Types and Values](./language/types.md) describes what constitutes a value in Lace, the type system, and the kinds of types available.

**Part II: The Literate Programming Model** covers the structures that organize a Lace codebase:

* [Documents](./literate/documents.md) describes how Lace documents are structured and interpreted by the Lace toolset.
* [Scraps](./literate/scraps.md) describes the mechanism for decomposing code across a document.
* [Packages](./literate/packages.md) describes how packages, modules, and build artifacts are discovered and organized.
* [Testing](./literate/testing.md) describes how tests, examples, and scenarios are authored.
