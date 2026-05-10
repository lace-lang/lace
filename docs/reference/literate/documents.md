Documents
=========

Lace codebases are authored as collections of *documents*---Markdown files that combine prose and code.
This chapter describes how Lace documents are structured and interpreted by the Lace toolset: how they are recognized, how their content is organized into a hierarchy of sections, and how code blocks and other structured elements are identified.

Lace Markdown
-------------

The Markdown dialect used by Lace is called *Lace Markdown*.
Rather than defining many custom extensions, Lace Markdown is largely a set of conventions for ascribing additional meaning to constructs that are valid in ordinary Markdown.

Lace Markdown does not define its own syntax extensions to Markdown.
It supports the following commonly available extensions:

* Fenced code blocks, as defined by CommonMark
* Tables, as defined by GitHub Flavored Markdown

### File Names

The standard extension for Lace Markdown documents is `.lace.md`.

Sections
--------

A Lace Markdown document represents a hierarchy of **sections**, inferred from Markdown headings.

An **ordinary section** consists of:

* A level-N Markdown heading
* Zero or more content blocks (paragraphs, code blocks, lists, etc.---anything that is not a heading)
* Zero or more child sections whose heading levels are strictly greater than N

A **document** is the top-level section.
It consists of:

* An optional leading heading (at any level)
* Zero or more content blocks
* Zero or more child sections (at any level)

If a document starts with a heading, that heading is effectively treated as a "level-0" heading regardless of its actual Markdown level.

A **section** is either an ordinary section or a document.
Every section has zero or more content blocks and zero or more child sections.

### Heading Level Normalization

Once a document has been organized into a hierarchy of sections, the actual numeric heading levels of the Markdown source are no longer significant---only the hierarchical nesting matters.
The Lace toolset may normalize headings to use the highest levels possible (level-1 for the document heading, level-2 for its immediate children, etc.).

> Note:
>
> Block quotes are always content blocks, even if they contain headings.

Callouts
--------

Lace repurposes the block-quote syntax of Markdown to represent **callouts**.
A callout is a block quote whose content is parsed as if it were an independent Lace document (with its own section hierarchy, code blocks, etc.).

### Callout Types

If the first block in a callout (heading or paragraph) has textual content in the form `TYPE: REST`, where `TYPE` contains no colons or line breaks, then `TYPE` determines the **type** of the callout and `REST` (if non-empty) determines its **title**.

Leading and trailing whitespace is stripped from `TYPE`, internal whitespace is normalized, and callout types are compared case-insensitively (for ASCII characters).

### Standard Callout Types

The following callout types are defined by the Lace programming model:

* **Example** --- defines a testable example
* **Test** --- defines a test case
* **Scenario** --- defines a scenario for behavior-driven development
* **Table** --- introduces a data table that can be referenced by title

These types are described in more detail in the [Testing](./testing.md) chapter.

Applications may define additional callout types.

### Untyped Callouts

A callout without a recognized type is treated as purely informative.
The Lace toolset will not attempt to semantically interpret its content.
Untyped callouts can be used to "escape" code blocks or other content that would otherwise be treated as part of the implementation.

Structured Metadata
-------------------

A section may include **structured metadata**: machine-readable data encoded in a bullet list immediately following the section heading.
Metadata uses conventions such as `**Key**: Value` records and `(tag)` annotations to mark content that the Lace toolset interprets.

The format and conventions for structured metadata are defined in the [Structured Metadata](./structured-metadata.md) chapter.

Code Blocks
-----------

Markdown code blocks (fenced or indented) are the mechanism by which code enters a Lace document.

A code block is a **Lace code block** if either:

* It is a fenced code block whose info string specifies `lace` as the language.
* It has no info string (whether fenced or indented).

Lace code blocks are treated as part of the implementation and are processed for [scrap](./scraps.md) definitions and references.

All other code blocks (e.g., those with info strings like `mermaid`, `json`, or `text`) are ignored by the Lace toolset unless otherwise specified.

Relationship to Other Documents
--------------------------------

Documents in a Lace codebase do not exist in isolation.
Each document may declare relationships to other documents: **parts** that help define the same module, **child modules** that introduce new entries in the module namespace, and a **parent** link back to the document that contains it.

These relationships, together with the module and build artifact hierarchy, determine how scrap definitions resolve across documents and how visibility is controlled.

The details of how documents are organized into modules and packages are covered in the [Packages](./packages.md) chapter.
The rules for scrap resolution across documents are covered in the [Scraps](./scraps.md) chapter.
