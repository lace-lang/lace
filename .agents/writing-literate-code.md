# Writing Good Literate-Style Codebases

This document describes how to write **semi-literate** code, which takes inspiration from literate programming (LP) and applies it to conventional languages.

We assume that the reader is following the conventions in [writing-good-code.md](./writing-good-code.md).
In particular, we assume familiarity with the *core loop* defined by those conventions, and how it guides clear hierarchical decomposition of code.

## Introduction

Think of the codebase as teaching material, akin to a good textbook or technical paper.
The goal is to teach the reader both about the domain that the software system applies to, and about the architecture and implementation of the system.
A fresh contributor on the project, with the experience level of a recent college graduate in CS, should be able to get up to speed simply by reading the codebase itself, along with any background material it links/references.
All of the "institutional knowledge" should be present in the files that get checked into source control.

Think of each source file as a chapter of a technical book.
It must cover a single well-defined topic by presenting a clear decomposition of the topic into sub-topics, and of those sub-topics into sub-sub-topics and so on.
In our case, the topics and the decomposition are exactly what we get by following the core loop.

A proper semi-literate code file then amounts to the following:

- Use the core loop to recursively/hierarchically decompose the description of the problem, challenges, and solution approach until you bottom out at actual code.

- Pick the right order of elaboration to use when presenting that decomposition: e.g., when to describe things in a top-down vs. bottom-up order.
  The order of declarations in the source file should follow that reading order whenever the language and tools allow it.

Code that was written using the core loop and the principles for writing good code will already be close to the semi-literate style.
The conventions described in this document are thus intended to support and reinforce those practices, rather than compete with them.

## The Short Version

- Write all implementation comments using Markdown syntax, while following the core loop to drive hierarchical decomposition.

- Imagine treating each source file as if it is also a Markdown document, where the implementation comments are the Markdown content, and the existing code is wrapped in code blocks.
  The hierarchy of sections in this imagined document should be driven by the hierarchical decomposition decisions made with the core loop.

- When a section states that a problem decomposes into a small number of sub-problems, make the next level down reflect that decomposition whenever possible.
  In a crate or package, those sub-problems should normally become child modules, source files, or clearly named declaration groups.
  In a function, they should normally become the next helper calls or statement groups.

- Order declarations by the logical order of elaboration that makes the best document.
  Use top-down order when the reader should see the service or algorithm before the supporting types and helpers.
  Use bottom-up order when the reader needs the representation or vocabulary before the operation can make sense.

- Ensure that the resulting document provides a good reading experience, and fully explains the software architecture and implementation.

- Think of your ideal audience as somebody who is trying to implement a comparable system of their own, and who is looking to understand our architecture and approach, in order to inform their own decisions.
  Focus on sharing the things that would matter most to somebody building their own system.

Note that client documentation, such as documentation comments and docstrings, should be thought of as code rather than prose, for the purposes of writing a literate-style codebase.

Do not start a literate cleanup by adding headings to the current file shape.
Start by writing the core-loop sketch for the unit: the problem it owns, the
challenges that make the problem non-trivial, and the approach that decomposes
the work. Headings, comments, declaration order, and helper boundaries should
fall out of that sketch.

## Reflect Decomposition Downward

Semi-literate structure is recursive.
When a parent section explains an approach by decomposing a problem into named sub-problems, a reader should usually see those same sub-problems become the immediate child structure below it.
A crate-level decomposition should lead to modules or files with matching responsibilities.
A file-level decomposition should lead to sections, declaration groups, and helper boundaries with matching responsibilities.
A function-level decomposition should lead to helper calls, statement groups, and local variables with matching responsibilities.

For example, if a backend chapter says code generation has two stages - translating LIR into LLVM IR, then materializing an artifact from that LLVM IR - the next structural level should make those two stages easy to find.
Files, modules, or sections named around generic implementation furniture such as "facade", "emission", "helpers", or "utilities" are a warning sign unless the prose has established those as real domain concepts.

Cross-cutting material such as dependencies, error handling, feature gates, and tests may still need sections.
Those sections should not replace the main decomposition.
They should either appear where they support one of the named sub-problems, or be introduced explicitly as cross-cutting constraints that affect the whole unit.

When the next level down cannot reflect the stated decomposition, treat that as design feedback rather than as a documentation inconvenience.
Reconsider whether the decomposition is wrong, whether the code needs different modules or helper boundaries, or whether an implementation constraint needs to be named as part of the approach.

## Declaration Order Is Presentation

The order of declarations is part of the semi-literate presentation.
Choose declaration order by asking what sequence of ideas best teaches the unit.
Sometimes that sequence is top-down: show the main operation first, then define the request types, representations, and helpers that the operation names.
Sometimes that sequence is bottom-up: establish a data representation or domain vocabulary first, then show the operations that depend on it.
Both orders are valid when they follow from the core-loop decomposition.

Do not let generic language or ecosystem habits override the reading flow.
For example, a Rust module does not need to define an enum before a function whose signature mentions that enum, so "types before functions" is only a convention there, not a reason to damage a clearer top-down explanation.
Likewise, a compiler pass may be more teachable when the phase entry point appears before the private state object and helper routines it uses.

Language conventions around declaration ordering take precedence only when the actual tools in use will diagnose the alternative order and the relevant rule cannot reasonably be disabled.
This includes compiler errors, required macro expansion order, linters configured as hard errors, type checkers for dynamic languages, code generators, documentation tools, or other project tooling.
When a tool restriction forces an order that is worse for the reading flow, name that constraint in the source prose and recover the logical order as much as possible through headings, wrapper functions, or smaller modules.

## Units: Packages, Modules, Source Files, etc.

Every unit (package, module, etc.) should have a corresponding file where its architectural description and decomposition is documented.
If the language prescribes such a file (e.g., every Python package has an `__init__.py`) then use that.
Otherwise, introduce a suitable file (you may use a plain Markdown file if there is no alternative).

The implementation documentation for a unit should appear at the top of the source file, preceded only by any boilerplate (copyright notices, etc.) and any unit-level client documentation (e.g., a module-level docstring).
In keeping with the core loop, the implementation documentation for a unit should:

- describe the purpose/responsibility of that unit (what problem or concern is it responsible for)

- if a reader might not come in with a full understanding of the problem at hand, provide a background section that includes references to external documentation/resources to help orient the reader in the problem domain

- describe any key challenges, constraints, or goals that have been imposed on the architecture and implementation of the unit

- describe the high-level approach, insight, or strategy that is used for decomposing the problem, and which motivates all of the sub-sections and/or sub-units.

The aggregated implementation comments for a typical source file might comprise sections like:

- `# <Title>`
- `## Background`
- `## Architecture` (or `Approach`, etc.)
- `## Dependencies`
- For each sub-part of the decomposition:
  - `## <Sub-Part Title>`
    ...
- As needed, for cross-cutting concerns:
  - `## Error Handling` (policy and supporting code)
  - `## Tests`

Good titles focus on the subject at hand, which is usually either a task (e.g., "Parsing" or "Representing Bindings") or a concrete thing like a data structure or subsystem (e.g., "The Abstract Syntax Tree (AST)" or "The Command-Line Interface (CLI)").

Good titles do not merely refer to entities in the code (e.g., "the `Lexeme` type" is a bad title, while "Lexemes" would be a fine title for the same section).
Titles that refer to code entities are a smell, because they imply that the core loop was not followed.
Titles should follow from the natural-language problem decomposition of the core loop, and not from the code that is the end product of decomposition.

## Subroutines

Every subroutine that gets declared should be a natural consequence of a problem decomposition made using the core loop, and documented in prose outside the subroutine itself.

If the problem a subroutine solves is so simple that it doesn't require any decomposition, and can be represented as a single, simple, and completely obvious line or two of code, then no comments are needed within its body.

All other subroutines should have comments in their body that walk the reader through how the solution works, by following the hierarchical structure of the core loop.
For each statement that appears in code, a reader should understand, from the prose that precedes it, *why* that statement is being used, how that statement fits into the overall solution strategy, and what the responsibility of the statement is, that will guide its further decomposition into sub-statements (if needed).

The comments should be collateral from the thought process of the core loop; they show the *reasoning* that led to the code being what it is.
This is not a matter of saying everything twice and merely having comments that re-state what the next line of code does.

Whenever control flow is not strictly structured (that is, whenever there is something like a conditional `break`, `continue`, `throw`/`raise`, or `return`), the preceding prose should leave a reader with no doubts about whether the branch (and its condition) are fully justified in context.

## Guidelines

### Reader Effect

Before writing each paragraph, state the effect it is intended to have on the reader; what is the point?
Do the same before each sentence as well.
After writing a paragraph, read it with the perspective of a skeptical domain expert and remove any sentence or phrase that is vague, clunky, or less precise than the surrounding code/prose.

Good technical writing is direct, prosaic, and feels obvious to the reader.
Making something feel obvious requires that there is no implicit context being introduced out of nowhere.
The start of a sentence, paragraph, section, or document should be something that can be understood without any more context than the text that precedes it.
When a section or sentence must depend on outside context, make that dependency explicit with a reference to the external material, earlier section, or relevant surrounding code.

### Use Present Tense

Prefer highly concrete, present-tense explanations and descriptions in all cases.
Describe what a given subsystem *does* as matter-of-factly as is possible, while still being accurate.
Avoid historical framing (don't tell the reader how the implementation got here; just describe where "here" is).
Heavily scrutinize forward-looking framing (e.g., content like "this will enable us to ..." or "once the ... is complete, ..." is a red flag; focus on the here and now).

Prefer statements about present responsibilities and behavior:

- "The code generator translates LIR functions into LLVM IR and asks LLVM to
  emit host object code."
- "The semantic checker produces HIR whose expressions all carry resolved
  semantic types."
- "The parser preserves source spans so diagnostics can point back to the
  user's document."

## Substance Before Structure

Source prose should teach the problem domain and the solution strategy, and not focus on the particular declarations/statements/etc. that make up the code.
A chapter is not improved by saying what types, functions, etc. it provides, or how they are organized; it is improved by explaining the problem at hand and the solution strategy being taken.

Prefer active, concrete verbs that name what a subsystem or subroutine *does*:

- "The dispatcher receives messages from the session and routes each one to the
  responsible handler."
- "The optimizer rewrites an LIR module in place to produce a more efficient
  module with the same observable behavior."
- "The backend translates LIR instructions into LLVM instructions, verifies the
  resulting LLVM module, and emits the requested artifact."

Avoid noun piles and vague ownership language:

- Do not use a long sentence whose only real verb is "owns," "handles,"
  "provides," or "manages" followed by a grab-bag list.
- Do not substitute structural phrases such as "public facade," "feature
  availability," "module boundary," or "tests section" for the services and
  concepts a reader actually needs to understand.
- Do not introduce a flat table of contents unless the table of contents teaches
  a conceptual progression. A list of where declarations live is not a
  narrative arc.

If prose collapses into a list of abstract nouns, rewrite it around the concrete
data flow: what comes in, what happens to it, what comes out, and why that path
is the right one.

## Line Breaks In Markup Text

When writing prose text in Markdown (or HTML, LaTeX, or any other markup formats where line breaks within a paragraph of markup are treated like ordinary horizontal space in the logical content), break lines at logical boundaries rather than an arbitrary column limit.
By default, break at the end of each sentence.
For long sentences with many clauses, it is suitable to break between clauses after a `:`, `;`, or `,`.

When Markdown or other markup appears inside of a code file (as comments, docstrings, etc.), the conventions for the code language take precedence, and inserting line breaks based on a column limit is appropriate.

## Prose-Driven Refactoring

Literate cleanup is refactoring work, not comment churn. During a cleanup pass,
expect the prose to pressure the code.

When the narrative feels clumsy, consider whether the code needs:

- More precise names for phases, representations, and intermediate values.
- A different declaration order so concepts are introduced before use.
- Smaller helpers that expose the algorithm's conceptual steps.
- A clearer API boundary between compiler phases.
- A representation that states invariants directly rather than through
  convention.
- Tests that describe intended behavior instead of freezing incidental dumps.

Do not accept a cleanup pass that only wraps the existing flow in perfunctory
paragraphs. The pass succeeds when the file becomes easier to learn from and the
code becomes easier to justify.

## Common Agent Failure Modes

Agents often fail at semi-literate code by imitating the visible shape of good
source without doing the design work that makes the shape meaningful.
Headings, comments, and docstrings are not the goal.
They are evidence that the code has been decomposed around a clear compiler
problem.

Use this section as a review checklist for agent-authored changes.

### Structure Theater

Failure mode: the file gains headings such as `Dependencies`, `Helpers`,
`Public API`, or `Tests`, but those headings describe declaration furniture
rather than the compiler problem.

Review question: if the code were removed and only the comments remained, would
the document teach a real decomposition of the task?

Fix: rewrite the top-level prose around inputs, outputs, invariants,
constraints, and the chosen approach.
Then change module boundaries, declaration order, and helper names to match that
decomposition.

### Table-of-Contents Prose

Failure mode: the prose says where things are located instead of explaining what
the system does.

Bad:

> The first section defines the request type. The next section contains helper
> functions for emission.

Better:

> Artifact materialization receives a verified LLVM module and turns it into the
> concrete representation requested by the backend client.
> Textual LLVM IR can be printed directly.
> Object code first binds the module to a target machine because object bytes
> depend on the target triple and data layout.

Fix: replace location summaries with data flow and design rationale.

### Noun-Pile Architecture

Failure mode: a sentence names many abstract concerns but no concrete action.

Bad:

> This module handles target artifact formats, target boundaries, feature
> availability, and emission helpers.

Better:

> The backend separates the artifact format from the compilation target.
> The format decides what kind of artifact the caller wants; the target decides
> which machine environment object code is generated for.

Fix: prefer concrete verbs: consumes, produces, checks, lowers, resolves,
materializes, verifies, records, preserves, rejects.

### Comments That Excuse Bad Code

Failure mode: the prose explains around awkward control flow, vague names, or
mixed responsibilities instead of forcing the code to improve.

Review question: did the comment make the code easier to justify, or did it
merely describe why the code is unpleasant?

Fix: treat awkward prose as design feedback.
Rename the concept, split the helper, change the representation, or move code to
a better module before adding more explanation.

### Premature Implementation Gravity

Failure mode: the agent starts from the existing code shape and wraps it in
semi-literate prose, even when the prose implies a different decomposition.

Fix: before editing, write the problem/challenges/approach sketch at the scale
of the change.
During review, check whether the final code follows that sketch.
If not, either revise the design honestly or reshape the code.

### API Shaped By Convenience

Failure mode: public types expose whatever was easiest for the implementation to
pass around.

Review question: does the API model the client's decision, or an internal
shortcut?

Fix: name the client-visible concepts first.
For example, if callers choose both a target and an artifact format, represent
those as separate concepts unless the language design says they are inseparable.

### Vague "Support" Claims

Failure mode: the prose says the compiler "supports," "handles," or "manages"
something without stating the precise behavior.

Fix: state the operation and its limits.
Say what input is accepted, what output is produced, which cases are rejected,
and whether a failure is a user-language diagnostic, a target capability error,
or an internal compiler invariant.

### Stale Or Decorative Design Evidence

Failure mode: the plan, comments, and code disagree, or the design evidence only
records process rather than teaching future readers.

Fix: keep evidence close to the code when it explains the final design.
Delete or revise stale prose.
A reader should not have to reverse-engineer which comments are still true.

### Agent Exit Check

Before marking any non-trivial code increment ready for review, answer these
questions for its staged review surface:

- What compiler problem does each touched file now own?
- What representation does it consume, produce, or preserve?
- What constraints make the problem non-trivial?
- Which names in the code correspond to terms defined in the prose?
- Which comments caused code structure to change?
- Which remaining awkward comments identify real deferred work?
- What test or build step confirms that the refactor preserved behavior?

If these answers are weak, the change is not finished.
The next step is not more prose.
The next step is better decomposition.

The failure modes in this guide are rejection conditions when they occur inside
the review surface. Passing tests does not make premature implementation
gravity, convenience-shaped APIs, stale prose, or structure theater acceptable.
Untouched legacy code outside that surface remains separate work.

## Increment Shape

Prefer one coherent file, module, or subsystem at a time. A good increment
should leave the touched area in a noticeably more teachable state without
spreading broad mechanical edits across the tree.

Before editing, sketch the intended reading order and the design questions the
file should answer. After editing, review the result by reading the prose and
code together. If the prose says something the code does not support, fix the
code or revise the claim.

## Quality Bar

Use books such as *Physically Based Rendering* and *Crafting Interpreters* as
practical references for the tone and density of explanation. Lace source should
feel precise, technically honest, and worth reading.

The test is simple: a capable reader should not feel that the source is mumbling
through its design choices. The source should teach the compiler as it builds
it.

## Guidance From the Human Architect

- A good lens to apply when considering the quality of a given file as a document/chapter is: imagine you turned a given code file into a Markdown document by stripping the leading `//` from all non-documentation comment lines (and un-indenting them), while wrapping all the remaining lines (code and documentation comments) as Markdown code blocks. For example, given a code file like:

  ```rust
  // # The Frobulator
  //
  // The *frobulator* is the part of the compiler that...
  //
  // ## Frobulating Code
  //
  // The most important service that the frobulator provides
  // is the ability to frobulate a piece of code:

  pub fun frobulate(code: Code)
  {
    // Frobulation of `code` comprises the following major steps:
    //
    // - Determine the gyration depth of the code
    // - ...
  }
  ```

  we can imagine it as being comparable to Markdown like:

  > # The Frobulator
  >
  > The *frobulator* is the part of the compiler that...
  >
  > ## Frobulating Code
  >
  > The most important service that the frobulator provides
  > is the ability to frobulate a piece of code:
  >
  > ```rust
  > pub fun frobulate(code: Code)
  > {
  > ```
  >
  > Frobulation of `code` comprises the following major steps:
  >
  > - Determine the gyration depth of the code
  > - ...
  >
  > ```rust
  > }
  > ```

  In this contrived example, the result of the transformation reads fairly well,
  with the main unsightliness stemming from the need to split the `{` and `}` for `frobulate()` across distinct code blocks (a largely unavoidable problem, for an approach that is only semi-literate instead of fully literate).

  If a file would not read well with the relationship between prose and code inverted like this, then that is a sign it is poorly written.


- Consider the terminology that makes the most sense for clearly and precisely describing the concepts and behavior in the codebase; these should be the terms you use in both prose and code.
  A mismatch in terminology between prose and code is a "smell."

  If following these guidelines would result in ambiguous or overloaded names in the code, then that is a strong indication that the prose needs to be using more precise terminology.
  Note that it is okay if prose sometimes uses a shorter term when the full details are clear from context (e.g., "instruction" instead of "LIR instruction", in contexts where the intent is clear); this is not the same as ambiguity.

- While narrative flow is important, recognize that readers of the code may drop into a file at nearly any point, in the process of debugging, navigating to search results, etc.
  Avoid heavy use of linking words/phrases across section boundaries, even when they might be desirable for a printed book.
  Be mindful when prose depends on concepts/terminology or background material that only appeared much earlier in the file, and consider adding an explicit reference back in cases where it might help (e.g., "as discussed in the 'Background' section earlier in this file, we frame the serialization problem as...").

## Fussy Source Languages

Our goal is to write code in existing languages that feels like reading a good technical book, where the author leads us carefully through a train of thought such that the system's design and implementation seem almost obvious.
The fly in the ointment is that most source languages are **fussy** in ways that force our hand.

Languages often impose structural rules (or conventions so established as to be de facto rules) about the way code may and may not be ordered.
Imports may need to come at the start of the file.
It may be impossible to separate the declaration and implementation of a function.
A function's declaration may need to appear before its call sites.

When the realities of a fussy source language impose an order or organization on code that leads to less-than-ideal presentation, accept it as a compromise dictated by semi-literate rather than truly literate languages, and find ways to craft a flow that works within the ordering constraints.

As a notable case, many languages expect `import`/`use`/include constructs to appear at the top of a file, either by rule or by convention.
In these languages, treat this material as a "Dependencies" section and take the opportunity to clearly state how the code at hand depends on other modules/subsystems in the project, third-party libraries, and code provided by the language environment itself.
