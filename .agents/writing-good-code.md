# Crafting a High-Quality Codebase

Use these conventions when authoring, modifying, or reviewing code files.
These conventions apply to all code in the Lace repository.

## Introduction

The conventions described here favor code that is explicit and clear, such that code that is correct *looks* correct.
The conventions focus on the experience of future contributors/maintainers of the project.
In order to provide a good onboarding experience, code should be:

- *pedagogical*: teach the reader about the domain and the system architecture

- *self-explanatory*: contextualize code and architecture decisions in terms of the problem domain, and ensure that it is clear *why* the code is correct and suitable

- *a joy to read*: remove friction and cognitive dissonance until every line of code/comment feels like a natural consequence of those before/around it

### Companion Documents

All code in the Lace codebase must also follow
[`writing-literate-code.md`](./writing-literate-code.md).
Agents should review their changes against the common failure modes in that
document before treating a literate cleanup as complete.

When working on any part of the compilation pipeline, including implementation,
design, tests, and diagnostics, you must also follow
[`writing-good-compiler-code.md`](./writing-good-compiler-code.md).

Active work should also consult [`plans/current.md`](./plans/current.md) and the
plan documents linked from it.

## Minimum Required Behavior

For any non-trivial code change, do not treat these conventions as background
advice. Leave evidence that you used them.

- Establish the key terminology before choosing names or APIs.
- Write a short problem/challenges/approach sketch in your work notes, plan, or
  source prose before implementing.
- Decompose the approach into a small number of sub-problems, ideally 2-4.
- Let that decomposition determine modules, types, helper functions, local
  variables, declaration order, comments, and tests.
- Review the finished change for mismatches between the prose, names, and code.

If the sketch is vague, the decomposition has too many unrelated parts, or the
code cannot be made to read like the sketch, treat that as design feedback. Fix
the structure before adding more implementation.

## Respect User-Provided Source Text

Treat any fragments of prose or code provided in user prompts as source text, not as inspiration.
Preserve sentence ordering, wording/naming, and rhetorical structure unless there are concrete facts that require making changes.
If you think a change is required, or that the user made a mistake, state it and get confirmation before editing.

Start from the assumption that Tess wrote or framed the prompt-provided material on purpose.
The details of how Tess frames a point, chooses punctuation, orders concepts, or names a thing may be significant even when the significance is not immediately obvious.
Tess can make mistakes, but agents should assume there is method to the madness until they can identify a concrete reason otherwise.

## Establish Consistent Terminology

Establish strong terminology with clear definitions, and then apply that terminology consistently throughout the repository.
Frame the work as authoring a clear *specification* for the system, to be read by an expert in the problem domain.

Good software architecture starts with choosing terms to use and giving them explicit and precise definitions.
For example: "**lexing** is the process of partitioning a source string into a sequence of lexemes".
Note that terms can be nouns, verbs, adjectives, etc. - whatever is relevant to the problem being solved.

Whenever possible, terminology should be rooted in the problem domain (for the Lace codebase that is compilers, languages, etc.), and should adopt existing terms of art when possible.
A guiding principle is that somebody who is a domain expert, but not familiar with the specific codebase (or the language it is authored in), should still be able to understand the description of most data types and functions in the system.

As in a technical book or paper, each term used in the codebase should have a single canonical point where its definition is established (in a codebase, this should be in a comment block, or a stand-alone document).
All other uses of that term throughout the codebase (whether in type/function names, implementation comments, documentation / documentation comments, tests, etc.) should be consistent with the given definition.

By convention, terms used in this codebase should be defined in a prose sentence where the term appears in `**...**`-style strong emphasis.
Use sites of a term use ordinary text; referencing or linking back to the definition site is optional.

When naming an entity in code (a type, function, variable, etc.), the name should use the established terminology in a way that is accurate.
Scrutinize cases where an entity in code has similar meaning to an established term, but is not a precise match.
Should the definition of the term be revisited, or should the architecture of the code change to better model the domain?
Which choice will lead to a cleaner and more understandable codebase?

## The Core Loop

When faced with a coding task, whether it is writing a single function or an entire subsystem, ask yourself the following questions:

- **problem**: What is the problem or task at hand? State it in terms of the domain. For example: "we need a subsystem for parsing source files into ASTs" or "we need to check whether or not this declaration is valid".

- **challenges**: What are the key challenges, constraints, goals or requirements?
  These may relate to the problem domain (e.g., "checking for infinite loops is undecidable, in general") or to constraints that come from the solution domain (e.g., "Rust makes the obvious approach difficult because...").

- **approach**: What is the solution strategy, approach, decomposition, or architecture we choose to use?
  What are the insights or trade-offs involved in that choice?
  What alternatives did we (or should we) consider?
  What gives us confidence that this strategy is correct?
  What are the sub-parts of sub-steps that come with the chosen approach?

Always answer the above questions in natural-language prose first, before diving down to the level of code.
The phrasing and terminology used in your answers will then guide the shape of your code.

Write comments and code that are sufficient to lead a reader along so that the answers to the above questions are clear to them (perhaps even feeling obvious).
Once you have clarified the problem/challenges/approach at the current granularity, drill down and apply the same process to each sub-part/sub-step that was identified for your approach.

If you run into problems following this process, or see a bug in the code, work your way up through the hierarchy of decisions made and identify where we failed in applying the process.
Did we misunderstand the problem/task?
Did we fail to identify a key challenge or constraint?
Did we pick the wrong approach, in retrospect?
Does the code that was written actually follow the approach that the comments claim?

### Example

Here is an example of an internal thought process for the above groups of questions:

- **problem**: "We need a system for converting structured data files between formats (JSON, YAML, TOML, etc.)."

- **challenge**: "Simply writing a different conversion function between every pair of formats would require O(N^2) code in the number of supported formats."

- **approach**: "We use a format-agnostic intermediate representation (IR) as a bottleneck between the format-specific readers and writers."

Once that process is complete, writing a suitable comment to help the reader along is largely straightforward. For example:

```python
# convert_data_file.py
"""
A library and command-line utility for converting structured data files between various formats (currently: JSON, YAML, and TOML).
"""

# Our approach uses a custom intermediate representation (IR) to decouple the input and output formats being converted.
# When using an IR, conversion amounts to:
#
# - Read the input file into IR in memory
# - Write the IR to the output file
#
# This flow is embodied in the function `convert_file`:

def convert_file(input_file_path: str, output_file_path: str) -> None:
  ...
```

When reading the output code file, the architecture of the system is manifestly obvious, and a reader can probably predict the next concerns that will be presented (e.g., the design of the IR, utilities for reading and writing files, and then implementations of specific formats).
The code above uses terms like "convert" and "IR" consistently between code, comments, and documentation (the docstring).
The code also introduces the term "format," and we would expect it to subsequently use that term consistently.

### Separation of Concerns

If you are following the core loop and find it difficult to state a clear and singular problem being solved, that is a strong indication that proper separation of concerns is not being achieved.

The core loop should take a clear and well-stated problem and turn it into a number of clear and well-stated sub-problems.
When you run into a problem statement that is not clear and unambiguous, work up through the conceptual hierarchy and identify where there was a failure to define a clean and clear decomposition.

Hierarchical decomposition applies across all kinds of code:

- A procedure should decompose its high-level goal into a sequence of steps.
  Each step should decompose into sub-steps until we are left with something that can be solved with a handful (1-5) of simple lines of code.

- A pure function should decompose the problem of computing its result value into a number of sub-computations.
  Each sub-computation should decompose into its own sub-sub-computations, until we are left with simple expressions that can be bound to a local variable.

- A unit (module, package, crate, etc.) that is responsible for providing a clearly-defined service should decompose into one or both of:

  - a set of sub-units with a clear DAG of dependencies between them, with each sub-unit providing a clearly-defined subset of the service the parent is responsible for, or a service that is required by one or more of its siblings

  - a set of types, operations, etc. that each have a clear and singular responsibility

- A data type that represents or encodes a single concept should decompose into one or both of:

  - A set of fields/slots/etc. that define the intrinsic properties of the concept, each with a clear purpose/role

  - A set of cases (enum cases, subclasses, etc.) that define all possible variations of the concept that are to be modeled/supported, each with a clear definition/purpose

  Cases or properties often require additional data types, which should each have a clear and singular concept they represent.

In each case, the core loop applies, and you should begin by describing the problem/challenges/approach, and the resulting decomposition, in plain natural language first, and only concern yourself with turning the decomposition into code once it can be stated with crisp, clear, and precise natural language.

Good decomposition of a problem should result in a *small* number of sub-problems.
Decomposition into 2-4 parts is the sweet spot.
Anything over 5 parts is a potential code smell and deserves scrutiny.

## Client Documentation

**Client Documentation** means all material that is facing toward the client/customer/user of a system or piece of code, including standalone documentation files, as well as documentation comments and docstrings.

Documentation comments / docstrings must appear on every new or materially
changed unit of code (meaning a module, crate, package, etc.), and every new or
materially changed code entity (type, function, etc.) that is part of the
outward-facing API of a unit.
Even if the client of a unit is other code within the same project/package, it
must still document its client-facing API.

Client documentation should always be written for the client/user of a piece of code, rather than the implementers/maintainers of that code.
Client documentation should not leak implementation concerns, details, or history.
Client documentation should be focused on the service(s) that a piece of code provides, and its behavioral contract.

Client documentation should aspire toward matter-of-fact statements that are phrased primarily in terms of the problem domain:

- Good: "lex a source file into a sequence of lexemes"
- Bad: "appends `Lexeme`s to the `output` vector until EOF"

## Architecture/Implementation Documentation

**Architecture Documentation** means all of the implementation comments and stand-alone documents that are targeted at the implementers/maintainers of a piece of code.
**Implementation comments** are all comments that are not documentation comments or pro forma things like boilerplate copyright headers.

Every new source file and every existing source section in the staged review
surface must have sufficient, and sufficiently *good*, implementation comments.

Every new source file, and every source file whose responsibility or
decomposition materially changes, must begin with at least one block comment
that sets up the problem/challenges/approach being addressed in the file,
following the core loop.
When an increment makes a local change to a legacy file, it must add or repair
the surrounding narrative needed to understand the changed responsibility
without requiring an unrelated rewrite of the whole file.
The remaining content of the file should use additional implementation comments corresponding to the recursive/hierarchical use of the core loop to further decompose the file's responsibilities.

The body of a non-trivial subroutine must make its conceptual flow legible
through decomposition, precise names, and implementation comments that explain
non-obvious phases, constraints, and rationale.
Very small subroutines can rely on clear names and obvious code instead.

Implementation comments should focus on statements that relate to the questions of the core loop, and focus on the problem domain rather than the details of the code or language constructs being used to solve it.
A reader should be able to understand how the problem is being decomposed and solved even if every single line of code were deleted, leaving only the comments.

## Names

The names of types, functions, modules, etc. should all be clear and consistent with the terminology established project-wide.

Reading the name of a construct as natural language should give a clear idea of what the construct is, does, or represents, and the idea a reader gets this way should be accurate/correct.
If reading the name of a construct doesn't tell the whole story, then that name is bad.
As much as possible, favor names that result in code reading cleanly as natural-language English, with clear meaning.

As an example, the name `get_target_machine_for_host` is good for a function: it is easy for a reader to infer that it *gets the target machine for the host*.
They might still be left confused what a "target machine" is, for example, but the function name itself is clear and unambiguous even without a reader knowing those details.
In contrast, a name like `host_target_machine` would be bad for the same functionality, because it is entirely unclear to a reader how to read it as meaningful natural language ("get the target machine for the host" is intended, but "get the host's target machine" or even "host the target machine" are equally reasonable).

Prefer names that clearly, explicitly, and correctly state what something is/does/represents, even if it results in a verbose name.
A procedure named `eat_sandwich_if_present` might feel a bit clunky, but if a procedure with the same semantics was simply called `eat_sandwich`, it would hide potentially-important information about its behavior.

When the only correct name something can be given is a clunky or verbose one, it is often a sign of incorrect abstractions: poor separation of concerns, missing separation between policy and mechanism, etc.
In these cases you should seek to find a better architectural approach, rather than shorten a name to hide the mess.

Take note whenever the prose description or explanation of something in comments (documentation or implementation) uses one phrasing or set of words but the names of corresponding constructs in the code use different words or phrasing.
For example, if a comment says "we write the expression to the output file" but the code says `term.serialize(path)`, that is a code smell that should be investigated and resolved.
Why isn't the code `expression.write_to(file)`, consistent with the comment, or why isn't the comment phrased in a way that matches the code?
Where does the mismatch in terminology originate?
What is the correct terminology to use in this case?

For every new or materially changed declaration, its name, opening documentation
sentence, signature, implementation, diagnostics, and tests must agree on what
it represents or does.
If those views suggest different meanings, the declaration is not ready for
review; revise the terminology or redesign the abstraction rather than
documenting around the mismatch.

### Naming Subroutines

Subroutines can broadly be categorized as either imperative procedures or (conceptually) true functions, even in languages where a single construct is used for both cases.
The key distinction is whether the focus is on what the subroutine does, or on the value it returns.

#### Procedures

The name of a procedure should describe what the procedure *does*.
Procedure names should almost always be imperative verb phrases:

- `load_workspace`
- `emit_diagnostic`
- `resolve_scrap_reference`

The terms, including verbs, used in procedure names must be used consistently with how they are used in the established project-wide terminology.
For example, if a procedure is named `resolve_scrap_reference` it must be consistent with the established definition of what a "scrap reference" is in the project, and with what it means to "resolve" one.
If the language reference defines corresponding semantic rules, for example, then the terminology between reference and implementation should align.

#### True Functions

True functions should be named for what they return or compute.

In the common case, the name of a true function should use a noun phrase that clearly describes the result to be computed, prefixed with the verb `get`:

- `get_source_span`
- `get_normalized_scrap_name`
- `get_diagnostic_for_missing_definition`

If a true function returns an optional value, representing the result of some kind of non-trivial lookup or search, then the verb `find` should be used instead of `get`.
For example: `find_purchases_made_by_user(user)`.

If calculating the result of a true function requires a significant enough amount of computation that callers should be aware of the potential overhead, then the verb `calculate` should be used instead of `get`.
For example: `calculate_minimum_spanning_tree`.

True functions that are intended to always be called on an argument value (not using dot syntax), and that retrieve or calculate some property of the argument may omit the `get` prefix.
For example: `sin(angle)`, `height(rectangle)`.

When a true function returns a Boolean value, it should be named as the proposition or predicate it represents, using verbs such as `is`, `does`, or `has`.
For example: `scene.has_any_lights()`, `is_enabled(button)`,
`does_host_support_simd_instructions()`.

### Naming Types

The name of a type should say the thing or concept it encodes/represents.
In most cases, a type name should be readable as an English-language noun phrase using a count noun:

- `SourceDocument`
- `DiagnosticLabel`
- `TokenReader`
- `WorkspaceID`

When type names include qualifying words (e.g., `Workspace` in `WorkspaceID` is qualifying the type of ID), render the name in an order that is readable as natural-language English.
For example, if building a GPU graphics abstraction layer, type names like `VulkanTexture` and `D3D12Texture` are appropriate, while `TextureVulkan` and `TextureD3D12` do not read cleanly as natural language.

Type names should focus on the problem domain (the thing being modeled) rather than the solution domain (the particulars of the language and code used).
The exception is when the thing being modeled by a type is part of the structure of the solution.
As a concrete example, if the compiler were to need a background thread for semantic checking, then a type named `BackgroundSemanticCheckingThread` or `SemanticCheckingBackgroundThread` is warranted.
Using the core loop with a clear problem statement makes it easier to determine the appropriate level being modeled.

#### Fields/Attributes

The fields or attributes of something like a `struct`/`class` type should have names that read as properties.
Anywhere a member access expression (e.g., `entity.bounding_box`) appears it should make sense when read as a reference to the selected property of the given object (e.g., "the bounding box of the entity" or "the entity's bounding box").

Field/attribute names will usually be noun phrases, falling into two main cases:

- For constituent parts or associated values/entities, a concrete noun phrase based on the type of the part or associated value, qualified if necessary for disambiguation (e.g., `car.left_side_mirror` or `car.owner`)

- For characteristics or qualities, an abstract noun phrase representing the characteristic or quality being measured (e.g., `car.weight` or `car.color`).

### Naming Variables / Parameters

The names of variables and parameters should state what the variable/parameter holds or represents.

Variable names should normally be noun phrases, such as `file_count`, `buffer_address`, etc.
The conventions that apply to picking good type names also apply to such variables.

When a variable holds a Boolean value, its name should read as a proposition, such as `lights_are_on` or `user_wants_cake`.
Unlike Boolean-returning functions, the name of such variables need not start with a verb like `is`/`does`/`has`, and can instead be a name that reads naturally when used with an `if` or other conditional (e.g., `if( lights_are_on ) ...`).

Short names, including single letters, are fine for very small scopes, narrow mathematical contexts, and short loop bodies.
When loops or local scopes grow larger than about 20 lines of code, prefer longer and more meaningful names.

Prefer computing intermediate values into local variables with meaningful names, over building complicated expressions or statements with many sub-expressions.
The core loop encourages aggressive hierarchical decomposition.

## Control Flow

Prefer flat code over nested control flow.
Handle early-out cases first: errors, invalid inputs, empty cases, early accept/reject cases, and other boundary conditions.
Let the main path follow with minimal indentation.

When code seems to require deep nesting, non-trivial boolean expressions, or hard-to-follow control flow, find ways to restructure the code or extract out well-defined subroutines.

Note that a boolean expression is already non-trivial when it contains more than two short-circuiting operations.
A loop body is suspicious when `return`, `break`, and `continue` all appear in its main flow.

The core loop is helpful in creating clear and simple control flow (which typically also means flat control flow).
Applying incremental hierarchical decomposition reveals the name and shape of the helper subroutines that are necessary to clean up messy control flow.

For example, imagine the task at hand is to rearrange a user's calendar to fit a new all-day event.
Following the core loop we would conclude that the challenge is that the user might have conflicting events, and that our solution will be to iteratively search for a conflict and, if we find one, reschedule it, until the search doesn't find anything.
That decomposition already suggests a shape for the control flow, along with candidate helper subroutines (finding a conflicting event, rescheduling an event, etc.).

If you cannot write your code with clean and simple control-flow structure, then you either did not write a clear description of the problem/challenges/approach, or you did not use that description to guide your implementation.

## Write The Correct Kind of Defensive Code

Proper defensive code defends the quality of the project and the reputation of entire team.
Always prefer to write code that is more likely to surface lurking bugs or unrecognized technical debt, rather than sweep them under the rug.

Write code that is "defensive" in the sense that it:

- clearly states (in comments or other documentation) its assumptions, such as preconditions, invariants, and postconditions

- aggressively uses `assert`ions or other mechanisms (as appropriate to the language) to enforce its assumptions, so that the program fails noisily when an assumption is violated at runtime (at the very least in debug/development builds)

Do not write code that detects and then silently ignores violated assumptions; such code is *selfish*, not defensive.

Note that assumptions - in the sense of preconditions, invariants, and postconditions - are about the contract between different parts of the system implementation, and not about the contract between the system and the outside world.
When reading/parsing/consuming content from files, sockets, or network requests, the validity of the content is not an assumption to be asserted, but something to be actively verified with all due consideration of security.

## Leverage Types to Support Correctness

- By default, prefer an explicit named type over a type alias

- Prefer a type alias over just using a complicated type (e.g., `Dictionary<Int, Array<String>>`)

- Anything that can be considered "stringly-typed" programming is forbidden, even in dynamic languages.

- Prefer data types that encode structural invariants in the type itself, such that consuming code does not need to assert those variants.
  When possible, frame validation of untrusted data in terms of conversion from a loose/unstructured representation that does not guarantee the desired validity conditions/invariants to a more constrained representation that is valid by construction.

- If a validity condition or invariant cannot be encoded structurally in the type itself, strive to enforce it in the constructors / factory functions for that type.

- When code consumes a recursively-defined data structure / type, seek ways to frame that code as a case analysis over the shape of the type, handling the general case, rather than focusing on detecting and handling each special case as it comes up through testing or bug reports.
  Think of your job as proving to a reader of your code that it can handle every possible input that the data type can represent.

- Carefully scrutinize use of bare Boolean types in types and function signatures.
  Consider whether a single bit is really all that is needed:

  - Does the value actually represent the presence or absence of something, such that an optional type would be more appropriate?

  - Does code that would query this conditional actually want additional information in practice, such as provenance (e.g., instead of checking if X contains a Y, should a function return one such Y as a *witness* in the affirmative case)?

  - If the value represents a choice between distinct modes or behaviors, are you confident there will only ever be two cases? Even so, could an enumeration type convey the same choice more explicitly?

## Details

This section described detailed conventions around naming and typography.
Adherence to these conventions is required, but they are not as foundational as the preceding material: the core loop and its consequences.
These conventions are instead focused on ensuring that code is pleasant for humans eyes to read, independent of the quality of its structure or design.

### Acronyms and Initialisms

Words conventionally written in all caps in English, including acronyms and
initialisms, must be written entirely in uppercase or entirely in lowercase.
Never use mixed-case forms:

- Use `SourceID`, `UserID`, `XMLNode`, `D3DFormat`, `HTTPRequest`.
- Use `source_id`, `user_id`, `xml_node`, `d3d_format`, `http_request`.
- Do not use `SourceId`, `UserId`, `XmlNode`, `D3dFormat`, or `HttpRequest`.

In prose, write `ID` when the meaning is identifier or identification. Do not
write `id` for that meaning. The word `id` already has a different English
meaning.

When this policy conflicts with language-specific tooling or conventions, those languages and tools are wrong.
Configure tools or disable linting rules rather than comply with conventions that hurt readability.

Always favor the comfort of people who are fluent in human language over any sort of foolish consistency to conventions defined for the sake of machines.

### Insert Spacing Lines After Comment Blocks

Comment blocks that appear right before code (such as documentation comments on a declaration, or a comment right before a statement in code) should end with a single comment line with blank contents, to allow for visual spacing. For example:

```rust
/// Exemplify the comment style
///
/// This function exemplifies the commenting style,
/// but serves no other purpose.
///
pub fun exemplify(style: CommentingStyle)
{
  // There's really nothing to it; just leave a blank line
  // so that there is room for a reader to breathe between
  // the prose and the code:
  //
  return
}
```
