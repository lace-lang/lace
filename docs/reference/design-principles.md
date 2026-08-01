Language Design Principles
==========================

This chapter records the principles that guide the design of the Lace language
and its programmer-facing environment. The other chapters of this reference
specify concrete syntax and semantics; this chapter explains what those choices
are trying to achieve.

These principles are especially important where the reference is incomplete.
They provide direction for investigating a gap, but they do not silently replace
a specific language rule. When an existing rule conflicts with a principle, the
conflict should be made explicit and the reference should be revised deliberately.

The North Star: Readable Meaning
--------------------------------

Lace is designed primarily for the people who read and review code, and
secondarily for the people who write it. Clarity of meaning matters more than
minimizing keystrokes. A well-written program should help a new contributor
understand the system without requiring a large body of external context; when
outside material is necessary, the program's documents should point readers to
it explicitly.

The paramount rule is that **code should do what it looks like it does and mean
what it looks like it means**. Syntax, semantics, libraries, diagnostics, and
tools should reinforce one another so that the most direct reading of a program
is also the correct one.

### Natural Technical Language

Lace code should read naturally to somebody familiar with English. If a
developer first describes an operation in prose and then writes it in code, a
reader should be able to see whether those descriptions agree. Names and call
syntax may draw on ordinary grammatical structures---including verb phrases,
noun phrases, prepositions, and explicit argument labels---when that makes roles
and intent easier to recognize.

Natural language is often ambiguous, while code cannot be. One of Lace's central
design challenges is therefore to find phrasing that feels natural without
hiding technical distinctions. Natural reading is a guide to clear notation,
not permission for the compiler to guess.

### Mundane Code over Clever Code

Concise code is not automatically clear code. Lace does not optimize its design
for point-free style, dense chains of combinators, or other forms of cleverness
whose meaning depends on specialized idioms. A few straightforward procedural
steps are preferable when they expose the operation more directly.

### Actions and Computation

Lace makes a conceptual distinction between an action-oriented **procedure**
and a **true function** that is called primarily to compute a value, even while
both use `func` as their declaration form.
Statements are primarily the notation for actions; expressions are primarily
the notation for computation.

Important actions should remain visible as an ordered sequence of statements.
Deterministic left-to-right expression evaluation is necessary, but it does not
make an expression with several effectful subexpressions easy to review.
Intermediate bindings and separate call statements are preferable when they
expose the actions and their order.
Names should reinforce the distinction: procedures normally use imperative
verb phrases, while true functions name the value or property they compute.

This principle describes intended style and the path the language and tools
should encourage.
It does not claim that the current compiler infers purity, classifies every
callable correctly, or diagnoses every action hidden inside an expression.

The Path of Least Resistance
----------------------------

Every programmer-facing choice creates incentives. Lace should make virtuous
patterns easy and unsurprising, while adding friction to patterns known to be
error-prone or difficult to review. Avoiding a catastrophic footgun is only the
most obvious application of this principle; the same reasoning applies to
everyday syntax, APIs, defaults, diagnostics, and tooling.

When evaluating a design, ask what code a developer will naturally produce by
following examples, completion suggestions, defaults, and the shortest ordinary
path through the APIs. That code---not an expert's carefully disciplined use of
an escape hatch---is the language's effective default. The default path should
lead toward code whose behavior and costs a reader can understand.

Explicitness is valuable when it exposes an important decision. Ceremony that
merely repeats something already obvious in context wastes both writing and
reading effort. Lace should distinguish those cases instead of treating either
brevity or verbosity as a goal in itself.

### Human Attention and Enforced Validation

A review surface should emphasize information that genuinely requires human
judgment.
When a required compiler, formatter, linter, test, analysis, or agent-review
gate detects a category of mistake reliably, source need not repeat all of the
same evidence merely to make that mistake visible to unaided inspection.
Carefully chosen implicitness can reduce cognitive load and leave more attention
for architecture, behavior, contracts, and rationale.

Automation earns that division of labor through measured reliability,
reproducibility, stable diagnostics, and actual inclusion in the project gate.
An optional or probabilistic check must not be treated as infallible.
The decisive question is what a reasonable reader may believe after every
required validation succeeds: hidden information is unacceptable when that
belief can still be materially wrong.

The principle does not make implicitness inherently desirable.
It asks designers to decide which facts must remain visible for sound human
understanding, which obligations automation can discharge, and whether the
result lowers rather than moves the cost of review.

Context, Overloading, and Ambiguity
-----------------------------------

Overloading and contextual inference are useful because humans naturally reuse
notation. Even mathematics relies on overloaded operators and conventional
precedence. They are also dangerous because an invisible or arbitrary selection
rule can make code mean something other than what a reader expects.

Lace follows this standard:

* If one interpretation is obvious from the local context, that interpretation
  should be the meaning of the code, provided that the code compiles.
* An alternative may be preferred only when the context supplies clear evidence
  in its favor and supplies no evidence favoring another alternative.
* If two interpretations remain plausible to a reader, the compiler should
  diagnose an ambiguity rather than break the tie using an arbitrary total
  ranking.

The rule applies broadly: to overload resolution, implicit conversions,
conformance selection, name lookup, and future forms of contextual inference.
Adding a new ranking rule carries a burden of proof. It should correspond to
evidence that a human reader would recognize, not merely make more programs pass
type checking.

Symbolic operators apply the same discipline in two distinct stages. Their
fixity and spelling must resolve one stable metadata declaration across the
complete visible provider closure; lexical nesting, import order, source order,
or a familiar spelling cannot shadow or choose among competing metadata.
Association then follows only the explicitly declared partial order of exact
precedence-group identities. If two neighboring operators genuinely require an
undeclared comparison, the source is ambiguous and must use parentheses. A
compiler must not manufacture a total order merely to accept more expressions.
After association, implementation selection is ordinary overload resolution,
so it remains subject to the contextual-evidence rule above.

Correctness before Performance
------------------------------

Lace should make it easy to write code that can be known to be correct and that
delivers good-enough performance for ordinary application development. It
should also make it possible to optimize correct code when measurement shows
that doing so matters.

When an obvious meaning appears to conflict with performance, consider the
options in this order:

1. Look for a representation or implementation strategy that removes the
   conflict.
2. Consider whether the default path can afford the semantics that are easiest
   to understand.
3. If the performant behavior must be the default, protect it with the best
   practical static or dynamic checks.
4. Provide explicit operations for expert policies and performance trade-offs.

Integer arithmetic illustrates the ladder. Arbitrary-precision integers have
the cleanest mathematical behavior but are too expensive as the universal
default. Fixed-width arithmetic may therefore be the ordinary representation,
while checked standard operations preserve their mathematical contract: a
required compile-time evaluation diagnoses an out-of-range concrete result,
and execution in runtime context traps on overflow. Neither context silently
wraps, and an optimizer may not replace the promised trap with poison,
undefined behavior, or an assumption that overflow never occurs. These
semantics belong to the selected standard operation's exact identity, not to a
familiar spelling that user code may overload. Explicit wrapping operations
and arbitrary-precision types serve code that needs those different policies.

Undefined behavior is the last and least desirable escape hatch. Lace should
avoid it to the greatest extent practical. An operation that cannot uphold its
contract should ordinarily be rejected, trap, panic, or use an explicit unsafe
facility rather than silently remove semantic guarantees.

Safety, Values, and the Runtime
-------------------------------

Memory safety is the default. Unsafe operations may exist for necessary
low-level work, but they belong away from the path of least resistance and must
be visibly distinguished from ordinary code.

Lace defaults to value semantics. Copying, passing, or returning an ordinary
value creates a logically independent value, so local reasoning does not depend
on hidden shared mutation. The physical representation and any storage sharing
used to realize that behavior are not observable parts of the language contract.

This choice differs from both conventional object-oriented reference semantics
and a model that requires programmers to manage ownership or spell every copy.
The language accepts a runtime and automatic resource lifetime as normal parts
of its execution model; ordinary code need not manage ownership or spell every
physical copy. Application programming is the primary goal, while systems
programming is secondary and aspirational. Concrete storage and lifetime
strategies are compiler and runtime design choices so long as they preserve the
language's observable safety and value semantics.

A Batteries-Included Application Language
-----------------------------------------

Lace aspires to include the fundamental types, containers, text facilities, and
application services that ordinary programs repeatedly need. Defining a custom
string or general-purpose collection should be as unusual in Lace application
code as it is in Python. Reaching that standard will take sustained library and
tooling work, but the expected destination should shape the language from the
start.

The default style is procedural, built on a smaller functional core. People
commonly explain a computation either as the definition of a result or as the
sequence of steps that produces it; Lace should serve both forms without
pressuring routine algorithms into compact functional idioms. When in doubt,
prefer the stepwise form that is easiest to narrate and inspect.

### Domain Modeling

Programs should model the vocabulary and relationships of their domain. A first
implementation should ideally read like a specification stated in domain terms.
If that direct formulation is correct and fast enough, it should remain direct.

Only demonstrated needs should introduce solution-domain machinery such as
caches, specialized encodings, intricate data structures, concurrency, or
clever algorithms. Make the program correct and legible first, then make it fast
where evidence requires it.

Domain modeling with types and operations is not the same as object-oriented
modeling. Types give names and structure to concepts; they do not require every
operation to be lexically owned by a type, every value to have reference
identity, or every abstraction to use inheritance and virtual dispatch.

Object-Oriented Features Stay at the Boundary
---------------------------------------------

Lace borrows familiar notation from object-oriented languages where that
notation helps people read, write, and navigate code. In particular,
`some_value.` followed by completion is a well-established and useful way to
discover operations. Familiar surface notation does not commit Lace to an
object-oriented semantic model.

The following boundaries are intentional:

* A record hierarchy is closed to a single module. Separately controlled modules
  cannot extend its inheritance hierarchy.
* Interfaces support conformance and potentially dynamic polymorphism, but not
  implementation inheritance or method overriding.
* Records have value semantics by default. They do not smuggle shared mutable
  state into otherwise ordinary-looking operations.
* Visibility and access control are organized around modules and documents,
  which represent meaningful ownership and dependency boundaries, rather than
  around individual types.
* Operations may be declared in the module or extension context where they make
  conceptual sense. They need not be lexically nested inside their operand's
  type declaration.

These boundaries deserve particular protection because developers familiar with
object-oriented languages will naturally try to transfer established designs to
a new language. Such familiarity is useful evidence about notation, but it is
not by itself a reason to import the underlying model.

Structure, Qualification, and Dependencies
------------------------------------------

Lace favors a flat declaration structure. Helpers, operations, and supporting
types normally live at module scope rather than being nested at the point of
use. Nesting is appropriate when it expresses an intrinsic relationship, such
as fields within a structure, requirements within an interface, or satisfying
declarations within an implementation.

Nesting is also useful when natural language consistently qualifies an inner
concept with an outer one. `Unicode.CodePoint` is appropriate because “Unicode
code point” is the ordinary full name of the concept. In a context where
“Unicode” is already understood, importing or otherwise establishing that
context may allow the shorter “code point.” An outer declaration should not be
used merely as a drawer for unrelated names.

### Imports Express Dependencies

Imports should first communicate a module's dependencies. Dependencies are a
high-order architectural fact, and making them explicit helps a reader
understand what a module relies upon.

Fine-grained name visibility is not the preferred cure for poor naming. If a
project contains exactly one declaration named `Foo`, a reference to `Foo` is
clear to a reader; repeatedly importing that individual name adds little. If
the current module has not declared a dependency on the module that provides
`Foo`, diagnostics should explain that dependency problem instead of pretending
that the intended declaration was unknowable.

Selective imports, local renaming, and similar controls remain useful when they
mirror an explanation a writer would give in prose. For example, a document
might establish that unqualified “code point” means `Unicode.CodePoint` for the
remainder of its discussion. Such code should be about communicating and
resolving a real contextual ambiguity, not about fetishizing fine-grained
control over which individual names enter a scope.

Using These Principles
----------------------

When syntax or semantics are unspecified, a proposed design should be tested
against a few concrete questions:

* What will a reader naturally believe the code means?
* What behavior does the path of least resistance encourage?
* Is every implicit choice supported by recognizable contextual evidence?
* Can an ambiguity be diagnosed instead of hidden behind a clever ranking rule?
* Can the direct, correct domain model provide adequate performance before more
  machinery is exposed?
* Does familiar notation improve readability without importing unwanted
  object-oriented semantics?
* Does the structure communicate the program's domains and dependencies?

Answers to those questions should be recorded alongside any concrete rules they
motivate. That paper trail lets later readers distinguish settled language
semantics from an accidental implementation choice.
