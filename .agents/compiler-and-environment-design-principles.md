# Compiler And Development-Environment Design Principles

This document records durable principles for the Lace compiler and its
development environment. It complements the language-facing principles in the
language reference: those principles explain what Lace programs should mean and
how programmers should experience the language, while this document explains
how the implementation should preserve, discover, and lower that meaning.

[Compiler Pipeline Ownership](compiler-pipeline-ownership.md) maps those
principles onto the checked-in compiler's current representations,
transformations, dependency direction, and subsystem reading order.

The active development sequence belongs in [`plans/current.md`](plans/current.md)
and its linked focus document. General implementation and writing guidance
remains in [`writing-good-compiler-code.md`](writing-good-compiler-code.md),
[`writing-good-code.md`](writing-good-code.md), and
[`writing-literate-code.md`](writing-literate-code.md). Do not turn the
principles below into an implicit work queue or preserve a temporary delivery
step as permanent architecture merely because it was expedient in one increment.

## General Posture

The compiler is a durable explanation of the language, not only a program that
accepts test cases. Its names and representations should preserve distinctions
that matter to the language, and its source prose should explain why those
distinctions exist. When an algorithm cannot be explained clearly, revisit its
decomposition rather than using comments to disguise a weak design.

Develop features by progressive top-down refinement: establish architecture,
design typed interfaces and their contracts, author black-box tests against
those contracts, and only then implement them. A discovery in a later step may
require returning to an earlier one. Record that loopback and repair all
downstream assumptions instead of quietly patching around it.

Represent semantic evidence explicitly. A later compiler stage should not have
to repeat an earlier stage's search to rediscover why a program was valid.
Prefer immutable, interned semantic values and stable identities at shared
boundaries; keep transactional mutation local to checking and solving work.

## Declaration Identity And Specialization

A source declaration has a logical binding and one or more layers of content.
Model these concepts separately:

- A **declaration binding**, represented by `DeclBinding`, owns the source
  identity visible to the programmer: its name, modifiers, documentation,
  source location, and containing scope.
- **Declaration content**, represented by `DeclContent`, describes what the
  binding means. Content cases include functions, records, protocols, and a
  generic content layer that wraps another content layer. Every content layer
  can navigate back to its binding.
- Stable IDs, not strings, connect resolved uses to bindings and content. Names
  remain useful for lookup, diagnostics, debugging, and linkage, but are not
  semantic identity after resolution.

This decomposition lets modifiers adhere to the logical declaration while
still distinguishing the generic value `Foo` from the specialized record
`Foo<Int>`. A **specialized declaration reference** targets `DeclContent`,
carries the substitution environment that makes that content meaningful, and
retains all substitutions inherited from containing declarations. A reference
such as `Foo<Int>.Bar<4>.someFunc` must therefore preserve the specialized
environments for `Foo`, `Bar`, and the selected function rather than flattening
the reference back into a name.

Canonical declaration references, substitution environments, types, and other
compile-time values should be interned or otherwise given structural identity.
Source-faithful syntax and qualification remain separate from canonical
semantic identity so diagnostics can retain what the programmer wrote.

## Terms, Compile-Time Values, And Universes

Do not divide the source grammar into unrelated value-expression and
type-expression languages. The same syntax term may resolve to a runtime value,
a compile-time value, a type, a protocol, a namespace, an overload set, or an
invalid term. Internal representations may and should encode these outcomes
precisely; language-level uniformity does not require an unstructured compiler
ADT.

There are two independent classifications to preserve.

The *elaboration state* records how much contextual checking has occurred:

```text
syntax -> prechecked (checked or deferred) -> checked
```

The *evaluation category* records where a checked term may be used:

```text
concrete value -> compile-time term -> arbitrary term
```

- A concrete value denotes one canonical known value, such as an integer,
  string, type, or fully known specialization.
- A compile-time term may instead be symbolic over rigid generic parameters;
  `N + 1` inside a generic declaration need not denote one concrete integer.
- An arbitrary term may require runtime evaluation. Its fully elaborated
  compiler representation is a `CheckedTerm`.

Use distinct data types when doing so makes illegal states unrepresentable.
Embedding a more restrictive category into a more expressive one is infallible;
recovering a concrete value or compile-time term from an arbitrary term is an
explicit, potentially failing operation. Checked generic specializations carry
compile-time terms as arguments, not arbitrary runtime expressions.

Generic parameters are typed compile-time bindings. A type parameter is not a
separate species of parameter: it is a parameter whose type is `Type`, while a
value parameter such as `N: Int` follows the same underlying model. Generic
signatures are dependent arrow-like types and may let later parameter types and
requirements refer to earlier parameters. Impredicativity is not required; the
representation must nevertheless preserve higher-rank and dependent structure
instead of erasing generics into ad hoc metadata.

Represent the universe tower finitely with a universe term carrying an integer
level. Asking for the type of `Universe(N)` synthesizes `Universe(N + 1)`. A
universe classifies values at its meta-level and lower levels, and more-specific
built-in classifiers may inhabit the same lattice. In particular, `Type` is a
proper subtype of `Universe(1)`, not an alias for it. Thus `Int : Type` also
implies `Int : Universe(1)`, while `Type` itself has meta-level 2 and initially
has `Universe(2)` as its most specific type. `Universe(0)` is an internal
classifier for ordinary values, not necessarily a surface top type.

These are two different judgments: `Type <: Universe(1)` describes the values
classified by `Type`, while `Type : Universe(2)` describes the `Type` term
itself. Do not collapse classifier inclusion into the operation that obtains a
term's type.

The compiler-known `Protocol` classifier is a second proper subtype of
`Universe(1)`, distinct from `Type`. Its instances are fully applied protocol
propositions: types whose values are conformance witnesses. Thus
`Proposition : Protocol` and `Witness : Proposition` do not imply either
`Proposition : Type` or a subtyping relation between the conformance subject and
the proposition. `Protocol` belongs to the bootstrap kernel and has no source
spelling.

A protocol constructor is a compile-time generic value, not a checked type
term. Its precise classifier is a dependent generic-arrow type over its
telescope. Until checked terms can represent that arrow, `Universe(1)` is a
conservative classifier for the constructor; that temporary classification
must not make conversion to `CheckedTypeTerm` succeed. Preserve this distinction
for partially applied surface interface constructors as well.

Definitional equality of compile-time terms should use normalization by
evaluation followed by structural comparison. The normalizer must cover the
compile-time forms guaranteed by the language reference; implementation may
arrive there incrementally, with unsupported specified forms tracked as delivery
gaps. It does not need to prove algebraic identities such as
`N + 1 == 1 + N` unless a deliberately supported normalization rule makes them
canonical.

## Demand-Driven Semantic Knowledge

Declaration order must not define semantic meaning. Index syntax first so every
declaration has a stable identity and every scope can expose its candidate
bindings. Resolve semantic facts through demand-driven, memoized queries such as
declaration signatures, expression types, conformances, compile-time values,
and checked bodies. Query results should be immutable semantic knowledge plus
owned diagnostics; a caller should not have to know which fixed pass happened
to compute them.

Cycles do not have one universal meaning. Each query kind must declare a cycle
policy:

- References to recursive nominal or callable declarations can often return
  stable identities without forcing their definitions.
- Deliberately monotone computations may opt into an explicit strongly
  connected component or fixed-point algorithm.
- Recursive aliases, compile-time evaluation cycles, and other semantically
  impossible dependencies produce source diagnostics.
- An unresolved inference cycle may require a source annotation rather than an
  arbitrary compiler choice.

Never add blanket cycle recovery to make one example terminate. The dependency
engine detects and describes cycles; the semantic query owns their meaning.

## Contextual Elaboration

Expression checking uses a fast bottom-up precheck followed by contextual
completion:

```text
precheck(syntax)                  -> PrecheckedTerm
coerce(prechecked, expected_type) -> CheckedTerm
synthesize(prechecked)            -> CheckedTerm
fully_check(syntax, expected_type) = coerce(precheck(syntax), expected_type)
```

A `PrecheckedTerm` is either already checked or deferred. Deferred cases include
an overload set, a contextual initializer, an implicit member, and any syntax
whose correct meaning depends on an expected type. A checked term may be used
where a prechecked term is expected, but not conversely. `synthesize` forces a
deferred term to choose a type or diagnoses that no unambiguous type can be
found.

This boundary permits calls to use whichever direction provides useful
information. A non-overloaded callee supplies parameter expectations to its
arguments. A checked argument can instead eliminate candidates from an
overloaded callee. Expected result types can further constrain a call without
requiring a single global rule that either callees or arguments always go first.
When an overloaded candidate supplies a ground parameter endpoint to a nested
deferred call, complete that nested call inside the candidate's solver world.
Do not default the nested expression bottom-up or commit its meaning to the
shared inference root before the enclosing call has selected a winner.

All contextual conversions flow through `coerce`. When its operand is already
checked, coercion obtains a `TypeConvertibilityWitness` from the source type to
the expected type and applies that witness to produce explicit checked HIR.
Applying a user-defined conversion must not recursively enter unrestricted
ordinary overload resolution and thereby start an unbounded conversion search.

## Solver Worlds And Scopes

Inference state is organized as a stack of solver worlds, each containing a
stack of lexical solver scopes. Only the top world is mutable during checking.
A child world can observe its parent but records constraints, tentative
solutions, diagnostics, and articulation variables in its own delta. Committing
the chosen child applies that delta to the parent once; rejecting a child needs
no rollback.

Candidate worlds may nest recursively. A selected inner candidate commits into
its still-speculative outer candidate, not directly into the statement root.
The outer transaction then represents the complete selected subtree: rejecting
it discards every nested constraint and buffered diagnostic, while committing
it publishes the composite delta atomically. Checked HIR is materialized only
after that outermost commit, from solver-free recipes retained in source
evaluation order.

A nested call failure crosses that boundary as an immutable, solver-free
failure receipt rather than as an emitted or buffered diagnostic. The receipt
may retain durable call extents, declaration identities, canonical types,
rejection categories, and candidate-comparison evidence, but never a candidate
world, prepared coercion, HIR node, or `Diagnostic` object. Only terminal
top-level resolution may render it. A deeper receipt is selected only when all
otherwise-relevant failed interpretations agree on equivalent structured
provenance; an unexplained or competing cause keeps the diagnostic at the
enclosing call. A successful sibling suppresses every speculative receipt, and
source declaration order never selects among competing explanations.

An existential solver variable:

- has a declared type and is not necessarily itself type-valued;
- belongs to one scope and must be solved before that scope exits;
- records relation-specific upper and lower bounds rather than being solved
  eagerly at the first constraint;
- records whether solving should prefer the least or greatest admissible value;
  and
- can refer only to variables that are valid to its left in the ordered
  context.

Declarations and statements are initially inference islands. Variables may not
escape those boundaries, and inference never crosses declaration boundaries.
This locality deliberately gives up some theoretically inferable programs in
exchange for predictable, explainable behavior.

Do not collapse semantic relations into one overloaded notion of subtyping.
**True subtyping** means representation-preserving substitutability; it does not
invoke code to create a different value. **Implicit convertibility** means that
a permitted operation can produce the destination value. **Protocol
conformance** supplies evidence that a concrete type satisfies a protocol.
Track those relations, identity and equality, structural shape, and universe
membership as distinct constraints with distinct evidence. Solving an
existential type may combine bounds from several relations, but the solver must
retain why each bound exists.

When a constraint would make an earlier variable depend on a later variable,
articulate the required shape by introducing variables to the left and relating
the later variables to them. A child world records proposed articulation into a
parent scope as part of its delta. Candidate-local existentials must be solved
before the candidate is viable; only committed constraints, solutions, and
properly scoped articulation variables may reach the parent.

Relation operations require both an enforcing mode and a probing mode. The
enforcing operation may add constraints because the source program requires a
witness to exist. The probing operation evaluates the same rules in a child
world. Success carries both a witness and the child delta that would justify it;
failure or indeterminacy leaves the caller unchanged. The caller explicitly
decides whether to commit a successful probe. Names such as `get_*_witness` and
`find_*_witness` are provisional; the API contract must make the commitment
behavior explicit. This distinction applies consistently to identity,
subtyping, convertibility, and conformance rather than being an isolated
conversion special case.

## Overload Resolution

Name lookup may produce a structured overload set during precheck. Candidate
checking instantiates each candidate in its own solver world and diagnostic
buffer. That candidate may introduce local existentials, including generic
arguments, but it must solve them before it is viable. Constraints placed on
outer variables remain isolated until the candidate is selected, and a
candidate is rejected if its delta would make an outer variable contradictory
or unsolvable.

Compare viable candidates in explicit, inspectable stages. Argument conversions
form the primary partial order: a unique candidate that dominates every
alternative on corresponding arguments wins even if another viable candidate
would adapt its result more directly to the surrounding context. Result
compatibility first eliminates inapplicable candidates and then breaks ties
only among candidates with equal argument evidence; it must not resolve
incomparable argument vectors. Weaker final criteria may include literal
defaults, use of default arguments, generic specificity, and eventually
well-justified lookup-scope evidence. Within a stage, a candidate wins only if
it is no worse by every applicable criterion and better by at least one. Do not
sum unrelated integer costs or use declaration order to manufacture a winner.
When contextual evidence does not identify one best candidate, diagnose
ambiguity.

Nested calls preserve the same boundary recursively. Each viable outer
candidate may impose a different ground expected type on one nested argument;
the nested overload inventory is prepared and ranked independently beneath
that outer candidate. If two complete outer interpretations remain viable,
their competing inner expectations do not authorize an early inner default or
source-order choice: the outer call remains ambiguous. The enclosing argument
criterion records only the conversion quality by which the completed nested
call's result satisfies that parameter endpoint. Evidence used to select the
nested callee's own operands remains internal to its child resolution. This
keeps argument identity or widening ahead of outer result adaptation without
flattening unrelated evidence across call boundaries. Weak default provenance
is carried separately through nested call boundaries: it does not change that
primary conversion tier, but it may break an otherwise complete tie after all
contextual argument and result evidence has been compared.

Postpone subtle scope and specialization priorities until the language can state
why they reveal programmer intent. The implementation should make ranking
criteria inspectable so diagnostics can explain both the winner and an
ambiguity.

Callable effects are an admission contract before ordinary overload ranking,
not another conversion cost. An unmarked direct call admits safe candidates;
an exact `unsafe` marker admits unsafe candidates. Resolve the admitted class
in isolated candidate worlds first. Only when it has no viable candidate may a
second, noncommitting probe test the opposite class, and that probe justifies a
missing- or redundant-marker diagnostic only when the opposite candidate is
otherwise fully applicable. Label, argument-type, and expected-result failures
must remain their ordinary diagnostics, and no rejected effect probe may leak
solver state. Checked HIR retains both the selected declaration's canonical
effects and the call site's exact authorization. Generic and monomorphic LIR
preserve that evidence for validation, but authorization is never an SSA value
or ABI operand and native lowering consumes it only after the LIR publication
seal has checked the pairing.

## Provider-Sensitive Module Visibility

Module ownership and provider visibility are related but distinct identities.
Resolve an exact use-site scope to its owning `ModuleID`, then select one
program-owned module-provider closure for that owner. A closure contains logical
module identities, not source files, physical chunks, environment roles, or
lexical scopes. The base closure for an ordinary module is the prelude plus that
module; the prelude's base is itself. The compiler kernel is an implementation
authority rather than a provider member. Ordinary prelude declarations may
wrap kernel facilities without admitting kernel declarations into ordinary
provider search.

Operator metadata, matching operator callables, automatic conformance search,
and implicit-conversion validation and lookup must consume that same closure
identity. Do not let each subsystem independently infer an approximation from
lexical parents or a whole-program declaration inventory. Ordinary unqualified
name lookup remains a lexical relation and does not expand merely because a
module belongs to the provider closure.

Precedence relations form one partial order per module-provider closure.
Collect edges, diagnose cycles, and compute transitive reachability within that
closure only. Neither a path completed by an invisible sibling nor opposing
edges split across sibling closures can influence association or manufacture a
program-wide cycle. Matching operator callables use the same closure key; an
inherited operator identity does not make sibling-local implementations global
candidates.

Conformance and conversion search may also observe declarations in nested
lexical scopes within the use site's owning module. Treat those scopes as a
local overlay on the owner-selected module closure. Every other closure member
contributes only its module-root provider inventory; importing a module must
not expose its nested implementation scopes. Deduplicate repeated paths by
exact module and declaration identity, and never interpret closure or inventory
order as ranking evidence.

An import promises more than a parsed declaration: it changes every one of
these provider-sensitive consumers. Until checked import edges and their
transitive closures can update all consumers atomically, explicit and automatic
imports must remain capability failures rather than partially changing source
meaning.

## Conversion And Conformance Evidence

Identity and true-subtype witnesses can satisfy a convertibility request, but
they remain distinguishable cases of `TypeConvertibilityWitness`.
Compiler-defined and user-defined conversions require further distinct cases.
The compiler-defined case is currently uninhabited: using a kernel intrinsic to
implement an ordinary prelude conversion does not make that conversion
compiler-defined. Checked HIR records the selected witness, inferred
substitutions, and any conformance evidence so lowering applies a known plan
instead of repeating semantic search.

Initially, a coercion may contain at most one user-defined conversion. Declared
conversion relationships form a directed acyclic graph. Validate this invariant
from complete, shape-only conformance templates before checking the selected
requirement bodies. A shape-only template records the canonical proposition and
the exact requirement-to-declaration map established from signatures; it does
not yet assert that those declaration bodies are healthy or publish witness
evidence. Separating these facts lets the compiler see every declaration before
it checks cross-declaration invariants, without making validity depend on source
order or asking a conversion body to bootstrap the graph that governs it.

Build concrete conversion graphs only for validation. Extract an edge from each
nongeneric compiler-bound conversion proposition by semantic constructor
identity and its normalized source and destination type values, never from
source spelling. Keep generic templates under guarded use-site validation even
when their endpoints do not mention every parameter: an uninferred parameter
can prevent an apparently concrete template from supplying evidence at all.
Analyze exactly the owner-selected module closure and within-owner lexical
overlay that conformance resolution uses. Prelude and owner edges can therefore
interact, while opposing edges in sibling modules cannot create a false cycle.
Diagnose each concrete self-loop or cyclic strongly connected component once,
with its declaration spans, and poison its providers. Neither the graph nor a
cyclic provider becomes conversion evidence; a successful checked program
contains only providers that passed the applicable validation and body checks.

Generic and conditional declarations may make a complete static cycle proof
impractical, so exact use-site conversion search must carry an explicit
re-entry guard keyed by the normalized proposition and its visibility context.
Re-entry is a structured poisoned result: it commits no solver constraints,
specializations, propositions, or witnesses, and its owning non-speculative
operation emits one diagnostic. The search still asks only for the unique
provider of the exact source-to-destination proposition. It must never traverse
the validation graph or recursively compose intermediate user-defined edges.

A known multi-edge path is diagnostic information only. A diagnostic operation
may inspect validated declarations to explain that the prelude or library lacks
a direct conversion, but that result must be represented separately from
relation evidence and must never make a candidate viable, satisfy a constraint,
or construct a witness.

Protocols are the foundational conformance representation. Indexing a source
interface `I<P...>` preserves its surface constructor while also creating an
internal protocol constructor with the complete telescope
`<This: Type, P...>`. `This` is a synthesized leading declaration whose name is
reserved from source redeclaration and available throughout the interface.
Applying the written arguments produces a surface interface specialization that
still awaits its subject. Supplying that subject produces the fully applied
protocol proposition.

Give protocol constructors, propositions, and witnesses program-owned stable
identities. Intern propositions from the constructor and canonical compile-time
arguments so repeated elaboration recognizes the same proposition. A witness's
authoritative semantic record comprises its proposition, the implementation
declaration that creates it, the substitution environment under which it
applies, and the exact satisfying declaration selected for every protocol
requirement. HIR and lowering consume this evidence rather than rediscovering
the implementation from names.

An ordinary unnamed conformance implementation contributes a witness candidate
eligible for automatic resolution. The initial requirement-matching model first
accepts one exact callable declaration from the implementation body. Only when
the body has no exact match does it accept one visible enclosing declaration
with the required canonical signature. This signature-only selection builds the
shape-only template; body checking follows declaration-wide validation. The
checker may prepare a provisional witness from that shape while checking other
bodies, but a successful checked program exposes it only after every selected
body has checked. Within either tier matching does not apply implicit
conversions, source-order precedence, or a specificity rule to manufacture a
match. Automatic witness resolution requires one viable candidate, diagnoses
overlap as ambiguity, and cannot make an invalid provider survive whole-program
checking. First-class named witness values remain a representable future
extension and should be explicit-only by default rather than silently entering
automatic resolution.
At every layer, conformance means that the compiler obtained a witness of the
required proposition; it is neither true subtyping nor implicit convertibility.

## Prelude And Bootstrap Boundary

Prefer language-defined facilities over compiler cases. A small compiler-known
kernel provides only what cannot bootstrap itself: universe machinery,
primitive representations, essential intrinsics, and the hooks by which the
prelude identifies compiler-recognized roles. Embedded Lace source then defines
ordinary operators, literal behavior, protocols, and implicit conversions,
including the initial `ImplicitlyConvertibleTo<Destination>` mechanism.

Give embedded sources stable virtual identities and ordinary source spans so
their diagnostics remain inspectable. Keep the kernel boundary explicit and
small. Moving a feature into the prelude is successful only when compiling the
prelude no longer presupposes that feature in a circular way.

### Named Kernel Declaration Authority

Use a source-backed hybrid for named kernel declarations. Rust continues to
own the irreducible semantic representations and exact compiler roles that
ordinary Lace cannot bootstrap: program ownership, the universe tower, the
declarationless `Protocol` classifier, canonical primitive type terms, and the
lowering identities for primitive operations. One compiler-owned kernel source
component supplies the *declarations* that give nameable primitive types and
intrinsic callables their source identity, spelling, signature syntax, and
diagnostic spans. The ordinary prelude remains a later source component that
defines language-facing protocols, conversions, operators, and wrappers over
that kernel.

Neither source syntax, source spelling, nor a filename such as
`<lace-kernel>` grants kernel authority. The driver passes the kernel component
through a distinct trusted input domain, and semantic checking binds each
written declaration to one exhaustive compiler role. A published kernel
declaration therefore requires trusted component provenance, one exact role
identity, the required declaration kind, and a checked contract matching that
role. A matching name or signature in the prelude or an ordinary package
remains ordinary source. The kernel source must diagnose unknown, missing,
duplicate, malformed, and mismatched roles at its ordinary source spans; it
must not publish a partially validated role registry.

Bootstrap this model in an explicit acyclic order:

1. Create the semantic-program owner and the declarationless structural type
   machinery needed to interpret kernel roles.
2. Index source-backed primitive bindings against those pre-existing canonical
   terms.
3. Check source-backed intrinsic callable signatures against the exact
   identity-owned contracts and publish the complete kernel role registry.
4. Check the ordinary prelude against that registry and publish its own exact
   roles.
5. Check user modules only after both trusted layers are complete.

The user-visible `Type`, `Unit`, `Bool`, `Int`, and `Int32` names remain bound
to those direct canonical semantic types. Do not insert nominal raw-value
wrappers merely to make their declarations look more ordinary: wrappers would
introduce raw/wrapper bridging, layout, generic-lowering, optimizer, and ABI
obligations. Any implicit source-level bridge would additionally require an
explicit conversion-evidence design. A future dedicated `Builtin` module may
organize kernel names after module identity and imports exist, but a namespace
is not authentication and does not justify paired raw and wrapper
representations. Similarly, parsing a compiler-only declaration marker may
improve diagnostics and reviewability, but the marker is never authority by
itself.

This declaration model introduces no compiler-defined implicit conversion.
The prelude's `Int32`-to-`Int` conformance remains user-defined conversion
evidence even when its implementation calls a compiler intrinsic. Direct
`Unit`-value erasure during native lowering and future foreign
calling-convention adaptations remain lowering operations rather than source
conversions.

Use the layer terminology defined by the normative [Language And Build
Environments](../docs/reference/environment.md) chapter. In particular, a
kernel facility, a compiler intrinsic, and a privileged declaration are not
synonyms. A privileged declaration derives authority from compiler-owned
provenance and exact semantic identity; an `unsafe` operation in ordinary code
assumes a documented safety obligation but gains no compiler privilege.

## Runtime And Standard Environment

Lace is an application language first, and the compiler may rely on a language
runtime to implement its source-level guarantees. Value semantics are the
observable contract; copy-on-write storage is the default optimization strategy
for values whose physical representation benefits from sharing. Ordinary
copying must remain logically independent even when storage is retained and
shared internally.

Reference counting is the default lifetime strategy for shared and aliased
runtime resources. These choices are implementation principles rather than ABI
promises: a representation may use a different strategy when it preserves the
same safety, lifetime, and value-semantics contract and has a documented reason.
The compiler, runtime, prelude, and standard library should be designed as one
coherent environment rather than forcing compiler-known substitutes for the
batteries that ordinary programs need.

Catalog knowledge, profile availability, request activation, source visibility,
automatic import, bootstrap necessity, runtime-provider selection, and native-
link necessity are independent properties.
Compiler inputs and build requests should represent those properties directly instead of inferring one from another.
An environment profile validates the independently selected target and supplies provider facts for one artifact build; it does not silently change declaration meaning or turn an understood foreign calling convention into a linked library.

Semantic module imports are exact, program-owned directed edges. Catalog names
resolve only to activated `ModuleID`s after availability has been checked; the
edge retains explicit and automatic provenance without becoming a lexical
declaration or flattening the target's names. Direct edges own namespace
visibility. Provider-sensitive facilities alone follow the graph transitively,
through one shared closure that excludes the kernel and treats order as
non-ranking presentation. In the current one-primary-source compilation model,
profile automatic-import policy contributes edges to that primary source;
compiler-distributed components declare their own dependencies explicitly.

Automatic roles and valid module-scope imports of available catalog entries
seed request activation. Imports written in each activated compiler component
extend the queue to a fixed point. The driver preserves deterministic first-
demand order, loads each exact role once, and terminates cycles. Malformed,
nested, unknown, or unavailable imports cannot load a component merely because
their tokens or spelling resemble a valid request. Activation itself creates no
namespace or provider contribution; only the checked edge does that.

Qualified module lookup consumes the target `ModuleID` from one such direct
edge and inspects only that module's declaration root. It must not perform a
second spelling-to-module lookup, walk the target's prelude parent, traverse a
provider closure, or flatten candidates into the caller. Function overload
selection and explicit generic specialization may operate on the resulting
exact declaration bucket, but selected HIR retains the target-owned `DeclRef`.
An explicit generic clause enters the same candidate-local telescope and
overload transaction used by an unqualified call; qualification changes only
how the candidate bucket is found. Private declarations never enter that
bucket, and a known nongeneric callable is diagnosed at the qualified
application rather than retried through type- or value-member lookup.
Sequential locals and nested lexical declarations shadow a module namespace
before this direct lookup boundary.

### Current Test Profiles And Hosted Native Contract

An environment profile declares which independently selected targets it admits and names the startup, linking, runtime, and host facilities assumed by an artifact build.
It validates the request's target rather than selecting a competing target identity.
It is an implementation/build contract, not a rule about what Lace source means.
The compiler CLI and every compiler fixture name the profile they actually exercise so a convenient host default cannot become an invisible language dependency.
Fixture RUN directives pass their one profile through the public CLI rather than recording documentary metadata or inferring a profile from the requested artifact kind.
Target and host-tool requirements remain independent fixture capabilities.
When a proof concerns a selected-target facility that is not universally
available, fixture applicability consumes the corresponding fact from that
same resolved target description. It must not duplicate target triples or
ambient host heuristics. Non-applicability is a distinct orchestration result
evaluated before resources or commands; it does not turn a hard requirement
into permission to skip a proof on a target that claims the facility.

The driver currently resolves two test-scoped profiles.
Both admit `Target::Host`, select the compiler-owned kernel source and ordinary
prelude, and know the exact `Core`, `UTF8`, `C`, and `POSIX` catalog entries.
Both make `Core` and `UTF8` available and automatic. `minimal-host-test` makes
no other environment module available; `hosted-native-test` additionally makes
`C` and `POSIX` available for explicit import when the selected target
description publishes their ABI capabilities, but does not make either
automatic. The automatic edges bind both namespaces. Core's ordinary
`Result<Value, Error>` declaration therefore requires qualified lookup as
`Core.Result` and receives no prelude-style lexical injection. Fixed arrays,
Byte, and String form narrow implemented exceptions: semantic authentication
resolves the exact Core declarations, and automatic policy projects those
existing bindings into the primary root as bare `Array`, `Byte`, and `String`.
The projections
create neither aliases nor second declarations and must not become a general
declaration-flattening import path. `UTF8.CodeUnit` is an ordinary transparent
alias to `Core.Byte`.
The driver derives initial activation roots from automatic-import policy, then
adds valid available explicit demands and their transitive component imports;
catalog knowledge and availability alone do not load syntax.
Compiler-distributed bytes may reside in the compiler binary, but a component is *loaded* here only when it is registered in the request `SourceManager`, lexed, parsed, checked, and assigned a program-owned module identity.
The activated component retains a typed environment role, logical module name,
and an explicitly cataloged public source plus optional private implementation
source before entering `EnvironmentModuleSyntaxInput`. Both sources are
ordinary parsed Lace contributions to one logical module; no filename or path
infers their publication role.
Its visibility in primary source is the resulting checked explicit or automatic
import edge, not bootstrap inheritance or global injection.
Neither profile contributes a runtime contract, runtime provider, or typed native input.

| Role | Kind | Logical name | Public source | Private implementation source |
|---|---|---|---|---|
| `Core` | core | `Core` | `stdlib/core.lace` (`<lace-core>`) | none |
| `UTF8` | core | `UTF8` | `stdlib/utf8.lace` (`<lace-utf8>`) | none |
| `C` | foreign | `C` | `stdlib/c.lace` (`<lace-c>`) | none |
| `POSIX` | platform | `POSIX` | `stdlib/posix.lace` (`<lace-posix>`) | `stdlib/posix-implementation.lace` (`<lace-posix-implementation>`) |

Public and private contributions share the environment module's internal root
scope, import graph node, HIR owner, and ordinary redeclaration rules. The
declaration index applies an exported-only projection of that shared scope
during cross-module qualified checking, before overload formation, so private
candidates and locations cannot leak through diagnostics. The checked module
later seals the equivalent exported declaration inventory from public bindings.
Private provider declarations (`implement`, operator, and precedence metadata)
are rejected by the initial boundary because the current provider closure is
module-granular rather than declaration-visibility-aware.
Generic LIR retains source-part provenance for reachable private declarations;
foreign metadata remains inert until ordinary body reachability selects it.

Outside the narrowly authenticated `core(array_type)` and `core(byte_type)` claims,
`stdlib/core.lace` is unprivileged source. Its positional
`Result.Success(Value)` and `Result.Failure(Error)` cases flow through ordinary
enum checking and lowering. Loading the generic template may retain checked or
Generic-LIR metadata, but cannot itself create a specialization-plan instance,
monomorphic definition, LLVM type, external symbol, runtime contract/provider,
or native input. Reachable closed applications alone may demand later
representation work.

The physical catalog and exact activated source identity select environment
provenance. Equal bytes, logical spelling, and virtual-looking filenames do not
authenticate user source, while compiler distribution alone grants no kernel
privilege. Unactivated component bytes are untouched. A failure in an activated
component is internal and retains its exact source span; a user-primary error
remains a source failure when compiler source appears only as secondary context.
`minimal-host-test` has no executable-link provider, so a request for executable emission fails during environment capability validation before source loading or linking.
`hosted-native-test` additionally selects the audited hosted executable contract:

- LLVM emits position-independent object code for `Target::Host`, using LLVM's
  default host triple, host CPU/features, and native target registry.
- Environment resolution selects the exact GNU-compatible compiler driver:
  `LACE_LINKER` is preserved when present, and absence selects `cc`. This step
  records the executable and dialect without checking tool availability.
- The driver writes the generated object to a temporary directory, composes the
  empty profile prefix and suffix around artifact inputs, and gives `lace-link`
  the complete immutable request.
- `lace-link` checks path-bearing native inputs before spawning the already-
  selected driver. It adds only the Lace object and `-o <output>`; the compiler
  driver supplies its normal startup files, dynamic-loader policy, support
  libraries, and system-library defaults.
- The resulting process uses the host ABI convention for `main`; the prototype
  currently maps the returned `Int32` to process status.

On the audited x86-64 Linux development host, GCC 13 supplied `Scrt1.o`,
`crti.o`, `crtbeginS.o`, `crtendS.o`, and `crtn.o`, selected a PIE executable and
the system dynamic loader, and linked GCC support libraries plus `libc`. The
resulting executable declared `libc.so.6` as a dynamic dependency. Those names
are evidence about that host toolchain, not portable contents guaranteed by the
profile.

The hosted profile therefore proves hosted native execution only.
It does not claim a freestanding process entry, a stable Lace ABI, a libc-free
executable, or a source-level dependency on C APIs.
Object and LLVM-IR emission do not run the linker.
The complete component inventory is source-only: it does not select a foreign
symbol, linker input, executable provider, or source-level libc dependency.
The current C and POSIX sources declare the authenticated target-owned carrier
identities `C.Int`, `C.Size`, `C.RawPtr`, and `POSIX.SSize`, together with the
authenticated `C.Ptr<T>` type constructor and safe `C.equal` target operation.
Their availability and semantic authentication are governed by the
compiler-neutral target ABI capabilities described below; their layout facts
are not copied into source or semantic identity. Contextual integer literals
materialize directly as exact authenticated integer carrier values and
`C.equal` compares two `C.Int` values through ordinary safe-call selection.
Neither facility is a conversion, foreign symbol, libc call, or native
dependency. Unsafe foreign declarations and calls use a separate checked
bodyless-callable path; reaching either that path or `C.equal` still does not
emit LLVM or add a native dependency by itself.
Making either module available, activating it, or importing its metadata does
not by itself introduce any foreign symbol, native dependency, or runtime
effect.
Startup/linker defaults remain distinct from foreign symbols that Lace source explicitly imports.
This inventory does not preselect package topology or a runtime provider model.

### Byte, String, And Call-Scoped Regions

The facilities in this section are the current bounded text and byte-I/O
surface: Byte and its UTF8 alias, String and its text observations, checked
target-carrier conversions, immutable and mutable call-scoped regions, checked
region advancement, raw provider outcomes, and stronger partial-transfer
wrappers.

Core owns one ordinary target-independent octet identity, `Core.Byte`.
`UTF8.CodeUnit` is a transparent namespace alias for that identity rather than
a second storage scalar. This keeps arbitrary binary input honest while still
making UTF-8 storage a sequence of exact octets. The identity is copyable and
supports contextual literals from 0 through 255, but it acquires neither
integer arithmetic nor a C ABI through representation resemblance.

`Core.String` is a copyable honest subset of the permanent
value type, not a temporary static-text identity. Copyability belongs to the
type and does not depend on a value's backing provenance. Semantic checking
decodes a plain literal to a scalar sequence once; checked HIR retains exact
canonical UTF-8 bytes, its explicit byte count, and source evidence. Generic
LIR, specialization, and monomorphic LIR carry the same length-bearing String
value as a distinct ordinary logical leaf. Calls, results,
control-flow joins, tuples, Arrays, nominal fields, and enum payloads transport
that leaf by value. LLVM privately realizes it as an immutable address plus
selected Lace-`Int` count and emits exact-size private byte storage, including
zero bytes and embedded NUL, without appending a terminator or exposing address
identity. Dynamic indexing checks `index < 0 || index >= count` and traps before
forming an address or loading; a statically authenticated index retains its
exact normalized value and is revalidated at both LIR boundaries. The initial
operations `Core.utf8_code_unit_count(of:)` and
`Core.utf8_code_unit(of:at:)` observe only byte count and checked code units.
They must not implement normalization-aware `String` equality as byte equality
or imply dynamic allocation, mutation, interpolation, or general Unicode
iteration.
String itself still has no address, terminator, pointer decay, or foreign ABI
projection. Its immediate immutable byte-region bridge is instead one
authenticated `C` operation whose result exists only as the direct operand of
the consuming foreign call. Semantic checking selects the String overload by
the prepared source's exact `Core.String` identity, then retains String as a
distinct region-source case through HIR and both LIR forms. Dynamic bounds use
the source descriptor's Lace-`Int` count; unlike a generic fixed Array, a
String region never defers its available extent to specialization.
Foreign metadata literals consume the same decoder and then impose their
additional nonempty/no-null rules instead of maintaining a divergent escape
implementation.

A repeated fixed-array literal evaluates one context-checked copyable element
once and copies it into a compile-time number of pairwise-disjoint element
places. This is the bounded construction primitive needed for byte buffers and
scratch storage. It neither invokes the expression repeatedly nor establishes
default initialization, allocation, or unknown-count storage.

The foreign byte bridge is represented as access evidence, not an address
value. HIR and both LIR forms retain one discriminated source descriptor:
read-only fixed Byte Array, read-only String, or exclusive-mutable fixed Byte
Array. The descriptor carries the already evaluated source identity together
with its storage-specific extent authority, while the region retains checked
start and count and the direct consuming foreign call. No intermediate
operation can publish a `C.RawPtr`, store the region, or erase the source
lifetime. One logical region parameter expands during C ABI normalization to
address and `C.Size` slots that both map back to the same source ordinal.

Mutable arrays lower independently of their ordinary value ABI. A backend may
spill the complete current value into contiguous one-byte call storage, pass a
selected region, reload after normal return, and then perform the ordinary
direct-`inout` writeback. That sequence promises address stability only during
the call and preserves array value semantics across calls. Zero length carries
no address identity or dereferenceability promise. Selecting a remaining
region after partial progress recomputes a checked logical start/count pair
over the original storage; it never exposes pointer arithmetic.

Bounds, direct nonescape, and Lace-side exclusivity are compiler-enforceable,
but an arbitrary native implementation can still retain an address or violate
the reported access extent. Region-consuming calls and wrappers that rely on
that promise therefore remain explicitly unsafe. A future safe surface must
authenticate a trusted provider contract rather than assuming that an ordinary
Lace wrapper makes foreign behavior safe.

The buffered POSIX proofs own a repository C shim and a C library input in each
artifact's explicit ordered native inputs. The deterministic primitive beneath
the production shim authenticates exact retry, partial-transfer, suffix, and
failure transitions; a separate regular-file smoke fixture lets the same shim
call the real POSIX primitives. The shim snapshots `errno` immediately and
returns one self-contained encoded scalar; both proof paths clobber ambient
`errno` before comparing the saved typed failure. Lace never consults ambient
last-error state. Neither module availability nor the hosted executable profile
supplies those inputs. This arrangement is evidence for a future selectable
provider seam, not permission to make libc a hidden Core, profile, or
pure-program dependency.

## Target And Foreign ABI Evidence

Resolve one immutable, compiler-neutral target description at the build-request boundary before environment policy or semantic checking runs.
The description retains the selected target identity and separately owns
ordinary Lace data-layout facts and the data-layout/calling-convention facts
needed to validate foreign ABI declarations. Numerically equal facts in those
two inventories never merge their semantic authority.
Environment resolution copies that exact evidence into its result, derives C and POSIX module availability from its capabilities, and passes it into every semantic program checked for the request.
A successful `CheckedProgram` retains the same description.
These construction paths, plus semantic-input validation of every target-dependent available role, prevent profile availability and semantic ABI meaning from silently disagreeing.

The prototype publishes foreign-ABI facts only for the audited default-LP64
`x86_64-unknown-linux-gnu` host configuration; the superficially similar x32
ABI is unaudited and receives no such facts.
The same audited target independently gives ordinary Lace `Int` a signed
64-bit layout aligned to eight bytes. This language fact is explicit target
evidence: it is never inferred from Rust or C integer types, pointer width,
LLVM types, or an LLVM data-layout string.
Its C ABI uses the C calling convention, a signed 32-bit `C.Int` aligned to four bytes, an unsigned 64-bit `C.Size` aligned to eight bytes, and 64-bit C-compatible pointers aligned to eight bytes.
Its POSIX ABI uses a signed 64-bit `POSIX.SSize` aligned to eight bytes.
Other host configurations retain their selected target and an honest
compiler-neutral classification of architecture, operating system, pointer
width, ABI environment, and target-ABI category, but publish neither C nor
POSIX ABI capability; a profile therefore cannot make those modules available
there.
These are audited compiler facts, not values calculated from Rust `size_of` or alignment queries.

The target description must not expose LLVM types.
LLVM target-machine construction consumes the same selected target identity later and privately adapts it to a triple, data layout, and LLVM types.
Textual LLVM IR, object emission, and executable linking must not silently choose different targets merely because they occur at different phases.

Generic LIR, the monomorphization plan, the private type-specialization draft,
and sealed monomorphic LIR retain the exact same selected target description;
no later phase resolves it again. Monomorphic LIR preserves ordinary Lace
`Int` as its own direct logical type and preserves concrete values as
mathematical `i128` data validated against the selected Lace integer layout.
Semantic runtime-readiness and copyability classification remain
target-independent language judgments, so they may admit logical `Int` even
when the selected target publishes no optional `LaceDataLayout`. Native
specialization is the physical-capability boundary: concrete `Int`
materialization retains its own range-and-layout gate, while source-anchored
runtime-type reachability rejects absent target evidence before publishing a
plan—including `Int` nested through tuple elements, stored fields, and enum
payload metadata. Monomorphic sealing, validation, and LLVM lowering may then
treat the retained Lace layout as an invariant; they must not forge it or infer
it downstream.
It separately gives `C.Int`, `C.Size`, and `POSIX.SSize` distinct logical
integer identities and preserves their constants without narrowing through
Lace `Int32`. Width, signedness, and alignment remain facts of the appropriate
Lace-data-layout or foreign-ABI inventory in the retained target description,
not fields copied into each IR type. Monomorphic LIR likewise distinguishes
`C.RawPtr` from every recursive `C.Ptr<T>` application. A typed pointer records
only a nonzero constructor depth and its exact terminal C/POSIX carrier, so the
compact Rust IR descriptor remains `Copy` and structural without retaining
generic plan identities or a physical pointee layout. Separately, the source
types belong to the initial copyable-type closure: a copy duplicates the opaque
carrier value and neither the pointee nor any ownership or alias guarantee.

The LLVM backend consumes the retained target description through one
request-owned adapter. That adapter creates the sole target machine, configures
the module, maps Lace `Int` from `LaceDataLayout`, maps each foreign logical
integer carrier from its ABI inventory, and maps every admitted logical C
pointer to LLVM's opaque default-address-space `ptr`. It checks LLVM width and
alignment against the corresponding retained authority, materializes
mathematical integer constants at their exact width, and supplies the same
machine to object emission. The shared final LLVM construction mechanics do
not merge Lace data-layout authority with foreign ABI authority. Signed
`Int32`-to-`Int` widening uses the selected Lace `Int` width and is independent
of C `int`. Exact ordinary Lace `Int` comparison likewise derives its LLVM
integer type only from `LaceDataLayout` and uses signed ordering; it neither
borrows a foreign carrier nor establishes a stable Lace ABI. The shared opaque
LLVM representation does not merge the distinct LIR pointer types or authorize
casts, dereference, pointer arithmetic, comparison, address-space changes, or
optimizer attributes. Direct Unit results and parameters continue to erase at
this value/ABI boundary, while stored Unit retains its zero-sized slot.

Compiler-contributed C and POSIX source uses a dedicated **target facility
declaration** claim rather than impersonating either an ordinary declaration or
a kernel intrinsic. The internal forms are `target(role) type Name;`,
`target(role) type Name<T>;`, and
`target(role) func name(parameters) -> Result;`. Their concrete syntax retains
the exact prefix, identifier-shaped role, declaration kind, generic binder or
callable signature, terminator, and source spans. Parsing establishes only that
source wrote a well-formed claim. Authority additionally requires the exact
compiler-contributed C or POSIX module role, trusted component provenance,
expected declaration kind and semantic identity, and matching resolved target
facts. The spelling, a matching name or signature, compiler distribution by
itself, and virtual-looking filenames grant no target facility to ordinary
source. Authentication must publish the complete required role set atomically
instead of exposing a partially validated target module.

The exact target-facility role vocabulary is `c_int` for `C.Int`, `c_size` for
`C.Size`, `c_raw_pointer` for `C.RawPtr`, `c_pointer` for `C.Ptr<T>`,
`posix_ssize` for `POSIX.SSize`, and `c_equal` for `C.equal`. Those
spellings are semantic authentication inputs, not parser keywords. Target-type
authentication closes `c_int`, `c_size`, `c_raw_pointer`, `c_pointer`, and
`posix_ssize`, then authenticates `c_equal` against those canonical types
before publishing the complete operation inventory. Each stage publishes its
complete required role set atomically. Target type claims alone admit one
ordinary generic-parameter clause so the source can retain the `T` binder of
`C.Ptr<T>`; target operations remain nongeneric, and
the internal forms admit no `where` clause, representation body, callable body,
or inferred terminator.
This deliberately narrower surface describes the closed compiler/target
contract without pretending that target facilities are ordinary generic
declarations. Syntax preserves a written binder without deciding whether a
particular role requires it or whether its arity and annotations match;
role-aware authentication owns those diagnostics.

`c_equal` requires the exact source shape
`target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Bool;` up to
alpha-renaming of the internal names and transparent aliases that normalize to
the exact carrier and kernel types. Its external labels are `left` and `right`
in that order. Authentication mints a dedicated program-owned target-operation
identity and retains source spans and a canonical safe callable signature.
Ordinary lookup, argument matching, overload selection, effect checking, and
HIR calls consume that identity without treating it as a kernel intrinsic,
foreign symbol, libc facility, or operator. Generic LIR retains exact target
operation identities in both direct calls and protocol-witness mappings.
Planning discovers reachable operations through ordinary calls and closed
evidence, type specialization carries them without a body, and monomorphic LIR
publishes fresh program-owned target-operation identities and closed logical
signatures. Unused component metadata and unreachable call graphs remain
inert. Target-integer literal values likewise seal as exact logical
monomorphic values. The LLVM backend maps authenticated `C.equal` identities to
an inline equality comparison over the selected `C.Int` carrier; it never
dispatches from spelling and emits no declaration, external symbol, provider,
or native input. Evidence-only reachability retains the operation inventory but
emits no comparison. Logical sealing itself still neither chooses an LLVM type
nor emits an operation.

The contextual words `target`, `type`, and `func` remain ordinary identifiers
and external labels wherever declaration grammar has not selected one of these
internal top-level forms. The parser does not interpret a role spelling or
consult the selected target. Keeping syntax lossless but semantically powerless
lets authentication diagnose malformed compiler components at their source
locations without turning parser recognition into privilege.

A foreign function is its own declaration kind, not an ordinary function with
a missing body and not a kernel intrinsic. Checked HIR retains exact source
identity, calling convention, symbol bytes, unsafe effect, target, and
ABI-normalized signatures. Semantic admission is an atomic identity-free batch:
surface, literal, linkage, signature, and namespace validation all finish
before the declaration store and ordinary lookup receive any foreign identity.
The compiler prelude cannot introduce foreign declarations; optional
environment and runtime modules own native contracts without making them
bootstrap primitives.

The checked representation exposes two ABI projections. The ordinal-bearing
lowering signature maps materialized ABI slots back to logical parameters. The
ordinal-free compatibility signature retains only the ABI parameter sequence
and result used by link-unit symbol validation. Generic LIR retains external
declaration inventories and exact foreign-callable references separately from
defined Lace functions, for direct calls as well as selected protocol-witness
entries. Planning discovers reachable foreign functions through those same
call and evidence edges without reserving a function instance, root, body, or
recursive body edge. Type specialization preserves the bodyless identity, and
monomorphic publication mints a fresh program-owned foreign-function identity
with its closed logical signature, source evidence, checked ABI lowering map,
and canonical exact-symbol contract. Compatible Lace declarations remain
distinct callables while sharing one reachable symbol contract; unused foreign
metadata and unreachable call graphs remain inert. This logical seal itself
emits no LLVM declaration and adds no native dependency. The LLVM backend
declares each reachable canonical symbol contract exactly once from its
retained compatibility signature, then maps every distinct logical foreign
identity to that shared declaration plus its own ordinal-bearing ABI
projection. It passes exact checked UTF-8 symbol bytes without display
escaping, explicitly applies the checked C convention to both declarations and
call sites, and consumes target-integer layouts only through the request's sole
target adapter. Evidence-only reachability emits a declaration without a call;
dormant metadata emits neither. Object emission may retain unresolved symbols,
while link requests continue to supply native inputs independently. Before
creating an LLVM context, the backend joins reachable exact foreign bytes and
Lace linkage names under LLVM's single global namespace. It rejects collisions
rather than silently merging a bodyless foreign contract with a Lace body, and
rejects the `llvm.` intrinsic namespace rather than allowing LLVM to reinterpret
an exact user symbol.

ABI normalization is checked evidence, not an implicit conversion. Ordinary
Lace scalars and nominal aggregates gain no C layout from their current LLVM
representation. Target-owned C and POSIX carriers enter a foreign signature
directly. A logical `Unit` result normalizes to C `void`, while every direct
Unit parameter occupies no C parameter slot; argument evaluation remains in
source order before its payload erases. Stored Unit uses a non-`void`,
zero-sized representation. The logical signature remains distinct from both
ABI-normalized views in HIR and both LIRs: direct Unit values and call operands
therefore remain typed SSA values through the monomorphic seal even though the
later foreign ABI drops their slots. A pointer, reference, or addressable place
of Unit remains semantically meaningful, while its physical pointer
representation and zero-sized-place address identity await the language memory
model. Admitted `C.RawPtr` and recursive `C.Ptr<T>` values remain distinct
logical types through monomorphic LIR while sharing the selected C pointer ABI
layout and opaque LLVM transport type. That transport carries no nullability,
aliasing, access, ownership, lifetime, pointee-layout, or address-identity
promise. Within one link unit, exact symbol bytes identify the external entity;
declarations may share it only after comparing the selected target ABI, calling
convention, and ordinal-free compatibility signature, including Unit erasure.

The repository's hosted pointer proof compiles a self-contained C sidecar and
supplies its object explicitly through the artifact's ordered native-input
boundary. C-owned static storage produces raw, typed, recursively typed, and
null pointer values; ordinary Lace functions only copy the opaque carriers
before one mixed foreign call returns a scalar status. C alone performs pointer
comparison and dereference. The sidecar calls no library API, so its explicit
object dependency is distinct from the hosted executable provider's separately
observed startup and libc dependencies. A dormant pointer-declaration proof and
driver inventory assertions independently establish that importing C metadata
adds no runtime provider, profile native input, or foreign implementation.

The hosted byte-filter proof makes the opposite dependency choice explicitly:
its artifact supplies both a repository-owned C sidecar object and the dynamic
library lookup name `c`. That sidecar owns C stdio, normalizes both EOF and input
failure to the `C.Int` sentinel 256, retains byte zero as data, records input,
output, and flush failures for a scalar finishing operation, and calls no
allocation API. Lace wraps its three unsafe entry points with ordinary
functions and implements the echo loop using scalar comparison and mutable
control flow. Exact streams prove byte preservation; they do not define Unicode
characters, strings, buffering, safe general I/O, or a language-level libc
dependency.

Foreign symbol compatibility is a phase-neutral contract over explicitly
ordered checked occurrences, not a reachability query or a reconstruction of
semantic types. Artifact-input order contains checked module-inventory order,
which contains each HIR module's foreign-declaration order. The first exact-byte
occurrence is a stable diagnostic anchor rather than a winner. Every later
incompatible occurrence retains structured first/later differences in fixed
target, convention, result, parameter-count, and ascending shared ABI-slot
order. Source checking applies this contract to every admitted module before
publishing a checked program; specialization and monomorphic publication
separately derive and canonicalize the reachable external-symbol inventory
without activating dormant environment modules or changing the compatibility
judgment. LLVM and linking consume that sealed result in later capabilities.

The compiler driver projects that sealed inventory once into exact-byte
`NativeSymbolName` evidence retained by successful native compile results and
executable-link failures. It does not reconstruct names from source, LLVM text,
object inspection, or linker diagnostics, and the low-level linker remains
unaware of semantic symbols. The current one-input native boundary maps its one
monomorphic inventory directly. A future multi-object boundary must validate
cross-program ABI compatibility before joining same-byte names; byte-only
deduplication would conceal conflicts. Because evidence-only reachability can
retain a symbol contract without emitting a call or relocation, even a
singleton inventory does not identify an unresolved symbol. That optional
failure field remains absent until portable inspection provides independent
evidence rather than platform linker prose.

The current native artifact request has exactly one explicit semantic input and
therefore one primary `CheckedProgram`. Semantic publication validates that
program as the artifact's sole occurrence sequence. The public validator can
already consume explicitly chained occurrence iterators from several checked
programs, but no current driver or artifact-emission path assembles such a
multi-input sequence. That orchestration remains a later artifact-boundary
capability rather than an implied behavior of the present compiler.

Every typed native input participates in one ordered link sequence; parallel
per-kind collections must not discard the relative placement of objects,
archives, libraries, or search paths. Environment profiles retain their own
ordered prefix and suffix around the artifact's ordered native inputs, so
startup and support defaults keep explicit provenance without making the merge
policy implicit. Link failures report the selected profile, executable-link
provider, linker, target, typed request, captured diagnostics, and reachable
foreign symbols. They name a particular unresolved symbol when the linker or a
portable inspection step identifies one, rather than assuming every linker
exposes that fact structurally.

## Generic IR And Lowering

Check each generic declaration body once, parametrically. Lace-specific HIR and
LIR preserve generic binders, compile-time parameters, substitutions, and
conformance witnesses explicitly. Monomorphization is an explicit operation on
generic Lace IR, preferably LIR, rather than an incidental side effect of LLVM
emission.

The initial native backend may require every reachable generic operation to be
fully monomorphizable. When valid source requires a dynamic generic lowering
that the compiler has not implemented, diagnose that unsupported capability at
the monomorphization-readiness boundary. After that boundary succeeds, generic
operations reaching LLVM code generation violate an internal compiler invariant
and are internal compiler errors. A future dynamic implementation can promote
generic arguments and witnesses to runtime parameters without forcing semantic
HIR to be redesigned.

The prototype's native reachability policy starts from every direct,
non-generic user function under the empty specialization environment. Generic
templates, compiler-supplied prelude declarations, and implementation members
are not roots merely because they exist. Exact calls and the requirement
targets of closed conformance evidence expand the reachable graph. A concrete
instance is keyed by its exact template plus a canonical, complete environment;
equal keys share one instance. Reserving the key before traversing its body
supports forward calls and recursion at the same environment without cloning a
second instance.

Changing-key recursive expansion, non-finite specialization, and non-closed
specialization environments are source capabilities that the static prototype
does not yet support and must be diagnosed before LLVM. Successful sealing
publishes the entire finite closure atomically in a runtime-only owner. The
driver retains that owner beside the generic-LIR owner that produced it, but
their identities never alias. LLVM may only consume the sealed program and
therefore performs no semantic lookup, generic selection, witness search, or
specialization.

## Diagnostics, Recovery, And Phase Invariants

Unsupported or invalid source is never a compiler invariant violation. The
semantic construct that recognizes a source problem owns its diagnostic and
should recover with a structurally valid poisoned value when continued checking
can produce useful independent diagnostics. Error values should suppress
cascades without erasing useful source structure.

A successful stage result must satisfy the documented invariants of its output
representation. Compilation stops before a downstream stage receives poisoned
IR. If a downstream stage observes an invariant that a successful upstream
stage promised to establish, report an internal compiler error rather than
misdiagnosing the Lace source.

Route diagnostics through a sink abstraction. Buffered child sinks are part of
speculative checking: a rejected overload, relation probe, or conformance
candidate must not leak diagnostics into the selected program meaning.

## Testing And Development Environment

Tests protect source behavior, diagnostics, and representation invariants, not
incidental dump spelling. HIR and LIR dumps are useful observation points when a
test can state the semantic fact being observed. Positive semantic tests should
eventually be complemented by end-to-end execution; negative tests should
normally assert diagnostics and recovery behavior.

Every change is validated in proportion to risk before integration.
Repository-local and hosted automation run the same authoritative checks rather
than defining competing notions of a valid change.
