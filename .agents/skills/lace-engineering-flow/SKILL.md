---
name: lace-engineering-flow
description: Guide every Lace increment through top-down architectural decomposition, API and representation design, black-box test authoring, implementation, and deliberate loopbacks. Use for new features, brown-field changes, language decisions, and compiler workflow improvements.
---

# Lace Engineering Flow

Every coherent increment follows four reasoning stages:

1. Architectural decomposition.
2. API and representation design.
3. Black-box test authoring.
4. Implementation and white-box tests.

This is progressive top-down refinement, not a one-way waterfall. A discovery
in a later stage can invalidate an earlier choice; explicitly return to that
stage, revise its artifacts, and then revisit every downstream choice.

Compiler work must meet `.agents/writing-good-code.md`,
`.agents/writing-literate-code.md`, and
`.agents/writing-good-compiler-code.md` across the staged review surface defined
in `AGENTS.md`. This is part of feature completion. It does not authorize
unrelated codebase-wide prose cleanup.

## Before the Stages

Read the active research direction, any supplied work-item acceptance criteria, relevant language
reference sections, affected implementation, and adjacent tests. Resolve
terminology before creating types or APIs. If the reference is ambiguous,
contradictory, or silent, make and document a principled language decision as
part of the increment rather than hiding policy in implementation behavior.

Use subagents aggressively for bounded work that preserves the main agent's
design context: repository archaeology, prior-art research, decomposition
alternatives, contract review, test-case enumeration, isolated implementation,
and independent review. The integrating agent remains responsible for reading
applicable instructions, reconciling conclusions, preventing overlapping file
edits, and ensuring that the final increment tells one coherent story.

## Design Evidence

Leave proportional evidence that the stages occurred. Evidence may live in an
external work item, a durable design document, the reference, API documentation, source-file
narrative, test names, or temporary notes while work is in flight. Before
commit, promote every current design decision to its durable home; ignored
`.agents/state/` notes are not project memory.

Work-item discussion or process notes do not make committed code understandable.
Before implementation is complete, make the final source reading order,
responsibilities, invariants, and algorithms clear in the code and adjacent
durable documentation that future maintainers will actually read.

For a non-trivial increment, record enough to answer:

```md
Problem:
Architectural decomposition:
Concepts and terminology:
API and behavioral contracts:
Black-box tests:
Implementation correspondence:
Loopbacks and rejected alternatives:
```

Scale this evidence to the work. A new semantic subsystem needs explicit
multi-file reasoning. An obvious helper may be fully explained by its name,
signature, and surrounding source prose.

## 1. Architectural Decomposition

Decide the top-level shape before designing individual declarations or writing
implementation bodies.

Determine:

- The responsibility and boundary of every module, submodule, crate, or file to
  create or touch.
- The dependency direction and the information that crosses each boundary.
- How the increment fits the active research direction and future language surface, including
  generic or diagnostic requirements already known to be coming.
- Which concepts need stable identities or durable intermediate
  representations instead of ephemeral strings or phase-local state.
- Which language-reference sections must change if the architecture embodies a
  syntax or semantic choice.
- How each touched source file will teach its problem, invariants, approach, and
  relationship to adjacent compiler stages.
- The increment's exact review surface under `AGENTS.md`, including which
  existing module narrative must change with its responsibility.

Prefer a narrow complete vertical slice over a broad collection of disconnected
internals, but do not force a vertical slice through architecture that cannot
represent planned features. Reject decompositions that rely on source order,
duplicate semantic decisions across phases, or ask a later lowering stage to
rediscover checked meaning.

Before proceeding, record the chosen decomposition, important alternatives, and
why dependencies point in their chosen direction.

## 2. API and Representation Design

Model the concepts, operations, contracts, and failure modes before implementing
their algorithms.

Determine:

- The client mental model and terminology.
- Types, identities, invariants, ownership, and legal state transitions.
- Public and module-internal operations, their signatures, and their observable
  behavior.
- Structured diagnostics and invalid/recovery values.
- Which checked facts and evidence later compiler stages may rely on.
- Documentation that makes declarations mean what their names suggest.

Write or revise signatures, type definitions, doc comments, and appropriate
stubs before substantive bodies. Design in dependency order, but validate
lower-level APIs against the needs of their higher-level clients. Keep
implementation convenience out of the API unless it represents a real client
constraint.

For every added or materially changed declaration, compare the proposed name,
opening documentation sentence, signature, and client-visible behavior. If they
do not state the same concept in the same terminology, redesign the declaration
before implementing it.

For language behavior, update the normative reference design before or alongside
the API that implements it. Ensure code, comments, diagnostics, tests, and the
reference use the same terms.

Before proceeding, review the API and representations independently when the
choice has broad architectural consequences.

## 3. Black-Box Test Authoring

Write tests against the contract before filling in implementation bodies.

Cover, as appropriate:

- Successful behavior through the public crate, compiler, or command-line
  boundary.
- Invalid programs and the structured diagnostics promised to users.
- Boundary cases, ambiguity, cycles, or recovery behavior named by the design.
- Interactions with already supported features and representative future-facing
  cases that the increment claims to enable.
- Reference examples whose behavior has become normative.

Black-box tests specify behavior the project wants to preserve. Do not expose a
private helper merely to test it or lock in incidental internal structure.
Confirm that each acceptance criterion has an observable test or a documented
reason why another validation form is appropriate.

The tests are allowed to fail at this stage for the expected reason. A compile
failure caused only by an intentional stub is different from an incoherent test
contract; resolve the latter by looping back to design.

## 4. Implementation

Implement the designed operations until the black-box tests pass without
weakening their intent.

- Preserve the chosen module boundaries and checked phase invariants.
- Use precise names and explicit intermediate values so each line does what it
  looks like it does.
- Explain non-trivial representations, algorithms, constraints, and trade-offs
  in durable source prose. Comments should teach why the design works, not
  narrate syntax or preserve implementation history.
- Reshape helpers, declaration order, and local abstractions when the code
  cannot be explained cleanly.
- Read each touched source section as a maintained document. Add enough prose
  to expose the conceptual phases and invariants; a long span of non-trivial
  logic with no explanatory narrative is a design warning, not a finished
  implementation.
- Add white-box tests only for internal corner cases or paths that the public
  contract cannot exercise naturally.
- Keep source/reference documentation and terminology synchronized with the
  implementation that actually emerged.

Do not silently widen the increment to nearby cleanup. Record an external follow-up when the
increment exposes independent work.

## Loopback Discipline

Pause implementation and revisit an earlier stage when, for example:

- A new file needs access to private state across the proposed dependency
  boundary.
- An API lacks information, makes invalid states easy to construct, or is hard
  to describe from the client's perspective.
- A black-box test cannot express the promised behavior without coupling to an
  implementation detail.
- A source comment becomes vague because the representation lacks a coherent
  invariant.
- A language edge case contradicts the reference or a newly chosen rule.

Record which stage changed and why. Revisit all following stages: an
architecture change can invalidate APIs and tests; an API change can invalidate
tests and implementation. Do not patch only the immediate symptom.

## Phase Review

Before local validation and commit, confirm:

- Architecture was chosen top-down with clear responsibilities and dependency
  direction.
- APIs and representations express current terminology, invariants, contracts,
  and errors before implementation details.
- Black-box tests protect intended observable behavior and negative cases.
- Implementation corresponds to the design, with white-box tests only where
  justified.
- Every loopback is reflected in later-stage artifacts rather than recorded as
  an excuse for stale design.
- Language decisions are normative in `docs/reference`, while current
  implementation rationale is durable in source or design documentation.
- Every declaration in the review surface has one consistent meaning across its
  name, documentation, signature, implementation, diagnostics, and tests.
- Every touched source file or surrounding section teaches its coherent
  problem, constraints, decomposition, and non-obvious algorithmic flow.
- The review surface meets the literate quality bar without turning unrelated
  legacy cleanup into a prerequisite for delivering the increment.
