# Agent Orientation

Start with [`README.md`](README.md) for an overview of the project, then read
[`./.agents/plans/current.md`](./.agents/plans/current.md) to learn the active
research focus and the repository's prototype goal.

## Mission

The active development mission is a working prototype of the Lace compiler for
the language described by [`docs/reference`](docs/reference/README.md). Work
autonomously toward that outcome in small, complete increments. When asked to
continue autonomous development, follow
[`./.agents/skills/autonomous-dev-process/`](./.agents/skills/autonomous-dev-process/)
and do not expect routine design decisions to be supplied by the user.

Supervisory and implementation agents are deputized to:

- Make reasonable architecture, language-design, and implementation decisions
  where the repository does not already decide them.
- Install tools and packages needed to implement or validate the compiler.
- Create and update plans, skills, and documentation as the work reveals better
  ways to organize the project.
- Record transient delivery status in an external tracker when it is useful.
- Delegate bounded research, design, implementation, testing, and review work
  aggressively to subagents so that each agent retains a focused context.

Record durable decisions rather than relying on conversation context. Language
behavior belongs in the reference, current implementation design and rationale
belong in the codebase, and transient delivery status belongs outside the
repository.

When sources differ, use this authority order:

1. [`docs/reference`](docs/reference/README.md) for normative language behavior.
2. [Compiler And Development-Environment Design
   Principles](.agents/compiler-and-environment-design-principles.md) for durable
   implementation and environment architecture.
3. [`plans/current.md`](.agents/plans/current.md) and its active research plan
   for delivery scope and sequencing.

An external work item may constrain an increment's scope and acceptance
criteria, but it is not architecture or language authority.

If implementation discovery invalidates a durable principle, revise that
principle explicitly in the same increment instead of letting the delivery plan
or external tracker become a competing architecture specification.

## Engineering Workflow

Agent-facing workflows live in [`./.agents/skills`](./.agents/skills). Every
non-trivial increment, including brown-field work, follows the progressive
top-down loop in
[`lace-engineering-flow`](./.agents/skills/lace-engineering-flow/SKILL.md):

1. Architectural decomposition.
2. API and representation design, including contracts and documentation.
3. Black-box tests written from those contracts.
4. Implementation and white-box tests.

Later discoveries may require a deliberate loop back to an earlier stage. Do
not silently redesign an API or architecture during implementation.

All new code and every materially changed portion of existing code must meet
the standards in
[`./.agents/writing-good-code.md`](./.agents/writing-good-code.md) and
[`./.agents/writing-literate-code.md`](./.agents/writing-literate-code.md).
Compiler-pipeline work must also meet
[`./.agents/writing-good-compiler-code.md`](./.agents/writing-good-compiler-code.md).
This is a delivery gate, not an aspiration. A feature is incomplete when its
tests pass but its code does not explain its design clearly and truthfully.

The gate applies to the increment's *review surface*: every new file; every
added or materially changed declaration; the surrounding section needed to
understand it; and the owning module narrative when the change alters that
module's responsibility or decomposition. Untouched legacy code outside that
surface is not a blocker or a mandate for repository-wide cleanup. Existing
code whose contract, responsibility, invariants, or structure the increment
changes is inside the surface and must be brought to the bar.

## Plans and Delivery State

Research goals and priorities live in
[`./.agents/plans/current.md`](./.agents/plans/current.md). External work items
may break that scope into independently deliverable increments and record their
transient status. The current plan remains the authority for why the active
work matters and what its exit criteria are.

Use [`./.agents/state`](./.agents/state) for disposable notes about in-flight
work or experiments. It is ignored by Git and is not durable project memory.

Each completed increment must be locally validated and reviewed before it is
integrated under the repository's current contribution policy. Local validation
remains a required quality gate even when hosted automation repeats it.

## Language Reference

The Lace language reference under [`docs/reference`](docs/reference/README.md)
is normative for the intended language, including surface that the prototype
has not implemented yet. When an increment makes or exposes a language-design
decision, update the reference in the same increment so the implementation is
guided by an explicit specification. Record unsupported compiler surface in
current capability documentation rather than weakening the language rule to
match a temporary limitation. When the reference is ambiguous or contradictory,
make the most principled decision supported by the language-design guidance,
document it, and continue rather than waiting for routine approval.

## Safety and User Work

Preserve unrelated user changes and never hide them in an autonomous commit.
Work around a dirty worktree, select a different increment when possible, and
only pause the affected work when changes genuinely overlap. Do not use force
pushes, destructive Git commands, broad deletion commands, or unrelated
external actions. The authority to install development dependencies, manage
the project's external planning state, commit, and publish does not authorize
destructive changes to user data or activity outside this repository and its
development workflow.
