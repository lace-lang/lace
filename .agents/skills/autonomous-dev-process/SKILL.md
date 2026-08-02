---
name: autonomous-dev-process
description: Drive autonomous Lace development from the active research focus through architecture, design, black-box tests, implementation, local validation, review, and authorized delivery. Use when the user asks Codex to advance the current focus, continue the autonomous development process, or pursue the Lace compiler prototype without routine supervision.
---

# Autonomous Dev Process

The user has deputized this workflow to pursue the compiler prototype without a
routine human decision loop. Continue across increments and research phases
until the prototype mission in `.agents/plans/current.md` is achieved or a genuine
catastrophic or repeated external blocker makes further progress impossible.

## Required Context

Before selecting work, read:

- `AGENTS.md`
- `README.md`
- `.agents/plans/current.md`
- `.agents/compiler-and-environment-design-principles.md`
- `.agents/skills/lace-engineering-flow/SKILL.md`
- `.agents/skills/test-lace/SKILL.md`
- `.agents/skills/review-lace-change/SKILL.md`
- `.agents/skills/commit-lace-change/SKILL.md`
- `.agents/writing-good-code.md`
- `.agents/writing-literate-code.md`
- `.agents/writing-good-compiler-code.md`
- The portions of `docs/reference` and durable design documents relevant to the
  active research focus or increment.

Inspect any externally supplied work item when the active work uses one for
acceptance criteria or transient delivery state.
Read ignored `.agents/state/` notes if present, but verify important claims
against committed sources because scratch files are not durable project memory.

## Authority and Boundaries

Within this repository and its development workflow, agents may:

- Make underspecified language, architecture, API, and implementation decisions
  that follow the repository's principles and existing behavior.
- Update the normative language reference when those decisions affect language
  syntax or semantics.
- Create or revise plans and skills when observed agent behavior shows that the
  process needs correction.
- Install development tools, compiler dependencies, libraries, and packages
  needed to implement or validate the project.
- Maintain external delivery state when the authorized workflow supplies a
  tracker.
- Commit completed increments and publish them through the repository's
  configured integration workflow.

This authority does not include force-pushing, discarding user changes,
destructive operations on broad paths, publishing unrelated content, contacting
people, changing unrelated projects, or weakening security boundaries. Prefer
repository-local or otherwise scoped dependencies when choices are equivalent,
and record material new build prerequisites.

## Durable State Model

Put each kind of knowledge where future agents will look for it:

- `docs/reference`: normative intended language syntax and semantics, including
  settled surface that the prototype does not support yet.
- Source, tests, and durable design documentation: current implementation,
  invariants, terminology, and rationale.
- `.agents/plans/current.md`: active research goal and exit criteria.
- External work items: forward deliverables, acceptance criteria, transient
  status, and blockers.
- `.agents/state/`: disposable notes for work that is still in flight.

Do not make an ignored journal the sole record of a design decision. Promote a
decision to the reference, source prose, tests, or a durable design document
before committing the increment that relies on it. Keep temporary prototype
limitations in external work items or implementation-support documentation; do
not silently redefine the intended language around them.

## Research Direction Maintenance

When the current research direction changes or its decomposition no longer
matches the plan:

1. Confirm the goal and exit criteria in `.agents/plans/current.md`.
2. Decompose the goal top-down into observable deliverables and dependencies.
3. Record that decomposition externally when transient coordination or status
   tracking helps.
4. Keep deliverables coherent, then split them into commit-sized increments as
   architecture becomes concrete.
5. Remove obsolete delivery state rather than preserving a stale roadmap in
   durable source.

When a research phase meets its exit criteria, define the next direction in the
current plan, update any external delivery state, and continue. Phase completion
is not a reason to wait for user approval.

## Continuous Work Loop

Repeat while the prototype mission remains incomplete:

1. Inspect `git status --short --branch`, recent commits, the active research
   focus, and any supplied external work item. Fetch the configured upstream
   and establish the current remote base before substantive work; if the remote
   advanced, integrate it safely before building the increment on stale history.
2. Preserve unrelated worktree changes. Work around overlap or select another
   increment rather than absorbing user changes into the active one.
3. Select the highest-priority unblocked deliverable. State one
   coherent increment and its acceptance criteria.
4. Delegate bounded context-gathering, prior-art research, independent design
   review, test enumeration, implementation components, and final review to
   subagents aggressively. Give each agent explicit files and outputs, avoid
   overlapping writes, and integrate their work under one accountable design.
5. Follow `lace-engineering-flow` in order: architecture, API/design,
   black-box tests, then implementation. Record and revisit loopbacks.
6. If the increment resolves a language ambiguity or makes a language decision,
   update `docs/reference` and its examples/tests in the same increment.
7. Stage only the complete coherent increment, including new files. Inspect the
   cached file list and diff; this staged snapshot is the candidate that every
   final check must validate and review.
8. Run targeted checks during development and the mandatory local validation in
   `test-lace` against that exact staged candidate.
9. Run `review-lace-change` against the same cached diff. Every non-trivial code
   increment requires a staged-snapshot review by an agent that did not author
   its implementation; self-review supplements but does not replace it. If a
   fix, restaging, or remote integration changes the candidate, rerun the
   applicable validation and the complete review.
10. Use `commit-lace-change` to commit the already validated and reviewed staged
    snapshot, then publish it through the configured integration workflow when
    authorized.
11. Update a supplied external work item only after integration exists. Keep
    durable design boundaries in the repository rather than a status comment.
12. Reassess the current research focus and immediately choose the next useful
    increment.

Keep commits self-contained: code, black-box and white-box tests, documentation,
reference changes, and durable rationale required by a feature land together.
Do not bundle unrelated cleanup merely because it was noticed while working.

## Decision Policy

Routine uncertainty is work, not a stop condition. When syntax, semantics, API
shape, architecture, terminology, or implementation detail is not fully
specified:

1. Gather repository context and relevant prior art.
2. Ask subagents for independent analysis when the choice is consequential.
3. Choose the option that best follows the project's language and compiler
   principles, keeps future features representable, and produces clear code.
4. Record the decision and rationale in the durable location that it governs.
5. Record an external follow-up only when genuinely deferred work remains.

Questions to the user may be sent as non-blocking requests for perspective, but
ordinary ambiguity does not pause autonomous progress. Prefer a reversible,
well-documented prototype decision over inactivity.

## Recovery and Stop Conditions

A failed approach, test, build, dependency install, publication, or external
tracker operation is not by itself a terminal blocker. Diagnose it, try safe
alternatives, revise an earlier engineering phase, or select independent work
while an external service recovers.

Stop the entire autonomous loop only when:

- The compiler-prototype mission and its documented acceptance criteria are
  genuinely achieved; or
- A catastrophic condition threatens repository or user data; or
- The same external condition repeatedly prevents all meaningful in-scope work
  after safe retries and alternatives have been exhausted, such as sustained
  repository unavailability, unavailable required credentials, or a required
  service outage.

Conflicting user changes, one blocked increment, a difficult design choice, a
failed check with an unknown fix, a large context, or an unavailable optional
tool do not normally stop the loop. Preserve work, document the local blocker in
an external work item when one exists, delegate investigation, choose another
increment, or hand the durable state to a fresh agent. If every useful increment
eventually depends on the same repeated external blocker, report the exact
evidence and the recovery needed.

## Quality Policy

A feature is incomplete if it passes tests but fails the readability gate in
`review-lace-change`. Reshape names, APIs, representations, helper boundaries,
declaration order, and source prose until the staged review surface defined in
`AGENTS.md` teaches the implemented design. In particular, a declaration's
name, documentation brief, signature, behavior, and terminology must describe
the same concept.

Explanation density follows reasoning density rather than a comment quota.
Non-trivial representations and algorithms require enough durable prose to make
their constraints, phases, invariants, and choices understandable; obvious
glue may rely on precise names and structure. Do not use this gate as authority
for unrelated repository-wide cleanup. Schedule legacy work outside the review
surface separately when it materially affects future delivery.
