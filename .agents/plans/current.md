# Current Plan

This file is the stable entry point for Lace's current development mission.
It records the active research goal, its dependency order, and the conditions
for moving to the next phase.

## Prototype Mission

Lace investigates whether a programming system designed for agent authorship
and human governance can reduce the cumulative cost of evolving software.
The compiler prototype is the executable vehicle for that research: it must be
capable enough to support representative programs and controlled experiments,
without treating language-surface growth as evidence for the thesis.

The intended language remains broader than the implemented prototype.
Development therefore favors complete vertical behavior needed by programs or
experiments, foundational correctness, and explicit research variants.
Unsupported surface remains visible rather than being silently reclassified as
out of scope for the language.

## Active Focus: Evidence Foundation

Make Lace ready to gather evidence.
The current prototype already compiles a bounded application through source
ingestion, semantic checking, both LIR forms, specialization, LLVM, explicit
native linking, and black-box execution.
That executable baseline is an experimental substrate, not proof that Lace's
research claims are true or that the final research kernel is complete.

The detailed contracts and deferments live in the [Evidence Foundation
plan](evidence-foundation.md).
Work proceeds in this dependency order:

1. Bound the positive research kernel and publish exact capability truth.
2. Define falsifiable hypotheses, measures, confounds, and decision rules.
3. Specify reproducible longitudinal workloads and experiment artifacts.
4. Establish the narrow compiler and agent-tooling boundary needed for
   controlled variants.
5. Run one thin end-to-end experiment through the complete architecture.
6. Consolidate the evidence foundation and prepare the representative-codebase
   phase.

### Exit Criteria

- Intended semantics, current capability, open design questions, research
  hypotheses, and experimental observations have distinct authorities.
- A positive research-kernel contract and explicit deferment inventory bound
  further prototype breadth.
- Initial hypotheses state their mechanisms, measures, confounds,
  counterevidence, and possible project decisions.
- Longitudinal tasks, oracles, budgets, versions, manifests, and results have
  reproducible artifact contracts.
- Deterministic compiler and tool behavior is separated from nondeterministic
  agent orchestration, with at least one controlled variant path.
- One thin experiment traverses the complete stack and candidly records its
  manual, unavailable, and nondeterministic parts.
- The successor application ladder has independent specifications, oracles,
  and an actionable entry audit.

## Expected Following Directions

1. **Representative Lace codebases:** build a maintained corpus from
   independent specifications and oracles, then turn its evolution into
   longitudinal evidence.
2. **Autonomous language-design evaluation:** use the evidence contracts and
   maintained corpus to compare controlled variants across evolving work.
3. **Evidence-driven prototype consolidation:** add language, library, and tool
   surface only under application pressure, foundational correctness, or an
   explicit research ablation.

## Documentation Authority

- [`docs/reference`](../../docs/reference/README.md) specifies intended
  language and literate-system behavior.
- [`docs/vision.md`](../../docs/vision.md) states the research thesis and human
  governance commitments.
- The active plan defines current research scope and sequencing.
- Source and adjacent design documents explain current implementation
  architecture and invariants.
- Capability inventories describe exact implemented behavior and restrictions.
- Versioned experiment artifacts record observations without turning them into
  intended semantics or architecture by implication.

Local scratch notes under `.agents/state/` may support in-flight work, but they
are not durable project knowledge.
