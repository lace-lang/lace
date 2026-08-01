# Lace Project Vision

Lace investigates a programming system for software authored increasingly by
agents but governed by humans.
It asks one central question:

> Can a programming system designed for agent authorship and human governance
> reduce the cumulative cost of evolving software—not merely the cost of
> generating its first version?

This question is a research direction, not a claim that Lace has already
answered it.
The current compiler and its example programs establish an executable base for
experiments; they do not show that Lace improves comprehension, agent
performance, or software economics.

## Human Governance Is The Constraint

Lace treats human governance as a project value rather than one interchangeable
benchmark among many.
The people responsible for a software system should be able to understand its
intent, review consequential decisions, steer its evolution, and take
satisfaction in the resulting craft.
Improvements in token use, task completion, throughput, or execution cost do
not automatically justify making a system harder for its human maintainers to
govern.

Human attention is scarce, so good governance does not require people to
recheck every mechanically verifiable detail.
Required compiler checks, tests, analyses, and agent review may let a project
omit redundant detail from its routine human review surface when those checks
have earned the required trust.
The boundary is the interpretation left after validation: hidden information is
harmful when a reasonable human understanding can still be materially wrong
after every required check passes.

Realization artifacts must remain coherent, well organized, and readable even
when humans do not routinely inspect them line by line.
Agents need that quality for continued maintenance, and humans still need to
drill into code and build machinery during debugging, performance analysis,
security review, and investigation of failed evidence.

## Intent, Realization, And Evidence

Software-development material serves three distinct purposes.
The categories describe responsibilities rather than requiring every document
to contain only one kind of material.

**Intent** records what the human authors and maintainers mean the system to
be.
Humans may collaborate with agents to express that normative intent through
natural-language prose and other notations chosen for compactness, clarity,
and the appropriate degree of precision or rigor.
Architecture, behavioral contracts, constraints, quality standards, and test
plans can all belong to intent.

**Realization** is the corpus that implements the intent: source code, build
logic, tests, generated artifacts, and the other material needed to produce and
maintain the system.
Agents and deterministic tools may synthesize or revise that corpus through a
nondeterministic workflow.
The realization nevertheless needs its own consistent architecture and
explanatory record; it is maintained software, not disposable output.

**Evidence** is the package that gives stakeholders justified confidence in
the realization.
Evidence can include an agentic judgment that implemented tests cover the
intent's test plan, successful test and build results for every supported
target, static-analysis and quality measurements, performance observations,
formal verification, or machine-checked proofs.
No single form is universally sufficient, and evidence must retain failures,
limits, provenance, and uncertainty rather than present confidence as a bare
conclusion.

Intent governs what maintainers mean the system to do; formal semantics govern
what a realization actually does.
Evidence informs confidence in the relationship and in other required
qualities, but does not silently redefine either side.
An apparent contradiction or a failed check therefore starts an arbitration
process rather than assigning blame in advance.
The problem may lie in implementation code, realized tests or tooling,
ambiguous or inconsistent intent, or the evidence mechanism itself.
The workflow either iterates on the realization or raises the concern to the
authorized maintainers of intent.
Changing intent is an explicit, reviewable decision; a workflow must not weaken
it merely to make an evidence gate pass.

## Why Integrate Documents And Code?

A Lace document can contain both intent and realization.
Its prose may state a behavioral or architectural contract, or it may explain
why implementation details realize a contract established elsewhere.
Its formally defined code blocks and structured constructs supply the
compiler-checkable part of the program.
Ordinary natural-language prose is not executable semantics, and the current
compiler does not prove that every prose claim agrees with the code beside it.

The proximity is intended to help each representation challenge the other.
A reader can compare an explanation with names and control flow; an agent can
use the same local context while maintaining the realization; tests and future
semantic tools can check increasingly structured parts of the agreement.
Reliable automatic validation of arbitrary prose against code remains a
research objective, not a current capability.

Lace hypothesizes that integrating the literate record, language semantics,
compiler feedback, and agent tooling can reduce intent drift, improve context
localization and repair, and lower cumulative human-and-machine maintenance
cost.
The language also favors predictable meaning, explicit evidence for implicit
choices, value semantics, strong checking, and source organization that exposes
important actions and decisions to review.
The [language design principles](reference/design-principles.md) give those
programmer-facing commitments their detailed decision framework.

## The Conventional Baseline

A compelling alternative needs no new source language or compiler.
Humans can maintain an intent package in ordinary documents; agents can realize
and evolve it in an established programming language; existing deterministic
toolchains can build it; and tests, analyses, agentic judgments, and formal
tools can produce evidence.
An agentic workflow can interpret Markdown intent without asking the compiler
to ingest that Markdown at all.

That separated architecture is Lace's strongest baseline, not a strawman.
Lace bears the burden of showing that its integrated model produces benefits
large enough to justify a new language, compiler, ecosystem, and migration
path.
Research must account for those costs rather than compare only the pleasant
parts of a Lace document with conventional code stripped of its surrounding
process.

Evidence may favor intent and evidence tooling around established languages.
That result would be useful: it could justify narrowing Lace, redirecting its
tools, or stopping language-surface expansion.
The project is motivated in part by the intrinsic interest of programming
language design, but that preference is not empirical evidence for the
integrated architecture.

## Research Posture

The broad thesis combines three concerns under the human-governance constraint:

- whether people can comprehend, review, and steer the evolving system;
- whether agents can implement, diagnose, repair, and maintain it effectively;
  and
- whether the complete lifecycle consumes less human attention, model context,
  failed work, repair effort, and architectural rework.

These outcomes require longitudinal evidence.
Fast generation of one correct first version is insufficient, as is one
favorable example or one agent/model combination.
Experiments must distinguish effects of the language from effects of libraries,
compiler diagnostics, semantic tools, prompts, scaffolding, and the surrounding
workflow.
They must retain adverse evidence and allow decisions to remove or redirect
features rather than treating every experiment as a justification for growth.

The [current development plan](../.agents/plans/current.md) establishes the
active evidence-building sequence.
The maintained capability inventory introduced by that sequence describes what
the compiler actually implements; the [language reference](reference/README.md)
separately describes intended language behavior.
Keeping vision, intended semantics, present capability, implementation
architecture, hypotheses, and experimental observations distinct is necessary
for Lace to investigate its own premise honestly.
