---
name: review-lace-change
description: Review one Lace increment before delivery, checking architecture, contracts, black-box behavior, implementation, language-reference alignment, literate quality, and local validation. Use for self-review and independent subagent review.
---

# Review Lace Change

Review with a findings-first stance. Required fixes come before summary and
must be resolved before commit. A non-trivial code increment requires an
independent staged-snapshot review by an agent that did not author its
implementation; the integrating agent remains responsible for verifying and
fixing the findings.

## Inputs

Inspect:

- `git status --short --branch`, `git diff --cached --stat`,
  `git diff --cached --name-status`, and the complete `git diff --cached`.
- The active focus in `.agents/plans/current.md` and any supplied external work
  item's acceptance criteria.
- Relevant `docs/reference` sections and durable compiler-design documents.
- `.agents/skills/lace-engineering-flow/SKILL.md`.
- `.agents/writing-good-code.md`, `.agents/writing-literate-code.md`, and
  `.agents/writing-good-compiler-code.md` as applicable.
- Black-box and white-box tests for the changed behavior.
- Local validation results and any intentionally deferred case recorded in an
  external work item or durable documentation.

Ignored scratch notes may explain the in-flight process, but cannot substitute
for durable design evidence needed to understand committed behavior.

## Engineering-Flow Review

- Does the increment show top-down architectural decomposition with clear
  responsibilities and dependency direction?
- Were concepts, representations, APIs, contracts, errors, and documentation
  designed before substantive implementation?
- Were black-box tests derived from observable contracts before implementation?
- Does implementation satisfy those tests without weakening or overspecifying
  them?
- Are white-box tests limited to meaningful internal corner cases?
- If a later discovery changed architecture, API, or tests, were all affected
  later stages revisited rather than silently patched?
- Does the final code correspond to the final design evidence, with rejected
  alternatives retained only when they teach an important constraint?

Treat a skipped phase as a required fix for non-trivial work. Tiny mechanical
or documentation-only changes may compress the evidence, but must still have a
clear contract and validation strategy.

## Language and Knowledge Review

- If syntax, semantics, inference behavior, built-in facilities, or diagnostics
  changed, does the normative reference change in the same increment?
- Does the reference describe settled intended language behavior rather than an
  implementation accident, and is temporarily unsupported surface tracked
  without weakening the normative rule?
- Do source, docs, diagnostics, and tests use the same terms?
- Are current implementation invariants and rationale in source or durable
  design documentation rather than only an external work item or ignored journal?
- Is independent forward-looking work recorded outside source comments rather
  than embedded as an unprioritized backlog?
- When the reference was ambiguous, is the chosen rule principled, explicit,
  tested, and compatible with planned language features?

## Compiler Architecture Review

Apply relevant checks rather than treating this list as a demand that every
increment touch every subsystem:

- Stable semantic entities use explicit identities rather than source strings
  where later phases need durable references.
- Semantic analysis produces a distinct typed representation instead of
  mutating syntax nodes into meaning.
- Types and compile-time values are not forced into separate expression syntax
  or incompatible generic-argument mechanisms.
- Declaration order and supported recursion do not depend on an accidental
  fixed whole-program pass sequence.
- Identity, true subtyping, implicit convertibility, and conformance remain
  distinct relations, and checked IR records the evidence later stages need.
- Invalid source yields structured diagnostics and recovery values; violated
  post-validation compiler invariants yield internal errors.
- Source locations and spans remain precise enough for diagnostics and future
  tools.
- Markdown and plain `.lace` sources share the intended code-chunk pipeline.
- Lexer and parser changes do not scatter keyword policy or bare spelling checks
  across unrelated code.
- LLVM-dependent code remains isolated from the front-end and receives only the
  IR form its phase contract promises.

## Readability Gate

Review every file in the staged review surface defined in `AGENTS.md`. Report a
required fix unless all applicable conditions hold:

- The file or surrounding section states one coherent problem, its non-obvious
  constraints, and the chosen decomposition. When the increment changes a
  module's responsibility, its narrative and reading order change with it.
- Names, types, helper boundaries, declaration order, and control flow visibly
  follow that decomposition.
- For every added or materially changed declaration, the identifier,
  documentation brief, signature, implementation, diagnostics, and tests use
  consistent terminology and describe the same meaning. A name/doc/body
  mismatch is a design defect, not cosmetic feedback.
- New or changed client-facing declarations document purpose, inputs, outputs,
  invariants, ownership, and failure behavior from the client's perspective.
  Non-obvious private concepts have an equally clear nearby explanation.
- Compiler code states the representation it consumes and produces, the facts
  it preserves, the owner of diagnostics, and the boundary between invalid user
  input and violated compiler invariants.
- Non-trivial routines expose their conceptual phases through decomposition,
  precise intermediate names, and rationale comments. An extended span of
  non-trivial logic without explanatory prose is presumptively a required fix;
  simple declarative data or obvious glue may be self-explanatory.
- Prose is current, concrete, and consistent with code and tests. Decorative
  headings, noun piles, syntax narration, stale claims, process history, and
  comments that excuse poor structure are required fixes rather than evidence
  of literate quality.

Do not use comment counts, line-length thresholds, or mandatory prose for every
statement as substitutes for judgment. Explanation density must follow the
reasoning density of the code.

For each touched source file, the review output must cite the reviewed surface
and report `pass` or a concrete required fix. If the reviewer cannot summarize
the file's problem and approach without reverse-engineering implementation
details, the file fails this gate.

## API Integrity And Increment Scope

- Are public and internal boundaries deliberate, with illegal states difficult
  to construct across them?
- Do APIs model the client's concepts and decisions rather than the data that
  was most convenient for one implementation?
- Is the change still one coherent commit-sized increment, without unrelated
  cleanup?

The readability gate applies to the entire review surface. Untouched legacy code
outside it does not block a correct feature. Pre-existing code whose contract,
responsibility, invariants, or structure the increment changes is not unrelated
and cannot be excluded merely because it predates the increment.

## Testing and Delivery Review

- Do focused tests cover every acceptance criterion and important negative or
  ambiguous case?
- Are tests expressed at the most public practical boundary and free of
  incidental private structure?
- Were targeted tests run while developing?
- Did the mandatory `test-lace` local sequence pass after the final changes?
- Were any waived checks demonstrably inapplicable or unavailable after safe
  remediation, explicitly accepted by review, and recorded with their risk?
- Does the diff exclude unrelated user changes and ignored `.agents/state/`
  files?
- Is the increment ready for the repository's authorized delivery workflow?

## Output

Report exactly one of:

- `Required fixes`: findings in descending severity, with file and line when
  possible, plus the violated contract or risk.
- `Ready to commit`: no blocking findings, followed by `Readability gate:
  passed`, one evidence bullet for each touched source file, and concise
  residual risks, unsupported cases, or validation gaps.

For documentation-only changes with no source file, state `Readability gate:
not applicable` and review the documentation's truth, organization, and
terminology under the other sections. A `Ready to commit` verdict for a code
increment is invalid without the per-file readability evidence.

The review verdict applies only to the exact staged snapshot. A required fix,
restaging, integration of remote changes, or any other cached-diff change
invalidates `Ready to commit`; rerun the applicable validation and the complete
review before invoking `commit-lace-change`.
