---
name: test-lace
description: Run the mandatory local validation gate for Lace increments after changes to Rust, Cargo metadata, build logic, tests, documentation, references, plans, or agent workflows.
---

# Test Lace

Local validation is mandatory before integration and complements any hosted
automation. Run targeted checks during development, then stage the complete
candidate and run the standard gate from the repository root against that exact
staged snapshot.

Before the gate, inspect `git status --short`, `git diff --cached --name-status`,
and `git diff --cached`. New files must be staged to be part of the candidate.
The worktree being tested must correspond to the staged candidate: there may be
no unstaged or untracked content that can alter the commands' behavior. When
unrelated user work prevents that condition, validate the staged candidate in a
clean temporary worktree or another equivalently isolated checkout. Never cite
tests of the combined dirty worktree as evidence for the staged snapshot.

## Standard Local Gate

Start with repository hygiene and formatting:

```sh
git diff --cached --check
cargo fmt --all -- --check
```

Then validate the complete Rust workspace:

```sh
cargo test --workspace
cargo clippy --workspace --all-targets --all-features -- -D warnings
cargo doc --workspace --no-deps
```

The workspace builds the LLVM backend by default. If `llvm-sys` cannot discover
LLVM 18, prefix Cargo commands with:

```sh
LLVM_SYS_181_PREFIX=/usr/lib/llvm-18
```

If Cargo is not available in the current shell, source the user's Rust
environment before the commands. Do not turn environment setup into a committed
project requirement unless the project actually adopts it.

## Targeted and Non-Rust Checks

In addition to the standard gate, run the checks implied by the increment:

- Focused crate tests or fixture filters while implementing a feature.
- Executable compiler invocations for end-to-end changes.
- Reference-example, Markdown-link, spelling, or documentation tooling when
  those artifacts change and suitable tooling exists.
- Installation and version checks for any newly introduced build tool or
  package.

A documentation- or workflow-only increment still runs the standard local gate;
passing Rust results confirm that operational instructions and repository
metadata did not leave the current workspace broken.

A mandatory command may be waived only when review explicitly accepts a precise
record showing that the command is demonstrably inapplicable or remains
unavailable after safe remediation. Record the command, reason, remediation
attempts, and resulting risk in the final report and any supplied external work
item before integration.
Never silently skip a check or replace a failed check with a weaker one.

## Failure Handling

On failure:

1. Preserve the important diagnostic lines without flooding the report with the
   complete build log.
2. Determine whether the increment, the pre-existing worktree, the toolchain,
   or an external dependency caused the failure.
3. Fix the increment or install the needed scoped dependency, restage the exact
   candidate, then rerun the failed command and every later command in the gate.
4. If the failure exposes a design problem, loop back through
   `lace-engineering-flow` instead of patching only the test symptom.

Any change to the staged candidate invalidates checks whose inputs it may have
affected. Rerun those checks; when the impact is uncertain, rerun the complete
standard gate. A change after review also invalidates that review regardless of
how small the edit appears.

One failed command is not a reason to stop the autonomous loop. Investigate,
delegate diagnosis, try safe alternatives, or work on an independent increment.
Only a repeated external condition that blocks all meaningful progress can
become a terminal blocker under `autonomous-dev-process`.

## Reporting

After the gate, confirm that the cached diff is byte-for-byte the candidate that
was inspected at the start. Report every command run, whether it passed, and any
material warnings. State precisely which checks were waived and why. The review
and commit skills rely on this report as evidence for the local quality gate.
