# Compiler Fixture Contract

Compiler fixtures are self-contained plain Lace or literate Lace Markdown
inputs. Each file embeds the commands that exercise it and, when useful, the
FileCheck constraints that describe the observable result. The harness runs
fixtures from `tests/fixtures/compiler` in sorted path order and reports every
fixture that fails.

## Run Directives

A `RUN:` directive has one of four status contracts:

```text
// RUN: <command>
// RUN: not <lace-compiler-command>
// RUN: exit <N> -- <command>
// RUN: trap -- %{artifact}
```

- A bare command must terminate normally with status `0`.
- `not` is reserved for a Lace compiler invocation that rejects its input by
  terminating normally with status `1`. A compiler panic, abort, signal,
  timeout, spawn failure, or any other exit status does not satisfy `not`.
  Every `not` directive must end in a FileCheck assertion for the intended
  diagnostic, so an unrelated status `1` cannot satisfy the fixture silently.
- `exit N --` requires exactly the unsigned status `N` in the range `0..=255`.
  Use it for an executable whose intended result is nonzero; `exit 1 --` is an
  ordinary program result and is not treated as compiler rejection.
- `trap --` is reserved for invoking the generated `%{artifact}` directly. It
  succeeds only when the host reports that program stopped by abort or signal.
  A normal nonzero exit, compiler rejection or crash, timeout, spawn failure,
  or unclassified abnormal termination does not satisfy it. The exact signal
  is target-specific and is deliberately not part of the Lace language
  contract; the directive proves that execution trapped, not how one host
  encoded that trap.

Every command has a ten-second deadline. The harness launches the producer and
its descendants in an isolated process group, kills that group on timeout,
reaps the producer, and distinguishes timeout, signal, abort, compiler panic,
spawn failure, and the wrong normal status in its failure report. Standard
input is closed unless that command has an explicit `STDIN` contract as
described below.

Commands are parsed into arguments and launched directly, without a shell.
Shell variables, environment assignments, globbing, command substitution,
redirection, `&&`, and general pipelines are not supported. Quoting may group
literal argument text according to shell-word rules, but substitutions must be
complete arguments rather than fragments such as `--output=%{artifact}`.

The harness recognizes these complete-argument substitutions:

- `%{lace}` is the just-built `lace` executable.
- `%s` is the fixture source path.
- `%{tmp}` is a unique temporary directory shared by all commands in this one
  fixture.
- `%{artifact}` is the fixture's conventional primary artifact path inside
  `%{tmp}`.

Each fixture receives a different temporary directory. The harness explicitly
cleans it after both success and failure, with drop-time cleanup as a panic
fallback. Commands in one fixture may therefore produce `%{artifact}` and
consume it in a later `RUN:` directive without colliding with parallel or later
fixtures.

## Output Checks

A command may end with this exact optional suffix:

```text
| %{filecheck} %s
```

The harness performs the check itself; this exact suffix is the only supported
pipeline. Without the suffix, output is captured for failure reporting but is
not checked.

FileCheck sees stdout by default. A terminal `2>&1` immediately before the
optional FileCheck suffix merges stderr into the checked stream:

```text
// RUN: not %{lace} compile %s --emit hir 2>&1 | %{filecheck} %s
```

`CHECK:`, `CHECK-LABEL:`, `CHECK-NEXT:`, and `CHECK-NOT:` directives in the
fixture constrain that selected stream.

### Exact Standard Streams

A `RUN` may instead declare exact UTF-8 input and separated output with
adjacent JSON string literals:

```text
// RUN: exit 0 -- %{artifact}
// STDIN: "one line\nsecond line\n"
// STDOUT: "ONE LINE\nSECOND LINE\n"
// STDERR: ""
```

`STDIN`, `STDOUT`, and `STDERR` belong only to the most recently declared
`RUN`, before the next `RUN`. `STDIN` is optional; an absent input preserves the
default immediate EOF. Exact output is an exhaustive pair: if either `STDOUT`
or `STDERR` appears, both are required, each may occur only once, and an
explicit empty string requires that stream to be empty. JSON escapes make
newlines, quotes, Unicode, and null bytes unambiguous. The decoded string is
supplied and compared as its exact UTF-8 bytes.

Exact output contracts require the streams to remain separate and therefore
cannot be combined with `2>&1`. They also cannot be combined with the FileCheck
suffix: use exact streams for application I/O and FileCheck for structural
compiler output or diagnostics. Input is materialized in the fixture sandbox
and opened as a regular file, so the harness never needs a pipe-writing thread
that could deadlock a stalled child.

Target predicates, auxiliary native inputs, and deterministic explicit-link
fixtures remain owned by the later increments of the external tracker.

## Native Artifact Profile

A fixture that emits or executes a host-native artifact must state the current
environment profile once:

```text
// PROFILE: hosted-native-test
```

This records the host target, linker-driver defaults, startup/runtime support,
and system-library assumptions exercised by the proof. It is not a Lace source
semantic requirement and does not make libc or C APIs implicitly available to
Lace programs.

For example, an executable proof compiles into its isolated artifact and then
asserts the program's exact result:

```text
// PROFILE: hosted-native-test
// RUN: %{lace} compile %s --emit executable -o %{artifact}
// RUN: exit 7 -- %{artifact}
```

An executable whose specified behavior is a runtime trap uses the same profile
and compilation step, followed by the artifact-only trap expectation:

```text
// PROFILE: hosted-native-test
// RUN: %{lace} compile %s --emit executable -o %{artifact}
// RUN: trap -- %{artifact}
```

## Adding Procedural Proofs

Add each Procedural Language Core proof as soon as its prerequisite slice
lands. Keep the source and its public command-line contract in one fixture:

1. Put phase-output proofs under the corresponding `hir` or `lir` directory
   and check only the semantic facts the test needs.
2. Put rejected-source or unsupported-capability proofs under `diagnostics`,
   use `not`, and check the focused diagnostic so an unrelated status `1`
   cannot satisfy the test silently.
3. Put runnable programs under `executable`, declare
   `PROFILE: hosted-native-test`, compile to `%{artifact}`, and invoke it with
   `exit N --` even when `N` is zero. Use `trap -- %{artifact}` only when the
   language contract intentionally requires abnormal runtime termination, such
   as a checked arithmetic overflow.
4. Keep fixtures self-contained. Use exact stream directives for controlled
   application I/O. If a proof needs target selection or auxiliary
   objects/libraries, leave that extension to the remaining later implementation increments
   instead of embedding shell behavior in `RUN:`.

Run the complete corpus with:

```sh
cargo test -p lace-cli --test compiler_fixtures
```

Filter by fixture path while developing with:

```sh
LACE_FIXTURE_FILTER=generic-specialization \
    cargo test -p lace-cli --test compiler_fixtures
```
