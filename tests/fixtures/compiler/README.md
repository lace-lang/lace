# Compiler Fixture Contract

Compiler fixtures are normally self-contained plain Lace or literate Lace
Markdown inputs. Each file embeds the commands that exercise it and, when
useful, the FileCheck constraints that describe the observable result. A
scenario whose subject is a checked-in example may instead be a directive-only
fixture whose compile command names that example by a workspace-relative path.
The harness runs every command from the workspace root, so this exceptional
form tests the actual example rather than a copied source surrogate. The
harness runs fixtures from `tests/fixtures/compiler` in sorted path order and
reports every fixture that fails.

Every fixture declares exactly one environment profile. Every Lace compiler RUN
passes that fixture-wide identity through `%{lace} compile`'s public
`--environment-profile %{profile}` option; an individual command cannot choose
a literal or different profile.

## Run Directives

A `RUN:` directive has one of five status contracts:

```text
// RUN: <command>
// RUN: not <lace-compiler-command>
// RUN: compiler-failure -- <lace-compiler-command>
// RUN: exit <N> -- <command>
// RUN: trap -- %{artifact}
```

- A bare command must terminate normally with status `0`.
- `not` is reserved for a Lace compiler invocation that rejects its input by
  terminating normally with status `1`. A compiler panic, abort, signal,
  timeout, spawn failure, or any other exit status does not satisfy `not`.
  Every `not` directive must end in a FileCheck assertion for the intended
  diagnostic, so an unrelated status `1` cannot satisfy the fixture silently.
- `compiler-failure --` is reserved for a Lace compiler invocation that reaches
  a non-source boundary and terminates normally with status `1`. It requires a
  FileCheck suffix so an unrelated failure cannot satisfy the fixture. Source
  rejection continues to use `not`; keeping the forms distinct preserves the
  meaning of both contracts.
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

The harness always recognizes these complete-argument substitutions:

- `%{lace}` is the just-built `lace` executable.
- `%{profile}` is the stable compiler environment-profile name declared by this
  fixture. It is valid only as the complete value of `--environment-profile`
  in a `%{lace} compile` RUN.
- `%s` is the fixture source path.
- `%{tmp}` is a unique temporary directory shared by all commands in this one
  fixture.
- `%{artifact}` is the fixture's conventional primary artifact path inside
  `%{tmp}`.

Fixtures with the explicit host-C requirements described below may also use:

- `%{c-compiler}` for the selected GNU-compatible host C compiler program.
- `%{c-source}` for the repository-owned `.c` sidecar beside the fixture.
- `%{aux-object}` for the conventional auxiliary object path in `%{tmp}`.
- `%{aux-object-input}` for the complete `object-file=<path>` argument accepted
  by `lace compile --native-input`.
- `%{missing-aux-object-input}` for the same typed argument with a distinct
  sandbox path that the harness guarantees it did not create.

The last two substitutions construct one operating-system string directly;
they do not convert the sandbox path through Unicode or reparse a generated
command-line string.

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
// PROFILE: minimal-host-test
// RUN: not %{lace} compile %s --environment-profile %{profile} --emit hir 2>&1 | %{filecheck} %s
```

`CHECK:`, `CHECK-LABEL:`, `CHECK-NEXT:`, and `CHECK-NOT:` directives in the
fixture constrain that selected stream.

Compiler failures with structured JSON use a second bounded suffix:

```text
// PROFILE: hosted-native-test
// RUN: compiler-failure -- %{lace} compile %s --environment-profile %{profile} --emit executable --diagnostic-format json | %{filecheck-json-stderr} %s
```

This checker preserves separated capture, requires stdout to be empty, and
requires stderr to contain exactly one newline-terminated JSON object before
applying the fixture's FileCheck directives to that JSON text. It cannot be
combined with `2>&1` or exact `STDOUT`/`STDERR` directives. The framing check
keeps portable structured fields authoritative while nested compiler-driver
stream bytes remain opaque unless a fixture deliberately checks their shape.

### Exact Standard Streams

A `RUN` may instead declare exact UTF-8 input and separated output with
adjacent JSON string literals:

```text
// PROFILE: hosted-native-test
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

## Target Applicability

A proof whose subject exists only on some selected targets may declare exactly
one typed applicability predicate:

```text
// APPLIES: target-has-posix-abi
// REQUIRES: target=host
```

`target-has-posix-abi` asks the compiler's selected host-target description
whether it publishes an audited POSIX ABI. The fixture harness does not infer
this fact from an operating-system name, libc availability, or another ambient
host observation. `target=host` remains required so the predicate and the Lace
compile command name the same target selection.

Applicability is not a soft spelling of `REQUIRES`. A false predicate produces
a distinct, reported *not applicable* result before native resources or child
commands are materialized. When the predicate is true, every `REQUIRES`,
sidecar, tool, command, and observation remains a hard contract whose absence
fails the fixture. This distinction lets a real POSIX proof describe its
legitimate target domain without silently discarding evidence that the target
claims it can provide.

The aggregate test emits the path and predicate for every non-applicable
fixture. Rust's test runner captures successful-test output by default, so use
`cargo test ... -- --nocapture` when auditing that inventory on a host where a
target capability may be absent. The typed outcome remains available to the
aggregate independently of this presentation policy.

Every current fixture that imports the target-owned `POSIX` module carries this
predicate, including dormant-import, scalar-carrier, provider-transition, and
trap proofs. This uniform rule avoids making two equivalent POSIX contracts
behave differently merely because one happens not to call a native primitive.
Fixtures concerned only with target-neutral language behavior do not acquire
applicability metadata.

## Host C Sidecars And Link Requirements

Native-link fixtures state hard requirements rather than skip predicates:

```text
// PROFILE: hosted-native-test
// REQUIRES: target=host
// REQUIRES: tool=c-compiler
// LINKER: host-c-compiler
```

`target=host` records that the C sidecar and Lace artifact use the same host
target. `tool=c-compiler` selects one GNU-compatible compiler executable from
`LACE_FIXTURE_C_COMPILER`, the existing `LACE_LINKER` selection, or finally the
single program name `cc`, in that order. The value is never shell-split and
implicit `CC`, `CFLAGS`, or `LDFLAGS` values are not interpreted. If the
selected program is unavailable, its `RUN` fails with contextual spawn
evidence; the fixture is never silently skipped.

`%{c-source}` is available to `.lace` and literate `.lace.md` fixtures. Both
forms resolve a natural sibling with the same program basename: `sample.lace`
and `sample.lace.md` each select `sample.c`, never `sample.lace.c`. The harness
requires that sibling to be a repository-owned regular file before executing
the scenario. `%{aux-object}` and both native-input substitutions refer only to
reserved paths below the fixture sandbox. A fixture compiles the sidecar
without a shell and can pass the resulting object through the public ordered
native-input CLI:

```text
// RUN: %{c-compiler} -c %{c-source} -o %{aux-object}
// RUN: %{lace} compile %s --environment-profile %{profile} --emit executable -o %{artifact} --native-input %{aux-object-input}
```

For example, `link/foreign-pointer-helper.lace` explicitly supplies a
self-contained C object that creates and checks raw, typed, nested, and null
pointers. The Lace half only transports those opaque carriers. Conversely,
`executable/dormant-foreign-declaration.lace` imports C and checks pointer-shaped
declarations while supplying no sidecar; its successful link proves that
source metadata alone does not select a foreign implementation.

`link/hosted-byte-filter.lace` makes a different contract explicit: it supplies
its sidecar object and `dynamic-library=c` in artifact order, then uses exact
input and output directives to preserve NUL, repeated bytes, and a newline.
That fixture demonstrates hosted byte codes and C stdio isolation; it does not
establish Lace text or general-I/O semantics.

`LINKER: host-c-compiler` supplies the same selected program to the hosted
environment resolver, which reads that bounded override once before building
the low-level link request. `LINKER: unavailable` instead supplies a known-
absent sandbox path, allowing a fixture to prove portable spawn-failure
evidence without relying on a host-specific executable name. The directive is
bounded to Lace executable-link commands; the fixture language does not expose
arbitrary child environment assignment.

## Environment Profiles

A fixture states one environment profile even when it only checks a language
representation or source diagnostic. Language-only HIR, LIR, LLVM IR, and
object proofs use:

```text
// PROFILE: minimal-host-test
// RUN: %{lace} compile %s --environment-profile %{profile} --emit hir | %{filecheck} %s
```

`minimal-host-test` selects the compiler-owned kernel and prelude for the host
target but no executable-link provider. It does not mean that Lace has a
freestanding executable environment.

A fixture that emits or executes a host-native executable instead declares:

```text
// PROFILE: hosted-native-test
```

This selects the audited compiler-driver executable provider and its host
startup and system-library defaults. Both profiles automatically import the
ordinary Core and UTF8 namespaces and contribute no runtime contracts, runtime
providers, or typed native inputs. Core's ordinary `Core.Result<Value, Error>` declaration is
available for qualified source lookup but creates no native root while unused.
`hosted-native-test` additionally makes the C and POSIX
modules available for explicit import. Those modules declare authenticated
target-carrier identities and compiler-provided operations such as `C.equal`,
but importing their metadata adds no foreign symbol, link input, libc
dependency, or POSIX native/system-library dependency. A source `foreign`
declaration likewise remains inert until monomorphic call-or-evidence
reachability names its external symbol.

Profiles do not replace fixture capabilities. `REQUIRES: target=host` still
states that auxiliary native artifacts share the compiler target, and
`REQUIRES: tool=c-compiler` still requires a host tool. `LINKER` selects a
controlled provider executable for a hosted link proof; none of those
directives selects or changes `PROFILE`.

For example, an executable proof compiles into its isolated artifact and then
asserts the program's exact result:

```text
// PROFILE: hosted-native-test
// RUN: %{lace} compile %s --environment-profile %{profile} --emit executable -o %{artifact}
// RUN: exit 7 -- %{artifact}
```

An executable whose specified behavior is a runtime trap uses the same profile
and compilation step, followed by the artifact-only trap expectation:

```text
// PROFILE: hosted-native-test
// RUN: %{lace} compile %s --environment-profile %{profile} --emit executable -o %{artifact}
// RUN: trap -- %{artifact}
```

### Shared Canonical Programs

An application-scale fixture may compile a canonical source under
`tests/programs` instead of placing a second implementation beside the fixture
directives. Such a fixture remains directive-only: its `RUN:` command names the
checked-in program path directly, and any natural `.c` sidecar supplies only
the native boundary selected by that scenario. Multiple manifests may compile
the same source when they prove materially different providers or environments;
none may fork the application's Lace implementation.

The fixed-capacity RPN pair demonstrates the convention. Its real-provider
manifest proves the complete public stream/status matrix through the audited
POSIX provider, while its deterministic manifest checks exact read and write
call sequences beneath the same source. Both order the provider object before
`dynamic-library=c`, because source imports still contribute no ambient native
input.

## Adding Procedural Proofs

Add each Procedural Language Core proof as soon as its prerequisite slice
lands. Keep the source and its public command-line contract in one fixture:

1. Put phase-output proofs under the corresponding `hir` or `lir` directory
   and check only the semantic facts the test needs. Declare
   `PROFILE: minimal-host-test` and pass it with the typed CLI substitution.
2. Put rejected-source or unsupported-capability proofs under `diagnostics`,
   declare the narrowest profile the failing phase requires, use `not`, and
   check the focused diagnostic so an unrelated status `1` cannot satisfy the
   test silently.
3. Put runnable programs under `executable`, declare
   `PROFILE: hosted-native-test`, pass `%{profile}` to the compile command,
   compile to `%{artifact}`, and invoke it with `exit N --` even when `N` is
   zero. Use `trap -- %{artifact}` only when the language contract intentionally
   requires abnormal runtime termination, such as a checked arithmetic
   overflow.
4. Keep fixtures self-contained. Use exact stream directives for controlled
   application I/O. Native-link proofs use explicit hard requirements,
   repository sidecars, sandbox outputs, and typed whole-argument substitutions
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
