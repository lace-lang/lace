# Lace

Lace is an experimental programming system for software authored increasingly
by agents but governed by humans.
It combines a statically typed language, a Markdown-based literate programming
model, and compiler-guided development tools.

The project is an early research prototype, not evidence that this combination
already improves software development.
Its central question is:

> Can a programming system designed for agent authorship and human governance
> reduce the cumulative cost of evolving software—not merely the cost of
> generating its first version?

Human governance is a constraint on that research rather than one metric to
trade against all others.
People responsible for a software system should be able to understand its
intent, review consequential decisions, and steer its evolution.
The empirical question is whether co-designing the language, literate record,
compiler feedback, and agent tools can improve agent efficacy and cumulative
human-and-machine lifecycle cost while preserving or improving that human
experience.

The [Lace Project Vision](docs/vision.md) explains this thesis, the distinction
between intent, realization, and evidence, and the conventional-language
baseline against which Lace must justify its additional machinery.

## A Design Record Next To Code

Lace documents put natural-language intent and implementation explanation next
to the formally checked code they govern.
The compiler does not prove arbitrary prose claims, but proximity lets the
prose and code challenge one another during human and agent review.

The current fixed-capacity RPN application contains a small example.
Its decimal parser must accept every `Int32`, including `-2147483648`.
A conventional positive accumulator cannot represent that value's magnitude,
so the parser accumulates the negative value instead.
Before each multiply-and-subtract step, this predicate proves that the next
digit still fits; the boundary admits 8 for a negative spelling but only 7 for
a positive one:

```lace
func next_decimal_digit_fits_int32(
    negative_accumulator: Int32,
    digit: Int32,
    spelling_is_negative: Bool
) -> Bool
{
    if negative_accumulator < -214748364 { return false }
    if -214748364 < negative_accumulator { return true }
    if spelling_is_negative { return digit < 9 }
    return digit < 8
}
```

The name, contract, and branch structure expose the same proof described by the
prose.
Without that design record, a future maintainer could plausibly "simplify" the
negative accumulator and introduce an overflow defect.
The [complete executable document](tests/programs/fixed-capacity-rpn/fixed-capacity-rpn.lace.md)
contains the surrounding parser and its checked arithmetic.
This low-level example is an honest starting point backed by the current
compiler; representative application code should eventually replace it at the
front door when equally strong executable evidence exists.

## Documentation Authority

Lace keeps different kinds of truth separate:

- The [Project Vision](docs/vision.md) records the human-governance commitment,
  research thesis, uncertainties, and evidence posture.
- The evolving [Language Reference](docs/reference/README.md) is normative for
  the language and literate system Lace intends to provide.
- The [Current Plan](.agents/plans/current.md) identifies the active research
  focus. That work is introducing a maintained capability inventory so current
  compiler behavior does not remain mixed into the aspirational reference.
- [Compiler Pipeline Ownership](.agents/compiler-pipeline-ownership.md) and the
  [Compiler And Development-Environment Design
  Principles](.agents/compiler-and-environment-design-principles.md) describe
  implementation architecture and invariants.
- Research hypotheses, experiment contracts, and observed results belong in
  separate research artifacts; none becomes intended semantics or current
  capability merely by being recorded.

Ordinary prose in a Lace program may express normative human intent, while
formally defined language constructs determine what its realization actually
does.
Tests, analyses, agent judgments, and formal methods can contribute evidence
that the realization conforms to intent and satisfies project standards.
When they expose a disagreement, maintainers must arbitrate whether to revise
the realization, clarify the intent, or repair the evidence mechanism; a
workflow must not silently weaken intent merely to make its gate pass.

## Repository Layout

- [`crates/lace-cli`](crates/lace-cli) contains the `lace` executable.
- [`docs/vision.md`](docs/vision.md) describes the project values and research
  thesis.
- [`docs/reference`](docs/reference/README.md) specifies the normative intended
  language and literate-programming model.
- [Compiler Pipeline Ownership](.agents/compiler-pipeline-ownership.md) maps the
  current compiler data flow, representation owners, dependency direction, and
  subsystem reading order.

The Cargo workspace uses focused crates for target identity, source ingestion,
front-end and semantic analysis, Lace IR, LLVM code generation, native linking,
driver orchestration, and CLI presentation. Those boundaries also leave room
for future clients and facilities such as an LSP daemon and standard-library
tooling.

## Common Commands

The workspace builds the LLVM backend by default.
If `llvm-sys` cannot discover LLVM 18 on your machine, prefix Cargo commands with `LLVM_SYS_181_PREFIX=/usr/lib/llvm-18`.

```sh
cargo run -p lace-cli
cargo build --workspace
cargo test --workspace
cargo clippy --workspace --all-targets --all-features -- -D warnings
cargo doc --workspace --no-deps
```

## Current Prototype

The current vertical slice can compile one source input under the
`hosted-native-test` profile when LLVM 18, a GNU-compatible compiler driver,
and the selected host's audited POSIX ABI are available:

```sh
cc -std=c11 -Wall -Wextra -Werror -pedantic \
    -c stdlib/posix-provider.c -o /tmp/lace-posix-provider.o
LLVM_SYS_181_PREFIX=/usr/lib/llvm-18 cargo run -p lace-cli -- compile \
    examples/hello/src/hello/hello.lace.md \
    --environment-profile hosted-native-test \
    --emit executable -o /tmp/lace-hello \
    --native-input object-file=/tmp/lace-posix-provider.o \
    --native-input dynamic-library=c
/tmp/lace-hello # prints: Hello, world!
```

The canonical fixed-capacity RPN application exercises the complete bounded
pipeline through the same production provider and explicit link contract:

```sh
cc -std=c11 -Wall -Wextra -Werror -pedantic \
    -c stdlib/posix-provider.c -o /tmp/lace-posix-provider.o
LLVM_SYS_181_PREFIX=/usr/lib/llvm-18 cargo run -p lace-cli -- compile \
    tests/programs/fixed-capacity-rpn/fixed-capacity-rpn.lace.md \
    --environment-profile hosted-native-test \
    --emit executable -o /tmp/lace-rpn \
    --native-input object-file=/tmp/lace-posix-provider.o \
    --native-input dynamic-library=c
printf '20 3 - 4 *' | /tmp/lace-rpn # prints: 68
```

Its [program guide](tests/programs/fixed-capacity-rpn/README.md) explains the
phase boundaries, fixed-capacity policy, fixture ownership, and currently
deferred compiler conveniences. The checked-in link fixtures compile that
exact literate source under both the production provider and deterministic
failure providers.

Executable linking currently requires a direct, concrete, parameterless
`main() -> Int32`; a generic wrapper cannot serve as the entry point. The
returned `Int32` becomes the host process status, so examples should use small
non-negative results when portability matters. Other emit kinds do not require
`main`.

Hello passes its static, length-bearing `String` to the ordinary unsafe
`POSIX.write_all` operation. The hosted profile does not inject either native
dependency: the recipe explicitly places the compiled production-provider
object before `dynamic-library=c`, which satisfies the provider's host `write`
reference. Package metadata cannot yet select an environment profile and
ordered native inputs, so this example uses the direct compile interface.

This profile resolves `LACE_LINKER`, or `cc` when that variable is absent, into
an explicit GNU-compatible compiler-driver selection. Executable linking then
invokes that resolved tool with the toolchain's ordinary startup and
system-library defaults. It demonstrates a hosted test executable; it does not
make libc, a C API, or that startup model a semantic dependency of Lace source.
The exact current contract and audited host observation live in
[Compiler And Development-Environment Design Principles](.agents/compiler-and-environment-design-principles.md#current-test-profiles-and-hosted-native-contract).
That design contract keeps a hosted linker's ambient startup libraries, an
explicitly supplied native artifact, and a source-visible C declaration as
three independent facts.

Before LLVM runs, the driver must discover a finite, statically
monomorphizable closure of every reachable generic call and protocol witness.
The current C/POSIX surface is available only for the audited default-LP64
`x86_64-unknown-linux-gnu` host; x32 and other hosts publish no C/POSIX ABI
capability.
The sealed runtime representation currently admits `Bool`, fixed `Int32`,
target-resolved Lace `Int`, the distinct ordinary `Core.Byte` octet,
immutable length-bearing `Core.String`, `Unit` as the empty structural product, nonempty
structural tuple values with logical element operations, compact fixed
`Array<N, T>` values with construction, structural count, and checked value
indexing, the distinct target-owned integers `C.Int`, `C.Size`, and
`POSIX.SSize`, the structurally distinct target-owned pointers `C.RawPtr` and
recursive `C.Ptr<T>`, closed nominal struct values with logical aggregate
operations, and reachable enum values with complete owner-qualified case and
payload products. Array identity retains one target-`Int` count and one element
type rather than expanding `N` copies; a zero-count Array retains `T` as
metadata without requiring its runtime layout. Lace `Int`
uses only the selected target's Lace data layout and remains logically
distinct from both `Int32` and every C/POSIX carrier even when physical facts
coincide. Its current ordinary operation subset includes signed less-than
comparison, signed widening from `Int32`, and checked signed addition and
subtraction. Those arithmetic operations trap on overflow at the selected
target's Lace `Int` width; this subset does not imply multiplication, division,
remainder, or wrapping arithmetic for `Int`. Semantic runtime and copyability
checking admits that logical data type independently of target support; native
specialization reports a structured readiness error if the selected target
publishes no audited Lace data layout, before any partial monomorphic program
can be published. Enum
specialization deliberately chooses no tag value, tag width, or storage
representation. Generic, type-specialized, and monomorphic LIR
represent exhaustive matching as a logical enum switch over the complete
runtime-possible case inventory, including grouped wildcard/default
destinations, exact payload-producing edges, and explicit uninhabited
termination. Complete impossible-case metadata remains available for checking
without forcing a physical layout for recursively retained types that cannot
reach storage.

Static String literals retain their exact canonical UTF-8 bytes and explicit
code-unit count from checked HIR through Generic LIR, specialization, and
monomorphic LIR. String remains an ordinary copyable value across parameters,
results, control-flow joins, tuples, Arrays, nominal fields, and enum payloads.
LLVM privately represents it as an immutable byte address plus Lace `Int`
count, with exact-size private storage: empty, embedded-NUL, and non-ASCII
payloads gain neither a terminator nor observable address identity. Count
observation reads the descriptor. Code-unit observation either carries an
authenticated constant proof or performs signed lower/upper checks and traps
before address calculation and load. String has no general foreign projection.
The exact authenticated `C.read_only_byte_region` overload can expose one
overflow-safe bounded byte interval only for the duration of its immediate
unsafe foreign call; it produces no Lace pointer or address-observation value.

The LLVM backend gives each runtime-required enum a distinct private physical
carrier comprising a packed tag and typed case-local payload products, then
lowers complete logical selection to an LLVM switch. Case construction,
internal calls and returns, copies, mutable joins, nested enum/tuple/Array/struct
containment, and exact-case payload extraction all preserve the logical value.
Direct Unit payloads keep their slot identity while erasing runtime value work.
LLVM's mandatory invalid-tag default ends in backend-only unreachable control
flow; it is not a source `default` arm. Empty-enum evidence likewise ends in
`unreachable` without inventing a case or result. Tag assignment, product
placement, width, padding, and storage are implementation details rather than
Lace semantics, native ABI, or C compatibility.

The sealed representation retains the selected target description as the
single authority for ordinary Lace data-layout and foreign-ABI facts; logical
types do not copy widths, alignments, or LLVM state. Lace `Int`, target
integers, and pointers lower through the backend's sole selected-target
adapter, but their separate layout authorities remain separate. Every admitted
C pointer uses LLVM's opaque default-address-space `ptr`, while its
raw-versus-typed identity remains in LIR. The current compiler can transport
those values but cannot create, dereference, index, compare, offset, cast, or
infer nullability, ownership, lifetime, or aliasing from them. `C.equal` lowers
inline. The opaque pointer carrier itself is copyable, which duplicates only
the pointer value and never its pointee or an ownership interest. Reachable
scalar or pointer-shaped C functions lower to exact external declarations and
calls using their checked convention and ABI signature. LLVM lowers each
runtime-required nominal struct and enum definition to a distinct identified
type, including zero-field and equal-shaped definitions, and preserves their
values across calls, returns, control flow, and aggregate containment or
functional update. These internal representations do not grant ordinary Lace
values a stable native or foreign ABI.

Fixed Arrays use a private LLVM value representation: positive counts form
literal LLVM arrays, while every zero-count Array uses an element-independent
empty carrier and therefore does not realize `T`. Stored Unit elements use
zero-sized placeholders, so `Array<N, Unit>` preserves `N` logical slots while
requiring zero target storage bytes. Construction preserves source order,
while `[element; N]` retains one element evaluation and a compact compile-time
count before LLVM copies that value into `N` logical places. Structural count
produces target `Int`, and Arrays cross internal parameters, results,
control-flow joins, tuples, nominal fields, and enum payloads. This
representation grants no pointer decay, stable address, C aggregate ABI, or
constraint on a future unknown-count `Array<_, T>`. Value indexing preserves
the full Array and target-`Int` index operands through generic LIR, discharges
rigid bounds during specialization, and admits only a proven constant index or
an explicit runtime-guard obligation into monomorphic LIR. LLVM uses direct
aggregate extraction for the proven case. The runtime case checks both signed
bounds and traps before a continuation-only private spill, inbounds address,
and load; entry allocation prevents loop-local stack growth. Unit selection
retains the same guard while erasing all payload access.

The hosted
[`structural-tuple-value-flow.lace`](tests/fixtures/compiler/executable/structural-tuple-value-flow.lace)
fixture carries a mixed tuple through construction, parameter, result,
projection, and independent-copy boundaries while preserving a stored Unit
ordinal. The hosted
[`generic-struct-value-flow.lace`](tests/fixtures/compiler/executable/generic-struct-value-flow.lace)
fixture exercises independently specialized generic products, nested
tuple/struct containment, functional update, and distinct zero-field nominal
applications.

The hosted
[`payload-free-enum-match.lace`](tests/fixtures/compiler/executable/payload-free-enum-match.lace)
fixture proves exact-over-wildcard best-match selection independently of source
order, statement and expression joins, case construction, pass/return/copy,
nested tuple/struct containment, and compile-time acceptance of empty-enum
divergence.

The hosted
[`enum-payload-match.lace`](tests/fixtures/compiler/executable/enum-payload-match.lace)
fixture executes heterogeneous success/failure products, sparse impossible
cases, exact positional extraction, direct Unit erasure, expression and
statement joins, value copying, and nested enum/tuple/struct containment.
[`enum-payload-initializer-order.lace`](tests/fixtures/compiler/link/enum-payload-initializer-order.lace)
uses an explicitly supplied C sidecar to prove that materialized and Unit
initializers each execute exactly once in written order before construction.

The hosted
[`fixed-array-value-flow.lace`](tests/fixtures/compiler/executable/fixed-array-value-flow.lace)
fixture executes positive, zero-count, and all-Unit Array construction,
pass/return, local rebinding, and structural count.
[`array-initializer-order.lace`](tests/fixtures/compiler/link/array-initializer-order.lace)
uses an explicitly supplied C sidecar to prove that materialized and Unit Array
initializers execute exactly once in written order.
[`repeated-fixed-array-values.lace.md`](tests/fixtures/compiler/executable/repeated-fixed-array-values.lace.md)
executes zero, singleton, 256-element, generic, nested, Unit, and
independently-mutable repeated Arrays, while
[`repeated-array-evaluation-once.lace`](tests/fixtures/compiler/link/repeated-array-evaluation-once.lace)
uses a C observer to prove one element evaluation even for count zero.
[`fixed-array-indexing.lace`](tests/fixtures/compiler/executable/fixed-array-indexing.lace)
executes proven, runtime, specialized, and nested value selections.
Separate negative, upper-bound, and Unit fixtures prove dynamic trap behavior,
while
[`array-index-evaluation-order.lace`](tests/fixtures/compiler/link/array-index-evaluation-order.lace)
proves that the complete base precedes the index and each executes exactly once.

The hosted
[`static-string-value-flow.lace`](tests/fixtures/compiler/executable/static-string-value-flow.lace)
fixture executes empty, embedded-NUL, and non-ASCII literals through calls,
control flow, tuples, Arrays, a nominal field, and an enum payload, then
observes exact counts and code units. Dedicated negative- and upper-index
fixtures prove that dynamic String access traps at both signed bounds.
The hosted
[`string-read-only-byte-regions.lace`](tests/fixtures/compiler/link/string-read-only-byte-regions.lace)
fixture passes empty, embedded-NUL, non-ASCII, complete, partial, transported,
and mixed Array/String regions to C while proving exact-once source-ordered
evaluation. Separate negative- and upper-bound fixtures prove descriptor-count
guards trap before the provider or any later argument executes.

The hosted
[`direct-inout.lace`](tests/fixtures/compiler/executable/direct-inout.lace)
fixture executes scalar, generic, projected aggregate, control-flow,
recursive, and sequential value-result calls without exposing an address. The
literate
[`mutable-fixed-array-places.lace.md`](tests/fixtures/compiler/executable/mutable-fixed-array-places.lace.md)
fixture executes a bounded stack, dynamic element reads and writes, independent
Array copying, unequal-index mutation, repeated access, and simultaneous
`inout` access to two logical Unit elements.

The hosted
[`core-result.lace`](tests/fixtures/compiler/executable/core-result.lace)
fixture constructs and observes both alternatives of the ordinary
`Core.Result<Value, Error>` from the automatically imported Core namespace, and
propagates either alternative through an explicit match and reconstruction.
The same program closes Result applications with two, one, and zero
runtime-possible cases
while retaining their complete source case identities.
Specialization removes the impossible Failure path before it can make its
helper reachable. A fully impossible application ends an uncallable function
in explicit unreachable control flow. These closed applications remain
nominally distinct from their payloads and activate no runtime provider,
external symbol, or native input. Their LLVM carriers and calling conventions
remain private implementation choices. This proof neither requires nor
precludes future impossible-alternative erasure.

The hosted [`foreign-scalar-helper.lace`](tests/fixtures/compiler/link/foreign-scalar-helper.lace)
fixture transports `C.Int`, `C.Size`, and `POSIX.SSize` through four exact
external symbols, including a C `void` call whose surrounding logical Unit
arguments erase. Its explicitly supplied sidecar object calls no library API;
the compiler's C ABI knowledge neither supplies those symbols nor selects a
native library.

The hosted [`foreign-pointer-helper.lace`](tests/fixtures/compiler/link/foreign-pointer-helper.lace)
fixture executes that pointer boundary with an explicitly compiled and supplied
`object-file` input. It round-trips raw, typed, recursively typed, raw-null, and
typed-null pointers through ordinary Lace functions and one mixed foreign call.
The self-contained C sidecar alone creates, dereferences, compares, and observes
those pointers; Lace only transports their opaque values. The sidecar calls no
library API, so this proof does not make libc, allocation, or a memory model an
implicit language dependency.

The separate hosted [`hosted-byte-filter.lace`](tests/fixtures/compiler/link/hosted-byte-filter.lace)
fixture deliberately opts in to both its C sidecar object and
`dynamic-library=c`. The sidecar normalizes C stdio end/error behavior to an
out-of-byte-range `C.Int` sentinel; Lace loops over those codes and echoes every
other value. Exact empty-input and `A\0zz\n` runs prove that byte zero, repeated
bytes, and newlines survive unchanged. This is an early hosted byte-I/O proof,
not a `Character`, `String`, buffering, safe general-I/O, or implicit-libc API.

The hosted
[`posix-partial-transfer-outcomes.lace`](tests/fixtures/compiler/link/posix-partial-transfer-outcomes.lace)
fixture instead drives the repository POSIX provider through deterministic
interruption, partial-progress, EOF, zero-progress, and exact-system-failure
scripts. It proves that strong reads stop after their first positive transfer,
strong writes advance only through checked source suffixes, and valid empty
Array and UTF-8 String selections complete without a provider call. Error-code
checks clobber ambient `errno` after each typed result has returned. A separate
[`posix-real-provider-echo.lace`](tests/fixtures/compiler/link/posix-real-provider-echo.lace)
fixture supplies the production provider object before `dynamic-library=c`,
checks real EBADF results, and echoes exact regular-file input across empty,
partial, embedded-NUL, UTF-8, and repeated-buffer reads. Dedicated invalid
extent fixtures retain their preflight traps, while a provider write over-count
proves that the shared result validator traps before fabricating progress. The
real POSIX proofs use a typed target-applicability predicate derived from the
selected target's published ABI rather than an ambient platform heuristic.
This is explicitly unsafe synchronous byte I/O; the library does not yet
provide a general buffering abstraction or a safe public I/O surface.

Three literate applications build ordinary procedural buffering over that
small API. [`buffered-echo.lace.md`](tests/fixtures/compiler/link/buffered-echo.lace.md)
copies exact four-byte chunks and retains global read/write failure prefixes.
[`buffered-byte-count.lace.md`](tests/fixtures/compiler/link/buffered-byte-count.lace.md)
counts every byte, while
[`buffered-line-count.lace.md`](tests/fixtures/compiler/link/buffered-line-count.lace.md)
counts byte `0x0A` exactly without treating NUL, UTF-8, or an unterminated tail
as special. Their real-provider runs cover empty, exact-boundary, and
multi-chunk streams; deterministic providers force interruption, short
progress, errors after read progress, and zero/system write failures after
confirmed output. Each fixture selects its natural `.c` sibling explicitly and
orders the resulting provider object before `dynamic-library=c`.

Materialized `Bool` values use LLVM `i1` inside generated modules; this is a
backend representation choice, not a C-compatibility or stable native-ABI
promise. LLVM lowering erases direct value-level `Unit`: Unit-returning
functions use `void`, and Unit parameters, arguments, constants, and call
results consume no LLVM value. Unit remains a real singleton value in the
language and LIR. A stored Unit field retains its logical ordinal and uses a
zero-sized, non-`void` LLVM slot; construction, projection, and update perform
no meaningful value work for that slot. A future pointer or reference to an
addressable Unit place remains semantically meaningful even though loading or
storing its payload is a no-op; the memory model will decide its physical
representation and zero-sized-place address identity. This lowering rule does
not promise C compatibility or a stable native ABI. Native executables still
require the distinct `main() -> Int32` contract described above.

## Compiler Diagnostics

`lace compile` requires an explicit environment profile; it never infers one
from the requested artifact kind. It writes successful textual artifacts to
standard output unless `-o` selects a file.
Before dispatching compilation, Lace rejects an explicit output that refers to
the same file as any explicit source input. The check uses file identity, so
different spellings, symbolic links, and hard links can all trigger it. On Unix,
it compares regular files and lets device and pipe output proceed.

On Windows, the preflight skips character devices such as `NUL` and skips
recognized named-pipe destinations without opening the endpoint. That includes
local, remote, and extended spellings such as `\\.\pipe\name`,
`\\server\IPC$\name`, and `\\?\UNC\server\pipe\name`. Opening a pipe for metadata
would connect to its server before the artifact is ready. A UNC share named
`pipe` or `IPC$` on `wsl.localhost` or `wsl$` can also be a WSL disk share. For
those ambiguous spellings the preflight examines the share root first.

The preflight uses the `invocation` diagnostic domain. A confirmed alias names
both paths and has failure class `invocation`. An inconclusive comparison names
both paths, explains the missing evidence, and has failure class `environment`.
A failed identity lookup has class `environment` and names the path whose
lookup failed. If the output lookup fails, Lace stops before checking the
inputs. When checking an existing output with a known identity, Lace reports
the first input lookup failure or inconclusive comparison, unless another
input is a confirmed alias. Input lookup failures such as a symbolic-link
loop are reported by the preflight instead of the source loader. Missing
inputs still reach the source loader when the preflight permits dispatch.

On Windows, providers without usable 128-bit file IDs need a verified legacy
identity. Lace can compare supported legacy IDs on a known local NTFS or UDF
volume and can compare scoped indices on a WSL 9P share. FAT, FAT32, and exFAT
lack 128-bit file IDs, and Windows does not guarantee that their legacy IDs
are unique within a volume. A volume GUID alone cannot supply that guarantee.
[Windows filesystem ID guarantees][windows-file-ids]

An unsupported identity on either the output or any source can block a rebuild
over an existing output, even when the other path is on NTFS. To avoid the
comparison, choose an unused output path or move the old artifact aside.
A Windows file ID and a WSL index can also leave distinctness unresolved
because WSL can expose Windows-backed files. Within a WSL share, mounted
filesystems can reuse the same index. Two different resolved names with a
matching index are inconclusive, even for a hard link.

[windows-file-ids]: https://learn.microsoft.com/en-us/openspecs/windows_protocols/ms-fscc/d4bc551b-7aaf-4b4f-ba0e-3a75e7c528f0#Appendix_A_10

Compilation diagnostics always go to standard error, and a successful
invocation emits no diagnostic record.
Human-readable diagnostics are the default:

```sh
lace compile input.lace --environment-profile minimal-host-test \
    --emit hir --diagnostic-format human
```

`--diagnostic-format json` emits one newline-terminated JSON failure envelope
per invocation. Schema version 1 preserves the failure class and compiler
domain together with an ordered array of structured diagnostics. Each
diagnostic carries its severity, optional code, message, primary and secondary
labels, and notes. Source ranges use zero-based, end-exclusive byte offsets and
one-based line and byte-column coordinates; compiler-local source handles and
source contents are not part of the wire format.

The envelope uses `failure_class` values `invocation`, `source`, `unsupported`,
`environment`, and `internal`. Its `domain` identifies the responsible boundary:
`invocation`, `environment`, `input`, `literate`, `lex`, `parse`, `semantic`, `lowering`,
`monomorphization`, `codegen`, `artifact`, `link`, or `diagnostic`. A source
diagnostic has this shape (actual output is serialized on one line):

```json
{
  "schema_version": 1,
  "kind": "failure",
  "failure_class": "source",
  "domain": "parse",
  "message": "failed to parse input.lace: expected a declaration",
  "diagnostics": [{
    "severity": "error",
    "code": null,
    "message": "expected a declaration",
    "primary": {
      "message": "this token cannot start a declaration",
      "source": { "name": "input.lace" },
      "range": {
        "start": { "byte_offset": 0, "line": 1, "byte_column": 1 },
        "end": { "byte_offset": 6, "line": 1, "byte_column": 7 }
      }
    },
    "secondary": [],
    "notes": [{ "message": "while parsing a module chunk" }]
  }]
}
```

Breaking removals or semantic changes require a new schema version; additive
optional fields may remain in version 1. Version-1 consumers must therefore
ignore object members they do not understand.

Link failures add an optional `link` object to the same version-1 envelope.
It retains the environment profile and executable-link provider, selected
target, compiler driver and flavor, output, ordered typed native inputs with
profile/artifact provenance, the typed failure reason, and any process status
or captured streams. `reachable_foreign_symbols` is an explicit byte-oriented
inventory projected from canonical contracts in the sealed runtime closure. It
preserves first-reachability order and is empty when the closure reaches no
foreign contract. Evidence-only reachability can name a symbol without
producing a relocation, so the compiler does not infer a particular unresolved
symbol from this inventory or from linker prose.
Operating-system strings and raw bytes use a one-member lossless object: UTF-8
values use `{"utf8": "..."}`;
non-UTF-8 Unix values use `{"unix_bytes": [...]}`; non-Unicode Windows values
use `{"windows_wide": [...]}`; and arbitrary non-UTF-8 process bytes use
`{"bytes": [...]}`. A process that reports nonzero status always supplies
`status`, `stdout`, and `stderr`; an empty captured stream is represented as
`{"utf8": ""}`. Those three members are omitted when no process ran. The
`link` member is omitted, rather than set to `null`, for every failure outside
executable linking.

Command-line syntax errors occur before a diagnostic format can be selected,
so Clap continues to render those errors in its human-readable form and exits
with status 2. Failures reported after successful argument parsing use the
selected format and exit with status 1.

## Version Strings

The `lace` executable prints a version generated at build time:

- `LACE_VERSION` in the environment overrides all Git-derived values.
- A clean checkout exactly at a tag matching `v[0-9]*` prints that tag, such as
  `v0.1.0`.
- Other tagged Git builds print the nearest tag plus the short commit hash, such
  as `v0.1.0+a49c2f82`.
- Untagged Git builds print only the short commit hash, such as `a49c2f82`.
- Dirty working trees add a `.dirty` suffix.
