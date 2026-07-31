Foreign Interoperation
======================

Foreign interoperation lets Lace source call a function implemented outside
Lace through an explicitly selected calling convention. It is a narrow unsafe
escape hatch, not a promise that ordinary Lace values have a C layout or that
every Lace program links a C library.

This chapter specifies the first C-compatible subset. It is intentionally
limited to bodyless foreign functions, target-owned scalar types, opaque
pointer transport, and the special call-scoped byte-region operands specified
below. C aggregates, variadic functions, callbacks, exports, general
dereference or pointer arithmetic, and user-observable address values remain
outside this initial contract.

Foreign Function Declarations
-----------------------------

A foreign function is declared with a `foreign` linkage clause and an `unsafe`
function contract:

```
import C
import POSIX

foreign("C", symbol: "read") unsafe func read(
    in descriptor: C.Int,
    into buffer: C.RawPtr,
    count: C.Size
) -> POSIX.SSize;
```

The initial form has the following rules:

* `foreign`, `symbol`, and `unsafe` are contextual words in these positions.
* The calling-convention and `symbol:` operands must be plain, non-interpolated
  compile-time string literals. The first names the calling convention; the
  initial implementation recognizes exactly `"C"`.
* `symbol:` supplies the exact external symbol. Its decoded literal value must
  be nonempty and contain no null code point. Its UTF-8 bytes are retained as
  checked linkage evidence; the selected target may impose a narrower symbol
  alphabet. Runtime string construction and interpolation cannot supply
  linkage evidence.
* The function has no Lace body and ends with an explicit semicolon. A foreign
  declaration with a block is invalid, as is an ordinary module-level `func`
  declaration with only a terminator.
* Every initial foreign function is `unsafe`. Writing both clauses is
  deliberate: `foreign` describes where the implementation comes from, while
  `unsafe` is part of the callable contract seen at each use.
* A foreign function is nongeneric and module-scoped. It has no receiver,
  default arguments, parameter passing modes, or `raises`, `async`, or
  `accessor` effect. Later extensions must define their foreign ABI before
  admitting any of those forms.

The declaration has an ordinary stable Lace identity, name, source span,
external parameter labels, and internal parameter names. Labels remain part of
its Lace callable type and follow the ordinary rule that any identifier-shaped
word other than `_` can be a label. Thus `in` above is valid in both the
declaration and its call:

```
let count = unsafe read(in: descriptor, into: storage, 4)
```

Internal names and external labels do not become C parameter names and do not
affect the foreign ABI. The checked foreign declaration additionally retains
its calling convention, exact symbol bytes, target, the ordinal-bearing ABI
lowering signature, and the ordinal-free ABI compatibility signature. It is a
foreign callable, not a Lace function with a missing body and not a compiler
intrinsic.

Unsafe Callable Contracts And Calls
-----------------------------------

`unsafe` is a function-type effect. An unsafe callable type writes the effect
between its parameters and result:

```
Func (in: C.Int, into: C.RawPtr, C.Size) unsafe -> POSIX.SSize
```

The effect remains part of the type when an unsafe callable is stored or
passed indirectly, so the obligation cannot disappear when the original
declaration name is lost. Safe and unsafe function types are distinct; Lace
does not implicitly discard the effect.

Calling an unsafe callable requires an `unsafe` prefix on that exact call
expression:

```
let result = unsafe read(in: descriptor, into: storage, count)
```

The initial surface has no broad unsafe block. Requiring a prefix at each call
keeps every unchecked boundary visible during review. The prefix authorizes
only the documented safety obligations of its operand; it does not disable
type checking, target checking, ABI validation, bounds checks elsewhere, or
diagnostics. Applying `unsafe` to a call that has no unsafe effect is itself a
diagnostic, because a redundant marker would mislead a reader about the
operation.

The marker also constrains overload selection. An unmarked call admits only
safe candidates; an otherwise viable unsafe candidate is rejected for lacking
authorization. An `unsafe` call admits only unsafe candidates; if its only
otherwise viable candidates are safe, the marker is diagnosed as redundant.
Ordinary ranking applies after that effect filter, so safe and unsafe overloads
with otherwise equal signatures can coexist without authorizing the wrong
declaration.

An ordinary function may expose an unsafe effect with `unsafe func` even when
it has a Lace body. Its body does not become an implicit unsafe region: each
unsafe operation inside remains individually marked. Conversely, a safe
wrapper can contain marked foreign calls and expose an ordinary safe callable
only when its implementation establishes the obligations promised by that
wrapper.

Arguments to an unsafe foreign call use the ordinary left-to-right evaluation
order. Authorization and ABI erasure do not suppress argument evaluation or
move it across the call.

Target-Owned C And POSIX Types
------------------------------

Foreign ABI types describe the selected target, not the Rust host that runs the
compiler. The driver must resolve target and ABI facts before checking a
foreign declaration. An unsupported or unavailable target ABI is a compile
diagnostic, not a reason to substitute host sizes.

The initial `C` module supplies these data types:

| Type | C meaning |
|---|---|
| `C.Int` | The target's signed C `int` type. |
| `C.Size` | The target's unsigned C `size_t` type. |
| `C.RawPtr` | An opaque C `void*` value. |
| `C.Ptr<T>` | An opaque pointer to a foreign-ABI object type `T`. |
| `C.ReadOnlyByteRegion` | A special call-scoped readable byte-region parameter. |
| `C.MutableByteRegion` | A special call-scoped exclusively mutable byte-region parameter. |

The integer and pointer carriers are target-owned identities supplied through
the exact `C` environment component; they are not structural aliases that
ordinary source can reproduce. The two region names instead authenticate the
special parameter contracts described below and have no independent run-time
carrier. Compiler implementations may use privileged source declarations to
describe either category, but parsing or copying such an internal declaration
spelling grants no authority. A matching user-defined name, signature, module
spelling, or representation shape remains an ordinary Lace declaration with
no C ABI.

`C` names the C language and ABI vocabulary. Making that module available does
not select libc or any particular C implementation library. Availability also
does not create source visibility: the initial surface requires an explicit
`import C`, and never auto-imports this low-level module. `C.Ptr<T>` accepts only
a type with a defined foreign object representation. The initial admitted set
is the authenticated C and POSIX scalar or raw-pointer carriers, aliases that
normalize to those identities, and recursively validated `C.Ptr<...>` types.
Ordinary Lace scalars, tuples, structs, enums, `Result` values, arrays,
function types, classifiers, and unconstrained generic type parameters do not
acquire foreign representation by resemblance.
The argument also cannot be a borrow type, memory-reference type, or access
qualifier. The initial type is an opaque carrier: Lace can receive it from one
foreign call and pass it to another, but cannot construct an arbitrary address,
dereference, index, compare, offset, or infer ownership, lifetime, aliasing,
nullability, or access guarantees from it. The carrier itself is copyable:
copying it duplicates only the opaque pointer value, never the pointee or an
ownership interest in that pointee.

`C.RawPtr` represents C `void*`; it is not shorthand for `C.Ptr<Unit>`.
`Unit` has no C object representation and is not an admissible `C.Ptr<T>`
argument in this subset. This restriction does not make an ordinary future
Lace pointer, reference, or addressable place of Unit meaningless. Its semantic
identity and access operations can matter even when loading or storing the
unique Unit payload performs no value work. This contract deliberately leaves
the physical pointer representation, zero-sized-place address identity,
equality, and arithmetic to the future Lace memory model.

The initial `POSIX` platform module supplies `POSIX.SSize`, the target's POSIX
`ssize_t` type. `ssize_t` does not belong to ISO C and therefore is not named
`C.SSize`. A profile without the POSIX platform component cannot import or name
`POSIX.SSize`, even if its current host happens to define a compatible Rust or
C type. Like `C`, `POSIX` requires an explicit import and is not auto-imported.

The `C` module also supplies the ordinary safe operation `C.equal`, with
callable type `Func (left: C.Int, right: C.Int) -> Bool`. For example,
`C.equal(left: result, right: 0)` observes two C integer values without
converting either value to an ordinary Lace integer or requiring a foreign
symbol. This narrow operation is sufficient to compare a foreign result with a
contextually materialized sentinel; later C integer operators can grow as
ordinary module facilities rather than implicit ABI conversions.

Ordinary Lace `Int32`, `Int`, `Size`, `USize`, and `Bool` have no implied C ABI
layout. Matching width on one target does not make them legal in a foreign
signature, and the initial interoperation surface provides no implicit
conversion between ordinary Lace values and C or POSIX values. An integer
literal may be checked directly with a C integer type supplied by its context;
that is literal materialization, not conversion from the literal's default
Lace integer type. The same rule applies to `POSIX.SSize`. The selected target
description determines each carrier's signedness and width, so a non-negative
literal must fit that exact ABI range; aliases normalize before the check.
Without a concrete carrier context the literal still defaults to Lace `Int`,
and an already materialized Lace integer value does not later become a C or
POSIX integer through this rule.

`Byte` and `String` are ordinary Core data types and have no implicit C object
representation. In particular, `Array<N, Byte>` does not decay to a pointer,
and neither a byte array nor a string is admitted as a direct foreign
parameter merely because its current lowering uses contiguous storage. The
named checked integer operations in [Explicit Integer Boundary
Operations](./types.md#explicit-integer-boundary-operations) likewise do not
expand the foreign-signature closure.

Bounded Foreign Byte Regions
----------------------------

`C.ReadOnlyByteRegion` and `C.MutableByteRegion` are parameter capabilities,
not ordinary first-class Lace values. They may appear only as direct parameter
types of a C foreign declaration. A matching argument is formed at that call
site by one of the exact authenticated `C` region operations:

```
let buffer_count = buffer.count

unsafe provider_write_once(
    to: descriptor,
    from: C.read_only_byte_region(
        from: text,
        starting_at: 0,
        count: Core.utf8_code_unit_count(of: text)
    )
)

unsafe provider_read_once(
    from: descriptor,
    into: C.mutable_byte_region(
        into: inout buffer,
        starting_at: 0,
        count: buffer_count
    )
)
```

The read-only operation accepts copyable `String` or `Array<N, Byte>` values
by value. Its call owns the resulting parameter value and may place that value
in temporary contiguous storage; it does not borrow the caller's place or
promise that storage's address. The mutable operation accepts only `inout
Array<N, Byte>` and begins one exclusive access to the complete array.
`start` and `count` are ordinary `Int` values and must satisfy
`0 <= start <= start + count <= available_count` without integer overflow.
A statically necessary violation is a compile-time error; a dynamic violation
traps before the foreign call. Zero and full-length regions are valid.

The mutable operation's exclusive access begins when its `into` argument place
is prepared in ordinary left-to-right argument order. It remains active while
the later `starting_at` and `count` arguments are evaluated and throughout the
immediate consuming foreign call, then ends when that call returns. Those later
argument expressions therefore cannot read or otherwise access the source
array. A caller computes a buffer-derived count before preparing the mutable
region, as the example does.

The result of either operation can occur only as the immediate argument for
the correspondingly typed parameter of the same foreign call. It cannot be
named, copied, stored, returned, compared, embedded in another value, passed
through an ordinary Lace function, or converted to `C.RawPtr` or `C.Ptr<T>`.
Region creation and any bounds failure occur in ordinary left-to-right
argument-evaluation order.

The capability retains the originating storage identity, access mode, start,
count, and call lifetime. Its address is stable only while that one foreign
call executes. A foreign provider must not retain the address, access outside
the selected count, write through a read-only region, or use a region after
return. A mutable provider may change only bytes in the selected region. The
complete array is made available to Lace again only after the call returns and
the exclusive access ends.

These rules do not promise that an array has a source-level address or expose
its current LLVM representation. An implementation may spill a complete array
to fresh contiguous one-byte storage for the call and reload it afterward.
For a zero-length region the passed address need only be acceptable to the
provider when paired with count zero: it need not be null, unique,
dereferenceable, or equal across calls. The provider must not inspect it.

The capability authenticates Lace-side bounds, nonescape, call duration, and
exclusive access. It cannot prove that arbitrary native code honors those
obligations. Every foreign function consuming a region therefore remains
`unsafe`, and every ordinary wrapper whose correctness relies on that native
promise also remains `unsafe` until a separately authenticated trusted-provider
contract can justify a safe surface.

### Region ABI Normalization

One logical byte-region parameter expands at the C ABI boundary to two
consecutive slots: a raw byte address and a `C.Size` count. The logical
parameter retains one source ordinal so its region expression is evaluated
once; the lowering signature maps both emitted slots back to that ordinal.
The foreign symbol's compatibility signature includes both slots in order.
This is a narrow normalization rule like direct `Unit` erasure, not an
admission of ordinary Lace aggregates or a general tuple-flattening ABI.

The address calculation is a backend detail of the eventual foreign call.
Selecting a remaining portion after a partial transfer is expressed by another
checked `start` and `count` region operation over the original storage, never
by producing, storing, or arithmetically offsetting a pointer in Lace.

The ordinary Core helper for deriving those bounds has this exact signature:

```
func Core.remaining_byte_region_bounds(
    starting_at start: Int,
    count selected_count: Int,
    after completed_count: Int
) -> (Int, Int)
```

It requires non-negative `start`, `selected_count`, and `completed_count`,
requires `completed_count <= selected_count`, and requires the original
endpoint `start + selected_count` to be representable as `Int`. It returns
`(start + completed_count, selected_count - completed_count)`. Zero completion
therefore preserves the original bounds, while full completion produces the
valid empty range at the original endpoint. A statically inevitable violation
may be diagnosed under the ordinary precondition and checked-arithmetic rules;
a dynamic violation traps before the helper returns a value.

The returned tuple contains only two ordinary `Int` values. It carries no
source or storage identity, access mode, region capability, address, lifetime,
or provider authority. A String or Array region operation must still consume
those bounds over the original source at the immediate foreign call; that
operation independently performs the authoritative source-extent check. The
helper is ordinary Core source rather than a `core(role)` claim, compiler
intrinsic, pointer-arithmetic operation, or bespoke trap.

The authenticated operations have these exact source-facing signatures. The
code block qualifies each operation to show ownership; its declaration inside
`C` uses the ordinary unqualified function name. `builtin(Int)` is the
component-only spelling for ordinary Lace `Int`, needed because `C.Int`
deliberately shadows that name inside the C component. It grants no authority
in user source.

```
func C.read_only_byte_region<N: builtin(Int)>(
    from source: Core.Array<N, Core.Byte>,
    starting_at start: builtin(Int),
    count selected_count: builtin(Int)
) -> C.ReadOnlyByteRegion

func C.read_only_byte_region(
    from source: Core.String,
    starting_at start: builtin(Int),
    count selected_count: builtin(Int)
) -> C.ReadOnlyByteRegion

func C.mutable_byte_region<N: builtin(Int)>(
    into destination: inout Core.Array<N, Core.Byte>,
    starting_at start: builtin(Int),
    count selected_count: builtin(Int)
) -> C.MutableByteRegion
```

Despite their displayed result positions, these are not ordinary
value-returning functions: the checker admits the result only as the immediate
matching foreign-call argument described above. Their parameter labels,
argument modes, overload ownership, source types, and bounds behavior are part
of the contract; a same-named ordinary function cannot acquire the privilege.
The by-value read-only overloads keep this first executable surface independent
of ordinary borrow-parameter support. A future implementation may avoid an
observable copy when ownership and lifetime analysis proves that optimization
valid, but doing so does not change the source contract or expose the caller's
address.

Initial POSIX Buffered Provider Contract
----------------------------------------

The first buffered provider is an ordinary `POSIX` facility implemented over a
repository-owned C shim. Its artifact names the shim object and its C library
input explicitly; importing `C` or `POSIX`, selecting the hosted test profile,
or merely compiling a pure program contributes neither input.

The provider implementation owns these private foreign declarations:

```
foreign("C", symbol: "lace_posix_read_once") unsafe func provider_read_once(
    from descriptor: C.Int,
    into destination: C.MutableByteRegion
) -> POSIX.SSize;

foreign("C", symbol: "lace_posix_write_once") unsafe func provider_write_once(
    to descriptor: C.Int,
    from source: C.ReadOnlyByteRegion
) -> POSIX.SSize;
```

Their normalized C signatures are respectively `(int, void*, size_t) ->
ssize_t` and `(int, const void*, size_t) -> ssize_t`; C `const` is an
obligation attached to the read-only region rather than a distinct pointer
carrier in Lace. The symbol spellings are repository-provider ABI, not POSIX
names exported to clients.

The shim calls `read` or `write` exactly once. On failure it snapshots `errno`
before any other call and returns one encoded `POSIX.SSize`: non-negative
values are provider transfer counts, `-1` means interruption, `-2` means an
invalid provider state, and values at most `-3` encode an exact positive errno
`e` as `-(e + 2)`. The provider first proves that a captured positive errno
fits this encoding; an invalid or unrepresentable value becomes `-2` instead.
A count larger than the requested region, the explicit `-2` provider-invalid
state, an invalid errno, or another malformed encoding violates the ordinary
Lace wrapper's provider precondition and traps. These states are not
recoverable public outcomes. Lace never reads ambient thread-local `errno`.

The unsafe one-shot operations decode that boundary into these logical
outcomes:

```
enum RawReadOutcome
{
    case Progress(Int)
    case EndOfInput
    case Interrupted
    case Error(C.Int)
}

enum RawWriteOutcome
{
    case Progress(Int)
    case ZeroProgress
    case Interrupted
    case Error(C.Int)
}

enum ReadOutcome
{
    case Read(Int)
    case EndOfInput
}

enum ReadFailure
{
    case System(C.Int)
}

enum WriteFailure
{
    case ZeroProgress(after: Int)
    case System(after: Int, code: C.Int)
}
```

For a nonempty request, `Progress` is in the closed range 1 through the region
count. A raw read count of zero is `EndOfInput`; a raw write count of zero is
`ZeroProgress`. `Error` preserves the captured target `errno` as `C.Int`.

The public POSIX operations have these exact overloads. The code block uses
qualified names as ownership notation; declarations inside `POSIX` omit the
module prefix.

```
unsafe func POSIX.read_once<N: Int>(
    from descriptor: C.Int,
    into buffer: inout Array<N, Byte>,
    starting_at start: Int,
    count requested_count: Int
) -> POSIX.RawReadOutcome

unsafe func POSIX.write_once<N: Int>(
    to descriptor: C.Int,
    from buffer: Array<N, Byte>,
    starting_at start: Int,
    count requested_count: Int
) -> POSIX.RawWriteOutcome

unsafe func POSIX.write_once(
    to descriptor: C.Int,
    from text: String,
    starting_at start: Int,
    count requested_count: Int
) -> POSIX.RawWriteOutcome

unsafe func POSIX.read_into<N: Int>(
    from descriptor: C.Int,
    into buffer: inout Array<N, Byte>,
    starting_at start: Int,
    count requested_count: Int
) -> Core.Result<POSIX.ReadOutcome, POSIX.ReadFailure>

unsafe func POSIX.write_all<N: Int>(
    to descriptor: C.Int,
    from buffer: Array<N, Byte>,
    starting_at start: Int,
    count requested_count: Int
) -> Core.Result<Unit, POSIX.WriteFailure>

unsafe func POSIX.write_all(
    to descriptor: C.Int,
    from text: String,
    starting_at start: Int,
    count requested_count: Int
) -> Core.Result<Unit, POSIX.WriteFailure>
```

Every descriptor is explicit; there is no ambient or default stream in these
operations. The hosted RPN proof passes contextually materialized `C.Int`
descriptors 0, 1, and 2 for standard input, output, and error. Another caller
may pass any descriptor supplied by its own POSIX environment.
Read-only source arguments use ordinary by-value copyable parameters. The
wrapper and provider may keep those parameter values in temporary storage for
the duration of their calls, but no caller-owned address or ordinary borrow
enters the API contract.
For either public read operation, ordinary direct-`inout` timing means that
`starting_at` and `count` expressions cannot inspect `buffer` after its place
has been prepared. A buffer-derived bound is computed into an ordinary value
before the call.

`read_once` uses provider scratch storage and publishes mutations only after
validating the encoded result. On `Progress(n)`, exactly the first `n` selected
elements receive the bytes read; the rest of the selected region and every
element outside it retain their pre-call values. `EndOfInput`, `Interrupted`,
and `Error` preserve the entire caller buffer; provider-invalid and malformed
results also preserve it before trapping. This sanitization discards writes
that a provider made within the scratch region beyond its reported progress. A
native access outside the supplied scratch region or after return still
violates the unsafe provider obligation and cannot be repaired by Lace.

The stronger unsafe `read_into` operation retries `Interrupted` and otherwise
returns after its first positive transfer rather than trying to fill the
buffer. An empty request performs no provider call and reports `Read(0)`, not
end of input. Its successful outcome distinguishes `Read(Int)` from
`EndOfInput`; its only typed error is `ReadFailure.System`. The `read_once`
preservation and provider-precondition rules apply across every retry.

Before taking that empty path, `read_into` validates the complete selected
extent against the Array capacity. Thus `start == N, count == 0` is valid and
call-free, while an empty selection beyond the endpoint still traps. The same
preflight rule applies to both `write_all` overloads, using Array capacity or
the String's UTF-8 code-unit count as appropriate. Empty completion bypasses
the provider only after this validation succeeds.

The stronger unsafe `write_all` operation also retries `Interrupted`, then
uses checked remaining regions until all bytes have transferred. An empty
request succeeds without a provider call. Zero progress on a nonempty request
is an error rather than a busy loop. A failure after partial progress reports
both the completed prefix count and the exact `WriteFailure.ZeroProgress` or
`WriteFailure.System` cause. A provider-precondition violation traps rather
than becoming a typed failure. Repeated interruption may wait indefinitely, as
is normal for a synchronous retrying API; callers that need interruption
exposed use the one-shot operation. After every positive transfer, the next
one-shot capability is reconstructed from the original source and the checked
remaining `(start, count)` pair; no pointer value or unchecked offset is
carried between calls.

Unit And C `void`
-----------------

`Unit` remains the one-value Lace type throughout source checking, HIR, generic
LIR, and monomorphic LIR. The C ABI normalization then applies the same direct-
value erasure used by native Lace lowering:

* A direct `Unit` result becomes a C `void` result and produces no LLVM value.
* Each direct `Unit` parameter contributes no C ABI parameter slot.
* A Unit argument expression is still evaluated in source order for its
  effects; only the resulting singleton payload is absent from the foreign
  operand list.
* Unit-typed call results and intermediate values remain logically available to
  Lace even though they have no LLVM SSA payload.

Thus a foreign declaration with one or more logical Unit parameters can name a
C function with no corresponding parameters. This is not a claim that C
permits an object parameter of type `void`; the logical parameters disappear
before the C function type is formed. The lowered C function type has zero
parameters; a C header can express that no-parameter prototype as `f(void)`.
The corresponding Lace callable types `Func () unsafe -> Unit` and
`Func (Unit) unsafe -> Unit` remain distinct.

Stored Unit is different from a direct value position. It uses a non-`void`,
zero-sized native storage representation when embedded in an internal Lace
aggregate. Ordinary Lace aggregate layout is not a C ABI, and the initial
foreign subset admits neither Unit fields nor Lace tuples, structs, enums,
results, or arrays in foreign signatures. Inline storage for a fixed array does
not imply C array layout or pointer decay, and zero-sized Unit elements create
no foreign address bridge.

ABI Normalization And Symbol Identity
-------------------------------------

The semantic checker derives two related **ABI-normalized signatures** from the
checked Lace signature and selected target. The lowering signature maps each
materialized ABI parameter slot back to its logical parameter ordinal. That
mapping lets lowering evaluate every logical argument in source order and then
omit the payload of a Unit argument or expand one region argument without
duplicating source evaluation. The compatibility signature removes those
source ordinals and retains only the ABI parameter sequence and result; it is
the view used to decide whether two declarations describe the same external
symbol contract.

Both views map every admitted scalar and pointer carrier to its target C ABI
type, map a Unit result to `void`, remove Unit parameter slots, and expand a
region parameter to raw-address then `C.Size` slots. Neither
inserts an ordinary Lace conversion. The logical signature and both normalized
views are retained separately; an ABI view cannot replace the source callable
type or its logical operands in HIR or either LIR. In particular, two logical
signatures can have different numbers or positions of Unit parameters while
sharing one compatibility signature; any region expansion remains explicit in
the logical signature and cannot be reconstructed from two coincident scalar
slots.

Within one artifact/link unit, the foreign symbol key is the exact emitted
symbol bytes. Every declaration with the same key is compatible only when
its selected target ABI, calling convention, and ABI compatibility signature
match. During semantic checking, every admitted logical module in each
artifact input contributes all of its checked foreign declarations, whether or
not ordinary source lookup makes them mutually visible and whether or not a
later executable-reachability pass finds a call. An available but unactivated
module is not admitted and contributes no declaration. Compatible declarations
retain distinct Lace identities and callable types even when labels or erased
Unit parameters differ; lowering may share one external LLVM declaration. A
different calling convention, normalized result, parameter sequence, or target
ABI is a symbol-contract conflict diagnosed before native declaration emission.

External labels, internal parameter names, and erased logical ordinals do not
enter the compatibility signature. Contract occurrences have a deterministic
order: artifact-input order, then admitted module-inventory order within an
input, then foreign-declaration order within a module. The first occurrence of
an exact symbol is the fixed comparison anchor, not a winning declaration; each
later incompatible occurrence is independently compared with that anchor and
diagnosed. Differences are reported in target, calling-convention, result,
parameter-count, and ascending shared ABI-slot order, with ABI slots numbered
from one. The compiler reports both declaration locations and every incompatible
ABI fact rather than waiting for LLVM or the linker to reject the module.

Environment And Link Dependencies
---------------------------------

A foreign declaration describes a callable contract; it does not find or link
its implementation. The selected target description determines which calling
conventions and target ABI facts are available, including whether the target
supports the C convention. The [environment
profile](../environment.md#environment-profiles) and its module catalog instead
determine whether source modules such as `C` or `POSIX` are available for
activation. They may also establish explicit runtime and executable-link
policy. These are independent axes: a Unit-only `"C"` declaration can be valid
for a C-capable target under a minimal profile that exposes no `C` module.

The artifact build request separately names native object files, libraries, and
search paths. A reachable foreign call may therefore leave an external symbol
for the native linker, but neither the `"C"` convention nor the `C` module
silently contributes libc.

This separation applies equally to a repository-owned C helper, a user's
private library, libc, and a POSIX provider. A hosted profile may contribute
startup objects and system-library defaults as an explicit profile property;
that does not turn those facilities into dependencies of pure Lace source.
Object and textual LLVM emission can retain unresolved foreign declarations.
Executable linking must diagnose a missing native input as a build/link failure
that reports the environment profile, executable-link provider, linker, target,
typed native-input request, captured linker diagnostics, and reachable
foreign-symbol inventory.
That condition is not a source type error or compiler panic.
The failure names the exact unresolved symbol when the linker or a portable
inspection step identifies one; the contract does not assume every linker
reports one in a machine-readable form.

Before LLVM artifact generation, the compiler also joins reachable foreign
symbols with native linkage names emitted for Lace definitions. A collision is
rejected rather than silently merging a bodyless foreign contract with a Lace
body. The LLVM backend likewise rejects exact foreign names beginning with its
reserved `llvm.` intrinsic prefix, because emitting such a name as an ordinary
external declaration would not preserve its promised meaning.

Initial Diagnostics And Deferred Surface
----------------------------------------

The initial checker diagnoses at least:

* an unknown calling convention or a target without the requested ABI;
* an empty, null-containing, or target-invalid external symbol;
* a foreign declaration that lacks `unsafe`, has a body, is generic, has a
  default or unsupported parameter mode/effect, or uses an unsupported ABI
  type;
* a C or POSIX type unavailable in the selected environment profile;
* a region parameter outside a C foreign declaration, a region expression
  outside its immediate matching argument, invalid bounds, or the wrong
  read-only/mutable storage source;
* an incompatible declaration for the same foreign symbol key;
* an unsafe call without its prefix, or a redundant prefix on a safe call; and
* a missing native implementation during executable linking.

For example, these declarations and calls are invalid for independent reasons:

```
import C

// error: every initial foreign declaration has an unsafe callable contract
foreign("C", symbol: "missing_effect") func missing_effect() -> Unit;

// error: ordinary Lace Int32 has no C ABI in this contract
foreign("C", symbol: "wrong_scalar") unsafe func wrong_scalar(
    value: Int32
) -> Unit;

foreign("C", symbol: "release") unsafe func release(
    pointer: C.RawPtr
) -> Unit;

func unmarked_call(pointer: C.RawPtr) -> Unit
{
    release(pointer) // error: an unsafe call requires its prefix
}
```

This first surface does not specify C variadics, aggregate layout, unions,
bitfields, callbacks, exported Lace functions, C++ ABIs, pointer dereference or
arithmetic, const qualification, or safe authenticated lifetime wrappers.
POSIX behavior beyond the bounded synchronous provider above is likewise
deferred. A tuple, generic struct, enum, `Result`, or array therefore remains
outside the foreign-signature closure even when its current LLVM layout
resembles a C type; a region expression is the one explicit bridge, not an
exception based on aggregate representation. Later features must extend the
checked ABI vocabulary and safety obligations explicitly rather than inferring
them from C spelling or LLVM types.
