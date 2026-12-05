Types and Values
================

Lace is a statically typed language.
Every expression in Lace has a type that is determined during semantic checking.
Depending on its context and form, an expression may denote a compile-time term
or a computation that must be evaluated at runtime. Whenever an expression is
evaluated at runtime, the compiler guarantees that the resulting value is an
instance of the expression's type.

Values also have types---a value's type is an intrinsic property of the value itself---but the work of the type system is primarily about reasoning over expressions, declarations, and other compile-time constructs, so that the types of values at runtime are known before the program ever executes.

This chapter describes what constitutes a value in Lace, the taxonomy of types, and the key properties of the type system.

Guiding Principles
------------------

* **Value semantics by default.** Data types in Lace have value semantics unless
  explicitly indicated otherwise. When an operation copies a data value, the
  result is logically independent. The ownership rules determine whether a
  particular binding, argument, return, or place access copies, moves, borrows,
  or otherwise preserves a relationship to its source. Borrow and reference
  types separately describe access to existing storage.

* **Bounded implicit conversions.** Lace permits implicit conversion only when
  the source-to-destination relationship is unambiguous and can be represented
  by a conversion witness. A single coercion applies at most one user-defined
  conversion. The standard prelude reserves implicit edges for relationships
  whose meaning is predictable from the source and destination; conversions
  that require the programmer to choose a policy remain explicit.

* **Type inference.** Lace infers types in many contexts (local variable bindings, closure parameters, generic arguments) but requires explicit type annotations on function signatures, struct fields, and other public interfaces.

Values
------

Values in Lace are abstract concepts or quantities.
They can be described and compared, but they are neither created nor destroyed by a program's execution---they simply *are*.
A value has no intrinsic notion of identity or location; two descriptions of the same value are interchangeable.

Examples of values, in a purely mathematical sense:

* The number 5
* The string "hello, world"
* The set of all pairs of integers

In the semantics of Lace, every value has a *type*.
Some Lace values corresponding to the abstract examples above:

* The `Int` value `5`
* The `String` value `"hello, world"`
* The `Type` value `(Int, Int)`

Note that the last example is itself a type---the tuple type of pairs of integers.
This is because types are values in Lace.

### Evaluation Categories

Lace uses one expression language for terms at every meta-level, but not every
term is suitable for every evaluation context. The language distinguishes three
nested categories:

* A **concrete value** denotes one fully known canonical value, such as `123`,
  `"hello"`, `Int`, or a fully specialized type such as `Array<3, Int>`.
* A **compile-time term** may be used where compilation requires a value but
  need not denote a single concrete value in isolation. Inside a declaration
  parameterized by `N: Int32`, for example, `N` and `N + 1` are symbolic
  compile-time terms. Types used in declarations and arguments supplied to
  generic parameters must be compile-time terms.
* An **arbitrary term** is an unrestricted typed computation. It may depend on runtime
  inputs or effects and therefore cannot necessarily be used as a generic
  argument or type.

Every concrete value can be represented as a compile-time term, and every
compile-time term can be represented as an arbitrary term. The reverse operations
are checks: an arbitrary term is usable at compile time only if it belongs to the
compile-time language, and a compile-time term has a concrete value only
when evaluation determines that value uniquely.

The compile-time language includes concrete values; references to generic
parameters, constants, and aliases; generic specializations whose arguments are
compile-time terms; and calls or primitive operations that this reference or the
standard prelude explicitly designates as compile-time evaluable. This boundary
is distinct from the concrete-value boundary: generic code must be able to
represent symbolic terms involving its generic parameters without pretending
those terms are runtime computations or already-known constants. A compiler may
support additional forms only when their compile-time behavior is specified as
part of the language or its standard environment.

Definitional equality of compile-time terms is decided by normalizing them
through evaluation and then comparing their resulting structure. The normalizer
may reduce constants and substitutions without proving arbitrary algebraic
identities. Thus `3 + 1` can normalize to the same value as `4`, while `N + 1`
need not normalize to the same term as `1 + N` merely because addition is
commutative.

Types
-----

Through a mathematical lens, a type can be thought of as a set of values: a value is an *instance* of a type if it is a member of the corresponding set.

Types are themselves values, which means they also have types.
In order for this self-referential structure to remain logically sound, Lace
stratifies values by *meta-level* and provides a tower of *universe* types.

* **Meta-level 0** contains ordinary values---the `Int` value `5`, the `String`
  value `"hello"`, the `Bool` value `true`, and so on.
* **Meta-level 1** contains the types of ordinary values---what one would
  normally think of as "types," including `Int`, `String`, `Bool`,
  `Array<3, Int>`, and user-defined types.
* **Meta-level 2** contains types that classify meta-level-1 values, including
  `Type`, `Protocol`, and `Universe(1)`.

`Universe(N)` classifies values at meta-level *N* or lower, and its own type is
`Universe(N + 1)`. `Universe(N)` is specification notation for this indefinitely
extensible tower and has no Lace surface syntax. An implementation need only
materialize the finite prefix a program uses.

`Type` is the built-in type whose instances are ordinary types. It is a proper
subtype of `Universe(1)`, not another spelling for that universe. Consequently,
both `Int : Type` and `Int : Universe(1)` hold. The value `Type` is itself at
meta-level 2, and its most specific type is `Universe(2)`. This arrangement
avoids the inconsistent equation `Type : Type` while reserving room for other
built-in classifiers at the same meta-level.

`Protocol` is another built-in classifier at meta-level 2. Its instances are
fully applied protocol propositions: meta-level-1 types whose values are
conformance witnesses. `Protocol` is a proper subtype of `Universe(1)`, but it
is distinct from `Type`; a protocol proposition is therefore a type without
being an ordinary type. The `Protocol` term itself has `Universe(2)` as its most
specific type. `Protocol` is specification notation for a compiler-kernel
concept and has no Lace surface spelling.

### Terminology

Throughout this reference, the following conventions apply:

* **value** --- on its own, may refer to a value at any meta-level.
* **ordinary value** --- a meta-level-0 value (e.g., the `Int` `5`, the `String` `"hello"`).
* **type** --- on its own, may refer to any type (meta-level 1 or above).
* **ordinary type** --- a meta-level-1 value that is an instance of `Type` (e.g., `Int`, `String`, `Array<3, Float>`).
* **kind** --- a meta-level-2 type, including `Type` and `Protocol`.

Where the meaning is clear from context, the unqualified terms "value" and "type" may be used informally to mean "ordinary value" and "ordinary type," respectively.

> **Note**
>
> For the vast majority of Lace programs, the universe-level machinery is invisible.
> Programmers work with ordinary values (meta-level 0) and ordinary types (meta-level 1) without needing to think about levels.
> The universe tower matters primarily at the boundaries of the type system's expressiveness---for example, when writing highly generic code that needs to abstract over types themselves.

Fundamental Types
-----------------

Lace provides a set of built-in types for common data:

### Scalar Numeric Types

#### Scalar Integer Types

Lace provides fixed-width signed and unsigned integer types:

| Signed | Unsigned | Width |
|--------|----------|-------|
| `Int8` | `UInt8` | 8 bits |
| `Int16` | `UInt16` | 16 bits |
| `Int32` | `UInt32` | 32 bits |
| `Int64` | `UInt64` | 64 bits |
| `Int128` | `UInt128` | 128 bits |

In addition, two pairs of platform-dependent integer types are provided:

| Signed | Unsigned | Semantics |
|--------|----------|-----------|
| `Int` | `UInt` | The platform's default Lace integer type |
| `Size` | `USize` | A pointer-sized integer type |

`Int`, `UInt`, `Size`, and `USize` are distinct types, not platform-dependent aliases for a fixed-width type.
Their platform dependence is determined by the selected target's ordinary
Lace data layout and does not give them a C ABI. Ordinary Lace integer
and Boolean types have no implied foreign layout, even when a particular
target happens to represent one with the same number of bits as a C type. Use
the target-owned types specified under [Foreign
Interoperation](./foreign-interoperation.md#target-owned-c-and-posix-types) in
a foreign signature.

The initial audited `x86_64-unknown-linux-gnu` target gives `Int` a signed
64-bit representation with eight-byte alignment. The target description owns
that fact independently of its foreign-ABI descriptions. A compiler must not
derive it from a Rust host type, the C ABI, pointer layout, or a backend type.

The following containment relationships are guaranteed:

* `Int` can hold all values of `Int32`.
* `Size` can hold all values of `Int`.
* `Int64` can hold all values of `Size`.

Containment in the other direction is not guaranteed for the platform-dependent types.

The standard prelude defines a direct, lossless implicit conversion from
`Int32` to `Int`, reflecting the guaranteed containment above. This edge is an
operation, not a declaration that `Int32` is a true subtype of `Int`; applying
it produces an `Int` value. No implicit conversion in the reverse direction is
inferred. Other containment relationships likewise do not create conversion
edges unless the standard library declares them explicitly.

The default type for integer literals is `Int`.

The default policy intended for standard fixed-width and platform-integer
arithmetic is checked arithmetic. The currently specified executable contract
is narrower: it covers the exact standard-library function declaration
identities for `Int32` addition, subtraction, multiplication, division,
remainder, and less-than comparison, plus target-resolved `Int` addition,
subtraction, multiplication, and less-than comparison. Ordinary association and
overload resolution must first select one of those declarations:

```
infix func +(left: Int32, right: Int32) -> Int32
infix func -(left: Int32, right: Int32) -> Int32
infix func *(left: Int32, right: Int32) -> Int32
infix func /(left: Int32, right: Int32) -> Int32
infix func %(left: Int32, right: Int32) -> Int32
infix func <(left: Int32, right: Int32) -> Bool
infix func +(left: Int, right: Int) -> Int
infix func -(left: Int, right: Int) -> Int
infix func *(left: Int, right: Int) -> Int
infix func <(left: Int, right: Int) -> Bool
```

Spelling, operand type, or result type alone does not confer checked-intrinsic
semantics. A user overload named `+` has the contract expressed by that
function, not either standard addition contract. Broader checked arithmetic
for `Int`, behavior for the other fixed-width types, and other operations
remains intended but is not specified by this initial executable subset. The
four standard `Int` operations use the signed range determined by the selected
target's ordinary Lace integer width. Comparison cannot overflow.

When both multiplication declarations accept a product's operands, the
ordinary overload rules decide between them, and operand evidence comes first.
An `Int32` operand therefore selects the `Int32` declaration even where an
`Int` result is expected, and the standard conversion then widens its result.
An integer literal whose value both `Int32` and `Int` can represent
materializes equally well at either operand type, so for such literal-only
operands an expected result decides next. An expected `Int32` result eliminates
the `Int` declaration, because `Int` does not implicitly convert to `Int32`.
An expected `Int` result prefers the `Int` declaration, whose result needs no
conversion, over the `Int32` declaration, whose result the standard conversion
would have to widen. Only when no expected result distinguishes them does the
integer-literal default select the `Int` declaration. Whether a literal's value
fits the operand type of the selected declaration is the separate
representability check described below.

For example:

```
func scale(count: Int32) -> Int32
{
    let wide = 3 * 4           // Int: the literal default
    let total: Int = 3 * 4     // Int: the expected result
    let narrow: Int32 = 3 * 4  // Int32: the expected result
    let index: Int = count * 4 // Int32: the operand, despite the expected Int
    return count * narrow      // Int32: the operands
}
```

Of these initial declarations, only standard `Int32` addition is designated as
compile-time evaluable. In a context that requires a compile-time term, a
selected addition with concrete operands is evaluated in the mathematical range
of `Int32`. An out-of-range result is a compile-time error and never wraps. If
an operand remains symbolic, as in `N + 1` inside a generic declaration
parameterized by `N: Int32`, the selected addition remains a symbolic
compile-time term. Substitution that makes the operands concrete performs the
same checked evaluation and can diagnose overflow then. `Int32` subtraction,
multiplication, division, and remainder; both less-than comparisons; and the
three `Int` arithmetic operations remain runtime-only in this initial executable
subset.

For example:

```
func preserve<N: Int32>(value: Int32) -> Int32
{
    return value
}

func check_compile_time_arguments()
{
    let five = preserve<2 + 3>(5)
    let too_many = preserve<2147483647 + 1>(0) // error: checked addition overflows
    let bad_literal = preserve<2147483648>(0)  // error: literal is not Int32-representable
}
```

Compile-time source uses the same operator metadata, association, and ordinary
overload decision as runtime source. Only after the exact standard function
identity has been selected may compile-time evaluation use the corresponding
intrinsic operation. Representability of an integer literal is a separate
check: an out-of-range literal is diagnosed while materializing the literal as
`Int32`, before an enclosing arithmetic operation is evaluated.

At runtime, executing standard `Int32` addition, subtraction, or multiplication
traps when its mathematical result is outside the `Int32` range. Standard
`Int` addition, subtraction, and multiplication apply the same rule at the
selected target's ordinary Lace `Int` width. These operations never wrap, and
their implementations may not turn overflow into LLVM poison, undefined
behavior, or any other optimization assumption that erases the trap. An
expression in runtime context is not rejected merely because its operands look
constant or an optimizer can fold it; if execution reaches that operation, the
checked runtime behavior remains observable.

Standard division computes the signed mathematical quotient rounded toward
zero. Standard remainder satisfies
`dividend == (dividend / divisor) * divisor + (dividend % divisor)`, and a
nonzero remainder has the same sign as the dividend. Both operations trap when
the divisor is zero. Both also trap for the two's-complement overflow pair
formed by the minimum representable `Int32` and `-1`; remainder does not expose
the mathematical zero for that pair because its operation has the same
invalid-input contract as division.
Their implementations must guard these cases before executing a target
instruction for which they would be undefined or poison.

Whether an arithmetic trap is catchable is not yet specified. The selected
less-than declaration performs an ordinary signed mathematical comparison and
returns `Bool`; it cannot overflow.

```
func increment(value: Int32) -> Int32
{
    return value + 1 // traps at runtime when value is 2147483647
}
```

> **Deferred design**
>
> Explicit wrapping variants of integer arithmetic will be provided in a
> future revision. They will be different operations rather than alternate
> lowering selected by optimization or compilation context.

#### Arbitrary-Precision Integer Types

Lace defines two arbitrary-precision integer types:

* `BigInt` --- an arbitrary-precision signed integer, corresponding to the mathematical integers (Z).
* `BigUInt` --- an arbitrary-precision unsigned integer, corresponding to the natural numbers including zero (N).

> **Note**
>
> `BigInt` and `BigUInt` make arbitrary-precision arithmetic a first-class part
> of the intended type system rather than an afterthought.

#### Scalar Floating-Point Types

Lace provides three scalar floating-point types corresponding to IEEE 754 formats:

| Type | Alias | IEEE 754 format |
|------|-------|-----------------|
| `Float16` | `Half` | `binary16` |
| `Float32` | `Float` | `binary32` |
| `Float64` | `Double` | `binary64` |

The aliases `Half`, `Float`, and `Double` are the conventional names.
`Float` (i.e., `Float32`) is the general-purpose floating-point type.
Programmers are encouraged to use `Float` unless they have a specific reason to choose a different precision.

The default type for floating-point literals is `Float`.

There is no notion of a platform's "default" floating-point type; the default is always `Float` regardless of target.

`Float16` may not be fully supported in hardware on all targets.
On platforms without native `Float16` support, operations may be emulated in software.
It is also possible that operations on a given floating-point type may be carried out internally at a higher intermediate precision and then rounded to the result type.

> **Deferred design**
>
> Lace will eventually need mechanisms to control floating-point optimization behavior---such as permitting reassociation, forming fused multiply-adds, controlling intermediate precision, and handling denormalized values.
> These controls are deferred until a numerical computing expert can inform the design.

### Bool

The type `Bool` has exactly two values: `true` and `false`.

### Character and Code-Point Types

Lace provides a family of types for working with individual characters and code points at varying levels of abstraction:

| Type | Represents |
|------|------------|
| `Character` | A single Unicode extended grapheme cluster---what a person would typically identify as one visible symbol. A `Character` may be composed of multiple Unicode scalar values. |
| `Unicode.CodePoint` | Any Unicode code point (U+0000 through U+10FFFF). |
| `Unicode.Scalar` | A Unicode scalar value---any code point that is *not* a surrogate code point (i.e., excluding U+D800 through U+DFFF). |
| `ASCII.Character` | Any ASCII code point (U+0000 through U+007F). |

All four types can be used as the type of a character literal expression.
The compiler verifies at compile time that the text within the literal satisfies the constraints of the target type (e.g., a character literal assigned to `ASCII.Character` must contain only an ASCII code point).

The following implicit conversions are available, reflecting that each narrower representation is a strict subset of the wider ones:

* `ASCII.Character` is convertible without loss to `Unicode.Scalar`, `Unicode.CodePoint`, or `Character`.
* `Unicode.Scalar` is convertible without loss to `Unicode.CodePoint` or `Character`.

No implicit conversion exists in the other direction; narrowing conversions must be explicit.

Lace also provides code-unit types for working with text at the level of specific binary encodings:

| Type | Represents |
|------|------------|
| `UTF8.CodeUnit` | A single UTF-8 code unit; definitionally the same type as `Byte`. |
| `UTF16.CodeUnit` | A single UTF-16 code unit. |
| `UTF32.CodeUnit` | A single UTF-32 code unit. |

Code-unit types are intended for low-level encoding and decoding operations.
They should not be confused with code points or characters: a single code point or character may require multiple code units in a given encoding, and a raw code unit does not necessarily correspond to a meaningful textual element on its own.

### The `Byte` Type

`Byte` is Lace's ordinary target-independent octet type. It has exactly 256
values, identified numerically with the integers from 0 through 255. It is a
copyable data type, but this numeric identification does not by itself provide
arithmetic, ordering, signedness, an address, or a C object representation.
The bare name denotes the exact declaration `Core.Byte`; a same-spelled user
declaration is unrelated.

`UTF8.CodeUnit` is a transparent namespace alias for this same identity rather
than a second nominal scalar. The alias records that UTF-8 is a sequence of
octets; it does not claim that an arbitrary `Byte`, or an arbitrary sequence of
bytes, is valid UTF-8.

Integer literals may materialize `Byte` values when an expected `Byte` context
is present and the literal lies in the closed range 0 through 255. That
contextual literal rule is not an implicit conversion from `Int`. Ordinary
integer values cross the boundary only through the explicit checked operations
described under [Explicit Integer Boundary
Operations](#explicit-integer-boundary-operations). In particular, `Byte` does not
borrow the identity or ABI of `C.Int`, `C.Size`, or any other target-owned
carrier.

### The `String` Type

The type `String` represents a sequence of `Character` values (Unicode extended grapheme clusters).
Strings are value types: mutating a copy of a string does not affect the original.

Because `String` is defined in terms of grapheme clusters, it does not always obey the properties one might expect of a simple sequence type.
In particular, concatenating a string of *N* characters with a string of *M* characters may produce a string of fewer than *N + M* characters, because Unicode scalar values at the boundary of the two strings may merge into a single extended grapheme cluster in the result.

Equality comparison on `String` values (and on `Character` values) is performed as if both operands are first converted to a Unicode normal form, so that precomposed characters and equivalent combining sequences compare as equal.

> **Open design question**
>
> The exact Unicode normalization form used for comparison (NFC, NFD, etc.) needs to be specified.

> **Deferred design**
>
> `String` will need to provide APIs for accessing its content as a sequence of `Unicode.Scalar` values and as the underlying `UTF8.CodeUnit` storage (and potentially other encoding views).
> The detailed design of these APIs is beyond the scope of the first version of Lace.

The initial executable subset admits immutable `String` values produced from
plain, non-interpolated single-line literals. Their implementation may use
static UTF-8 storage, but that is not part of the value's source identity.
`String` itself is a copyable type in this subset; copyability is not
conditioned on how an individual value happens to be backed. Copying, passing,
or returning a value preserves ordinary value semantics; an implementation may
pool equal storage without exposing address identity.
No capacity, ownership header, stable address, or trailing null code unit is
observable.

This subset exposes only the following exact Core-owned observations. The code
block qualifies each operation to show ownership; its declaration inside
`Core` uses the ordinary unqualified function name.

```
func Core.utf8_code_unit_count(of text: String) -> Int
func Core.utf8_code_unit(of text: String, at index: Int) -> Byte
```

The corresponding calls are `Core.utf8_code_unit_count(of: text)` and
`Core.utf8_code_unit(of: text, at: index)`. Both accept the copyable `String`
by value and have no mutation, address, iterator, or C-string semantics. The
single-unit operation requires `0 <= index <
Core.utf8_code_unit_count(of: text)`. A statically inevitable violation is a
compile-time error; a dynamic violation traps before observing storage. A
successful observation returns the exact canonical UTF-8 byte at that index.

The subset also admits the call-scoped read-only foreign region described
under [Bounded Foreign Byte
Regions](./foreign-interoperation.md#bounded-foreign-byte-regions). Byte
observation preserves the decoded scalar sequence exactly: it performs no
Unicode normalization. `String` equality remains the normalization-aware
operation specified above and is not part of the initial executable subset.
Character or scalar iteration, mutation, concatenation, interpolation,
run-time construction, C-string conversion, hashing, and general encoding
conversion remain unavailable until their full contracts are implemented.

Tuple Types
-----------

A tuple type groups a fixed number of values of potentially different types into a single compound value.
Lace has one canonical structural tuple family, keyed by the ordered sequence of
its element types. The parenthesized syntax `(A, B, C)` and the named spelling
`Tuple<A, B, C>` denote the same canonical type.

`Tuple` is not an ordinary variadic generic. It resolves to one authenticated,
source-backed declaration whose variable-arity representation role is owned by
the compiler. Recognizing that declaration by identity rather than spelling
prevents a user declaration named `Tuple` from acquiring this privilege. The
tuple facility does not imply general generic packs or user-definable variadic
types.

```
let pair: (Int, String) = (42, "answer")
let same: Tuple<Int, String> = pair        // equivalent type
```

Tuple elements are accessed by positional index using dot syntax:

```
let x = pair.0    // 42
let y = pair.1    // "answer"
```

Tuples do not support named labels on their elements.
All elements are identified by index alone.

A two-or-more-element comma-separated list inside parentheses forms a tuple
and may carry the ordinary optional trailing comma.
A single expression in parentheses is a parenthesized expression, not a one-element tuple.
The authenticated `Tuple` construction operation accepts every arity.
`Tuple()` constructs the same Unit value as `()`, while `Tuple(a, b, ...)`
constructs the same structural tuple value as `(a, b, ...)`. Parenthesized
syntax is preferred except for `Tuple(value)`, where the named operation is
required to express a one-element tuple.

Tuple construction evaluates every element initializer exactly once, from left
to right. A tuple value exists only after every initializer continues normally.
Copying a tuple recursively copies each copyable element and gives the
destination independent value semantics. Neither the logical element order nor
the canonical structural identity promises physical offsets, padding, a stable
Lace calling convention, or a C aggregate ABI.

The Python-style trailing-comma syntax for one-element tuples (e.g., `(a,)`) is
not supported and is diagnosed as an error because it is ambiguous with Lace's
general support for trailing commas in argument and element lists.

### Unit

In type position, `Unit`, the empty tuple type `()`, and `Tuple<>` are definitionally equal spellings of exactly the same type.
In expression position, `()` is that type's unique value.
These spellings cannot distinguish overload signatures, generic specialization keys, implicit conversions, or ABI identities.
An implementation may use any internal representation, but the representation cannot make these distinctions observable by Lace code or linked code.

`Unit` is the implicit result type of ordinary functions that do not declare a result type.
A function whose result type is definitionally equal to `Unit` may fall through to its closing brace, which implicitly returns `()`.
See [Function Completion](./statements.md#function-completion) for the return and reachability rules.

Direct native lowering may erase the unique Unit payload without erasing the
language value: Unit results lower to `void`, and direct Unit parameters and
operands occupy no machine-value slot. Stored Unit instead requires a legal
non-`void`, zero-sized representation. A pointer or reference to a Unit place
remains semantically meaningful even when a load or store performs no payload
work; its physical representation and zero-sized-place address identity remain
memory-model questions. The C boundary applies the more specific [Unit and C
`void`](./foreign-interoperation.md#unit-and-c-void) rules.

```
func empty_tuple_fallthrough() -> Tuple<>
{
}

func empty_tuple_value() -> ()
{
    let value: Tuple<> = ()
    return value
}
```

Collection Types
----------------

### Array

`Array<N, T>` is an ordered collection of `N` elements of type `T`, where `N` is a non-negative integer and `T` is the element type.
Arrays are value types.

`Array` is the exact structural family declared by the compiler-distributed
Core component as `core(array_type) type Array<N: Int, T>;`. The claim has
authority only after the compiler authenticates both its role and Core
provenance. Automatic Core policy makes that exact declaration available as
both `Array` and `Core.Array`; these spellings do not create distinct families.
A user declaration named `Array` is unrelated and cannot impersonate the
structural family.

```
let rgb: Array<3, Float> = [0.2, 0.5, 0.8]
let matrix: Array<3, Array<3, Float>> = [[1,0,0], [0,1,0], [0,0,1]]
```

The count `N` is a compile-time value of type `Int`, must be nonnegative, and is
part of the type: `Array<3, Float>` and `Array<4, Float>` are distinct types.
When `N` is a rigid `Int` parameter, it remains symbolic until substitution;
any substitution that makes it concrete performs the same non-negativity
check. `T` must denote a runtime data type. Canonical equality follows the
normalized ordered pair `(N, T)`, and canonical diagnostics always present the
family as `Core.Array<N, T>`.
The array's `count` is an `Int` value equal to `N`.

When an array literal appears in a context without a specific element-count
constraint, its element count is inferred from the literal. For a non-empty
literal, the element type may likewise be inferred from the elements when no
expected element type is available. An empty literal still determines that its
count is zero, but it has no element from which to infer an element type and
therefore requires that type from context:

```
let pair = [10, 20]          // Array<2, Int>
let empty: Array<0, Int> = []
let missing = []             // error: no expected element type
```

When a fixed-count type is expected, the literal count must equal that count.
Every element initializer and its required conversion evaluates exactly once,
from left to right. An array value exists only after all initializers continue
normally.

Copying an array recursively copies its copyable elements. Later mutation
through one copy cannot affect another, although an implementation may use
copy-on-write or another sharing strategy to preserve that behavior.

Ordinary indexing projects an element value or place and performs a bounds
check. A dynamically out-of-range index traps or panics; it does not return an
optional or `Result`, and it is not undefined behavior. If the compiler proves
that an indexing expression must be out of range whenever execution reaches
it, the program is statically invalid. A separately named fallible operation
may be added in the future without changing ordinary indexing.

The element places of an Array are pairwise logically disjoint: projections
with unequal indices designate non-overlapping storage locations. This remains
true for `Array<N, Unit>`, but it does not require zero-sized elements to have
distinct storage identities, bytes, addresses, or memory locations. Unequal
Unit elements may have the same address and zero-extent physical realization;
their logical disjointness comes from the Array contract rather than address
inequality. When realized as memory, an empty byte-offset set permits that same
location and address to remain non-overlapping, including with itself.

The physical array representation may be inline, indirect, shared, or selected
from `N` and `T`. None of those choices is observable as pointer decay, a
stable element address, a C array or aggregate ABI, or permission to expose
Lace-owned storage to foreign code. The logical disjointness rule grants no
additional pointer, address, layout, or calling-convention guarantee.

#### Unknown-Count Arrays

`Array<_, T>` and `Array [] T` are reserved as the intended unknown-count
surface of the same broad array abstraction. Their exact semantics are not yet
specified. In particular, Lace has not selected the rules for existential
packaging and opening, count-changing repackaging, multidimensional unknown
counts, storage, allocation, or operations such as `append`.

Until those rules are specified, unknown-count forms are not valid ordinary
array types. Code should use a fixed `Array<N, T>` or another collection whose
contract is already defined.

> **Note**
>
> The generic arguments are ordered `<N, T>` rather than `<T, N>` for two reasons: consistency with `Dictionary<K, V>` and function types (domain before codomain), and improved readability for nested arrays (`Array<3, Array<5, Float>>` reads more naturally than the alternative ordering).

### Bracket Syntax for Arrays

In addition to the generic spelling `Array<N, T>`, Lace provides a bracket syntax that is more compact and scales naturally to multi-dimensional arrays:

| Syntax | Meaning |
|--------|---------|
| `Array [N] T` | Fixed-length array of `N` elements of type `T`. Equivalent to `Array<N, T>`. |
| `Array [N][M] T` | 2D fixed-length array. Sugar for `Array [N] (Array [M] T)` (equivalently, `Array<N, Array<M, T>>`). Dimension order matches indexing order: `a[i][j]` indexes with `i` along `N` and `j` along `M`. |
| `Array [] T` | Reserved unknown-count spelling; semantics deferred. |
| `Array [][] T` | Reserved multidimensional unknown-count spelling; semantics deferred. |

```
let rgb: Array [3] Float = [0.2, 0.5, 0.8]
let identity: Array [3][3] Float = [[1,0,0], [0,1,0], [0,0,1]]
```

`Array` acts as a semi-keyword (like `Func`), triggering special parsing behavior.
Even `Array[...]` (without a space) triggers the type syntax parser, not subscript.
The space between `Array` and `[` is a formatting convention enforced by the auto-formatter, not a semantic requirement.
If a user writes `Array[Int]` (Python-style), the compiler produces a tailored diagnostic.

The `ContainerType [dims] ElementType` pattern is reserved for future array-like types (tensors, matrices, vectors), motivated by the longer-term goal of making Lace a strong language for GPU and tensor computations.

> **Evaluation concern**
>
> Lace intentionally provides a single array type rather than separate types for fixed-count arrays, dynamic arrays, slices, vectors, matrices, or tensors.
> Whether this unified approach proves tractable for all use cases---particularly for numerical and tensor computing---remains to be seen.
> The bracket syntax is designed to scale to multi-dimensional use cases, and future array-like types may adopt the same `ContainerType [dims] ElementType` pattern.

**Terminology.** When referring to the number of elements in an array (or any other collection), Lace documentation and APIs use the term *element count* or simply *count*.
The term *length* is acceptable where it reads more naturally.
The term *size* is reserved for measurements in bytes or other explicitly stated units, and is never used to mean element count.

### Dictionary

`Dictionary<K, V>` is a collection of key-value pairs, where keys are of type `K` and values are of type `V`.
`K` must conform to the `Hashable` interface.
Dictionaries are value types.

```
let scores: Dictionary<String, Int> = ["Alice": 95, "Bob": 87]
```

Two dictionaries are equal if they contain the same set of key-value pairs, regardless of insertion order.
However, iteration over a particular `Dictionary` variable is guaranteed to enumerate its entries in a deterministic order that reflects the order in which keys were inserted.

> **Deferred design**
>
> If a use case demands the extra performance that nondeterministic iteration order can provide, a dedicated type (e.g., `UnorderedDictionary`) may be added in the future.

### Set

`Set<T>` is a collection of unique elements of type `T`.
`T` must conform to the `Hashable` interface.
Sets are value types.

```
let tags: Set<String> = ["urgent", "bug", "frontend"]
```

Sets support the following operators for combining sets:

| Operator | Meaning |
|----------|---------|
| `a & b` | Intersection --- elements present in both `a` and `b` |
| `a \| b` | Union --- elements present in `a`, `b`, or both |
| `a - b` | Difference --- elements present in `a` but not in `b` |

Two sets are equal if they contain the same elements, regardless of insertion order.
However, iteration over a particular `Set` variable is guaranteed to enumerate its elements in a deterministic order that reflects the order in which elements were inserted.

> **Deferred design**
>
> If a use case demands the extra performance that nondeterministic iteration order can provide, a dedicated type (e.g., `UnorderedSet`) may be added in the future.

> **Open design question**
>
> The literal syntax for sets (if it differs from arrays) is still being determined.

> **Open design question**
>
> The rules for hashing of the standard floating-point types require careful design, because IEEE 754 not-a-number (NaN) values violate the reflexivity property of equality (`NaN != NaN`), which most `Hashable` contracts assume.
> Until a rule is selected, this reference does not specify that floating-point
> types conform to `Hashable`.
> Options include a wrapper type that defines a specific NaN-handling policy, a separate `HashableFloat` interface, or canonicalizing NaN values during hashing.

Optional Types
--------------

An optional type `T?` represents a value that is either present (of type `T`) or absent (`null`).

```
var name: String? = "Alice"
name = null
```

Optionals are the standard way to represent the absence of a value in Lace.
Conceptually, `Optional<T>` is an untagged union equivalent to `T | Null`---a value is either of type `T` or it is the unique value `null` of type `Null`.
This is a deliberate design choice: because optionals are not a tagged algebraic data type, the compiler can refine type information through conditions like `if x is not null`, narrowing the type of `x` in subsequent code.

Lace does not support arbitrary untagged union types.
The `T | Null` model is a specific, built-in case that applies only to optional
types.
The `T?` syntax remains the standard shorthand for `Optional<T>`.

Unwrapping an optional can be done with `if let`, `guard let`, pattern matching in a `match`, or a condition such as `x is not null`.

Uninhabited Types
-----------------

An *uninhabited type* is a type with no instances---it corresponds to the empty set.
A type is uninhabited if there is no way to construct a value of that type.

Examples of uninhabited types:

* An `enum` type with no `case`s.
* A `struct` or `record` type where the type of any field is uninhabited.
* An enum specialization for which every case payload is uninhabited.

An enum case with an uninhabited payload cannot occur. Exhaustiveness checking
therefore ignores that alternative, and an enum with no inhabited cases is
itself uninhabited. A `match` over any statically uninhabited scrutinee may have
no arms and is still exhaustive.

Evaluation of an expression whose source type is statically known to be uninhabited cannot produce a value or continue normally.
Such an expression is implicitly convertible to every other type because the conversion can never execute at runtime.
Contextual checking may consequently assign the enclosing expression the type required by its destination, but that conversion does not manufacture a value or restore a normal continuation.
The checked semantics preserve the noncontinuation of the uninhabited source so that enclosing statements and control-flow joins account for it.

Lace provides a canonical uninhabited type called `Never`.
The name reflects its primary use case: a function with result type `Never` is one that never returns a value to its caller.
Such a function must not fall through to its closing brace.
It may explicitly transfer control by executing a valid `raise` statement, terminate abruptly by panicking, or diverge through nontermination such as an infinite loop or recursion.
The term **diverge** refers specifically to nontermination, not to every way that evaluation can fail to continue normally.
Reaching the closing brace is an error because there is no `Never` value that could be returned implicitly.

Calling a function whose result type is `Never` produces an expression with source type `Never`.
Evaluating such an expression need not transfer control to any destination: for example, the called function may instead run forever.
The universal conversion from an uninhabited source allows noncontinuing expressions to appear in any context without a type mismatch:

```
func stop() -> Never
{
    return stop()
}

let value: Int = stop()
```

The special effect normalization involving `Never` does not extend to every
user-defined uninhabited type. Such a type remains distinct from `Never`.

Function Types
--------------

A function type describes the signature of a callable value.
The general form is:

```
Func (parameters) effects -> ResultType
```

where `Func` is a required keyword, *parameters* is a comma-separated list, *effects* is zero or more effect clauses, and *ResultType* is the type of the value the function returns.

The `Func` keyword makes function types immediately distinguishable from parenthesized or tuple types.
Without it, an expression like `(Int, Int)` would be ambiguous between a tuple type and the parameter list of a function type.
The space between `Func` and the parameter list is required, to avoid visually grouping `Func(...)` as if it were a constructor call.

### Parameters in Function Types

Each parameter in a function type may include:

* An optional **external label**, written before the type (e.g., `to: String`).
* An optional **passing mode**, using the same keywords as function declarations (`borrow`, `inout`, `out`, `consume`, `ref`, etc.).

```
Func (Int, Int) -> Int
Func (from: String, to: String) -> Bool
Func (a: inout Int, b: inout Int) -> Unit
Func (in: Int32, true: Bool, and: Bool) -> Unit
```

The direct `inout` subset gives `inout` precise meaning in a function-type parameter and keeps value passing implicit:

```
Func (Int32) -> Unit
Func (inout Int32) -> Unit
Func (value: inout Int32) -> Unit
```

The first two types are distinct.
Passing mode is part of each parameter slot's canonical identity, alongside its optional external label and data type.
The third type adds the external label `value`; it does not introduce an internal parameter name.
The default value mode has no explicit source keyword.

Function types contain external labels but never internal parameter names. This
makes the declaration-to-type correspondence intentionally asymmetric:

```
func add(left: Int32, right: Int32) -> Int32 { ... }
// `add` has type `Func (Int32, Int32) -> Int32`

func move(from source: Point, to destination: Point) { ... }
// `move` has type `Func (from: Point, to: Point) -> Unit`
```

The one-name declaration form supplies an internal name and no label, so
`left` and `right` disappear from `add`'s function type. The two-name form
supplies an external label followed by an internal name, so `from` and `to`
remain while `source` and `destination` disappear. Conversely, `x: Int` in a
function type can only mean an externally labeled slot; there is no syntax for
an internal name there.

As in declarations and calls, a function-type label may be any
[identifier-shaped
word](./lexical-syntax.md#identifier-shaped-words-in-label-positions) except
exactly `_`. Label position is recognized before a spelling's keyword,
literal, word-operator, or semi-keyword meaning. Thus `in`, `true`, and `and`
are labels in the example above. `_`, symbolic operators, and punctuation
cannot be function-type labels.

All present external labels in one function type must be unique. Unlabeled
slots do not violate this rule, because absence of a label is not a shared
label:

```
Func (to: Point, to: Point) -> Unit // error: duplicate external label `to`
Func (Point, Point) -> Unit         // valid: two unlabeled slots
```

The ordered sequence of absent or present external labels is part of function
type identity. A labeled slot is distinct from an unlabeled slot, and two
differently labeled slots are distinct even when their parameter types are
definitionally identical. For example, all three of these types are distinct:

```
Func (Int32) -> Unit
Func (left: Int32) -> Unit
Func (right: Int32) -> Unit
```

There is no implicit label erasure, insertion, or replacement that makes these
types equivalent. Internal names, source spans, annotation spelling, and
default expressions are absent from function types and therefore cannot affect
their identity.

### Result Types

The result type appears after `->`.
The `-> ResultType` clause is required; it cannot be omitted even when the result type is `Unit`.

The result type may be a reference or borrow type when the function yields a reference to storage rather than returning a value by copy.
This arises most commonly with `property` and `subscript` accessor functions:

```
Func (this: Array<4, Int>, index: Int) -> borrow Int
```

### Effect Clauses

Between the parameter list and `->`, a function type may include zero or more *effect clauses* that describe the type-system-relevant effects the function may have:

| Clause | Meaning |
|--------|---------|
| `raises X` | The function may raise errors of type `X`. `Func (X) -> Y` is the canonical shorthand for, and is definitionally equal to, `Func (X) raises Never -> Y`. |
| `async` | The function may suspend execution (i.e., it may `await` internally). |
| `accessor` | The function is a coroutine that `yield`s exactly once, as used by `property` and `subscript` accessors. |
| `unsafe` | Calling the function requires an explicit `unsafe` expression that accepts its documented safety obligations. |

```
Func (String) raises IOError -> Data
Func (URL) async raises NetworkError -> Response
Func () async -> Unit
Func (C.RawPtr) unsafe -> Unit
```

A function type without any effect clauses describes a function that is
synchronous, cannot raise, and does not require unsafe authorization merely to
call it. See [Unsafe Callable Contracts And
Calls](./foreign-interoperation.md#unsafe-callable-contracts-and-calls) for the
initial unsafe effect.

The no-`raises` normalization is specific to the canonical `Never` type. It
does not make `raises SomeOtherUninhabitedType` equivalent to no `raises`
clause. Nor does it make `Func (X) raises E -> Y` equivalent to
`Func (X) -> Result<Y, E>`; a future explicit adapter between those signatures
would be an operation, even if an implementation can eventually make it cheap.

> **Open design question**
>
> The `accessor` effect is documented as a modifier *before* `func` in function declarations (`accessor func`), but consistency argues for all effects to appear in a single position in both declarations and types.
> The exact resolution of this syntactic tension is still being worked out.

> **Deferred design**
>
> [Automatic Differentiation](./autodiff.md) describes a planned differentiability annotation that may eventually appear as an effect clause or type-level property on function types.

### Examples

```
Func (Int, Int) -> Int                                // simple pure function
Func (from: String, to: String) -> Bool               // labeled parameters
Func (a: inout Int, b: inout Int) -> Unit             // mutable-borrow parameters
Func (String) raises IOError -> Data                  // may raise
Func (URL) async raises NetworkError -> Response      // async, may raise
```

Functions may be assigned to variables, passed as arguments, and returned from other functions.

User-Defined Types
------------------

### Struct Types

A `struct` declaration introduces a nominal value type with named fields.
The declaration, rather than the sequence of field names and types, determines
type identity. Struct types support member access but do not support subtyping
or inheritance:

```
struct Point
{
    let x: Int32
    let y: Int32
}

struct Size
{
    let x: Int32
    let y: Int32
}

func reject_structural_substitution()
{
    let point: Point = Point(x: 1, y: 2)
    let size: Size = point // error: `Point` and `Size` are distinct nominal types
}
```

A struct body contains only field declarations. Functions and other
declarations associated with the type are placed in `implement` blocks, which
populate the type's namespace. See [Struct
Declarations](./declarations.md#struct-declarations).

#### By-Value Containment

An aggregate may store another aggregate by value. Containment uses nominal or
structural type identity after compile-time arguments are substituted and may
refer forward to a declaration that appears later in the same scope. After
aliases are resolved, every required finite by-value layout must be acyclic. A
direct, mutual, generic-specialization, or alias-exposed cycle would require a
value to contain itself at unbounded depth and is therefore invalid. The
initial rule is intentionally conservative even where a zero-count or
uninhabited component might permit a more refined analysis. See [Forward
Containment and Layout
Cycles](./declarations.md#forward-containment-and-layout-cycles).

#### Struct Value Semantics

Structs have value semantics. When an ownership operation copies a struct
value, the destination receives logically independent storage for every field;
later mutation through one copy cannot change the other:

```
struct Counter
{
    var value: Int32
}

func demonstrate_copy_independence() -> Int32
{
    let original = Counter(value: 1)
    var copied = original
    copied.value = 2

    return original.value * 10 + copied.value // returns 12
}
```

The initial executable *copyable-type closure* contains `Unit`, `Bool`, `Byte`,
`Int`, `Int32`, `String`, the
authenticated target-integer carriers `C.Int`, `C.Size`, and `POSIX.SSize`, the
opaque C pointer carriers `C.RawPtr` and every admitted `C.Ptr<T>`, every
nonempty structural tuple whose elements all recursively belong to that
closure, every fixed array whose count is zero or whose element recursively
belongs to that closure, and every struct whose fields all recursively belong
to that closure. The empty tuple is `Unit`. A zero-count array is an empty
product and requires no copyability evidence for its element type. Pointer
copyability is independent of `T`: copying an opaque pointer duplicates only
the carrier value, not the foreign object it designates, and grants no
ownership, lifetime, aliasing, nullability, or access guarantee.

When a value-required local initializer, assignment right-hand side, ordinary
by-value argument, or by-value return uses a readable place containing one of
these types, that context copies the value and leaves the source place
initialized and usable. Thus `var copied = original` in the example performs a
copy rather than invalidating `original`.

A place read remains ownership-neutral by itself: the consuming context makes
the copy decision. Types outside the initial copyable closure remain subject to
the general ownership and parameter-passing rules, which decide whether a use
copies, moves, or borrows. A future pointer- or handle-like data field is
itself copied according to that data type's semantics; struct value semantics
do not imply a recursive deep copy of storage reached through the pointer or
handle.

The language-level rule applies recursively to all aggregate forms. A tuple or
array is copyable when all of its elements are copyable; a struct
specialization is copyable when all of its fields are copyable; and an enum
specialization, including an ordinary `Result`, is copyable when every
inhabited case payload is copyable. Copying duplicates the aggregate's logical
values, not storage reached through a pointer or handle.

#### Struct Layout

Field declaration order determines stable logical field ordinals. Those
ordinals govern memberwise parameter order and argument evaluation order. A
member projection denotes an owner-qualified field identity rather than a name
or physical offset. Neither identity nor ordinal promises physical byte
offsets, padding, alignment, a stable Lace ABI, or compatibility with a C
struct. An implementation may choose any physical aggregate layout and
pass/return convention that preserves the language's nominal identity, field
behavior, and value semantics.

#### Current Executable Struct Closure

Native specialization planning admits a reachable closed struct application
only when every stored field belongs to the recursive runtime closure generated
by `Unit`, `Bool`, `Int`, `Int32`, the authenticated target integers and opaque C
pointer carriers listed above, nonempty structural tuples whose elements all
belong to the closure, and finite closed struct applications whose fields all
belong to the closure. Equal applications share one planned instance; distinct
applications of the same generic template remain distinct. By-value
containment must not re-enter an active source template, even when substitution
changes its arguments at each step. Opaque pointer pointees do not contribute a
containment edge.

This is a prototype capability boundary, not the definition of a valid Lace
struct or data type. In particular, storing those carriers or tuples in a Lace
struct does not give that struct a C aggregate layout. Unused generic templates
do not require a native layout. Every planned closed application materializes
one type-specialized nominal definition, seals as one distinct monomorphic
definition with owner-qualified fields, and receives its own internal LLVM
aggregate type. Construction, projection, update, parameter passage, and return
select that exact instance. Distinct applications retain distinct nominal,
monomorphic, and internal LLVM type identities even when their physical shapes
and layouts coincide; none of those internal identities or layouts creates a
stable Lace or C aggregate ABI.

For example, `Never` remains a valid data type and may make a struct
uninhabited, but it is outside this executable closure. A valid logical field
type retained by generic LIR but outside the native subset is diagnosed when a
reachable closed generic application requests that field layout, at the source
field annotation. Unsupported concrete non-generic fields continue to be
diagnosed before generic-LIR publication. Neither case is an invalid field
annotation.

### Enum Types

An `enum` declaration introduces one nominal closed-sum type for each generic
specialization. Its cases form a stable closed inventory of tags and
construction operations. Cases are not record subtypes, refinement types, or
separately nameable data types. Constructing any case produces a value of the
owning enum specialization.

A payload-bearing case associates its tag with an ordered product of payload
values. The active tag determines which product is present. Payload labels
control construction syntax but create neither fields nor distinct payload
types. The tag encoding, payload layout, padding, and calling convention are
implementation details and do not establish a stable Lace or C ABI.

Enum types support inhabitation-aware pattern matching via `match` and obey the
recursive value-copy rule above. A future design may explore reducing enums and
records to more general shared machinery, but that direction does not change
the current single-nominal-sum semantics.

An enum body contains only `case` declarations; functions and other declarations associated with the type are placed in `implement` blocks.
See [Declarations](./declarations.md#enum-declarations).

### Result Types

`Core.Result<Value, Error>` is an ordinary generic nominal enum with two
positional cases: `Success(Value)` and `Failure(Error)`. It represents an
explicit success-or-error value; it is not hidden compiler control flow and
does not require `raise`, `try`, or `catch`. An environment profile may import
the `Core` namespace automatically without importing `Result` as an unqualified
name. Construction consequently uses the ordinary qualified forms
`Core.Result<Value, Error>.Success(value)` and
`Core.Result<Value, Error>.Failure(error)` unless source explicitly brings the
declaration into scope through another supported import mechanism.

`Core.Result<T, Never>` remains nominally distinct from `T`. There is no
definitional equality or general implicit conversion between them. An
implementation may eventually give them the same internal layout or calling
convention because the error alternative is uninhabited, but Lace currently
promises neither that optimization nor a source-visible layout or stable ABI.
Likewise, a future explicit adapter between raising and result-returning
functions does not make their function types equivalent.

### Record Types

A `record` declaration introduces a nominal value type that supports hierarchical subtyping.
Records may be `abstract` (serving as base types that cannot be instantiated directly) or concrete.
Unlike class-based inheritance in other languages, record hierarchies preserve value semantics and do not involve virtual dispatch.
A record body contains only field declarations; functions and other declarations associated with the type are placed in `implement` blocks.
See [Declarations](./declarations.md#record-declarations).

For details on how type namespaces work---including lookup rules and `implement` blocks---see [Types as Namespaces](./declarations.md#types-as-namespaces).

Interfaces
----------

An `interface` declaration defines a set of callable requirements that types
may conform to. The currently specified interface body contains bodyless
function requirements; associated-type requirements and default requirement
bodies are deferred.
A type conforms to an interface through an explicit `implement` declaration.
All declarations inside an `implement` block---whether a plain implementation or a conformance implementation---are visible for lookup on the type (see [Implementation Declarations](./declarations.md#implementation-declarations)).

The semantic model distinguishes five related concepts:

* A **surface interface constructor** is the compile-time generic value named by
  an interface declaration `I<P...>`. Applying its written arguments produces
  an **interface specialization** `I<A...>` that still awaits the conforming
  subject. Even an interface with no written parameters, such as `Printable`,
  denotes this subject-awaiting form in source.
* An **internal protocol constructor** is the general constructor obtained by
  adding a synthesized leading `This: Type` parameter to the interface's
  written telescope: schematically, `protocol I<This: Type, P...>`. The name
  `This` is reserved by an interface declaration and is available in its
  generic annotations, constraints, and requirements. Lace does not currently
  expose a surface `protocol` declaration form.
* A **protocol proposition** is the fully applied result `I<T, A...>` after the
  conforming subject `T` has been supplied. It is a type classified by the
  kernel-only `Protocol` classifier, not an ordinary type classified by `Type`.
* A **conformance template** is introduced by an unnamed conformance `implement` declaration.
  It is checked once, parametrically, and maps every specialized interface requirement to its exact satisfying declaration.
  A generic template describes a family of possible conformances rather than a single witness value.
* A **conformance witness** is a value of a protocol proposition.
  It identifies a selected application of a conformance template, including the substitutions and the distinct satisfying declaration chosen for each specialized requirement.

A constructor or subject-awaiting specialization is a compile-time generic
value, not a type. Its precise type is a dependent generic-arrow type. A
compiler whose checked term representation cannot yet express that arrow may
conservatively classify the term with `Universe(1)`, but must not thereby treat
the term as a type or as a protocol proposition.

The proposition `I<T, A...>` holds exactly when semantic checking obtains a
conformance witness whose type is that proposition. This conformance judgment
is separate from type identity, true subtyping, and implicit convertibility.
In particular, conforming to an interface does not make `T` a subtype of either
the interface specialization or its protocol proposition.

The constraint syntax `T: Printable` first resolves `Printable` as a surface
interface constructor, forms the subject-awaiting specialization, and supplies
`T` to obtain the proposition whose witness is required. Generic interface
arguments work the same way: `T: Collection<Element>` requires a witness of the
fully applied proposition represented schematically as
`Collection<T, Element>`.

An unnamed `implement Printable for Point` declaration introduces a conformance template that is eligible for automatic resolution.
When checking a constraint, the compiler starts from the logical module that
owns the exact use-site scope. It accumulates provider-level candidates from
that module's complete provider closure, whose base is the standard prelude
plus the owning module for an ordinary non-prelude module, and overlays
candidates from nested lexical scopes within that owning module. Another
closure member contributes only its module root inventory; its nested scopes do
not leak across the module boundary. The compiler kernel is not a provider
module.

This accumulation is not ordinary name lookup: a candidate in a nearer scope
or a different provider module neither shadows nor outranks another candidate,
and the provider closure does not alter lexical identifier lookup.
A generic conformance template is applicable only when matching its protocol-proposition pattern against the required proposition uniquely infers every generic parameter declared by the implementation.
Selecting and specializing the unique applicable template yields the required witness; a generic template may therefore yield distinct witnesses for distinct applications.
Implementation declarations have no ordinary lookup name, and a plain `implement Point` declaration does not enter the conformance inventory.
Finding no applicable template leaves the constraint unsatisfied; finding more than one is an ambiguity.
Overlap remains ambiguous even when the applicable templates come from
different nested scopes or provider modules in the same closure; neither source
order, scope distance, provider order, nor a specificity preference
manufactures a winner in the initial model.
Named first-class witness declarations are deferred; if introduced, they are explicit-only by default rather than silently joining automatic resolution.

Because an interface constructor or subject-awaiting specialization is not a
type, using one in a position where an ordinary type is expected (for example,
as a parameter type) is an error:

```
func print(value: Printable) {} // ERROR: `Printable` is an interface, not a type.
                                // Did you mean `any Printable` or `some Printable`?
```

To use an interface to describe the type of a value, a programmer must choose between an *existential* (`any`) or a *constrained opaque* (`some`) type, described below.

Interfaces can also be used as constraints on generic parameters, allowing functions and types to be generic over any conforming type:

```
func print<T: Printable>(value: T)
{
    let text = value.description()
    // ...
}
```

### `any` Types

An `any` type is an existential type that can hold a value of *any* ordinary type conforming to the named interface.
For example, `any Printable` can hold a `String`, an `Int`, or a value of any other type that implements `Printable`.

```
let printable_number: any Printable = 42
let printable_text: any Printable = "hello"
```

Semantically, `any Printable` is equivalent to the existential quantification `exists T: Printable . T`.
At runtime, a value of type `any Printable` carries both the underlying value and a *conformance witness* that provides access to the interface's requirements for the value's concrete type.

Because the concrete type is erased, only the operations declared by the
interface are available on a value of `any` type. Interface inheritance is a
deferred extension rather than part of the currently specified requirement
model.

### `some` Types

A `some` type hides the identity of an ordinary type that conforms to the named
interface. The quantification, and therefore which context chooses and knows
that hidden type, depends on whether `some` appears in a parameter or result
position.

Syntactically, `some InterfaceExpression` is a prefix form in the ordinary
expression grammar. Its operand is checked contextually to determine whether it
denotes an interface constructor or subject-awaiting specialization; `some`
supplies the hidden type as that specialization's subject and does not introduce
a separate type-expression grammar.

When used as a **parameter type**, `some` is shorthand for universal quantification---the function accepts any conforming type, and each call site may provide a different concrete type:

```
func print(value: some Printable)
{
    let text = value.description()
    // ...
}
```

This is equivalent to the generic form `func print<T: Printable>(value: T)`,
and the compiler may use either form interchangeably. More precisely, every
parameter-position `some` occurrence introduces a fresh hidden generic type
parameter and a conformance requirement for that parameter. Two occurrences
are therefore independent, even when they use the same interface expression:

```
func compare(left: some Comparable, right: some Comparable)
```

The types of `left` and `right` need not be equal. When two or more parameter
positions must use the same type, the declaration expresses that relationship
with one explicitly written generic parameter:

```
func compare<T: Comparable>(left: T, right: T)
```

For a function that has both written generic parameters and parameter-position
`some` types, the written parameters form the prefix of the function's generic
parameter list. The fresh hidden parameters form a suffix in function-parameter
order. Explicit generic arguments at a call supply only the written prefix;
arguments for the hidden suffix are always inferred from the corresponding
function arguments.

The function body is checked once, parametrically. Each hidden type remains a
rigid type within the body, and its interface conformance is available as an
abstract witness. At every call, the caller may infer a different concrete type
for each hidden parameter, but it must also supply a uniquely determined
conformance witness for that inferred type.

When used as a **result type**, `some` indicates that the function returns a value of a fixed concrete type that the caller cannot name, but can rely on conforming to the stated interface:

```
func make_greeting() -> some Printable
{
    return "hello, world"
}
```

The caller of `make_greeting` knows the result conforms to `Printable`, and the compiler tracks the concrete type for optimization purposes, but the type is not exposed in the function's public interface.

> **Provisional rule**
>
> The interface type forms described in this section are normative for now.
> Associated types, conditional conformances, and the interaction between `any`
> and `some` remain subject to refinement.
> The syntax for constraints and `where` clauses is described in [Generic Declarations](./declarations.md#generic-declarations).

> **Deferred design**
>
> `Differentiable` is a planned standard-library interface central to Lace's automatic differentiation support; see [Automatic Differentiation](./autodiff.md).

Type Aliases
------------

A type alias introduces a new name for an existing type.
The alias and the original type are fully interchangeable:

```
alias Name = String
alias Matrix3x3 = Array<3, Array<3, Float>>
```

See [Declarations](./declarations.md#alias-declarations).

Generics
--------

Many types and functions in Lace can be parameterized with generic parameters.
Every generic parameter is a typed compile-time binding. A type parameter is not
a separate category of parameter; it is a generic parameter whose declared type
is `Type`. Other parameters may have types such as `Int`, allowing both type and
value arguments to use the same generic mechanism.

When a generic parameter has type `Type`, the set of operations available on
values of that type is determined by the constraints placed on the parameter.

```
func max<T: Comparable>(a: T, b: T) -> T
{
    if a >= b { return a } else { return b }
}
```

Here `T` is a generic parameter constrained to conform to the `Comparable` interface, so the `>=` operator is available.
The binder is shorthand for `<T: Type> where T: Comparable`.

Internally, the compiler represents the type of a generic declaration as a *generic type*---a form of dependent function type where the parameters are given inside `<>` rather than `()`, and where the types of later parameters (and the result) may reference earlier generic parameters.
For example, the type of `max` above could be written in pseudo-notation as:

```
<T: Type, _: T is Comparable> -> (a: T, b: T) -> T
```

This notation is not part of Lace's surface syntax.
At present, Lace provides no way for users to write generic types directly; generic parameters can only be introduced as part of a declaration (a `func`, `struct`, `interface`, etc.).
This restriction is a deliberate design choice to limit the complexity exposed to programmers, and is expected to remain in place unless a strongly compelling use case for user-facing generic types is identified.

> **Deferred design**
>
> The dependent structure of generic types---where later parameter types can reference earlier parameters---hints at a deeper generalization.
> Ordinary function types may eventually need a similar ability to express dependencies between parameters, but that extension is not currently planned.

The syntax for declaring generic parameters, `where` clauses, and constraints is described in [Generic Declarations](./declarations.md#generic-declarations).

Subtyping
---------

Lace's subtyping relationships are intentionally limited:

* A concrete record type is a subtype of any abstract record type it (transitively) extends.
* An optional type `T?` is a supertype of `T` (a non-optional value can be used where an optional is expected).

There is no general structural subtyping. Lace does not have class-based inheritance, and interfaces do not introduce subtyping relationships (they constrain generics).

> **Provisional rule**
>
> The subtyping rules stated above are normative for now. Their treatment of
> records and optionals remains subject to refinement as the type system is
> finalized.

Implicit Convertibility
-----------------------

Type identity, true subtyping, implicit convertibility, and interface
conformance are distinct relations in Lace:

* Identity says that two type terms denote the same type.
* True subtyping says that a value can be used through the destination type's
  representation and operations without running a conversion function.
* Implicit convertibility says that a value can be transformed to the
  destination type by applying conversion evidence.
* Interface conformance supplies a witness that a type satisfies an interface;
  an interface is not thereby a supertype of the conforming type.

Identity and subtype evidence can satisfy a context that asks whether one type
is convertible to another, but the underlying relation remains visible in the
semantics. In particular, a user-defined conversion is an operation, not a
subtyping assertion.

The standard prelude defines the conversion interface as follows:

```
interface ImplicitlyConvertibleTo<Destination: Type>
{
    func convert_implicitly(this) -> Destination
}
```

An unnamed conformance of a source type to a specialization of this
interface---written with the ordinary header
`implement ImplicitlyConvertibleTo<Destination> for Source`---declares a
user-defined conversion edge and supplies `convert_implicitly` as the operation
that realizes it. A conversion may be used implicitly in assignments,
arguments, returns, type ascriptions, and other contexts that check a term
against an expected type.

For source type `Source` and required type `Destination`, user-defined
conversion lookup asks only for the exact proposition
`Source: ImplicitlyConvertibleTo<Destination>`. A unique conformance witness
selects the corresponding `convert_implicitly` implementation, and the
coercion applies that implementation to the source value. Lookup does not
search for a similarly named free function, infer a reverse edge, or substitute
a conformance to a different specialization of the interface.

A single coercion selects identity evidence, true-subtype evidence, a reserved
compiler-defined conversion, or one exact user-defined conversion edge. The
currently specified environment contains no compiler-defined conversion; the
category is kept distinct so a future language rule cannot be implemented
dishonestly as a user-defined edge. A compiler intrinsic used inside an
ordinary prelude conversion does not inhabit this reserved category.

A coercion does not compose a user-defined edge with a subtype or
compiler-defined conversion step, and it does not chain two user-defined
conversions merely because `A` converts to `B` and `B` converts to `C`. Code
that needs either composition must make an intermediate conversion explicit or
declare a direct conversion from `A` to `C`. This remains true even when the
compiler knows every declaration in an acyclic path from `A` through `B` to
`C`: the path may explain why a direct declaration would be useful, but it
never proves `A: ImplicitlyConvertibleTo<C>` and cannot justify the coercion.

The visible declared conversion edges, including edges supplied by the
standard prelude, must form a directed acyclic graph. Conversion visibility is
the same owner-selected provider closure and within-owner lexical overlay used
for conformance resolution. Edges from sibling modules therefore neither
supply conversion evidence nor combine into a cycle unless an import makes
both modules members of the use site's closure. For nongeneric
declarations whose source and destination are concrete types, the compiler
rejects every self-loop and every strongly connected component containing more
than one type. It diagnoses each such component once and identifies the
participating conversion declarations. A generic declaration remains subject
to guarded use-site validation even when its written endpoints happen not to
mention every parameter, because an uninferred parameter may prevent it from
supplying evidence at all. A self-loop remains invalid even though an ordinary
use of a value at the same type would select identity evidence before consulting
user-defined conversions.

Generic and conditional conversion declarations may prevent a complete static
graph check. Conversion resolution must therefore guard its exact proposition
search against re-entry and reject any cycle exposed by specializing or using
such a declaration. This guard does not authorize a search through intermediate
conversion edges: both static validation and guarded use-site rejection preserve
the rule that only a unique direct conformance to the exact requested
proposition supplies conversion evidence. A diagnostic may mention a known
multi-edge path to help locate a missing direct declaration, but that path has
no role in deciding whether the conversion succeeds.

### Explicit Integer Boundary Operations

The standard environment keeps `Byte`, ordinary Lace integers, and
target-owned C or POSIX integers as distinct identities. Crossing among those
identities uses the following exact module-owned operations, never an implicit
conversion edge or an `as` coercion. The code block qualifies each operation
to show ownership; its declaration inside that module uses the ordinary
unqualified function name.

```
func Core.int32(byte: Byte) -> Int32
func Core.byte(value: Int32)
    -> Core.Result<Byte, Core.IntegerConversionError>

func C.int(value: Int)
    -> Core.Result<C.Int, Core.IntegerConversionError>
func C.lace_int(value: C.Int)
    -> Core.Result<Int, Core.IntegerConversionError>
func C.size(value: Int)
    -> Core.Result<C.Size, Core.IntegerConversionError>
func C.lace_int(value: C.Size)
    -> Core.Result<Int, Core.IntegerConversionError>

func POSIX.ssize(value: Int)
    -> Core.Result<POSIX.SSize, Core.IntegerConversionError>
func POSIX.lace_int(value: POSIX.SSize)
    -> Core.Result<Int, Core.IntegerConversionError>
```

The single parameter name in each signature is internal, so the calls are
positional: for example, `Core.byte(value)` and `C.size(count)`. The two
`C.lace_int` declarations form one ordinary overload family rooted in `C`.
`POSIX.lace_int` is a separate family rooted in `POSIX`. Core owns Byte
observation/construction and the error type; C and POSIX own operations that
mention their optional target carriers.

`Core.int32` is total. Every other operation is checked against its exact
destination range. The `Byte` range is target-independent; the selected target
supplies each C or POSIX carrier range.

A checked operation returns `Core.Result` with a
`Core.IntegerConversionError` whose cases distinguish `BelowMinimum` from
`AboveMaximum`. It never traps, wraps, saturates, or assumes that two carriers
having the same current LLVM width makes their values interchangeable. A
direction that happens to be range-total on one target still consumes the
selected target's evidence; it does not become an identity conversion.

No initial direct operation crosses between `Byte` and a C or POSIX carrier,
between `C.Int` and `C.Size`, or between `C.Size` and `POSIX.SSize`.
Applications compose through `Int` or `Int32` explicitly when they genuinely
need such a path. Contextual integer-literal materialization remains separate:
it creates a value directly at the expected type and does not add an edge to
this matrix.

Places and Stored Types
-----------------------

A *place* is a semantic designation of typed storage. It has a stored data type
and access capabilities such as readable or writable. A place is not itself a
data value, a type value, a borrow or reference value, or a promise that the
compiler allocated a distinct physical memory location.

An identifier introduced by a local `let` binding designates a readable place;
an identifier introduced by a local `var` binding designates a readable and
writable place. These capabilities belong to the place rather than to its
stored data type. Consequently, `let` prevents writes through that local place
but does not make the stored value's type deeply immutable or make state
reachable through other places or explicit references immutable.

A stored-field projection preserves place meaning only when its base is a
place. The projected place is readable when its base is readable. It is
writable only when the root place is writable and every field on the complete
projection path is declared `var`. A `let` root, a `let` field anywhere on the
path, or a temporary value base therefore prevents writes through that
projection. These rules derive capabilities from an already-resolved nominal
field path; they do not search for fields by structural shape.

Using a readable place in a value-required context performs a *place read* and
produces a value of the place's stored data type. A place read is not an
implicit conversion and does not, by itself, promise a copy. It retains the
source-place relationship needed to apply the language's ownership and
borrowing rules once those rules require a distinction among copying, moving,
and borrowing.

Reference Types
---------------

Lace is designed around value semantics, and the types that most programmers work with day-to-day are *data types*---ordinary types like `Int`, `String`, `Array<3, Float>`, user-defined `struct`s, and so on.
Data types describe values that can be stored and accessed through a place,
passed by value, or used as generic type arguments.

However, the Lace type system also understands a broader family of types that capture how a value is *accessed* rather than what the value *is*.
These *reference types* arise in specific, limited contexts:

* **Parameter and result types** of functions, where modifiers like `inout`, `borrow`, or `ref` describe how the callee accesses an argument's storage.
* **Expression types during type-checking**, where the compiler tracks reference information to enforce borrowing rules, diagnose access errors, and resolve overloads.

Reference types do *not* appear as the stored types of local variables, fields,
or generic type arguments. When a binding initializer reads a readable place
whose stored type is `T`, the initializer receives a data value of type `T` and
the new local may infer `T`. This result follows from the place read, not from
silently erasing reference information. An expression that independently
synthesizes a borrow, reference, or other non-data term is not automatically
reinterpreted as its underlying data type merely because it appears as a
binding initializer.

### Data Types

A *data type* is any ordinary type that describes storable data.
All of the types described earlier in this chapter---scalar types, strings, tuples, collections, optionals, user-defined types, and so on---are data types.

Data types are the stored types of places, including places backed by memory,
because they describe the values that can be stored there.
The types of local variables (`let` and `var`), fields of `struct`s and
`record`s, payload values of `enum` `case`s, and ordinary generic type
arguments must all be data types. Tuple element arguments likewise must be data
types, although the authenticated structural `Tuple` constructor is not an
ordinary variadic generic.

### Borrow Types

A *borrow type* represents a temporary, scoped reference to an existing storage location, with guarantees about exclusivity that eliminate concerns about aliasing and concurrent mutation.

Lace distinguishes two borrow types:

| Type | Meaning |
|------|---------|
| `borrow T` | An immutable borrow: the callee may read from the location but not write to it. Other immutable borrows of the same location may coexist. |
| `inout T` | A mutable borrow: the callee may read from and write to the location. The borrow is *exclusive*---no other access to the location is permitted for the duration of the borrow. |

Within a function body, a parameter declared as `borrow T` or `inout T` carries
the corresponding borrow information when used as an expression.
For the [direct `inout` subset](./declarations.md#direct-inout-functions), an `inout T` parameter is a writable place with stored type `T`, and its borrow cannot escape the synchronous call.
The exact unification of other borrow forms with places remains part of the broader borrowing model and is not established by that direct contract.

### Memory Reference Types

A *memory reference type* represents a reference to a memory location without the exclusivity guarantees of a borrow.
Code operating through a memory reference must account for the possibility of aliased or concurrent access.

A memory reference type is written `ref <access> T`, where the access mode qualifier may be:

| Access | Meaning |
|--------|---------|
| *(omitted)* | Read-write access (the default). |
| `readonly` | Read-only access. |
| `writeonly` | Write-only access. |

Memory reference types are primarily relevant to low-level and systems programming (e.g., GPU programming, interop with C APIs).
For most Lace code, borrow types are the appropriate mechanism for passing values by reference.

> **Deferred design**
>
> Memory reference types may eventually support an *address-space* qualifier (e.g., `ref readonly groupshared Float`) for GPU and other heterogeneous-memory targets.
> Address-space qualifiers are deferred until the relevant use cases are better understood.

The foreign interface supplies opaque `C.Ptr<T>` and `C.RawPtr` carrier types.
`C.Ptr<T>` accepts an ordinary foreign object type as `T`; it does not place
`readonly T`, `ref T`, or another reference type in a generic argument. See
[Target-Owned C And POSIX
Types](./foreign-interoperation.md#target-owned-c-and-posix-types).

> **Deferred design**
>
> General unsafe Lace pointers remain future work. Future const, access, or
> address-space behavior must use pointer-specific capabilities or types rather
> than contradicting the rule that reference types are not generic arguments.

### Parameter-Passing Modes

The reference types described above surface most visibly as *parameter-passing modes* on function parameters.
The full set of modes is:

| Syntax | Meaning |
|--------|---------|
| `T` (or equivalently `in T`) | Call by value. The callee receives an independent copy. This is the default for copyable types. |
| `borrow T` | Immutable borrow. The callee receives a read-only reference to the caller's storage. This is the default for non-copyable types. |
| `inout T` | Mutable borrow. The callee receives an exclusive read-write reference. The caller's value may be modified when the callee returns. |
| `out T` | Output parameter. The argument location must be uninitialized on entry; the callee must fully initialize it before returning normally. Semantically equivalent to an additional return value. |
| `consume T` | Ownership transfer into the callee. The callee takes ownership of the argument; the caller's binding becomes uninitialized after the call. This is the dual of `out`. |
| `ref T` | Explicit memory reference (read-write by default). Unlike `inout`, no exclusivity is guaranteed. |
| `ref readonly T` | Read-only memory reference, without exclusivity. |
| `ref writeonly T` | Write-only memory reference, without exclusivity. |

At a call site, arguments for parameters using a non-default mode must be preceded by the corresponding keyword:

```
func swap(a: inout Int, b: inout Int) { ... }

var x = 1
var y = 2
swap(a: inout x, b: inout y)
```

The `in` keyword for the default call-by-value mode is implicit and cannot be
written explicitly.
It is listed in the table for completeness; parameters are declared with their
data type in source.

The direct `inout` subset fixes exact place, type-identity, exclusivity, and
call-lifetime rules.

> **Open design question**
>
> The rules for how the remaining borrow and reference types interact with
> expression typing, overload resolution, and diagnostics have not yet been
> selected.
