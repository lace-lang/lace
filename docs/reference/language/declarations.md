Declarations
============

Declarations introduce named entities---functions, types, constants, and other constructs---into a Lace program.
Declarations may appear at the top level of a module (inside top-level chunks and scrap definitions in a Lace document) or inside `implement` blocks.
Type bodies (`struct`, `enum`, `record`) contain only data declarations---fields and cases---not functions or other constructs.
To associate functions, properties, or other declarations with a type, use `implement` blocks (see [Implementation Declarations](#implementation-declarations) and [Types as Namespaces](#types-as-namespaces)).
Declarations are not statements, and ordinary function bodies are not declaration contexts.
Lace intentionally keeps declaration structure flat: helper functions, helper types, and other named declarations should be written at module scope or in an appropriate declaration context, not nested inside the function that uses them.
The `let` and `var` forms used inside function bodies are [statement syntax](./statements.md#variable-bindings), not declaration syntax.

This chapter describes each form of declaration syntax.

Function Declarations
---------------------

A function declaration introduces a named subroutine.

```
func function_name(external_label internal_name: ParamType, ...) -> ReturnType
{
    // body
}
```

An ordinary function declaration always ends in a block containing its body.
The bodyless callable syntax used for requirements inside an `interface` is a
distinct declaration form; it does not make the body of an ordinary function
optional.

### Parameters

Each parameter in a function declaration has:

* An **internal name**, which is used to refer to the parameter within the function body
* A **type annotation**
* An optional **external label**, which callers must use at the call site
* An optional **default value**

The text after `:` uses the ordinary expression grammar. Semantic checking
requires that expression to denote a type; parsing does not place it in a
separate type-expression syntax category. The same rule applies to the
expression after `->` in a return type clause.

If a parameter is declared with a single name, it has no external label and is passed positionally at the call site.
If a parameter is declared with two names, the first is the external label and the second is the internal name.
The one-name form is the unlabeled form; `_` is not label-suppression syntax.
An external label may have the same spelling as its internal name:

```
func trace(value: Int32) { ... }          // no external label
func send(to value: Int32) { ... }        // external `to`, internal `value`
func measure(value value: Int32) { ... }  // external and internal both `value`
```

External labels occupy a label-only namespace. They introduce no binding in
the function body. Any [identifier-shaped
word](./lexical-syntax.md#identifier-shaped-words-in-label-positions) except
exactly `_` may be an external label, including a contextual keyword such as
`in`, a reserved literal word such as `true`, or a word-form operator such as
`not`. A word in this position is classified as a label before its other
language meaning:

```
func classify(in value: Int32, true flag: Bool, not predicate: Bool)
{
    inspect(value, flag, predicate)
}

classify(in: 1, true: true, not: false)
```

The internal names of one callable must be unique, because they are introduced
together in the same parameter scope. Its external labels must also be unique,
independently of the internal names. Any number of parameters may have no
external label.

```
func combine(left value: Int32, right value: Int32) { ... }
// error: both internal names are `value`

func move(to first: Point, to second: Point) { ... }
// error: both external labels are `to`

func add(left: Int32, right: Int32) { ... }
// valid: both parameter slots are unlabeled
```

#### Parameter Scope

The internal names of an ordinary function's value parameters occupy a
**parameter scope** whose lexical region is exactly the function body. All of
those names enter the parameter scope together. The body's braces introduce a
separate, nested [sequential statement
scope](./statements.md#sequential-statement-scopes), so a local in the body may
shadow a parameter without being a duplicate parameter:

```
func normalize(value: Int) -> Int
{
    inspect(value) // the parameter
    let value = clamp(value) // the initializer still sees the parameter
    return value // the local
}
```

The parameter scope does not extend to the declaration header. In particular,
it does not change lookup in the generic telescope, any parameter annotation,
the result annotation, or a default-value expression; each of those regions
obeys the lookup rules of its owning construct. An external argument label is
part of the function's callable interface, not a value binding in the
parameter scope.

```
func add(left: Int, right: Int) -> Int
{
    return left + right
}

func move(from source: Point, to destination: Point) { ... }
```

In the first function, `left` and `right` are positional parameters with no external labels: the call site reads `add(1, 2)`.
In the second, `from` and `to` are external labels that appear at the call site: `move(from: a, to: b)`.

### Default Values

A parameter may specify a default value with `=`:

```
func connect(to host: String, port: Int = 80) { ... }
```

Parameters with default values may be omitted at the call site.

### Parameter-Passing Modes

By default, a parameter receives a copy of the argument's value (call by value).
A parameter may specify a *passing mode* that changes how the argument is received:

```
func swap(a: inout Int, b: inout Int)
{
    let tmp = a
    a = b
    b = tmp
}
```

The available modes are:

| Mode | Declaration syntax | Meaning |
|------|--------------------|---------|
| *(default)* | `name: T` | Call by value. The callee receives an independent copy. This is the default for copyable types. |
| `borrow` | `name: borrow T` | Immutable borrow. The callee receives a read-only reference to the caller's storage. This is the default for non-copyable types. |
| `inout` | `name: inout T` | Mutable borrow. The callee receives an exclusive read-write reference. Changes are visible to the caller when the callee returns. |
| `out` | `name: out T` | Output parameter. The argument must be uninitialized on entry; the callee must initialize it before returning normally. |
| `consume` | `name: consume T` | Ownership transfer. The callee takes ownership of the argument; the caller's binding becomes uninitialized after the call. |
| `ref` | `name: ref T` | Explicit memory reference (read-write). Unlike `inout`, no exclusivity is guaranteed. |
| `ref readonly` | `name: ref readonly T` | Read-only memory reference, without exclusivity. |
| `ref writeonly` | `name: ref writeonly T` | Write-only memory reference, without exclusivity. |

At a call site, arguments for parameters using a non-default mode must be preceded by the corresponding keyword:

```
var x = 1
var y = 2
swap(a: inout x, b: inout y)
```

This requirement makes it visible at the call site that a variable may be mutated or consumed by the call.

#### Direct `inout` Functions

The direct `inout` subset gives ordinary synchronous functions one non-default passing mode with complete call semantics.
An ordinary function parameter written `name: inout T` denotes an exclusive, read-write borrow of a caller-owned place whose stored type is exactly `T`.
The parameter itself is a writable place of type `T` throughout the function body, and every write performed through it is visible in the caller after the function returns normally.

```
func increment(value: inout Int32)
{
    value = value + 1
}

var count: Int32 = 0
increment(inout count)
```

A direct `inout` argument must be an existing writable place.
Its stored type must be identical to the parameter type; an implicit conversion cannot create a temporary place or mediate the write back.
The exclusive access starts when that argument's place is prepared during left-to-right argument evaluation and lasts until the synchronous invocation returns.
Every later argument is therefore checked while earlier `inout` arguments remain exclusively borrowed.
Every pair of simultaneous `inout` arguments must be proven to designate non-overlapping places.

This initial contract applies to direct calls of ordinary functions, including generic ordinary functions.
It does not apply to a `this` parameter or dot-call receiver, an interface requirement or satisfying declaration, a property or subscript accessor, an operator, a foreign, kernel, or target-facility declaration, an anonymous function or callable value, or an asynchronous or concurrent invocation.
An `inout` borrow cannot be returned, captured, stored, or otherwise outlive the direct call.
The `borrow`, `out`, `consume`, and `ref` families remain part of the broader passing-mode design, but are not alternatives admitted by this direct subset.

The source-level contract is about places and exclusive access rather than addresses.
An implementation may pass values and return updated values internally; the mode grants neither pointer identity nor a stable native ABI.

For a detailed discussion of the underlying type-system concepts---including the distinction between borrow types and memory reference types---see [Reference Types](./types.md#reference-types).

### Return Type

The return type is specified after `->`.
If the `-> ReturnType` clause is omitted from an ordinary function declaration, the function has an implicit return type of `Unit`.
These declarations therefore have the same result type:

```
func finish_implicitly()
{
}

func finish_explicitly() -> Unit
{
    return
}
```

An ordinary function whose result is definitionally equal to `Unit` may fall through to the closing brace, which implicitly returns the unique `Unit` value.
For every other result type, each reachable path must return a suitable value or otherwise fail to reach the closing brace; the brace supplies no implicit value for an inhabited, custom uninhabited, generic or opaque, or `Never` result.
The [function-completion rules](./statements.md#function-completion) define this behavior and the corresponding reachability diagnostics.

### Generic Parameters

A function may declare generic parameters in angle brackets after the function name.
See [Generic Declarations](#generic-declarations) for details on generic parameter clauses and constraints.

```
func identity<T>(value: T) -> T
{
    return value
}
```

### Overload Sets and Redeclarations

All declarations found by ordinary identifier lookup share one declaration
namespace within a scope. A name may identify more than one declaration only
when every declaration in that same-name group is a function and their
canonical callable signatures are pairwise distinct. Those declarations form
an *overload set*: a use of the shared name denotes the set until the
surrounding context provides enough evidence to select one declaration.
If the available context does not establish a unique best declaration, the use is ambiguous and the compiler reports an error at that use.

Two functions with the same name and the same canonical callable signature in one declaration scope are instead an invalid redeclaration, which the compiler diagnoses at the later declaration.
The canonical signature describes the callable interface rather than incidental
source details. It contains the ordered external-label vector alongside the
normalized local generic telescope, parameter types, result type, constraints,
and any parameter modes or effects that are part of the function type. Each
parameter slot is therefore either unlabeled or has one particular external
label; labeled and unlabeled slots are distinct.

The canonical signature excludes internal parameter names, source spans,
equivalent annotation spellings, and default-value expressions. The presence
or value of a default does not distinguish redeclarations. Function types
likewise retain external labels but have no internal parameter names, and Lace
does not implicitly erase or replace labels to make two signatures equivalent.
Result information remains part of the signature when it can distinguish
overloads under an expected result type, so this rule does not preclude
contextual result overloading.

Consequently overloads may differ only in their external-label vectors:

```
func choose(left value: Int32) -> Int32 { return value }
func choose(right value: Int32) -> Int32 { return value }

choose(left: 1)   // selects the first declaration
choose(right: 1)  // selects the second declaration
```

Changing only an internal name does not create an overload:

```
func move(from source: Point) { ... }
func move(from value: Point) { ... }
// error: invalid redeclaration; both have external label `from`

func inspect(value: Int32) { ... }
func inspect(item: Int32) { ... }
// error: invalid redeclaration; both parameter slots are unlabeled
```

Declarations that are not functions do not overload. Two aliases with the same
name, an alias and a function with the same name, or any corresponding
same-name group containing another non-function declaration are invalid
redeclarations. Contextual checking does not divide such a group into separate
"type" and "value" namespaces or select a meaning based on how the name is
used. Reordering the declarations cannot make the group valid or give one
declaration priority over another; source order affects only which later
declaration anchors each diagnostic.

### The `this` Parameter

Any parameter of a function may be named `this`.
A `this` parameter is not syntactically special---it may appear at any position in the parameter list and may have an external label, a type annotation, and a default value like any other parameter.
Its significance is that it enables *dot-call syntax* at the call site.
Receiver recognition uses the internal name, not the external label:
`to this: T` declares a receiver parameter labeled `to`, while
`this value: T` declares an ordinary parameter labeled `this` whose internal
name is `value`.

When the compiler encounters a call of the form `x.foo(...)`, it considers all functions named `foo` that have a `this` parameter, and checks whether the expression `x` can be matched to that parameter.
If the `this` parameter has an external label, the dot-call syntax implicitly satisfies it---the caller does not spell out the label.

For example, given this function:

```
func append<T>(value: T, to this: List<T>) { ... }
```

Both of the following calls are valid:

```
append(y, to: x)
x.append(y)
```

In the second form, `x` is matched to the `this` parameter, and the external label `to` is implicitly satisfied by the dot-call notation.

Because internal names are absent from canonical callable identity, the
spelling `this` does not distinguish overloads and exact interface-requirement
matching ignores it. Two otherwise-identical declarations cannot overload
merely because one calls an internal parameter `this`. Dot-call lookup
separately restricts candidates to declarations whose internal parameter
inventory contains `this`.

Waiving the receiver's external label can make label-distinguished overloads
indistinguishable in dot syntax:

```
func store(into this: Box, value: Int32) { ... }
func store(on this: Box, value: Int32) { ... }

store(into: box, 1) // selects the `into` overload
store(on: box, 1)   // selects the `on` overload
box.store(1)        // error: ambiguous; the receiver labels are implicit
```

The implicit label supplies no overload-ranking advantage. If the remaining
arguments and context do not distinguish these candidates, neither declaration
is preferred.

This mechanism is the sole basis for "method-like" call syntax in Lace.
There is no special `method` declaration form; any function with a `this` parameter can be called with dot syntax, and any function without one cannot.

### Inferring the Type of `this`

In certain declaration contexts, a `this` parameter may elide its type annotation, and the type is inferred from the surrounding context:

* Inside an `interface` body, `this` has the implicit type `This` (the conforming type).
* Inside an `implement` body, `this` has the implicit type of the concrete type named in the `implement` declaration. If the type is generic, the implicit type includes the generic parameters of the `implement` block (e.g., inside `implement<A, B> Pair<A, B> { ... }`, an unadorned `this` has type `Pair<A, B>`).

In all cases, explicit type annotations on `this` are permitted and override the inferred type.

### Operator Functions

A function may implement an operator by using the operator symbol as its name.
An operator function does not itself declare that operator. Its fixity modifier
and spelling must resolve to the one visible operator declaration with the
same exact key, and the function remains associated with that declaration's
stable identity thereafter. Thus an unrelated function named `+` cannot gain
operator meaning merely from its spelling.

The currently specified executable subset consists of `infix` functions with
exactly two explicit, ordinary by-value operand parameters:

```
infix func **(base: Int32, exponent: Int32) -> Int32 { ... }
infix func +<T: Addable>(left: T, right: T) -> T { ... }
```

The two operands are the explicit value parameters in the function's parameter
list. Generic parameters and compiler-synthesized conformance evidence do not
count toward that arity. A parameter named `this` does count as an operand, just
like any other explicit parameter. External argument labels are ignored at an
operator use site because the left and right positions supply the arguments:

```
infix operator ∈ : ComparisonPrecedence

func contains(value: Int32, within this: Set<Int32>) -> Bool { ... }
infix func ∈(value: Int32, within this: Set<Int32>) -> Bool
{
    return contains(value, within: this)
}

item ∈ collection
```

The example's internal names and labels do not reverse the positional mapping:
`item` is the first operand and `collection` is the second. A default value also
does not change the declared arity, and operator syntax always supplies both
operands rather than omitting one by default.

External labels remain part of each operator function's canonical callable
identity and must match exactly when the function satisfies an interface
requirement. Operator syntax merely satisfies the two labels implicitly; label
compatibility contributes no ranking evidence. Label-distinguished operator
overloads are therefore valid declarations but are indistinguishable at an
operator occurrence:

```
infix operator <+> : AdditionPrecedence

infix func <+>(left lhs: Int32, right rhs: Int32) -> Int32 { ... }
infix func <+>(first lhs: Int32, second rhs: Int32) -> Int32 { ... }

a <+> b // error: ambiguous; operand positions waive both label vectors
```

Lace does not rank one candidate by its labels or invent a label preference for
the left or right operand.

Functions with one or three explicit parameters do not implement an infix
declaration:

```
infix func **(only: Int32) -> Int32 { ... } // error: one operand
infix func **(a: Int32, b: Int32, c: Int32) -> Int32 { ... } // error: three operands
```

This subset does not admit explicit `borrow`, `inout`, `out`, `consume`, or
`ref` operand modes. In particular, it does not yet define place-consuming
compound-update behavior. Prefix and postfix declaration identities are
reserved by the model, but their operator-function arity and execution
semantics are deferred. Declarations such as the following therefore describe
future surface, not part of the currently executable subset:

```
prefix func -(n: Int) -> Int { ... }
postfix func ++(n: inout Int) -> Int { ... }
```

Operator functions participate in ordinary overload sets. After expression
association, the two operands and expected result type are checked using the
same generic inference, conversions, conformance evidence, default comparison,
and ambiguity rules as a two-argument function call. There is no separate
operator-overload ranking system.

An operator function used to satisfy an interface requirement must carry the
same exact operator-declaration identity as that requirement, in addition to
the ordinary exact callable-contract checks. Matching only the symbol spelling,
parameter types, and result type is insufficient; a non-operator callable
cannot satisfy an operator requirement by coincidence.

Failure to find visible metadata for the exact `(infix, spelling)` key is an
*unknown operator* error. If the metadata exists but none of its ordinary
function overloads applies to the two operands, the error is instead the usual
no-applicable-overload error. An ambiguous best implementation is likewise an
ordinary overload ambiguity. These distinctions keep declaration authority
separate from callable applicability.

For generic operator functions, the generic parameter clause follows the
operator symbol, just as it would follow an alphabetic function name. See
[Operator Declarations](#operator-declarations) for metadata visibility and
identity.

Lace does not support user-defined named infix functions (using ordinary identifiers as infix operators).
The logical operators `and` and `or` are built-in syntax with hardcoded short-circuit semantics (see [Expressions](./expressions.md#infix-operator-expressions)), not user-defined operators.

> See also:
>
> Function declarations may eventually carry a *differentiability annotation* indicating that the function is suitable for automatic differentiation.
> The syntax and semantics for this are still being designed; see [Automatic Differentiation](./autodiff.md).

Foreign Function Declarations
-----------------------------

A foreign function declaration is a distinct bodyless form that names an
implementation outside Lace:

```
import C

foreign("C", symbol: "inspect") unsafe func inspect(
    in value: C.Int
) -> Unit;
```

The linkage clause, required unsafe contract, explicit terminator, admitted
signature types, and exact symbol identity are specified under [Foreign
Interoperation](./foreign-interoperation.md#foreign-function-declarations).
Foreign functions keep ordinary Lace declaration and callable identities, but
they are neither ordinary functions with omitted bodies nor compiler
intrinsics.

The special `C.ReadOnlyByteRegion` and `C.MutableByteRegion` parameter types do
not introduce foreign `borrow` or `inout` modes. They admit only an immediate
authenticated region expression at a direct foreign call and normalize to
address-plus-count ABI slots. Their call-scoped access and no-retain contract
is specified under [Bounded Foreign Byte
Regions](./foreign-interoperation.md#bounded-foreign-byte-regions).

Struct Declarations
-------------------

A `struct` declaration introduces a nominal value type with a fixed, ordered
set of stored fields. A struct may declare ordinary generic parameters:

```
struct Point<Coordinate>
{
    var x: Coordinate
    var y: Coordinate
}
```

Each specialization retains the struct declaration's nominal identity together
with its compile-time arguments. Generic fields are checked using the rigid
parameters declared by the struct; representation is selected only after those
parameters are specialized. The selected arguments substitute through stored
field types, the synthesized memberwise constructor's parameter and result
types, and stored-field projections; they do not create new field or
constructor declarations for each application.

A struct body contains only field declarations. Functions and other
declarations associated with a struct type belong in `implement` blocks; a
struct body does not create a nested declaration context. See [Types as
Namespaces](#types-as-namespaces) for the relationship between the type and its
associated declarations.

### Fields

Every field has a unique name within its owning struct, an explicit type
annotation, and either `let` or `var` mutability. The annotation must denote a
[data type](./types.md#data-types). A field declaration does not have an
initializer in the currently specified struct form:

```
struct Status
{
    let code: Int32
    var active: Bool
    let marker: Unit
}
```

A `let` field cannot be written after the containing value is initialized. A
`var` field may participate in a writable field projection when the complete
projection path is writable; the precise rule is given under [Assignment
Statements](./statements.md#assignment-statements). Field mutability does not
change the struct's value semantics or make a value implicitly shared.

Field names identify source members only within their owning nominal type. Two
structs may use the same field spelling without sharing a field or becoming
structurally interchangeable. The spelling is copied into the corresponding
memberwise constructor parameter as its external label, where it participates
in that constructor's canonical callable signature under the ordinary
[external-label identity](#overload-sets-and-redeclarations) rule. It does not
replace the owner-qualified identity of the field itself or determine physical
layout. Within one struct, a duplicate field name is an error:

```
struct Invalid
{
    let value: Int32
    var value: Bool // error: duplicate field `value`
}
```

Field declaration order supplies each field's logical ordinal. The same order
determines the synthesized memberwise constructor's parameter order and the
left-to-right evaluation order of its arguments. It does not specify physical
offsets, padding, or a foreign ABI; see [Struct
Layout](./types.md#struct-layout).

### Forward Containment and Layout Cycles

Field annotations may refer to structs declared later in the same declaration
scope. A struct may therefore contain values of another struct specialization
by value without requiring source-order sorting:

```
struct Segment
{
    let start: Point
    let end: Point
}

struct Point
{
    let x: Int32
    let y: Int32
}
```

The resulting by-value containment graph must be acyclic after aliases are
resolved and compile-time arguments are substituted. Cycle validity is
determined from all required specializations, so every direct, mutual,
generic-specialization, or alias-exposed cycle is an error and declaration
order cannot make a cycle valid:

```
struct Direct
{
    let next: Direct // error: direct by-value cycle
}

struct Left
{
    let right: Right
}

struct Right
{
    let left: Left // error: mutual by-value cycle
}

alias AliasToNode = Node

struct Node
{
    let next: AliasToNode // error: alias exposes a by-value cycle
}
```

This rule concerns containment of values in fields. It does not introduce
nested struct declarations or imply any particular physical representation.

### Zero-Field Structs

A struct may have no fields. It still introduces a distinct nominal type and a
zero-parameter memberwise constructor:

```
struct Empty {}

func make_empty() -> Empty
{
    return Empty()
}
```

### Deferred Struct Surface

Field default expressions, conformance lists in struct headers, user-defined
constructors, and field-level access modifiers are not part of this struct
contract. Conformance is expressed with a separate `implement Interface for
Type` declaration. Visibility instead follows the literate document that
contributed each declaration; in particular, a field supplied by a private
scrap remains hidden from clients of an otherwise visible struct. See [The Public
Interface](../literate/packages.md#the-public-interface).

Structs have value semantics. Copying, moving, and borrowing remain ownership
operations rather than consequences of the `struct` spelling; see [Struct
Value Semantics](./types.md#struct-value-semantics).

Enum Declarations
-----------------

An `enum` declaration introduces a named algebraic data type whose values are drawn from a fixed set of *cases*.

```
enum Direction
{
    case North
    case South
    case East
    case West
}
```

### Associated Values

Each case of an enum may carry an ordered payload:

```
enum Shape
{
    case Circle(radius: Float)
    case Rectangle(width: Float, height: Float)
    case Segment(Point, Point)
    case Marker(_: Point)
}
```

`label: Type` introduces an externally labeled construction slot. Bare `Type`
introduces an unlabeled slot, and `_: Type` is an explicitly unlabeled spelling
with the same meaning. The initial language rejects and reserves two-name forms
such as `external internal: Type` and `external _: Type`; payload slots have no
internal parameter names to declare.

When a payload clause is present, it contains at least one slot. A payload-free
case is written without parentheses (`case Empty`), not as `case Empty()`.
Present external labels must be unique within one case. Unlabeled slots may
occur any number of times because their declaration position, rather than a
name, identifies them.

This one-name rule deliberately differs from function parameters, where one
name denotes the internal binding and an external label is a separate slot.
An enum payload declaration has no case-body scope in which an internal name
could mean anything, so interpreting its useful name as the construction label
makes the common call read fluently without inventing a dead binding. Bare
`Type` remains the concise unlabeled form.

The shorthand is provisional because the context-dependent difference is
subtle. Tooling and empirical use should track mistaken parameter-list
copying, surprising construction calls, and pressure for more explicit forms.
The language may refine the surface if evidence outweighs the readability
benefit; it does not preemptively accept meaningless two-name syntax merely to
improve diagnostics.

Construction must reproduce the exact ordered sequence of labeled and
unlabeled slots. Labels validate the source spelling but never reorder payload
evaluation. Every payload expression and required conversion evaluates exactly
once from left to right, and the enum value exists only after all of them
continue normally.

Payload labels do not introduce fields, properties, record members, or case
subtypes. The result of every case construction has the owning enum
specialization's type. Initial case patterns destructure payloads positionally,
so names bound by a pattern are independent of declaration-site labels.

Enum types, like structs, have value semantics. The set of cases is closed:
all cases are known to the implementation, and exhaustiveness checking in
`match` statements accounts for every inhabited case. A client that cannot see
all cases must use a wildcard or `default` arm without learning private case
details.

An enum body contains only `case` declarations.
Functions and other declarations associated with an enum type are placed in `implement` blocks.
See [Types as Namespaces](#types-as-namespaces) for how namespace membership works.

### Interface Conformance

An enum declares conformance with a separate `implement` declaration:

```
implement Printable for Direction {}
```

Each requirement must have one exact satisfying callable declaration, as
described under [Satisfying Requirements](#satisfying-requirements).
Conformance-list syntax in a type header is deferred.

### Generic Enums

An enum may declare generic parameters.
See [Generic Declarations](#generic-declarations) for details.

```
enum Optional<T>
{
    case Some(T)
    case None
}
```

Record Declarations
-------------------

A `record` declaration introduces a value type that supports hierarchical subtyping.
At the most basic level, a record is similar to a struct:

```
record MyThing
{
    var x: Int
    var y: Int
}
```

As with structs, fields are declared with `var` (mutable) or `let`
(immutable). Record construction and record-field default expressions are not
specified by the initial struct contract and remain deferred.

### Abstract Records

A record may be declared `abstract`, in which case it cannot be instantiated directly but may be *extended* by other record declarations:

```
abstract record Expr
{
    var type: Type
}

record AddExpr extends Expr
{
    var left: Expr
    var right: Expr
}

record LiteralExpr extends Expr
{
    var value: Int
}
```

A concrete record that extends an abstract record inherits all of the base record's fields and is considered a *subtype* of the base.

Key properties of record hierarchies:

* Only `abstract` records may be extended.
* Every record in an inheritance hierarchy must be declared in the same module.
  A separately controlled module cannot add a subtype to the hierarchy.
* Record types have value semantics, regardless of the complexity of their hierarchy. The implementation may use indirection internally, but this is not observable to the programmer.
* A `match` on an abstract record type may have cases that match on any subtype of that type, whether concrete or abstract. A case matching an abstract subtype covers the entire subtree of the hierarchy rooted at that subtype. Exhaustiveness checking considers all concrete records that transitively extend the abstract base.
* Records do not support virtual functions, method overriding, or any other OOP-style dispatch.

### Grouping with Intermediate Abstract Records

Hierarchies of records can be used to group related cases:

```
abstract record BinExpr extends Expr
{
    var left: Expr
    var right: Expr
}

record AddExpr extends BinExpr { }
record MulExpr extends BinExpr { }
```

A `match` on an `Expr` value may include a case for `BinExpr`, which will match any concrete subtype of `BinExpr` (`AddExpr`, `MulExpr`, etc.) and handle them uniformly:

```
match expr
{
    case let bin as BinExpr:
        // handles AddExpr, MulExpr, and any other subtypes of BinExpr
        evaluate(bin.left) + evaluate(bin.right)
    case let lit as LiteralExpr:
        lit.value
}
```

> Note:
>
> The Lace compiler is expected to assign integer tags to concrete record subtypes such that the subtypes of any given abstract record always occupy a contiguous range.
> This allows subtype checks to be compiled into a small number of comparison instructions rather than a chain of individual type tests.

A record body contains only field declarations.
Functions and other declarations associated with a record type are placed in `implement` blocks.
See [Types as Namespaces](#types-as-namespaces) for how namespace membership works.

### Interface Conformance

A record declares conformance with a separate `implement` declaration:

```
implement Printable for LiteralExpr {}
```

Conformance-list syntax alongside an `extends` clause is deferred.

Interface Declarations
----------------------

An `interface` declaration defines a set of requirements that types may conform to.
Interfaces serve a role similar to Swift's `protocol`s or Rust's `trait`s.

```
interface Printable
{
    func description(this) -> String
}
```

A source interface is elaborated through a more general, protocol-first
semantic model. The declaration names a surface interface constructor whose
written telescope is `<P...>`. Applying those written arguments yields an
interface specialization `I<A...>` that still awaits its conforming subject.

Semantic checking also constructs a complete internal protocol telescope by
inserting a leading `This: Type` parameter before the written parameters,
schematically `protocol I<This: Type, P...>`. `This` is a reserved binding in an
interface declaration: source cannot redeclare it, but may name it in generic
parameter annotations, constraints, and requirements. Supplying both the
subject and written arguments produces the fully applied protocol proposition
`I<T, A...>`. That proposition is a type whose values are conformance witnesses.
`protocol` and the `Protocol` classifier name internal semantic concepts; Lace
does not currently provide either with a surface declaration or type spelling.

The complete telescope order is semantic, not merely descriptive.
`This` occupies position zero, and the written parameters follow it in source order.
Consequently every written parameter annotation may refer to `This`, while retaining the ordinary rule that it may refer only to earlier written parameters.
The interface's `where` clause and requirement inventory are checked exactly once, parametrically, under the completed telescope.
Its parameters are rigid: checking a requirement cannot choose particular values for `This` or the written parameters.
A generic requirement introduces a local telescope that extends this interface telescope; specializing the interface substitutes only the interface parameters and leaves those local parameters rigid, modulo alpha-renaming.
Even an interface with no written generic parameters therefore has a generic context and may constrain `This` directly:

```
interface Ordered where This: Comparable
{
    func precedes(this, other: This) -> Bool
}
```

The surface constructor and its specializations are compile-time generic
values, not types. A constraint such as `T: I<A...>` or a conformance header
such as `implement I<A...> for T` supplies the missing subject and requires or
defines a witness of the resulting proposition. See
[Interfaces](./types.md#interfaces) for the complete distinction between
interface constructors, protocol propositions, and witness values.

Functions declared inside an `interface` use an explicit `this` parameter to refer to the conforming type.
When the `this` parameter appears without a type annotation, it implicitly has the type `This`---a placeholder for whatever type conforms to the interface.

An interface body currently contains only bodyless callable requirements. A
requirement records a function signature but has no block. Ordinary function
definitions, including functions written inside an `implement` block, still
require blocks. Interface inheritance, associated-type requirements, and
default requirement bodies are deferred; the current requirement set consists
exactly of the callables written in the interface body.

Requirements form an interface-owned inventory rather than entering the enclosing ordinary declaration scope.
Their names become available when a value is known to satisfy the interface; declaring a requirement does not introduce a module-level function of the same name.
Source order is retained for source correspondence and diagnostics, but does not give one requirement priority over another.
An interface with no requirements is a *marker interface*.
It is satisfied by an otherwise valid conformance whose requirement map is empty; no member declarations are required merely because the interface is a marker.

### When Interface Functions Are Callable

The function signatures declared inside an `interface` body serve as *requirements* that conforming types must satisfy.
They are used for overload resolution whenever the type of a value is constrained by the interface---whether through a generic parameter (`T: Printable`) or an existential type (`any Printable`).

```
func print_it<T: Printable>(value: T)
{
    let text = value.description()
    // ...
}
```

When a concrete type conforms to an interface via an `implement` block, the functions declared in that `implement` block are visible for lookup on the concrete type (see [Implementation Declarations](#implementation-declarations)).
The interface's function *signatures* define the contract. The conformance
witness identifies the exact satisfying function definitions, whether they
come from the `implement` body or the visible enclosing scope. Those definitions
remain ordinary callables on the concrete type.

> Note:
>
> The details of interface declarations---including the deferred associated-type
> and default-requirement forms---are still being refined.

### Generic Interfaces

An interface may declare generic parameters.
See [Generic Declarations](#generic-declarations) for details.

```
interface Collection<Element: Type>
{
    func count(this) -> Int
    func contains(this, value: Element) -> Bool
}
```

Implementation Declarations
---------------------------

An `implement` declaration associates declarations with a type's namespace.
There are two forms: *conformance implementations* that provide an interface conformance for a type, and *plain implementations* that inject declarations into a type's namespace without establishing a conformance.
Neither form binds a source-level name for the implementation declaration itself.
Consequently an implementation declaration cannot be named or selected through ordinary name lookup.

### Interface Conformance

An `implement Interface for Type` declaration provides the implementation of an interface for a specific type:

```
implement Printable for Point
{
    func description(this) -> String
    {
        return "(\(this.x), \(this.y))"
    }
}
```

The expression before `for` must denote a surface interface constructor or an interface specialization that has received all of its written arguments and still awaits a subject.
The expression after `for` supplies that subject.
Together they determine one fully applied protocol proposition.
The unnamed `implement` declaration introduces a conformance template eligible for automatic resolution.
Selecting an applicable template produces a conformance witness of the proposition.
Conformance implementations are collected in a dedicated inventory associated with their containing declaration scope; ordinary name lookup does not discover them.
Automatic resolution determines provider visibility from the logical module that
owns the exact use-site scope. It accumulates provider-level candidates from
every module in that module's transitive provider closure. Within the owning
module, it additionally accumulates candidates from nested declaration scopes
between the use site and the module root. A different module contributes only
its provider-level inventory; its nested lexical scopes do not become visible
merely because the module belongs to the closure.

Before explicit or automatic imports are added, an ordinary non-prelude
module's base provider closure contains the standard prelude and that module
itself. The compiler kernel is not a provider module: ordinary prelude
declarations may wrap kernel facilities, but kernel declarations do not enter
automatic conformance search. Provider visibility is distinct from ordinary
name lookup and does not change its lexical shadowing rules.

A candidate from a nearer scope or different provider module neither shadows
nor outranks another applicable candidate, so overlap across any visible
inventories is ambiguous.
A plain implementation does not enter this inventory because it establishes no conformance.

As in `interface` declarations, a `this` parameter inside an `implement` block may elide its type annotation.
The implicit type is the concrete type named in the `implement` declaration (here, `Point`).

### Plain Implementations

An `implement Type` declaration (without an interface name) injects declarations into a type's namespace:

```
implement Point
{
    func dot_product(this, other: Point) -> Int32
    {
        return this.x * other.x + this.y * other.y
    }

    func origin() -> Point
    {
        return Point(x: 0, y: 0)
    }
}
```

The function `dot_product` has a `this` parameter, so it is callable via both `p.dot_product(q)` and `dot_product(p, q)`.
The function `origin` has no `this` parameter, so it is an *associated function* callable only via `Point.origin()`.

Plain `implement` blocks serve the same organizational role as `impl` blocks in Rust or `extension` declarations in Swift: they group declarations that are conceptually associated with a type, without requiring those declarations to appear inside the type body.

### Satisfying Requirements

An `implement Interface for Type` declaration must provide a satisfying definition for every callable requirement.
The current interface surface has no default requirement bodies, so every requirement is resolved explicitly.
A satisfying declaration is a declaration in its own right, distinct from the requirement declaration whose contract it fulfills.

Semantic checking constructs the template's requirement map once, parametrically, under the implementation's rigid generic telescope.
Declaration-namespace validation precedes requirement selection, so every same-name candidate set considered below is either one declaration or a valid overload set with pairwise-distinct canonical callable signatures.
For each requirement semantic checking substitutes the conformance subject and written interface arguments, leaves any requirement-local generic parameters rigid, and applies these tiers in order:

1. Consider direct named callable declarations in the implementation body with the requirement's name.
   Select the exact match, if one exists.
   If there is no exact match, including when the body contains only inexact declarations with that name, continue to the fallback tier.
2. Starting immediately outside the implementation body, perform ordinary lexical lookup for the requirement's name.
   Consider only the nearest visible same-name declaration set.
   Select the exact match, if one exists; no exact match leaves the requirement unsatisfied.

There can be at most one exact match in either tier: two callables that both
match the same requirement exactly have equivalent canonical signatures and
would already have been diagnosed as invalid redeclarations in their shared
scope. Requirement selection never uses ambiguity or source order to choose
between such declarations.

Once the direct tier selects an exact match, the fallback tier is not examined.
Conversely, an inexact direct declaration does not hide an exact fallback declaration.
Nested anonymous `implement` declarations are not direct named callable declarations for this purpose.

Two callable signatures match exactly when their normalized local generic
telescopes have the same arity, parameter annotations, and constraints modulo
alpha-renaming, their ordered parameter slots have identical external labels
(including identical absence of a label), modes, and definitionally identical
types, and their result types and effects are definitionally identical.
Internal parameter names do not participate in this comparison and may differ;
an implicit `this` parameter is an ordinary positional parameter after
elaboration, and its internal spelling is not identity. Default presence and
default expressions are likewise ignored. Implicit conversions, subtyping,
conformance, overload ranking, source order, and specialization preferences
cannot repair an external-label mismatch or select among matches.

For example, changing the internal name `destination` to `target` still
satisfies this requirement because the external label remains `to`:

```
interface Relocatable
{
    func relocate(to destination: Point, this)
}

implement Relocatable for Sprite
{
    func relocate(to target: Point, this: Sprite)
    {
        this.position = target
    }
}
```

Changing the external label does not satisfy it, even when the parameter types
are identical and an ordinary call could otherwise use the function:

```
implement Relocatable for BadSprite
{
    func relocate(toward target: Point, this: BadSprite)
    {
        this.position = target
    }
}
// error: requirement label `to` does not match declaration label `toward`
```

If neither tier contains a callable with the required name, the requirement is missing; if same-name callables exist but none is exact, their signatures are mismatched.

For example, if a module-scope function already provides the right signature:

```
func description(this: Point) -> String
{
    return "(\(this.x), \(this.y))"
}
```

then the `implement` body can be empty, because the existing function satisfies the `Printable` requirement:

```
implement Printable for Point {}
```

The resulting conformance template records the exact satisfying declaration selected for every requirement.
When automatic resolution selects and specializes that template, the resulting witness records the conformance implementation, its substitutions, and the specialized requirement-to-declaration map.
Later checking and lowering consume that evidence rather than repeating the search.

### Visibility of Declarations Inside `implement`

The direct named declarations inside any `implement` block---whether a plain implementation or a conformance implementation---are visible for lookup on the type.
The anonymous implementation declaration itself does not become a named member of that namespace.
There is no distinction between "interface method" and "regular method" for dispatch or lookup purposes.

The direct declarations form an unordered implementation-body declaration set under the implementation's completed generic telescope.
Every implementation generic parameter is therefore visible throughout the body, but the source order of body declarations gives no declaration lookup or conformance-matching priority.
Direct body membership remains semantically significant because a conformance applies the direct-body-first requirement rule described above.

A function declared inside `implement Printable for Point { ... }` is callable via dot syntax on `Point` values, via qualified lookup as `Point.description(p)`, and via unqualified lookup as `description(p)`, following the same [lookup rules](#lookup-rules) as any other declaration in the type's namespace.

This design avoids a known source of confusion in languages like Swift, where methods declared in a protocol extension may dispatch statically while methods declared directly on a type dispatch dynamically.
In Lace, all declarations in `implement` blocks are treated uniformly.

If two `implement` blocks (or an `implement` block and a module-scope function) introduce declarations with the same name and overlapping signatures, the compiler reports an ambiguity error at the call site.
The developer resolves it by consolidating, renaming, or using the literate model's `(private)` parts to control visibility.

### Generic Implementations

An `implement` declaration may introduce generic parameters immediately after the `implement` keyword, allowing a single implementation to cover a family of types:

```
implement<N: Int, T: Type> Printable for Array<N, T>
    where T: Printable
{
    func description(this) -> String { ... }
}
```

A plain `implement` may also be generic:

```
implement<N: Int, T: Type> Array<N, T>
    where T: Comparable
{
    func sorted(this) -> Array<N, T> { ... }
}
```

The applicability of a generic `implement` block is resolved at the **call site** by solving for the generic parameters, `where` constraints, and callee signature together, rather than by pre-computing which extensions apply to a given type instantiation.
Its requirement map is nevertheless checked once under the rigid generic telescope of the implementation.
Applying the template specializes the stored map; it does not repeat requirement lookup or matching for each instantiation.

See [Generic Declarations](#generic-declarations) for details on generic parameter clauses and constraints.

Constant Declarations
---------------------

A `constant` declaration introduces a named compile-time constant:

```
constant MAX_RETRIES: Int = 3
constant PI: Float = 3.14159265358979
```

The value of a constant must be determinable at compile time.

A `constant` may be generic:

```
constant ZERO<T: Numeric>: T = T.zero
```

See [Generic Declarations](#generic-declarations) for details on generic parameter clauses and constraints.

Alias Declarations
------------------

An `alias` declaration introduces an alternative name for a type:

```
alias StringTriple = Array<3, String>
```

Aliases are transparent: the alias and its underlying type are interchangeable in all contexts.

An `alias` declaration may include a type annotation, though it is typically elided:

```
alias StringTriple: Type = Array<3, String>
```

An `alias` may be generic:

```
alias Pair<T> = (T, T)
```

Conceptually, `alias` and `constant` are closely related: both bind a name to a
compile-time term, using the same expression and value model. An `alias`
specifically promises that its bound term denotes a type, while `constant`
communicates an ordinary compile-time value such as an integer, float, or
string. The distinct keywords clarify the author's intent; they do not imply
separate type-expression and value-expression languages.

The right-hand side of an `alias` is an ordinary Lace expression. It is parsed
and checked using the same expression rules and name lookup as any other term,
and must be usable as a compile-time term that denotes a type. A type annotation
supplies context for checking that expression; it does not select a separate
type-expression grammar.

Alias declarations participate in their enclosing unordered declaration scope,
so an alias may refer to a declaration written later. Because an alias is
transparent, however, it does not introduce a nominal or equi-recursive type.
An alias is ill-formed when evaluating its bound term directly or indirectly
requires evaluating that same alias again. The compiler diagnoses such a
recursive alias cycle. Recursive data structures must instead be introduced
through an appropriate nominal type declaration.

Import Declarations
-------------------

An `import` declaration makes one available module visible through a namespace
binding in the importing module:

```
import collections
```

The imported module remains a distinct namespace. Its declarations are reached
through qualified names such as `collections.SortedMap`; a whole-module import
does not copy those declarations into unqualified lookup.

Each successful import binds one exact available module in the importing
module's root namespace. Repeating the same whole-module import is idempotent;
the compiler may retain every source and automatic-import origin for tools and
diagnostics, but they denote one edge. A same-root value, function, or type
declaration cannot use the imported namespace name. Nested declarations and
local values may shadow a module namespace, while a root namespace may shadow
an inherited prelude declaration.

The initial import form consists of the contextual word `import` followed by
one ordinary user-defined identifier naming a top-level module. Contextual
declaration and statement words may serve as that name, just as they may in
other name positions; built-in literal spellings such as `true` and `false` do
not become names merely because the lexer keeps them identifier-shaped. The
declaration ends with a semicolon, a line break, or the end of the module chunk:

```
import C;
import POSIX
```

Imports are module-level declarations, not statements or members of a type or
`implement` body. When referenced from module declaration context, a literate
declaration scrap contributes its definitions to that same context, so a
whole-module import may be written in such a definition just like any other
module declaration. A declaration scrap referenced inside an `implement` body
does not escape that nested placement and therefore cannot contribute an
import. A missing module name ends at the line boundary after `import`; it does
not consume the first declaration on the following line as its name.

Only modules available in the selected [language and build
environment](../environment.md) can be imported. Environment availability and
automatic import are separate from ordinary module visibility: an available
module may still require a written import, while an automatically imported
core module remains an ordinary source dependency rather than part of the
compiler kernel.

Module namespaces are direct. If `application` imports `collections`, and
`collections` imports `ordering`, `application` does not thereby acquire an
`ordering` namespace. This initial form has no reexports. Provider-level
operators, conformances, and implicit conversions do follow the checked import
graph transitively, because those facilities are explicitly non-lexical and
must agree on one complete visibility closure. Imported ordinary functions and
types still require qualified lookup.

Qualified lookup resolves the namespace binding to one exact module identity
before looking up the member. It searches only that module's own root
declarations: it does not search declarations inherited from the target's
prelude and does not follow modules imported by the target. Thus, if
`application` imports `collections`, `collections.Sort` may name a direct
declaration of `collections`, but it cannot accidentally select a prelude
declaration or a declaration belonging only to `ordering`.

The current prototype elaborates direct qualified type-valued declarations
(including transparent aliases), direct qualified function calls, and explicit
generic application to a qualified function such as
`collections.make<Int32>()`. Unique, overloaded, inferred-generic, and
explicitly specialized functions all retain their exact module-owned
declaration identity through HIR. A local binding for the qualifier shadows the
module namespace before this lookup. Private module members are absent from
the candidate set, and a known nongeneric qualified callable diagnoses that it
does not accept explicit generic arguments rather than falling back to type or
value-member lookup. Qualified module members used as standalone runtime
values, qualified construction of nongeneric structs, and longer dotted paths
remain explicit capability errors.

Child or dotted module paths, package-loading and package-discovery rules,
selective forms such as `from collections import SortedMap`, import aliases,
reexports, and public/private export policy are not yet specified. These forms
are rejected rather than being partially interpreted as whole-module imports.

Subscript Declarations
----------------------

Subscript operations are declared using `func []`, following the same pattern as other operator functions.
The `this` parameter identifies the value being subscripted; the remaining parameters correspond to the indices inside the brackets at the call site.

There are several flavors of subscript declaration, representing progressive levels of complexity and flexibility.

### Value Getters

The simplest form is a pure getter that returns an element by value:

```
func [](this: MyCollection, index: Int) -> Element
{
    return this.storage[index]
}
```

At the call site, `my_collection[i]` calls this function, passing `my_collection` as `this` and `i` as `index`.
The result is a copy of the element.

This form is straightforward and sufficient when the caller only needs to read a value and the element type is cheaply copyable.
It does not support writing back through the subscript (`my_collection[i] = new_value` would not compile).

### By-Reference Getters

A subscript may return a *borrow* rather than a value, allowing the caller to access the element in place without copying.
This is analogous to returning a `ref` in C# or a reference in C++.

A read-only borrow allows the caller to read the element without copying, but not to modify it:

```
func [](this: MyCollection, index: Int) -> ref Element
{
    return ref this.storage[index]
}
```

A mutable borrow additionally allows the caller to modify the element through the subscript:

```
func [](this: inout MyCollection, index: Int) -> inout Element
{
    return ref this.storage[index]
}
```

With the mutable form, `my_collection[i] = new_value` and `modify(inout my_collection[i])` are both valid.

These examples describe the intended behavior once user-declared borrowed
subscript results can form places. Their exact writable-place formation and
assignment rules remain deferred. The structural fixed-Array subscript is a
compiler-owned exception: indexing a writable local- or
direct-`inout`-parameter-rooted Array projects a checked element place under
the fixed-Array rules, without selecting a user-declared accessor.

By-reference getters are limited to returning borrows of storage that outlives the call frame---they cannot return references to temporaries or locally computed values.
The lifetime of the returned borrow is tied to the lifetime of the `this` argument at the call site: as long as the borrow of the element is live, the borrow of the collection is extended to cover it.

> Note:
>
> The exact syntax for borrow types (`ref`, `inout`, etc.) is still being refined.
> The examples above use `ref` for an immutable borrow and `inout` for a mutable borrow as placeholders.

### Accessor Coroutines

The most flexible form of subscript is an *accessor*---a special-purpose coroutine that `yield`s a borrow to the caller, and resumes after the caller is done with it.
This allows the subscript implementation to perform setup before yielding and cleanup (including write-back) after.

A read-only accessor yields an immutable borrow:

```
accessor func [](this: MyCleverArray, index: Int)
    yields Element
{
    var tmp: Float = decompress(this.compressed_storage[index])
    yield tmp
}
```

A read-write accessor yields a mutable borrow and can perform write-back when control returns:

```
accessor func [](this: inout MyCleverArray, index: Int)
    yields inout Float
{
    var tmp: Float = decompress(this.compressed_storage[index])
    yield tmp
    this.compressed_storage[index] = compress(tmp)
}
```

In the read-write case, the caller may modify the yielded value (here, `tmp`).
When the caller's use of the borrow ends, control returns to the accessor, which can observe any modifications and write the value back to the underlying storage in whatever form is appropriate.

This mechanism solves the problem that plagues C++ `operator[]` implementations: a type that stores data in a different internal representation (compressed, packed, reduced precision, etc.) can expose clean read-write access to elements *as if* they were of the exposed type, with automatic conversion in both directions.

### Choosing a Flavor

The compiler uses bidirectional type checking to select among the available subscript declarations based on how the result is used at the call site.
If a subscript result is only read, a read-only form (value getter, immutable borrow, or read-only accessor) is preferred.
If the result is written to or passed as a mutable borrow, a mutable form is required.

This means a type may provide multiple subscript declarations---for example, both a simple value getter for the common read case and an accessor coroutine for the mutation case---and the compiler will select the appropriate one at each call site.

For copyable types, the distinction between returning a value and returning an immutable borrow is primarily an optimization choice, and the compiler may treat them interchangeably.
For non-copyable types, borrow semantics become the default and the distinction is meaningful.

### Subscripts with Multiple Indices

Subscripts may take multiple index parameters, which correspond to comma-separated arguments inside the brackets:

```
func [](this: Matrix, row: Int, col: Int) -> Float
{
    return this.data[row * this.cols + col]
}
```

At the call site: `my_matrix[r, c]`.

### Generic Subscripts

Subscripts may be generic, with the generic parameter clause following `[]`:

```
func []<V>(this: JSONObject, key: String) -> V
    where V: Decodable
{
    ...
}
```

> Note:
>
> The precise syntax and semantics of accessor coroutines---including the `accessor` modifier, `yield`/`yields` keywords, lifetime rules, and interaction with the borrow system---are still being refined.
> The descriptions above represent the intended design direction, not a final specification.
> The simpler forms (value getters and by-reference getters) are expected to be stable earlier than the accessor coroutine mechanism.

### Relationship to Properties

The accessor mechanism described above---value getters, by-reference getters, and accessor coroutines---applies equally to property declarations.
See [Property Declarations](#property-declarations) for details.

Property Declarations
---------------------

A *property* is a named attribute that provides computed or mediated access to state.
A property declaration is an ordinary `func` declaration with the `property` modifier.
A property function must have exactly one parameter, which must be a `this` parameter:

```
property func height(this: Rectangle) -> Float
{
    return this.max.y - this.min.y
}
```

A property function remains callable as a regular function (`height(r)`), but when accessed via dot syntax on the `this` value, the call parentheses are omitted:

```
let h = r.height
```

This means that `r.height` and `height(r)` are equivalent.

### Property Flavors

Properties support the same progression of flavors as subscripts, allowing increasingly flexible access patterns.

**Value getter.**
The simplest form, shown above, returns a value by copy.
It is read-only: `r.height = 10.0` would not compile.

**By-reference getter (read-only).**
A property may return an immutable borrow, allowing the caller to access the value in place:

```
property func name(this: User) -> ref String
{
    return ref this.stored_name
}
```

**By-reference getter (mutable).**
A property may return a mutable borrow, enabling both reading and assignment through the property:

```
property func name(this: inout User) -> inout String
{
    return ref this.stored_name
}
```

With this declaration, `user.name = "Alice"` compiles and modifies `stored_name` in place.

This is intended behavior once borrowed property results can form places. The
exact writable-place formation and assignment rules for properties are
deferred; the initial assignment contract covers only writable local or
direct-`inout`-parameter places and aggregate projection paths rooted at either
kind. Those paths may contain stored-field, tuple-element, and structural
fixed-Array element projections, but not borrowed property results.

**Read-only accessor coroutine.**
A `property accessor func` may yield an immutable borrow, performing setup or conversion before yielding:

```
property accessor func display_name(this: User)
    yields String
{
    var result = format_name(this.first_name, this.last_name)
    yield result
}
```

**Read-write accessor coroutine.**
A `property accessor func` may yield a mutable borrow and perform write-back when control returns:

```
property accessor func temperature_fahrenheit(this: inout Sensor)
    yields inout Float
{
    var fahrenheit = this.celsius * 9.0 / 5.0 + 32.0
    yield fahrenheit
    this.celsius = (fahrenheit - 32.0) * 5.0 / 9.0
}
```

Here, reading `sensor.temperature_fahrenheit` converts from the internal Celsius representation, and assigning to it converts back.

### Choosing Among Flavors

As with subscripts, the compiler uses bidirectional type checking to select among available property declarations based on how the result is used at the call site.
A type may provide both a value getter for the common read case and an accessor coroutine for mutation, and the compiler will select the appropriate one.

### Generic Properties

A property may be generic:

```
property func parsed_value<T>(this: JSONField) -> T
    where T: Decodable
{
    return T.decode(from: this.raw_text)
}
```

> Note:
>
> The property modifier, its interaction with accessor coroutines, and the precise rules for when parentheses may be omitted are still being refined.
> The examples above represent the intended design direction.

Operator Declarations
---------------------

An `operator` declaration introduces a new operator symbol and specifies its
fixity and, for infix operators, its precedence group.
This design follows Swift's model of separating operator *declaration* (which establishes the symbol, fixity, and precedence) from operator *implementation* (which is an ordinary `func` declaration using the operator symbol as its name; see [Operator Functions](#operator-functions)).

An infix operator is declared with the `infix` modifier and a precedence group:

```
infix operator ** : ExponentiationPrecedence
```

The identity model reserves corresponding prefix and postfix declaration forms
for their future metadata-backed features:

```
prefix operator √
postfix operator °
```

Prefix and postfix operators do not belong to a precedence group, since precedence only governs the relative binding of infix operators.

An operator declaration is non-overloadable metadata keyed by the exact pair
`(fixity, spelling)`. Consequently, `prefix operator -` and `infix operator -`
have distinct keys, while two visible `infix operator -` declarations conflict.
Each valid declaration owns a stable program identity. An infix declaration records the
stable identity of its precedence group rather than merely retaining the
group's source spelling.

The named precedence group must resolve to exactly one visible group declaration
under the provider-closure rules below. A missing or multiply provided group is
a declaration error rather than a reason to invent a group or choose one by
source order:

```
infix operator ** : MissingPrecedence // error: no such precedence group
```

Metadata visibility is determined from the complete *provider closure* of the
logical module that owns the exact use-site scope: that module and its visible
imported or built-in providers, followed transitively through those providers.
Every operator key must identify exactly one distinct declaration throughout
that closure. Reaching the same declaration identity through more than one
import or re-export path still finds one declaration; reaching distinct
declarations with the same key is an error even if their source text is
structurally identical.

Operator metadata does not participate in ordinary lexical shadowing. A nested
or more local declaration cannot replace metadata supplied by the provider
closure, and source or import order cannot choose among duplicates. In
particular, code may add ordinary function overloads that implement a visible
standard operator, but it may not redeclare that operator's metadata or create
a second declaration that impersonates it.

`precedence` and `operator` declarations consequently occur only at provider
level. They are not permitted inside an `implement` body: an implementation may
add ordinary operator functions for metadata already visible through its
provider closure, but it cannot create implementation-local metadata. This
restriction keeps metadata visibility independent of the lexical scope in
which a particular overload is found.

> The current prototype gives each ordinary logical module a provider closure
> containing the embedded prelude, every transitively imported provider module,
> and that module itself. Physical chunks are not separate closure members. The
> kernel is excluded. One checked import graph expands operator metadata and
> matching callables, conformances, and implicit conversions atomically; import
> or source order never ranks competing providers.

For example, the second declaration here is an error rather than a harmless
redeclaration or a new overload:

```
infix operator ** : ExponentiationPrecedence
infix operator ** : ExponentiationPrecedence // error: duplicate metadata
```

Once an infix operator is declared, it can be implemented by writing a
function with the matching symbol and fixity:

```
infix func **(base: Float, exponent: Float) -> Float { ... }
```

After an operator's metadata identity has been selected, its matching callable
overloads come from the same provider closure and are compared by ordinary
overload applicability and ranking. A callable attached to the same inherited
operator identity in a sibling module is not a candidate unless that module is
in the use site's closure. This provider filter is specific to operator
notation; it does not change ordinary unqualified identifier lookup.

The standard library uses this mechanism for the currently selected arithmetic
and comparison operators. Additional arithmetic, logical, and bitwise metadata
is deferred. User-defined infix operators follow the same mechanism: declare
the operator, then implement it with one or more `func` declarations
(potentially generic).

The initial implementation parses, indexes, and executes only infix operator
declarations and their by-value functions. A token classified as prefix or
postfix, apart from dedicated language syntax such as `not`, is diagnosed as an
unsupported fixity until the corresponding metadata-backed feature is
specified and implemented. Its familiar spelling does not provide fallback
built-in meaning.

Precedence Group Declarations
-----------------------------

A *precedence group* declaration defines the relative precedence and associativity of a group of infix operators.
This follows the Swift model, where precedence is defined by named groups rather than numeric levels.

```
precedence ExponentiationPrecedence
{
    higher_than: MultiplicationPrecedence
    associativity: right
}
```

A precedence group may specify:

* **`higher_than`** and/or **`lower_than`**: one or more other precedence groups that this group binds more tightly or more loosely than. Multiple names in one clause are separated by commas; the initial grammar does not admit a trailing comma. These define a partial order on precedence.
* **`associativity`**: one of `left`, `right`, or `none`. Determines how a chain of operators from the same group is parenthesized. An associativity of `none` means the operators cannot be chained without explicit parentheses.

A clause ends with an explicit semicolon, a line break before the next clause,
or the closing brace. A semicolon permits another clause on the same line.
Either relation clause may be repeated; syntax preserves every written clause
and semantic validation combines all of their directed edges.

Omitting `associativity` means `none`. A group may have at most one
associativity clause; repeating it is a declaration error even when the values
agree, and conflicting values are also errors.

Precedence-group metadata is non-overloadable and keyed by its declared name.
It has the same provider-closure uniqueness and no-shadowing rules as operator
metadata: repeated paths to one stable declaration identity are harmless, but
two distinct visible declarations named `AdditionPrecedence` conflict.
Each provider closure has its own precedence graph. Relation paths contribute
only where every declaring module is a member of that closure, so declarations
split across sibling modules neither order one another's operators nor combine
into a program-wide cycle.

Precedence declarations are unordered and may refer to groups declared later:

```
precedence AdditionPrecedence
{
    lower_than: MultiplicationPrecedence
    higher_than: ComparisonPrecedence
    associativity: left
}

precedence ComparisonPrecedence { associativity: none }
precedence MultiplicationPrecedence { associativity: left }
```

Each `higher_than` or `lower_than` item contributes a directed, identity-based
edge from the more tightly binding group to the less tightly binding group.
Repeating the same directed relation is idempotent, including when one clause
says `A higher_than B` and another says `B lower_than A`. Implementations may
lint that redundancy, but it is not a conflicting declaration. An unknown group
name, a self-edge, or any direct or indirect cycle is an error:

```
precedence A { higher_than: B }
precedence B { higher_than: A } // error: A and B form a cycle
```

The resulting graph is a partial order, and comparisons use its transitive
closure. Declaration order and table order never supply an unstated edge. See
[Operator Precedence](./expressions.md#operator-precedence) for the association
algorithm and examples.

The currently selected standard precedence groups and their member operators
are listed in the
[Expressions](./expressions.md#standard-operators-and-precedence-groups)
chapter. Further arithmetic, logical, and bitwise groups remain future library
surface rather than implicit members of this partial order.

Generic Declarations
--------------------

Several declaration forms may be parameterized with *generic parameters*.
This section describes the shared syntax for declaring and constraining those
parameters. Each declaration form separately determines whether it accepts a
generic parameter clause.

### Generic Parameter Clauses

A *generic parameter clause* is a comma-separated list of parameter declarations enclosed in angle brackets (`<` ... `>`), placed after the name of the declaration:

```
func first<N: Int, T>(items: Array<N, T>) -> T { ... }

func preserve<N: Int32, T: Type>(value: T) -> T
{
    return value
}
```

Each generic parameter is a typed compile-time binding. Syntactically, a
parameter is an identifier followed by an optional `:` and an ordinary
expression. The syntax `Name: Type` introduces a type parameter, while
`N: Int` introduces an integer-valued parameter. A later parameter's type may
refer to earlier generic parameters.

The annotation may be omitted for a type parameter: `<T>` is sugar for
`<T: Type>`. When the expression after `:` resolves to a surface interface
constructor or a specialization awaiting its subject rather than to a type,
the binder is also conformance sugar. Semantic checking supplies the new
parameter as that subject. Thus `<T: Printable>` means
`<T: Type> where T: Printable`, and `<T: Collection<Element>>` requires a
witness of the proposition formed by supplying `T` to
`Collection<Element>`. The shorthand is accepted because it is common and
readable even though `:` also introduces the declared type in `<N: Int>`.
Name resolution and semantic classification of the expression after `:`
determine which meaning applies.

A generic parameter clause must contain at least one parameter. A trailing
comma is permitted, as in `<N: Int, Element,>`.

Generic parameters form an ordered telescope. While checking one parameter's
annotation, parameters written earlier in the same clause are visible, but the
parameter itself and parameters written later are not. Names must be unique
within one clause. For example, `V: T` is valid in `<T: Type, V: T>`, while
`<T: U, U: Type>` is invalid because `U` is not yet visible when `T` is
introduced.

The names bound by a generic parameter clause are reserved throughout that
clause. A self or later reference is therefore an error even if an enclosing
scope contains another declaration with the same spelling; it does not fall
through to that enclosing declaration. This rule keeps the meaning of an
annotation stable when a binder is added to or reordered within a telescope.

Only the order inside the telescope controls this visibility. The enclosing
declaration scope is unordered: an annotation may name a module declaration
written later in the same module, just as it may name one written earlier.

After the complete telescope has been established, all of its parameters are
visible throughout the declaration that the generic clause parameterizes,
including the declaration's signature and body. That declaration must be valid
parametrically: its implementation must type-check for every substitution that
satisfies the parameter annotations and declared constraints. A generic
definition cannot rely on facts that hold only for one particular
specialization.

The semantic signature keeps each parameter's declared type separate from an
ordered list of requirements. In particular, the declared type of `T` in
`<T: Printable>` is `Type`; the corresponding `Printable for T` proposition is
a separate requirement. While checking the generic body, each requirement
supplies an abstract conformance witness. The body is checked once against
those rigid parameters and abstract witnesses rather than being re-checked for
each application.

### Where Clauses

A declaration with generic parameters may use a `where` clause to impose
additional constraints on them. The clause follows the complete
declaration-specific header or callable signature and appears immediately
before the declaration's body. It does not necessarily appear immediately
after the generic parameter clause; a function's parameter and result clauses,
for example, precede its `where` clause:

```
func sort<N: Int, T: Type>(items: Array<N, T>) -> Array<N, T>
    where T: Comparable
{
    ...
}
```

A `where` clause consists of the keyword `where` followed by a comma-separated list of constraints.

### Constraints

A *constraint* restricts the compile-time values that may be substituted for a generic parameter.
The following forms of constraint are anticipated:

* **Conformance constraints** resolve the expression after `:` as a surface
  interface constructor or specialization, supply the subject expression on
  the left, and require a witness of the resulting protocol proposition:
  `T: Comparable`.
* **Same-type constraints** require that two types be identical: `T == U` or `T.Element == Int`.

The full set of supported constraint forms is still being refined.

Every generic application must supply one implicit conformance witness for
each requirement, in declaration order. If the application occurs in a
generic body that already assumes the same normalized proposition, that
abstract witness is forwarded. Otherwise the compiler searches the conformance
templates visible from the application. No applicable template is a missing
conformance error; multiple applicable templates are an ambiguity error.
Source order and lexical distance do not choose between otherwise applicable
templates.

Implicit witnesses are part of the semantic specialization even though they
are not written inside the source argument list. Two applications have the
same specialization identity only when both their explicit compile-time
arguments and their implicit evidence arguments are identical. Checked calls
retain those evidence arguments so later lowering consumes the conformance
that semantic checking selected instead of repeating conformance search.

Types as Namespaces
-------------------

Every type declaration (`struct`, `enum`, `record`) defines a *namespace*.
Declarations are placed in a type's namespace in two ways:

1. **Auto-generated members**: the synthetic memberwise constructor for a
   `struct` and the case construction operations of an `enum` are automatically
   part of the type's namespace.
2. **`implement` blocks**: declarations inside an `implement Type { ... }` or `implement Interface for Type { ... }` block are placed in the type's namespace.

Type bodies themselves contain only data: fields for `struct` and `record`, cases for `enum`.
Functions, properties, constants, and other declarations that should be associated with a type are placed in `implement` blocks.

Namespace membership is orthogonal to dot-call syntax.
The `this` parameter determines whether a function can be called with dot syntax (`p.f(...)`), regardless of which namespace the function lives in.
Namespace membership determines whether a function can be found via qualified lookup (`Point.f`).
Both, neither, or either may apply to a given function.

### Lookup Rules

Lace defines three modes of name lookup, reflecting the different ways a declaration may be referenced:

**Qualified lookup** (`Point.f`): searches the namespace of `Point` only.
This is how you reach associated functions, constructors, and any other declarations that live in the type's namespace.

**Dot-call lookup** (`p.f(...)`): searches broadly.
When the compiler encounters `p.f(...)`, it considers all functions named `f` that have a `this` parameter whose type matches `p`---whether those functions live in the namespace of `p`'s type, at module scope, or in the namespace of some other type.
This is the mechanism that keeps dot-call syntax universal: a function with `this: Point` is callable via `p.f(...)` regardless of where it was declared.

**Unqualified lookup** (`f(...)`): searches module scope and, for functions that have a `this` parameter, also searches type namespaces.
A function in a type's namespace is a viable candidate for unqualified lookup only if it has a `this` parameter and a corresponding argument at the call site matches that parameter's type.
Functions in type namespaces that have no `this` parameter are *not* found by unqualified lookup---they must be reached via qualified lookup (`Point.origin()`).

This rule keeps `f(x)` and `x.f()` as close to equivalent as possible.
A function declared inside `implement Point { ... }` with a `this` parameter can be called as `p.dot_product(q)`, `Point.dot_product(p, q)`, or simply `dot_product(p, q)`.

### Associated Functions

A function in a type's namespace that has no `this` parameter is an *associated function*.
It is callable only via qualified lookup:

```
implement Point
{
    func origin() -> Point
    {
        return Point(x: 0, y: 0)
    }
}

let p = Point.origin()
```

No `static` keyword is needed.
The absence of a `this` parameter is sufficient to distinguish associated functions from functions that operate on a value of the type.

### Constructors

A `struct` has exactly one synthesized *memberwise constructor*. The
constructor has a stable identity owned by the nominal struct and lives in the
struct's type namespace. It is invoked by calling the type name:

```
let point = Point(x: 1, y: 2)
```

The constructor has one parameter for each field in field declaration order.
Every parameter is required and has an external label equal to its field name.
Its internal parameter identity is synthesized and anonymous rather than a
source name. Consequently, even a field named `this` does not synthesize a
receiver or make the constructor available through dot-call lookup:

```
struct Envelope
{
    let this: Int32
}

func enclose(value: Int32) -> Envelope
{
    return Envelope(this: value)
}
```

The synthetic constructor is not an ordinary `func` declaration and has no
fabricated body. Calling the type selects this struct-owned identity directly;
it does not search an unrelated ordinary function overload set. User-defined
constructors and record construction are deferred, so they neither add
candidates nor replace the synthetic constructor in the currently specified
language.

Enum cases follow the same construction-operation boundary: qualification by
the owning enum selects a stable case identity, and invoking it produces the
owning enum type. Neither a synthesized struct constructor nor an enum case
operation is a first-class `Func` value. Code that needs a callable value must
write an explicit anonymous `func` wrapper, which leaves the selected
construction and parameter labels visible in source.

The constructor is visible at a call site only when the struct and every one of
its fields are visible there. A private field therefore hides the complete
memberwise constructor from a client rather than producing a constructor that
could omit or bypass that field. See [The Public
Interface](../literate/packages.md#the-public-interface).

Construction initializes every field exactly once before the struct value
exists. Field defaults and omitted memberwise arguments are not part of this
contract. Argument correspondence, diagnostics, conversions, and evaluation
order are specified under [Constructor
Calls](./expressions.md#constructor-calls).

### Type-Header Conformance (Deferred)

The currently specified language expresses conformance only through a separate
`implement Interface for Type` declaration. A conformance list in a `struct`,
`enum`, or `record` header is reserved for future specification and does not
implicitly populate the type namespace.

Visibility
----------

The Lace code language does not provide any dedicated syntax for controlling the visibility of declarations.
There are no `public`, `private`, `internal`, or similar modifiers.

Instead, visibility is governed entirely by the literate programming model, at the granularity of entire *documents*.
If a document is visible to some body of code, then all declarations in that document are also visible to that code.
If the document is not visible, none of its declarations are visible.

This means that the author controls visibility by choosing *where* a declaration is written, not by annotating it with a keyword.
A declaration that belongs to the public API of a module is placed in one of the module's public-facing documents (e.g., those under an `api/` directory).
A declaration that is an internal implementation detail is placed in a document that is not visible beyond the module.

Note that Lace deliberately models *visibility* rather than *accessibility*.
An invisible declaration is not merely inaccessible---it is as if it does not exist from the perspective of code that cannot see its document.
This avoids a class of subtle issues that arise in languages (such as C++) where a declaration can be visible but not accessible, potentially affecting overload resolution or name lookup even though the programmer cannot use it directly.

See the [Packages](../literate/packages.md) chapter for details on how document organization and package structure determine which documents are visible to which code.
