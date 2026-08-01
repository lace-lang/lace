Statements
==========

Statements are the building blocks of executable code inside function bodies and other block contexts.
This chapter describes the forms of statement syntax in Lace.

Variable Bindings
-----------------

A `let` or `var` statement checks and evaluates an initializer and applies a binding pattern to its result:

```
let <binding-pattern> = <expression>
var <binding-pattern> = <expression>
```

Each name introduced by the pattern denotes a typed local
[place](./types.md#places-and-stored-types).
A name introduced by `let` denotes a readable but non-writable place after
initialization. A name introduced by `var` denotes a readable and writable
place for the remainder of its scope. Pattern components that introduce no
name, such as the wildcard `_`, create no place.
Inside a function body, `let` and `var` are statement forms rather than declaration forms.
Most declaration forms are intentionally not allowed in statement contexts, so Lace code keeps helper functions, helper types, and other named declarations at module scope or in another explicit declaration context.

### Simple Bindings

The most common binding patterns are a single name or the wildcard `_`,
optionally accompanied by a whole-pattern type annotation:

```
let count = items.length
let count: Int = items.length
var total: Int = 0
let _ = compute_and_log()
var _: Int = narrow_integer
```

The initializer is checked and evaluated exactly once. It is checked in the
scope before the binding, as specified under
[Sequential Statement Scopes](#sequential-statement-scopes), so the new name
cannot affect its own initializer.

For an unannotated named binding, the initializer supplies its own type without
an expected type from the binding or from later uses of the local. The
initializer must produce a data value. If it designates a readable place, the
value-required initializer context reads that place, and the resulting value's
data type becomes the new place's stored type. A borrow, reference, type value,
or other non-data term synthesized by the initializer is not silently stripped
or converted into storable data merely because it appears in a named binding.

For an annotated binding `pattern: T`, the type expression must denote a data
type. The initializer is checked against expected type `T`; its data value is
subject to identity evidence or the ordinary single contextual conversion
before being stored or discarded. Identity evidence executes no operation. If
a user-defined conversion is selected, that operation executes exactly once
and may have effects or fail to continue normally. The annotation is not a
runtime type test.

An unannotated whole-pattern wildcard supplies no expected type and may discard
any term that can synthesize its own meaning, including a compile-time term.
When its initializer synthesizes a readable place, the binding reads the place
before discarding the resulting value:

```
let _ = Int                       // valid: discard a compile-time type term
let _ = []                        // error: the empty literal needs context
let _: Array<0, Int> = []         // valid: check with context, then discard
let _: Int = narrow_integer       // convert once, then discard
```

An annotated wildcard still requires a data type and performs the same
contextual conversion as an annotated named binding, but it creates no place.
`var _` and `var _: T` have the same discard semantics as their `let` forms;
the `var` keyword grants no capability when there is no place. An implementation
may warn that `var` is unnecessary in such a statement.

### Destructuring Bindings

A binding pattern may destructure a composite value.
For example, a tuple can be decomposed into its elements:

```
let (x, y) = get_position()
var (first, rest) = split(items)
```

The wildcard pattern `_` may be used to ignore a component:

```
let (_, second) = pair
```

The initializer is checked and evaluated exactly once before decomposition.
Tuple elements are then presented to their child patterns in ordinal order;
the act of destructuring does not invoke an element-wise conversion. A
whole-pattern ascription may contextually convert the initializer once before
that decomposition. Every identifier leaf under `let` introduces an immutable
local place, while every identifier leaf under `var` introduces an independent
writable local place. A wildcard leaf introduces no place and does not require
the compiler to materialize an otherwise-unused element projection.

See the [Patterns](./patterns.md) chapter for the full grammar of binding patterns.

### Mutability

A `var` binding may be reassigned:

```
var x = 0
x = x + 1
```

A `let` binding may not.
Once a `let` binding has been initialized, its local place cannot be written.
This restriction is not deep immutability: it does not by itself prevent
mutation through a separate place or explicit reference that reaches related
state.

### Sequential Statement Scopes

A function body and every nested statement block have a **sequential statement
scope**. A `let` or `var` statement is checked in the environment immediately
before that statement: none of the names in its binding pattern is visible in
the pattern's annotations or initializer. After the complete statement has
been checked, all names introduced by its pattern enter the scope together and
remain active through the rest of that scope. This semantic order is
independent of runtime reachability; it also governs name resolution while the
compiler checks unreachable code for diagnostic recovery.

```
func choose(outer: Int)
{
    let inner = outer // `outer` is the parameter
    do
    {
        use(inner) // the active local from the enclosing body
        let inner = inner + 1 // the initializer sees that outer local
        use(inner) // the nested local
    }
    use(inner) // the outer local again
}
```

All names introduced by one pattern must be distinct. Introducing a name that
already belongs to the same statement scope is also an error, even when the
later statement would not execute. A nested statement scope may shadow an
active binding from an enclosing scope. Because a new binding does not become
active retroactively, a use earlier in the nested scope continues to resolve
to an active outer binding rather than to the later shadow:

```
func invalid_duplicates()
{
    let (left, left) = pair() // error: `left` repeats in one pattern
    let value = 1
    let value = 2 // error: duplicate in this statement scope
}

func shadowing(value: Int)
{
    do
    {
        consume(value) // the parameter remains active here
        let value = value + 1
        consume(value) // the nested local is active here
    }
}
```

Ordinary identifier lookup searches active lexical value bindings from the
innermost scope outward. An active local or value parameter shadows declaration
lookup completely; the compiler does not add a same-named module declaration
as an overload candidate. Only when ordinary lookup finds no meaning may the
compiler look ahead to report a focused use-before-binding diagnostic. That
diagnostic lookahead is limited to a later binding whose lexical region would
have covered the use had the binding appeared earlier. It never makes the
future binding visible and never changes the meaning of a use that already
resolves:

```
func invalid_order()
{
    consume(answer) // error: use of `answer` before its binding
    let answer = 42
}
```

A local remains local to its lexical statement scopes. It does not enter the
containing document or module, and it is never visible in an unrelated
function body. A lexically nested closure may capture an active local according
to the [closure capture rules](./expressions.md#closures-and-captures); that is ordinary
lexical nesting, not escape into an unrelated function.

```
func owner()
{
    let private_to_owner = 1
}

func unrelated()
{
    consume(private_to_owner) // error: no such binding is visible here
}
```

The binding points settled here are the internal names of ordinary function
value parameters and names introduced by `let`, `var`, and `guard` bindings.
The wildcard `_` introduces no name. Labels, generic parameters, loop binders,
branch-condition binders other than `guard`, catch bindings, match-arm
bindings, and closure parameters follow the rules of their owning features;
this section does not settle their exact introduction points. The type,
value-versus-place, and mutability behavior of a resolved local are separate
from this lexical-scope contract.

Expression Statements
---------------------

An expression may appear as a statement.
The expression of an expression statement must be of type `Unit`, or have a source type that is statically known to be uninhabited, such as the built-in `Never` type:

```
print("hello")
do_something()
```

Evaluating an expression with a statically known uninhabited source type has no normal continuation.
It therefore affects [reachability](#control-flow-summaries-and-reachability); contextual conversion does not turn it into a value that may be silently discarded.

If the programmer wishes to evaluate an expression that returns a non-`Unit` value purely for its side effects, the result must be explicitly discarded with a wildcard binding:

```
let _ = compute_and_log()
```

This makes the intent to discard a value visible to both human readers and tooling.
As with other wildcard bindings, an unannotated discard supplies no expected
type to its initializer. A contextual expression that cannot synthesize a type
therefore requires an annotation or another source of expected type.

> **Deferred design**
>
> A future version of Lace may introduce a modifier or annotation that can be applied to a `func` declaration to indicate that its result may be discarded at the call site without requiring `let _ = ...`.

Preconditions
-------------

The standard prelude declares the ordinary operation
`func precondition(condition: Bool) -> Unit`. Its argument is evaluated once,
in the ordinary source order for call arguments. When the resulting value is
`true`, the operation returns the unique `Unit` value. When it is `false`,
execution traps and has no normal continuation:

```
func use_positive(value: Int)
{
    precondition(0 < value)
    // Reached only when the checked condition was true.
}
```

The first precondition facility does not carry a message and cannot be caught,
recovered from, or observed through unwinding. It does not imply an exception,
assertion hierarchy, logging service, or general behavioral-contract system.
Its trap requires no C library, foreign symbol, runtime provider, or other
native input.

A compiler may diagnose a precondition failure as a static error when the
source construct that owns the check makes failure inevitable whenever
execution reaches it. The language does not require interprocedural proof or
constant propagation through an ordinary call. In particular, a runtime call
is not rejected merely because optimization could later prove its condition
false; if execution reaches a dynamically false precondition, it must trap.

Assignment Statements
---------------------

An assignment statement uses `=` to update an existing writable place:

```
x = 42
```

The assignment behavior defined here applies when the left-hand side is either
a local identifier, a direct `inout` parameter, or a chain of stored-field,
tuple-element, and structural fixed-Array element projections rooted at either
kind of place.
The complete expression must designate a writable place.
A local introduced by `let` is a place, but it is not writable.
A value parameter is a value rather than a place, while an `inout` parameter is writable for the duration of its direct synchronous invocation.
A literal, call result, or other value is not a place and cannot be an assignment destination:

```
let fixed = 0
fixed = 1               // error: `fixed` is not writable
make_value() = 1        // error: a call result is not a place

var count: Int32 = 0
count = true             // error: `Bool` does not match `Int32`
```

### Stored-Field Places

A stored-field projection is a place only when its base is a place. It is
writable only when the root place is writable and every field traversed by the
projection is declared `var`. These conditions apply to the complete path, not
only to the final field:

```
struct Inner
{
    var value: Int32
}

struct Outer
{
    var changing: Inner
    let fixed: Inner
}

func demonstrate_field_places()
{
    var outer = Outer(
        changing: Inner(value: 1),
        fixed: Inner(value: 2))
    outer.changing.value = 3 // valid: writable root and all-`var` path
    outer.fixed.value = 4    // error: the path traverses `let` field `fixed`

    outer = Outer(
        changing: Inner(value: 7),
        fixed: Inner(value: 8)) // valid: writes `outer`, not `outer.fixed`

    let frozen = outer
    frozen.changing.value = 5 // error: the root local is not writable

    Outer(
        changing: Inner(value: 1),
        fixed: Inner(value: 2)).changing.value = 6
    // error: the temporary base is a value, not a place
}
```

A field's `let` restriction applies to writes through that projection path. It
does not prevent replacing an enclosing writable local as a whole, as the
second write to `outer` demonstrates.

### Tuple-Element Places

A tuple-element projection is a place only when its base is a place. Unlike a
nominal stored field, a tuple element has no independent `let` or `var`
declaration. Projecting an element therefore preserves the base place's read
and write capabilities without adding another mutability restriction:

```
struct Payload
{
    var pair: Tuple<Int32, Unit>
}

func demonstrate_tuple_places(input: Payload, replacement: Int32)
{
    var local = input
    local.pair.0 = replacement // valid: writable root and `var` field
    local.pair.1 = ()          // valid: Unit remains a logical element place

    let frozen = local.pair
    frozen.0 = replacement     // error: the root local is not writable
}
```

Stored-field and tuple-element edges may be mixed arbitrarily in one path. A
tuple edge preserves the capabilities it receives, while any traversed `let`
field makes the complete suffix read-only. A tuple element selected from a
temporary or parameter value remains readable as a value but does not become
an assignment place.

An assignment proceeds in this exact order:

1. Resolve the destination exactly once and verify that it is a writable place.
   For an aggregate path, this resolves the root and every exact nominal field
   or structural tuple ordinal in the path. For a fixed-Array element, it also
   evaluates the index exactly once and performs the required bounds check.
   This happens before the right-hand side is evaluated.
2. Evaluate the right-hand side exactly once in a value-required context. The
   destination is not written yet. Resolving a projected destination does not
   snapshot its enclosing aggregates: right-hand-side mutations to storage
   disjoint from the destination remain observable after the assignment.
3. Check and convert the resulting data value to the destination's stored data
   type using identity evidence or the ordinary single contextual conversion.
   Identity evidence executes no conversion operation. When a user-defined
   conversion is selected, execute that operation exactly once.
4. Only after the right-hand side and conversion continue normally, write the
   converted value through the already-resolved destination. Aggregate
   assignment does not repeat member lookup, ordinal selection, Array-index
   evaluation, bounds checking, or any other part of the destination. It
   rebuilds value aggregates from their then-current contents, so applying the
   destination write preserves any disjoint mutations performed while
   evaluating the right-hand side.

The conversion is the same bounded contextual conversion used by annotations
and other expected-type contexts:

```
var wide: Int = 0
let narrow: Int32 = 1
wide = narrow // read `narrow`, convert once to `Int`, then write `wide`
```

Thus a right-hand-side use of the destination reads its old value:

```
var x: Int = 1
x = next(x) // `next` receives the old value of `x`
```

If right-hand-side evaluation or conversion does not continue normally, no
write occurs. Initialization is not assignment: a binding statement creates a
new place only after its initializer has been handled, and a memberwise
constructor establishes every field before its value exists. Assignment
instead requires an existing writable place. The ownership operation used to
dispose of, copy, move, or otherwise replace the overwritten value is governed
by the ownership model rather than by assignment evaluation order.

Direct `inout` parameter places and structural fixed-Array element projections
follow the same destination, right-hand-side evaluation, conversion, and write
ordering described above.
User-declared property and subscript destinations; other parameter modes;
general borrowing and lvalue formation; and uninitialized storage require
their own rules and are not established by this assignment contract.

A spelling such as `+=` forms an ordinary symbolic infix operator token, not a
distinct assignment statement. It is usable only when the exact infix metadata
and an applicable ordinary function implementation are visible; neither its
suffix nor a `Unit` result gives it built-in meaning. By contrast, the single
`=` token is assignment punctuation and can never be declared as an operator.

> **Deferred design**
>
> Standard compound-update declarations and the place-consuming operand
> behavior needed for `a += b` to update `a` are not yet specified.

Conditional Statements
----------------------

### Conditions

Several statement forms in Lace---`if`, `guard`, `while`---accept a *condition*.
A condition is one of:

* An expression of type `Bool`.
* A binding condition of the form `let <binding-pattern> = <expression>`, where the expression is of optional type. If the value is not `null`, it is unwrapped and bound to the pattern; the condition succeeds. If the value is `null`, the condition fails.

```
if count > 0 { ... }
if let value = optional_value { ... }
```

All condition forms are available uniformly to `if`, `guard`, `while`, and any future statements that accept conditions.

> **Deferred design**
>
> Additional condition forms may be introduced over time, such as pattern-matching conditions.
> The intent is for the set of conditions to be a shared mechanism across all condition-bearing statements, so that new condition forms are immediately available everywhere.

### Type Narrowing

Conditional expressions can influence the type information the compiler has available in subsequent code.
When a condition tests a property of a value's type, the compiler may *narrow* the type in the branches that follow.

For example, given a variable `my_thing` of type `Optional<Thing>` (equivalently, `Thing?`):

```
if my_thing is not null
{
    // here, my_thing has type Thing (not Optional<Thing>)
}
else
{
    // here, my_thing has type Null
}
```

In the true branch, the compiler knows that `my_thing` cannot be `null`, and treats it as having type `Thing` directly.
In the false branch, the compiler knows that `my_thing` is `null`, and treats it as having type `Null`.

This is possible because optionals in Lace are modeled as an untagged union (`Optional<T>` is equivalent to `T | Null`) rather than as a tagged algebraic data type.
See [Types and Values](./types.md) for details on the optional type model.

> **Note**
>
> The `if let` idiom accomplishes a similar purpose, but requires introducing a new binding (and encourages shadowing, e.g., `if let foo = foo`).
> Type narrowing through conditions like `is not null` avoids introducing a new name and instead refines the compiler's understanding of an *existing* binding at different points in the code.
> Both mechanisms are supported; the choice between them is a matter of style and clarity.

### Predicate-Based Conditions

An `is` expression can serve directly as a condition, testing a value against a *predicate*.
Predicates support value tests, type tests, membership tests, pattern matching, negation, and conjunction/disjunction.
See [Is Expressions](./expressions.md#is-expressions) for the full predicate grammar.

```
if my_thing is not null { ... }
if shape is a Circle { ... }
if expr is AddExpr(left: let l, right: let r) { ... }
if c is in vowels { ... }
```

When an `is` expression is used as a condition, any variable bindings introduced by a pattern predicate are available in the body of the true branch.
The propositions derived from the predicate enable type narrowing and other refinements in both the true and false branches.

### If Statements

An `if` statement conditionally executes a block based on a condition:

```
if condition
{
    // ...
}
else if other_condition
{
    // ...
}
else
{
    // ...
}
```

The `else if` and `else` clauses are optional.
Multiple `else if` clauses may be chained.
Each condition follows the rules described in [Conditions](#conditions).
Control-flow analysis first accounts for whether evaluation of each condition continues normally and then joins the reachable arms.
A chain with a final `else` has a normal continuation exactly when at least one reachable arm has one.
A chain without a final `else` also has a normal continuation through the all-false outcome whenever condition evaluation can reach that outcome.
The analysis does not use constant values to remove written outcomes from that join.

Each arm body is a nested lexical scope.
A name introduced inside an arm is visible only within that arm, while an assignment may update a writable place from an enclosing scope.
If the selected arm continues normally, subsequent statements observe the value established by its assignments.
An omitted `else` leaves enclosing places unchanged on the all-false path.

### Guard Statements

A `guard` statement asserts a condition that must hold for execution to continue past it.
If the condition fails, the `else` block must transfer control out of the enclosing scope (via `return`, `break`, `continue`, or `raise`):

```
guard count > 0 else
{
    return
}
```

A `guard let` provides a binding condition; the bound names are available for the remainder of the enclosing scope:

```
guard let value = optional_value else
{
    return
}
// value is available here
```

The binding condition is checked in the environment immediately before the
`guard`, so its initializer cannot see the names it is about to introduce. The
failure `else` block is checked in that same pre-guard environment, extended
only by the block's own nested statement scope. On the success path, all names
from the binding pattern must be distinct and enter together in a new
continuation scope that contains the remaining statements of the surrounding
scope. Consequently,
`guard let value = value` is ordinary shadowing: the initializer and failure
block see the previously active `value`, while subsequent statements see the
new one.

```
func require(value: Int?) -> Int
{
    guard let value = value else
    {
        report_missing(value) // the original optional parameter
        return 0
    }
    return value // the unwrapped guard binding
}
```

A later binding in that continuation scope conflicts with the guard binding,
just like any other duplicate in one sequential statement scope. A later
`guard` creates another nested continuation scope and may therefore shadow an
active name again.

Loop Statements
---------------

### For-In Loops

A `for`-`in` loop iterates over the elements of a sequence.
The loop variable is specified as a pattern:

```
for <pattern> in <expression>
{
    // ...
}
```

The simplest case is a single name:

```
for item in collection
{
    process(item)
}
```

Destructuring patterns are also permitted:

```
for (key, value) in dictionary
{
    print("\(key): \(value)")
}
```

See the [Patterns](./patterns.md) chapter for the full grammar of patterns.

### While Loops

A `while` loop repeatedly executes its body as long as a condition holds.
The condition follows the same rules as conditions in `if` statements (see [Conditions](#conditions)):

```
while condition
{
    // ...
}

while let item = iterator.next()
{
    process(item)
}
```

The condition is evaluated before the first possible iteration and again after every body execution that completes normally or performs a `continue` targeting this loop.
If condition evaluation produces `false`, execution skips the body and continues after the loop; consequently a `while` body may execute zero times.
If it produces `true`, the body executes once before control returns to condition evaluation.
Any other abrupt outcome from the condition or body is propagated according to that construct's ordinary control-flow rules instead of beginning another iteration.

The body is a nested sequential statement scope.
Names introduced in it are visible only from their introduction through the remainder of that iteration's body; they are not visible in the loop condition or after the loop.
For a binding condition such as `while let`, names introduced when the condition succeeds are visible in that iteration's body, but not in their own initializer, a later condition evaluation, or after the loop.
Assignments may update writable places from an enclosing scope, and each later condition evaluation and iteration observes the values left by the preceding continuing iteration.
Values left in enclosing writable places by the final continuing path remain visible after the condition becomes false.

These rules describe runtime behavior rather than compile-time reachability proofs.
As specified under [Control-Flow Summaries and Reachability](#control-flow-summaries-and-reachability), semantic checking conservatively retains the condition-false continuation without using a literal or constant-folded condition to declare the body or following statement unreachable.

### Loop

A `loop` statement introduces an unconditional loop (equivalent to `while true`):

```
loop
{
    // ...
    if done { break }
}
```

### Labels

Loops (and `do` blocks; see below) may be given labels, which can be targeted by `break` and `continue`:

```
outer: for row in grid
{
    for cell in row
    {
        if cell.is_target
        {
            break outer
        }
    }
}
```

Label names are in the same binding space as variables, types, functions, and other names.
A label and a local variable with the same name shadow one another.

### Loop Expressions

A labeled `loop` may be used as an expression.
A `break` targeting the labeled loop may pass an argument, which becomes the value of the loop expression:

```
let val: Int = my_loop: loop
{
    let candidate = compute_next()
    if candidate > threshold
    {
        break my_loop(candidate)
    }
}
```

The type of the loop expression is determined by the types of the values passed to `break`.

> **Provisional rule**
>
> Only labeled `loop` statements may be used as expressions.
> `for`-`in` and `while` loops do not currently support this form.

### Loop Parameters

A labeled `loop` may declare one or more *parameters* with default-value expressions.
A `continue` targeting the loop must provide arguments for those parameters, which are bound for the next iteration:

```
my_loop: loop(i: Int = 0)
{
    if i >= items.length { break }
    process(items[i])
    continue my_loop(i + 1)
}
```

Loop parameters provide a structured way to carry state across iterations without mutable variables.

> **Provisional rule**
>
> The loop-parameter forms described above are normative for now. Their precise
> interaction with `break` values and type inference remains subject to
> refinement.

Match Statements
-----------------

A `match` statement performs pattern matching on a value and executes the body of the matching arm:

```
match direction
{
case .North:
    move_north()
case .South:
    move_south()
case .East:
    move_east()
case .West:
    move_west()
}
```

Each arm begins with `case <pattern>:` followed by one or more statements.
The `case` labels are not indented relative to the braces of the `match`; the body of each arm is indented one level from the `case`.

### Default Arms

A `default` arm matches any value.
It is sugar for `case _:`:

```
match value
{
case .SpecificCase:
    handle_specific()
default:
    handle_other()
}
```

### Pattern Matching in Cases

Cases may bind values from the matched data:

```
match shape
{
case .Circle(let radius):
    print("Circle with radius \(radius)")
case .Rectangle(let width, let height):
    print("Rectangle: \(width) x \(height)")
}
```

Cases may also match on record subtypes using constructor patterns:

```
match expr
{
case AddExpr(left: let l, right: let r):
    evaluate(l) + evaluate(r)
case LiteralExpr(value: let v):
    v
}
```

See the [Patterns](./patterns.md) chapter for the full grammar of patterns available in `case` labels.

### Multiple Cases per Arm

A single arm may have multiple `case` labels.
The body of the arm executes if any of the listed patterns matches:

```
match direction
{
case .North:
case .South:
    move_vertically()
case .East:
case .West:
    move_horizontally()
}
```

When multiple `case` labels introduce bindings, the names and types of those bindings must agree across all labels of the arm.

### Exhaustiveness

A `match` must be exhaustive: for every possible value of the matched
expression's type, there must be at least one `case` whose pattern matches it.
Alternatives with uninhabited payloads cannot occur and do not require an arm.
Consequently, an empty `match` is exhaustive when its scrutinee type is
uninhabited:

```
match impossible
{
}
```

If the compiler cannot verify exhaustiveness from the listed structural
patterns, a `default` arm must be provided. A client that cannot see every case
of an enum must use `default` or `case _` without receiving diagnostics that
leak private case names, payloads, counts, or source locations.

Duplicate or equivalent arms and arms that can never match are errors rather
than silent dead code.

An exact arm for a case with an uninhabited payload is therefore an error even
when a general arm is also present. Exhaustiveness ignores that impossible
case. If no inhabited case remains, any written arm is unreachable and the
empty match is the only valid arm set. For an enum with hidden cases, this
analysis may reveal only whether some hidden inhabited alternative still
requires a general arm; diagnostics must not reveal which hidden case was
discarded as uninhabited or any fact about its payload.

### Case Ordering and Specificity

Lace uses **best-match** semantics. It determines every applicable arm and
selects the unique arm whose pattern is more specific than every competing
applicable pattern. Pattern `P` is more specific than pattern `Q` when every
value matched by `P` is also matched by `Q`, but not vice versa. For example,
an exact enum-case pattern is more specific than a wildcard or `default`, while
distinct exact cases are disjoint.

If two or more applicable patterns are incomparable maximal matches, the
`match` is ambiguous and the compiler rejects it. Source order never breaks the
tie.

> **Note**
>
> Best-match semantics make a `match` independent of whether its arms were
> written directly or assembled from homogeneous scrap contributions. Idiomatic
> source still places more-specific patterns before more-general ones so a
> reader expecting first-match behavior reaches the same conclusion. The
> on-by-default linter diagnoses misleading order, but reordering arms does not
> change program meaning.

The initial `match` surface contains statically comparable structural patterns.
Code that needs predicate tests or guards must use an `if`/`else` cascade until
those constructs receive a design compatible with best-match selection.

### No Fall-Through

Lace does not support fall-through between `case` arms.
Each arm is independent; control does not flow from one arm's body into the next.

Do Blocks
---------

A `do` statement introduces a new nested sequential statement scope:

```
do
{
    let temp = compute_something()
    use(temp)
}
// temp is not in scope here
```

`do` blocks may be labeled and targeted by `break`:

```
setup: do
{
    // ...
    if early_exit { break setup }
    // ...
}
```

A `do` block may also have `catch` clauses attached, providing a way to handle errors raised within the block.
See [Error Handling](#error-handling) for details.

Lace does not have a C-style `do`-`while` loop.
If a `while` keyword appears immediately after a `do` block, the compiler emits
a dedicated diagnostic directing the developer toward the correct Lace idiom
(`loop` with a conditional `break`, or simply `while`).

Return Statements
-----------------

A `return` statement exits the current function, optionally providing a return value:

```
return result
```

The returned expression is checked against the function's result type.
The ordinary implicit-conversion rules apply, so an expression with a statically known uninhabited source type may be returned from any function and another expression may be returned when the required conversion to the result type is available.

A bare `return` (with no expression) returns the unique value of `Unit`, exactly as if the statement were `return ()`.
It is valid only when `Unit` is implicitly convertible to the function's result type.
In the standard environment this normally means that the result type is `Unit`, whether it was written explicitly or supplied by an omitted return-type clause:

```
func finish_explicitly()
{
    return
}

func invalid_answer() -> Int32
{
    return // error: Unit is not convertible to Int32
}
```

An environment may define a conversion that makes bare `return` valid for some non-`Unit` result type.
That conversion does not authorize silent fallthrough: only a result type definitionally equal to `Unit` may receive the implicit value supplied at the closing brace.

When evaluation of its operand continues, a valid `return` explicitly transfers control to the exit of the current function.
If operand evaluation does not continue, that transfer is never performed, but execution still cannot reach the following statement.

Function Completion
-------------------

This section governs the braced body of an ordinary function declaration.
[Braced closures](./expressions.md#braced-closure-completion) use the same contract, but accessor, coroutine, and other bodies whose purpose is to yield rather than return have their own completion rules.

An ordinary function body **falls through** when execution reaches its closing brace.
Fallthrough is permitted only when the function's result type is definitionally equal to `Unit`; reaching the closing brace then performs an implicit `return ()`:

```
func finish_implicitly()
{
}

func finish_implicitly_too() -> Unit
{
}
```

Every other result type must have no reachable path to the closing brace because the brace supplies no implicit value of that type.
This rule applies uniformly to inhabited types, custom uninhabited types, generic or otherwise opaque types, and `Never`.
Each reachable path must return a suitable value or otherwise fail to reach the closing brace; an explicit `return` is not required on a path that cannot continue normally.

```
func diverge() -> Never
{
    return diverge()
}

func terminate_without_answer() -> Int32
{
    diverge()
}

func missing_answer() -> Int32
{
    // error: the body may reach the closing brace without producing an Int32
}

func impossible_completion() -> Never
{
    // error: a Never-returning function may not reach the closing brace
}

func missing_generic<T>() -> T
{
    // error: an opaque result type receives no implicit value
}
```

These errors belong to semantic checking.
A later lowering or code-generation phase may rely on every checked function body either returning the required result or not continuing normally.

Control-Flow Summaries and Reachability
---------------------------------------

Semantic checking assigns each statement and statement sequence a syntax-directed **control-flow summary**.
A **normal continuation** proceeds to the next statement in a sequence or, at the end of a function body, reaches its closing brace.
An **explicit transfer** redirects execution to a resolved target, as `return`, `break`, `continue`, and a `raise` statement do.
A construct **does not continue normally** when none of its reachable paths reaches the following statement, whether because of an explicit transfer, abrupt termination such as a panic, or divergence.
Here **divergence** means nontermination, such as an infinite loop or recursion; it does not include every way that execution can fail to continue normally.

The summary records whether normal continuation is possible and enough information about explicit-transfer targets for enclosing constructs to handle them.
It is conservative over the paths established by the checked syntax and applies these composition rules:

* If evaluation of a `return` operand continues, the statement transfers to the current function's exit. In all cases a valid `return` has no normal continuation to the next statement.
* If evaluation of a `break` argument continues, or the `break` has no argument, the statement transfers to its resolved destination. A noncontinuing argument's outcome is preserved and the transfer is never performed. In all cases a valid `break` has no normal continuation to the next statement.
* A `continue` evaluates its arguments in source order. If every argument continues, or the statement has no arguments, it transfers to its resolved destination. A noncontinuing argument's outcome is preserved and the transfer is never performed. In all cases a valid `continue` has no normal continuation to the next statement. Whether an enclosing construct can continue normally after a performed `break` or `continue` depends on that destination and the construct's own rules.
* If evaluation of a `raise` operand continues, the statement transfers to its resolved error-handling destination. In all cases a valid `raise` has no normal continuation to the next statement; when its operand does not continue, the operand's outcome is preserved and the transfer is never performed.
* Evaluating a subexpression whose source type is statically known to be uninhabited does not continue normally. Contextual conversion of the enclosing checked expression does not restore a continuation.
* A sequence is checked from left to right. Once one statement does not continue normally on any reachable path, the remaining suffix is unreachable.
* An `if`/`else if`/`else` chain first accounts for condition evaluation in source order. A path on which condition evaluation does not continue does not reach an arm. Among paths on which it does continue, every written outcome is considered reachable without constant-value reasoning. A final `else` joins the reachable arms; without one, the all-false outcome contributes a normal continuation whenever evaluation can reach it.
* An unconditional `loop` has a normal continuation after the loop exactly when a reachable `break` whose argument evaluation can continue targets that loop. Reaching the end of its body begins another iteration, as does a performed `continue` transfer targeting the loop. By contrast, `while` and `for` loops conservatively retain their condition-false or zero-iteration continuation whenever evaluation can reach it.

Other exhaustive branching constructs apply the same reachable-alternatives principle.
For example, an exhaustive `match` has no normal continuation when every reachable arm has none.

The first statement in each maximal structurally unreachable suffix is an error at that statement's source location:

```
func duplicate_answer() -> Int32
{
    return 1
    return 2 // error: this statement is unreachable
}

func stop() -> Never
{
    stop()
}

func unreachable_after_stop()
{
    stop()
    return // error: this statement is unreachable
}
```

The compiler may continue checking later statements in that suffix to diagnose independent errors as part of recovery, but it does not issue a redundant reachability error for every statement in the same suffix.

The same summaries determine whether a function body can reach its closing brace:

```
func choose(condition: Bool) -> Int32
{
    if condition
    {
        return 1
    }
    else
    {
        return 2
    }
}

func incomplete(condition: Bool) -> Int32
{
    if condition
    {
        return 1
    }
    // error: the false path can reach the closing brace
}
```

This analysis does not prove arbitrary propositions about execution.
In particular, it does not mark a branch unreachable because its condition constant-folds to `false`, infer definite transfer because a condition constant-folds to `true`, or try to prove that a `while` or `for` loop never terminates.
Treating an unconditional `loop` without a reachable `break` as noncontinuing follows directly from its syntax and resolved transfer targets; it requires no termination proof.
Programmers may use an explicit control-transfer construct when a path must be visibly non-completing.

Break and Continue
------------------

A `break` statement exits the innermost enclosing loop or `do` block.
A `continue` statement skips to the next iteration of the innermost enclosing loop.

Both may target a specific labeled loop or block:

```
break outer_loop
continue outer_loop
```

`continue` may not target a `do` block (only loops).

Error Handling
--------------

### Raise

A `raise` statement raises an error value, transferring control to the nearest enclosing `catch` clause:

```
raise FileNotFoundError(path: "/missing.txt")
```

### Catch Clauses

A `catch` clause has the form `catch <pattern> { ... }`, where the pattern is matched against the raised error.
The pattern follows the same grammar as patterns in `match` arms (see [Patterns](./patterns.md)).

Catch clauses may be attached to either a `do` block or a `try` block:

```
do
{
    let data = read_file(path)
    process(data)
}
catch FileNotFoundError
{
    print("File not found")
}
catch let error
{
    print("Unexpected error: \(error)")
}
```

Multiple `catch` clauses may follow a single `do` or `try` block.
They are tried in order, and the first matching clause handles the error.

### Try Statements

A `try` statement is an alternative to `do` for introducing a block with `catch` clauses:

```
try
{
    let data = read_file(path)
    process(data)
}
catch let error
{
    handle(error)
}
```

The `try` statement form is a convenience; it is equivalent to a `do` block with the same `catch` clauses.
However, because `try` does not make it clear which specific operations within the block may raise errors, the linter may suggest narrowing the scope by using `try` expressions (see [Expressions](./expressions.md#try-expressions)) around individual raising calls within a `do`-`catch` instead.

### Try Expressions

In addition to the statement form, `try` may be used as an expression prefix to mark a specific expression that may raise an error:

```
let data = try read_file(path)
```

A `try` expression propagates any raised error to the nearest enclosing `catch` clause.
See [Expressions](./expressions.md#try-expressions) for details.

> **Open design question**
>
> The error-handling model (checked vs. unchecked exceptions, error types, etc.) is still being refined.

Scrap Reference Statements
---------------------------

Within a Lace document, a *scrap reference* may appear where a statement or sequence of statements is expected:

```
func process<N: Int>(items: Array<N, Item>)
{
    <<validate items>>
    <<transform items>>
    <<store results>>
}
```

Each scrap reference is a placeholder that will be filled by the corresponding scrap definition(s) elsewhere in the same module.
A statement scrap does not introduce a lexical scope of its own. Its expanded
statements participate in the surrounding sequential statement scope at the
reference position, so locals may flow into, through, and out of scrap
definitions just as they do across directly written statements. Blocks and
other scope-introducing constructs written inside a definition still introduce
their ordinary nested scopes.
See the [Scraps](../literate/scraps.md) chapter for details.

Scrap references are permitted in several syntactic positions beyond
statements, including expression and declaration contexts.

> **Deferred design**
>
> Beyond the positions already described by this reference, no additional scrap
> positions are specified. A future revision should provide one unified listing
> in the [Scraps](../literate/scraps.md) chapter rather than document additions
> piecemeal alongside conventional language syntax.

Semicolons
----------

Semicolons (`;`) may be used as a separator after or between statements.
They are only *required* when separating adjacent statements that appear on the same line:

```
let a = 1; let b = 2
```

When each statement occupies its own line (which is the overwhelmingly common case), semicolons are unnecessary.
Unnecessary use of semicolons is discouraged and will result in a linter diagnostic.

> **Deferred design**
>
> The intended Lace toolset includes an auto-formatter that defines standard
> code layout, including indentation, line breaking, and whitespace. Its exact
> formatting contract is not yet specified. The design goal is for formatting
> to be automatic in the routine development workflow rather than a manually
> enforced source convention.
