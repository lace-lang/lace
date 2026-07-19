Statements
==========

Statements are the building blocks of executable code inside function bodies and other block contexts.
This chapter describes the forms of statement syntax in Lace.

Variable Bindings
-----------------

A `let` or `var` statement evaluates an initializer and applies a binding pattern to its value:

```
let <binding-pattern> = <expression>
var <binding-pattern> = <expression>
```

Each name introduced by the pattern denotes a storage location.
A name introduced by `let` denotes storage that is read-only (immutable) after initialization.
A name introduced by `var` denotes mutable storage---it may be read and written for the remainder of its scope.
Pattern components that introduce no name, such as the wildcard `_`, allocate no storage.
Inside a function body, `let` and `var` are statement forms rather than declaration forms.
Most declaration forms are intentionally not allowed in statement contexts, so Lace code keeps helper functions, helper types, and other named declarations at module scope or in another explicit declaration context.

### Simple Bindings

The most common binding patterns are a single name, optionally accompanied by a type annotation:

```
let count = items.length
let count: Int = items.length
var total: Int = 0
```

When the type annotation is omitted, the type is inferred from the initializer expression.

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

It may also be the complete pattern when the initializer should be evaluated and
its result explicitly discarded:

```
let _ = compute_and_log()
```

This form introduces neither a binding nor a storage location. The initializer
is still checked and evaluated. When the wildcard has no type ascription, it
supplies no expected type, so the initializer must synthesize its own type.

See the [Patterns](./patterns.md) chapter for the full grammar of binding patterns.

### Mutability

A `var` binding may be reassigned:

```
var x = 0
x = x + 1
```

A `let` binding may not.
Once a `let` binding has been initialized, neither the binding itself nor the storage it names may be modified.

Expression Statements
---------------------

An expression may appear as a statement.
The expression of an expression statement must be of type `Unit`, or of an uninhabited type such as the built-in `Never` type:

```
print("hello")
do_something()
```

If the programmer wishes to evaluate an expression that returns a non-`Unit` value purely for its side effects, the result must be explicitly discarded with a wildcard binding:

```
let _ = compute_and_log()
```

This makes the intent to discard a value visible to both human readers and tooling.
As with other wildcard bindings, an unannotated discard supplies no expected
type to its initializer. A contextual expression that cannot synthesize a type
therefore requires an annotation or another source of expected type.

> Note:
>
> A future version of Lace may introduce a modifier or annotation that can be applied to a `func` declaration to indicate that its result may be discarded at the call site without requiring `let _ = ...`.
> Until then, all non-`Unit` results must be explicitly handled or discarded.

Assignment Statements
---------------------

An assignment statement uses `=` to update a writable storage location:

```
x = 42
point.x = 10.0
items[0] = "first"
```

The left-hand side of `=` must resolve to a writable *storage location*.
Mutable variables (introduced by `var`) and their fields are writable storage locations.
Subscript and property invocations also resolve to writable storage locations when a suitable overload returns or yields a mutable borrow.

> Note:
>
> Compound assignment expressions like `a += b` are ordinary infix expressions, not a distinct statement form.
> The operator `+=` is a regular infix operator whose result type is `Unit`, making `a += b` a valid expression statement.
> The same applies to `-=`, `*=`, `/=`, `%=`, and any other user-defined compound assignment operators.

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

> Note:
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

> Note:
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

> Note:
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

> Note:
>
> The precise syntax and semantics of loop parameters---including how they interact with `break` values and type inference---are still being refined.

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

A `match` must be exhaustive: for every possible value of the matched expression's type, there must be at least one `case` whose pattern matches it.
If the compiler cannot verify exhaustiveness from the listed patterns, a `default` arm must be provided.

### Case Ordering and Specificity

When all `case` arms of a `match` are written directly (no scrap references), Lace uses **first-match-wins** semantics: the arms are tried in the order they appear, and the first matching arm is taken.
This is the standard behavior that most programmers expect.

When a `match` contains any scrap-reference arms, the compiler uses **automatic ordering** to determine the evaluation order of all arms (including those not introduced via scraps).
The compiler finds a total ordering of arms such that:

1. The relative order of arms within each directly-written code block is preserved.
2. The relative order of scrap definitions for each scrap reference is preserved.
3. No less-specific arm precedes a more-specific arm in the resulting order (where pattern P is more specific than pattern Q if every value matching P would also match Q, but not vice versa).

If no valid ordering exists that satisfies all three constraints, the compiler reports an ambiguity error.
When a valid ordering exists, the result is equivalent to first-match-wins with that ordering.

In the common case, this is a "do what I mean" feature: the compiler arranges the arms so that the most specific patterns are tried first, and the programmer can think of the behavior as first-match-wins without worrying about how scrap-contributed arms are interleaved.

> Note:
>
> This hybrid approach is motivated by the literate programming model, where the arms of a `match` may be assembled from scrap definitions in different parts of a document.
> In that context, the textual order of arms is not necessarily meaningful, and the compiler's automatic ordering provides deterministic behavior regardless of assembly order.
> For `match` statements written entirely in a single code block, the behavior is simply first-match-wins.

### No Fall-Through

Lace does not support fall-through between `case` arms.
Each arm is independent; control does not flow from one arm's body into the next.

Do Blocks
---------

A `do` statement introduces a new scope:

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

> Note:
>
> Lace does not have a C-style `do`-`while` loop.
> If a `while` keyword appears immediately after a `do` block, the compiler will emit a dedicated diagnostic directing the developer toward the correct Lace idiom (`loop` with a conditional `break`, or simply `while`).

Return Statements
-----------------

A `return` statement exits the current function, optionally providing a return value:

```
return result
```

A bare `return` (with no expression) implicitly returns a value of `Unit` type.
This is appropriate for functions without an explicit return-type clause, which have an implicit return type of `Unit`.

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

> Note:
>
> The error-handling model (checked vs. unchecked exceptions, error types, etc.) is still being refined.

Scrap Reference Statements
---------------------------

Within a Lace document, a *scrap reference* may appear where a statement or sequence of statements is expected:

```
func process(items: Array<_, Item>)
{
    <<validate items>>
    <<transform items>>
    <<store results>>
}
```

Each scrap reference is a placeholder that will be filled by the corresponding scrap definition(s) elsewhere in the document or package.
See the [Scraps](../literate/scraps.md) chapter for details.

> Note:
>
> Scrap references are permitted in several syntactic positions beyond statements---including expression context and declaration context.
> A unified listing of all syntactic locations where scrap references are allowed will be provided in the [Scraps](../literate/scraps.md) chapter, rather than being documented piecemeal alongside the conventional language syntax.

Semicolons
----------

Semicolons (`;`) may be used as a separator after or between statements.
They are only *required* when separating adjacent statements that appear on the same line:

```
let a = 1; let b = 2
```

When each statement occupies its own line (which is the overwhelmingly common case), semicolons are unnecessary.
Unnecessary use of semicolons is discouraged and will result in a linter diagnostic.

> Note:
>
> The Lace toolset includes an auto-formatter that defines the standard formatting style for Lace code, including indentation, line breaking, and whitespace.
> Rather than requiring developers to manually adhere to formatting rules, the expectation is that code is formatted automatically as a routine part of the development workflow.
