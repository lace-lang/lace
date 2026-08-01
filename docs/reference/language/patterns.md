Patterns
========

Patterns describe the *shape* of a value and optionally bind parts of that value to names.
Lace distinguishes two categories of pattern based on the syntactic context in which they appear:

* **Binding patterns** appear in *irrefutable* contexts---where the pattern must match any value of the expected type.
  In a binding pattern, a bare identifier introduces a new variable binding.
  Examples: the left-hand side of `let` and `var` statements, `for`-`in` loop variables, and `catch` clause bindings.

* **Matching patterns** appear in *refutable* contexts---where the pattern may fail to match.
  Matching patterns include forms for testing against literals, constants, and structural shapes.
  Examples: `case` arms of a `match` statement or expression, and pattern predicates in `is` expressions.

Many pattern forms are shared between the two categories.
Unless stated otherwise, sub-patterns follow the same category as the enclosing pattern: the sub-patterns of a binding pattern are binding patterns, and the sub-patterns of a matching pattern are matching patterns.

The two categories differ in which additional forms are available and in how bare identifiers are interpreted; see [Identifier Rules in Matching Patterns](#identifier-rules-in-matching-patterns) for the latter.

> **Provisional rule**
>
> The pattern forms described below are the normative grammar for now. Details
> remain subject to refinement as the language solidifies.


Common Pattern Forms
--------------------

The following pattern forms are available in both binding and matching contexts.

### Wildcard Patterns

The wildcard `_` matches any value without introducing a binding:

```
let _ = evaluate_for_side_effects()
let (_, second) = pair
case _: ...
```

In a `match` arm, `case _:` is equivalent to `default:`.

### Tuple Patterns

A parenthesized, comma-separated list of sub-patterns matches a tuple and decomposes its elements:

```
let (x, y) = get_position()
let (_, _, z) = get_3d_position()
case (0, 0): ...
case (let x, 0): ...
```

A tuple pattern has the same arity as the tuple value presented to it. Its
sub-patterns receive the corresponding element types and values in ordinal
order. Decomposition itself performs no element-wise conversions. In
particular, a whole-pattern ascription first checks and, when required,
converts the initializer once to the ascribed tuple type; only then are that
tuple's elements presented to the child patterns.

### Constructor Patterns

A type name followed by a parenthesized list of labeled sub-patterns destructures a value by its properties:

```
let Point(x: px, y: py) = origin
case AddExpr(left: let l, right: let r): ...
case Point(x: 0, y: let y): ...
```

The constructor pattern syntax mirrors constructor call syntax.
The labeled sub-patterns correspond to properties of the type.

In a **binding context**, the type test implied by the constructor must be irrefutable: the static type of the matched value must already be known to be the named type (or a subtype).

In a **matching context**, the type test may be refutable---the runtime value might not be of the named type.
The pattern succeeds when the value matches the type *and* all sub-patterns match.

A constructor pattern with empty parentheses tests only the type, without destructuring:

```
case AddExpr(): ...
```

When the type name is redundant or unimportant, `_` may be used in its place:

```
let _(x: px, y: py) = some_point
```

> **Open design question**
>
> The details of which properties participate in constructor patterns---and how this interacts with the `property` declaration mechanism---will be refined in a later revision.

#### Enum Case Patterns

An enum case pattern tests the owning enum's stable case identity and then
destructures that case's ordered payload product:

```
case .Circle(let radius): ...
case .RGB(let red, let green, let blue): ...
```

The scrutinee retains the owning enum type; a case is not a record subtype or a
separately nameable data type. Initial enum payload patterns are
positional-only. Declaration-site construction labels are not repeated or
accepted in a pattern, and names introduced by `let` sub-patterns are
independent of those labels.

The initial executable subset admits exactly two payload sub-patterns: `_`
discards the value in that position, while `let <identifier>` introduces one
immutable arm-local binding with the declared payload-slot type. The number of
sub-patterns must exactly equal the case's payload arity. Parenthesized payload
syntax is not accepted for a payload-free case.

Every name introduced by one case pattern must be distinct. Those names enter
scope together only in that arm's statement sequence or result expression.
They may refer neither to one another from the pattern nor escape to a sibling
arm or the continuation after a statement match. Each arm remains a nested
lexical scope, so an arm binding may shadow an outer local while ordinary outer
locals remain visible within the arm.

Enum case patterns are refutable and therefore belong in matching contexts,
most commonly using [implicit member syntax](#implicit-member-patterns).
Labeled constructor patterns for structs and records remain a separate,
property-oriented form.


Binding-Only Pattern Forms
--------------------------

The following pattern forms are available only in binding patterns (or within a `let` sub-pattern inside a matching pattern; see [Binding Sub-Patterns](#binding-sub-patterns)).

### Simple Binding Patterns

The simple binding patterns used by `let` and `var` statements consist of an
identifier or the wildcard `_`, optionally followed by a type ascription that
applies to the whole pattern:

```
let count = items.length
var total: Int = 0
let _ = compute_and_log()
let _: Int = narrow_integer
```

An identifier introduces one binding, while `_` introduces none. The
ascription's type expression must denote a [data type](./types.md#data-types).
Tuple, constructor, and other compound binding patterns remain part of the
language; their decomposition rules build on these simple leaves.

The `let` or `var` introducer of an enclosing binding statement applies to
every identifier leaf in the pattern. A wildcard leaf neither introduces a
name nor creates a local place.

### Identifier Patterns

A bare identifier introduces a new variable binding:

```
let count = items.length
let (x, y) = get_position()
```

In matching patterns, bare identifiers follow different rules; see [Identifier Rules in Matching Patterns](#identifier-rules-in-matching-patterns).

### Type Ascription

A binding pattern followed by `: <type-expression>` constrains the expected type.
The annotation influences bidirectional type checking---it supplies an expected
type for the value presented to the pattern---but it does not introduce a
runtime type test:

```
let count: Int64 = items.length
let (x, y): (Float, Float) = get_position()
let name: String = compute_name()
```

The type expression is checked at compile time and must denote a data type. The
value presented to the pattern is then checked against that expected type using
the ordinary single-conversion rule. A selected user-defined conversion is an
operation and may execute at runtime; the absence of a runtime *type test* does
not make the entire ascription operationally inert.

Whether type ascription should also be available in matching patterns (and what semantics it would have there) is an [open question](#type-ascription-in-matching-patterns).


Matching-Only Pattern Forms
---------------------------

The following pattern forms are available only in matching patterns.

### Literal Patterns

A literal value matches by equality:

```
case 0: ...
case "hello": ...
case -5: ...
```

Negated numeric literals (e.g., `-5`, `-3.14`) are treated as literal patterns.
More general expressions are not allowed in pattern position.

### Literal Value Patterns

The built-in literals `true`, `false`, and `null` are treated as literal patterns in matching contexts, just like numeric and string literals:

```
case true: ...
case null: ...
```

### Constant Patterns

An upper-case identifier matches by identity (for reference types) or equality (for value types) against the named constant:

```
case EOF: ...
case MAX_RETRIES: ...
```

Only identifiers that follow the `SCREAMING_SNAKE_CASE` naming convention for constants are treated as constant patterns.
See [Identifier Rules in Matching Patterns](#identifier-rules-in-matching-patterns) for the full rules.

### Implicit Member Patterns

A dot-prefix expression matches against a member of the expected type:

```
case .North: ...
case .Red: ...
```

This is the most common way to match enum cases in practice.
When the case has a payload, the sub-patterns are matching patterns:

```
case .Circle(let radius): ...
case .Rectangle(let width, let height): ...
case .Some(let value): ...
```

### Predicate Patterns

Predicate patterns are a future extension to the structural `match` subset.
The intended spelling uses `is` followed by a predicate (as defined in [Is
Expressions](./expressions.md#is-expressions)):

```
case is not null: ...
case is a Shape: ...
case is in valid_range: ...
```

For now, code that needs arbitrary predicates or guard expressions must use an
`if`/`else` cascade. Deferring this surface keeps every initial `match` arm
statically comparable under the language's best-match rule.

### Binding Sub-Patterns

The keyword `let` followed by a binding pattern switches from matching-pattern rules to binding-pattern rules for the enclosed sub-pattern:

```
case .Circle(let radius): ...
case (let x, let y): ...
case AddExpr(left: let l, right: _): ...
```

Within `let <binding-pattern>`, bare identifiers introduce new bindings (as they do in any binding context).
This is the mechanism by which variables are introduced in matching patterns.

A `let` can wrap a larger binding pattern to bind multiple names at once:

```
case .Rectangle(let width, let height): ...
case let Point(x: px, y: py): ...
```


Identifier Rules in Matching Patterns
--------------------------------------

In matching patterns, bare identifiers are interpreted based on Lace's naming conventions:

* **Built-in literals** `true`, `false`, and `null` are literal patterns (like `0` or `"hello"`). They match by equality.

* **`SCREAMING_SNAKE_CASE` identifiers** (following the convention for compile-time constants) are treated as constant patterns.
  They match by identity or equality against the named constant.

* **`UpperCamelCase` identifiers** in matching patterns are treated as constructor patterns (for types or enum cases) when followed by parentheses, or as a compile error when bare. To match an enum case, use implicit member syntax (`.North`) or constructor pattern syntax (`Direction.North`).

* **Bare lower-case identifiers** are diagnosed as an error.
  To introduce a binding, the programmer must write `let x`.
  To compare with an in-scope variable's value in the initial language, use an
  `if`/`else` cascade outside `match`.

This rule ensures that the intent of every identifier in a matching pattern is unambiguous.
The common cases are unaffected: matching against `true`, `false`, `null`, or constants like `EOF` requires no extra syntax, and introducing bindings via `let` is already the idiomatic form in matching patterns.

```
match direction
{
case .North:
    // implicit member pattern -- always fine
case null:
    // built-in literal pattern
case MAX_RETRIES:
    // SCREAMING_SNAKE_CASE identifier -- constant pattern
case let (x, y):
    // let -- introduces bindings via binding-pattern rules
case count:
    // ERROR: bare lower-case identifier in matching pattern;
    //   write `let count` to bind, or use `if`/`else` to compare a value
}
```

Note that labels in struct or record constructor patterns (e.g., the `x:` and
`y:` in `case Point(x: 0, y: let py):`) are property names, not identifiers
being bound or matched. Enum payload patterns are positional and do not accept
such labels.
They are not subject to the bare-identifier rule.

### Matching Against a Value

Matching against the *value* of a lower-case variable in scope is an uncommon operation.
The initial `match` surface does not admit a runtime value predicate or guard.
Use an `if`/`else` cascade:

```
if value == threshold { ... } else { ... }
```

> **Deferred design**
>
> A potential future shorthand for value-matching within patterns is `_ == <expr>`, so that one could write `case _ == threshold:` to match against the value of `threshold`.
> This syntax is not currently part of the language; it would only be added if there is clear evidence of demand for a more concise form than a conditional.

### Interaction with Match Ordering

The requirement that lower-case identifiers use `let` (rather than silently
introducing bindings) is reinforced by Lace's uniform best-match semantics, in
which the compiler must reason about [arm
specificity](./statements.md#case-ordering-and-specificity) independently of
source or scrap order.

A pattern that matches against the runtime value of a variable (as opposed to a compile-time constant or literal) is inherently difficult to rank in a specificity partial ordering, because the compiler generally cannot know what values the variable might hold.
For now, comparisons against runtime variable values belong in `if`/`else`
cascades rather than escaping the specificity analysis.

This means the most natural matching-pattern forms---literals, built-in literals (`true`, `false`, `null`), constants, constructor patterns, and implicit member patterns---are all forms that the compiler *can* reason about statically for specificity and exhaustiveness.


Type Ascription in Matching Patterns
------------------------------------

Whether `<matching-pattern> : <type-expression>` should be allowed in matching patterns is an open question.

In binding patterns, `: T` is a compile-time annotation that does not perform a runtime test.
If matching patterns were to support the same syntax, a question arises: should `: T` in a matching pattern perform a runtime type test (which would be a semantic divergence from the binding case), or should it remain a compile-time annotation (which limits its usefulness in a refutable context)?

For the initial version, structural type tests in matching patterns use
constructor patterns such as `AddExpr(...)`. General predicate tests such as
`is a Shape` remain available in conditional expressions, not `match` arms.

> **Deferred design**
>
> Additional pattern features---such as guard clauses (`case <pattern> where <condition>`), range patterns, and `and`/`or` pattern combinators---are expected as the design matures.
