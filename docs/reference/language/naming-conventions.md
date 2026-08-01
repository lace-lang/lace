Naming Conventions
==================

Lace does not enforce naming conventions through the compiler, but the standard toolset (including the auto-formatter and linter) expects code to follow the conventions described here.
These conventions apply to all Lace code, including the standard library, and are intended to promote consistency and readability across codebases authored by both humans and AI agents.

General Principles
------------------

Names should be chosen to communicate intent clearly.
Favor names that read naturally in context over names that satisfy a mechanical rule.
When a name is long enough to be self-documenting, prefer that over brevity; when the scope is narrow enough that a short name is unambiguous, prefer brevity over ceremony.

Type Names
----------

Names of types, interfaces, and precedence groups use `UpperCamelCase`:

```
struct FileHandle { ... }
enum Direction { ... }
record SyntaxNode { ... }
interface Printable { ... }
precedence MultiplicationPrecedence { ... }
```

### Acronyms and Initialisms

A word that is conventionally written entirely in upper-case letters---most commonly an acronym or initialism---uses uppercase letters in an `UpperCamelCase` name and lowercase letters in a `snake_case` name:

```
struct XMLNode { ... }
alias UserID = Int
func parse_http_header(...) { ... }
```

Lace favors names that look natural and right over the kind of mechanical consistency that would produce `XmlNode` or `UserId`.
Names like `XMLHTTPRequest` are acceptable; readability is not impaired by adjacent uppercase words.

### Specific Types

Names for `struct`, `record`, `enum`, and other concrete type declarations should be noun phrases describing what values of the type represent:

```
struct Point { ... }
record LiteralExpr { ... }
enum Color { ... }
```

### Interfaces

Interface names should be either a noun phrase describing a category of functionality, or an adjective describing a quality of conforming types:

```
interface Serialization { ... }
interface Addition { ... }
interface Printable { ... }
interface Comparable { ... }
```

> **Provisional rule**
>
> The interface naming conventions stated here are normative for now and may
> evolve as more of the standard library takes shape.

### Associated Types

Associated types of interfaces follow the same conventions as concrete types---`UpperCamelCase` noun phrases:

```
interface Collection<Element>
{
    alias Index: Type
    // ...
}
```

### Generic Type Parameters

Generic type parameter names follow the same `UpperCamelCase` convention as other type names.
Single-character names are acceptable when there is little risk of confusion:

```
func identity<T>(value: T) -> T { ... }
func replace<Old, New>(old: Old, with new: New) -> New { return new }
```

Compile-Time Constants
----------------------

Names of compile-time constant values declared with `constant` use `SCREAMING_SNAKE_CASE`:

```
constant MAX_RETRIES: Int = 3
constant DEFAULT_TIMEOUT: Float = 30.0
```

Generic value parameters, associated constants, and values derived from them follow the same convention.
Single-character names are acceptable for generic value parameters when the scope is narrow:

```
constant IDENTITY_MATRIX<N: Int>: Matrix<N, N> = ...
```

The built-in literals `true`, `false`, and `null` are syntax, not named constants, and are not subject to naming conventions.

Functions
---------

Function names use `snake_case`:

```
func read_file(at path: String) -> String { ... }
func connect(to host: String, port: Int = 80) { ... }
```

A function that acts as a *procedure*---performing an action for its side effects---should have a name that reads as an imperative verb, describing what it does:

```
func send_message(to recipient: User, body: String) { ... }
func close(this: FileHandle) { ... }
```

A function that acts as a *true function*---computing and returning a value---should have a name that is a noun phrase, describing what it computes or returns:

```
func greeting(for name: String) -> String { ... }
func distance(from a: Point, to b: Point) -> Float { ... }
```

Variables and Parameters
------------------------

Variable and parameter names use `snake_case`:

```
let file_path = "/tmp/data.txt"
var retry_count = 0
func process<N: Int>(input_buffer: Array<N, Byte>) { ... }
```

External labels for parameters follow the same convention:

```
func move(from source: Point, to destination: Point) { ... }
```

Most variable and parameter names should be noun phrases that describe what the value represents.
When the scope is narrow enough that context makes the meaning clear, single-character names are acceptable (e.g., `i` for a loop index, `n` for a count, `x` and `y` for coordinates).

### Booleans

Values of Boolean type are often more natural when named as a predicate or declarative statement:

```
let has_feedback = !comments.is_empty()
let source_is_available = check_source(path)
var should_retry = true
```

Enum Cases
----------

All enum cases use `UpperCamelCase`, regardless of whether they carry a payload:

```
enum Direction
{
    case North
    case South
    case East
    case West
}

enum Shape
{
    case Circle(radius: Float)
    case Rectangle(width: Float, height: Float)
}
```

This convention reflects that enum cases are stable tag and construction names
associated with a nominal enum. They are not themselves types, despite sharing
the `UpperCamelCase` convention with type names.
`SCREAMING_SNAKE_CASE` is reserved for `constant` declarations.
