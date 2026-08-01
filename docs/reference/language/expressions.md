Expressions
===========

Expressions are syntactic forms that may compute values, designate places, or
denote compile-time terms.
This chapter describes the forms of expression syntax in Lace.

Expression Contexts, Values, and Places
---------------------------------------

Semantic checking distinguishes three ways in which an expression result can
be requested:

* A **place-required context**, such as the destination of an assignment,
  requires the expression to designate a place with the necessary access
  capability. It does not read that place.
* A **value-required context**, such as a named or annotated binding
  initializer, assignment right-hand side, return expression, or ordinary
  by-value argument, requires a value rather than a place designation. If the
  expression designates a readable place, the place is read before the result
  is checked against any expected type. The consumer separately decides which
  meta-level and value category it accepts; for example, a named local requires
  a data value, while other language contexts may accept a compile-time type
  value.
* **Context-free synthesis** supplies no expected result type and asks the
  expression to determine its own semantic result. That result may designate a
  place or synthesize a typed term; a synthesized term may, among other cases,
  denote a data value or be usable at compile time. An unannotated whole-pattern
  wildcard initializer uses synthesis so that it supplies no expected type. If
  the synthesized result designates a place, the binding reads that place
  before discarding the resulting value; otherwise it discards the synthesized
  term directly.

An identifier introduced by a local `let` or `var` statement initially
designates its typed local place. This rule does not establish place semantics
for parameters, `guard` bindings, or other feature-owned binders. A
place-required consumer retains the local-place designation. A value-required
consumer performs a *place read*, producing the stored data value, and only
then applies any contextual conversion. The read is a semantic operation
distinct from conversion. It preserves the relationship between the produced
value and its source place for future ownership and borrowing rules; it does
not by itself promise that the value was copied.

Conversions never rehabilitate a value as a place. Literals, call results, and
other temporary values therefore cannot satisfy a place-required context merely
because their data type matches the type stored by some place.

Literals
--------

Each literal form in Lace is associated with an `interface` that defines how the literal value is produced.
Any type that conforms to the corresponding interface can be expressed using that literal syntax.
For example, a user-defined `BigInt` type could conform to the integer-literal interface and then be initialized directly from an integer literal like `99999999999999999999`.

An expected type constrains a literal when the surrounding context supplies
one. Without that context, some literal forms use a *default type*, while
composite literals may infer types from their contents or require context.
The rules are noted in the subsections below.

Lace does not support literal suffixes.
There is no equivalent of C-style notation like `32u`, `1.0f`, or `42ull`;
the type of a literal is determined by expected context, information in the
literal itself, or the form's documented default. A literal for which those
sources provide insufficient information is an error.

> **Provisional rule**
>
> The literal-expressibility interface names used in this section are normative
> for now but have not been finalized.
> Swift's naming convention (e.g., `ExpressibleByIntegerLiteral`, `ExpressibleByStringLiteral`) provides a useful reference point, but the Lace names will be chosen to fit Lace's own naming conventions and style.

### Integer Literals

Integer literals produce values of an integer type.
The default type for an integer literal is `Int`.
The selected compilation target determines the signed range of `Int`; the
initial audited `x86_64-unknown-linux-gnu` contract gives it a 64-bit signed
range. This is an ordinary Lace language-layout fact, not a consequence of
Rust's host types, pointer width, LLVM, or any C/POSIX ABI carrier.

An expected `Byte` context instead admits exactly the values 0 through 255.
Materializing the literal directly at that type is not an implicit conversion
from the default `Int` type. The standard adjacent signed-integer source form
is checked as a whole against the expected type. Its mathematical value must
lie in the same range: `-0` materializes the `Byte` value zero, while `-1` and
every other genuinely negative value are out of range.

```
42
0xFF
0b1010
1_000_000
```

See the [Lexical Syntax](./lexical-syntax.md) chapter for the full lexical rules.

### Floating-Point Literals

Floating-point literals produce values of a floating-point type.
The default type for a floating-point literal is `Float`.

```
3.14
1.0e10
2.5E-3
```

### String Literals

String literals produce values of a string type.
The default type for a string literal is `String`.

```
"hello, world"
"tab:\there"
```

The initial executable subset accepts plain, non-interpolated single-line
literals at that default type. It decodes ordinary source scalars and the
closed escape set from the lexical grammar, then encodes the resulting scalar
sequence as canonical UTF-8 without applying Unicode normalization.
Consequently, `"é"` and `"\u{e9}"` expose the same UTF-8 code units, while
canonically equivalent precomposed and decomposed spellings may expose
different code units. U+0000 is ordinary content and contributes one code
unit. The code-unit count excludes any implementation-private terminator;
source code cannot observe whether one exists.

Escape spelling is not retained in the run-time value. The empty literal has a
code-unit count of zero. Interpolation and multi-line literals remain language
surface, but the initial executable subset diagnoses them as unsupported
rather than assigning them a misleading static representation.

### String Interpolation

String literals may contain interpolated expressions, written as `\(`*expression*`)`:

```
"Hello, \(name)! You have \(count) messages."
```

### Character Literals

Character literals produce values of a character type.
The default type for a character literal is `Character` (a Unicode extended grapheme cluster).

```
'A'
'\n'
'\u{1F600}'
```

### Collection Literals

Array literals are written with square brackets:

```
[1, 2, 3]
["alpha", "beta", "gamma"]
```

Dictionary literals use colon-separated key-value pairs:

```
["name": "Alice", "role": "Engineer"]
```

When no expected collection type is available, a non-empty array literal
infers its element type from its elements, and a non-empty dictionary literal
infers its key and value types from its entries. The resulting array type is
`Array<N, T>`, where `N` is the literal's element count; the resulting
dictionary type is `Dictionary<K, V>`.

Array element inference synthesizes every element independently; no element
supplies an expected type to any peer. A context-free array type exists only
when all synthesized elements have the same canonical data type. Lace does not
search for a common type or apply element conversions merely to make an
otherwise heterogeneous literal homogeneous.

An empty collection literal is written as `[]` for an array or `[:]` for a
dictionary. It contains no element or entry from which to infer `T`, or `K` and
`V`, and those types have no context-free default. An empty collection literal
therefore requires an expected collection type. If none is available, the
compiler reports a missing-context error and suggests adding a type annotation:

```
let empty: Array<0, Int> = []
let _ = [] // error: the empty array has no expected element type
```

When an expected fixed-array type supplies `N`, the literal must contain
exactly `N` elements. Array element initializers and their required conversions
evaluate exactly once in written order, from left to right. The array value
exists only after every element continues normally.

A repeated fixed-array literal is written `[element; N]`. `N` is a
compile-time non-negative `Int` and is the resulting fixed count. The element
expression is checked once against the expected or inferred element type and
is evaluated exactly once, including when `N` is zero. The resulting value is
then copied into all `N` pairwise-disjoint element places. The initial form
therefore requires a copyable element type; it does not imply default
initialization, repeated side effects, allocation, or unknown-count storage.

```
var input_buffer: Array<256, Byte> = [0; 256]
let empty: Array<0, Int32> = [compute_seed(); 0] // computes once
```

When an expected `Array<M, T>` is present, `N` must be provably equal to `M`
and `element` is checked directly as `T`. Without expected context, `element`
synthesizes `T`. Evaluation happens only after the compile-time count and
copyability requirements have succeeded.

### Tuple Expressions

Parenthesized, comma-separated expressions form tuple values:

```
(1, 2)
("hello", 42, true)
(origin, direction, speed)
```

The rules for parenthesized expressions and tuples are:

* An empty pair of parentheses `()` is the unique value of the zero-element tuple type. In type position, `()`, `Unit`, and `Tuple<>` are definitionally equal spellings of that same [unit type](./types.md#unit).
* A single expression inside parentheses is a parenthesized expression, not a tuple. `(x + y)` is equivalent to `x + y`.
* Two or more comma-separated expressions inside parentheses form an N-element tuple (N >= 2).
* A tuple with two or more elements may use the ordinary trailing-list comma,
  so `(a, b,)` is equivalent to `(a, b)`. The superficially similar `(a,)`
  form remains invalid for the distinct reason described below.

When a tuple expression appears in a context where a type is expected, it represents a tuple type.
For example, in `let pair: (Int, String) = (42, "hello")`, the `(Int, String)` resolves to a tuple type equivalent to `Tuple<Int, String>`.

Tuple elements are accessed by index using dot syntax; see [Tuple Element Access](#tuple-element-access) under Member Access Expressions.

Tuple syntax does not support labels on elements.
Tuple elements always have numeric indices, not names.

Tuple expressions use the authenticated structural `Tuple` facility rather
than an ordinary variadic generic or function call. Their element initializers
evaluate exactly once from left to right, and the tuple value exists only after
all elements continue normally.

A non-empty array or tuple literal that synthesizes successfully without an
expected type contributes its resulting canonical structural type to generic
argument inference for a call candidate. If a candidate instead requires a
different type, the literal may first materialize at that synthesized
structural type and then use an ordinary whole-value conversion. These probes
are candidate-isolated: rejected candidates publish neither inferred generic
arguments nor conversion evidence. An empty array has no context-free element
type and therefore contributes no such inference evidence.

If any leaf of a synthesized structural type uses a language default, the
complete structural type is default-derived inference evidence. Checked values,
places, and structural values whose leaves all have independently known types
constrain a directly used generic parameter before an expected result does; an
expected result in turn constrains it before default-derived evidence is used
as a fallback. Equal-strength structural sources never gain priority from
written argument order. If they offer unequal canonical types for the same
direct generic parameter, neither silently determines the other.

The compiler-owned `Tuple` construction operation accepts any arity:
`Tuple()` is the Unit value, `Tuple(some_value)` is the one-element form, and
`Tuple(a, b, ...)` denotes the same structural value as the corresponding
parenthesized tuple. The named form is required only for the one-element case;
the parenthesized forms are preferred for zero and two-or-more elements.
The Python-style trailing-comma syntax `(a,)` is not supported and will be diagnosed as an error, because it is ambiguous whether the author intended a single-element tuple (per Python conventions) or was relying on general trailing-comma support (which Lace provides elsewhere, but not here where confusion is too likely).

Built-In Literals
-----------------

Lace provides built-in literal syntax for a few commonly used values.
These are literal tokens (like numeric literals), not named constants and not subject to naming conventions.

### Boolean Literals

The literals `true` and `false` produce values of type `Bool`.

### Null

The literal `null` represents the absence of a value for optional types.
It is the unique value of type `Null`.
See [Types and Values](./types.md) for the relationship between `null`, `Null`, and optional types.

Identifier Expressions
----------------------

An identifier expression names a binding. An identifier introduced by a local
`let` or `var` statement designates that local's place; a value-required use
reads it as described in [Expression Contexts, Values, and
Places](#expression-contexts-values-and-places). Place behavior for parameters,
`guard` bindings, and other binders remains with their owning features.
Other identifiers may denote constants, functions, types, interfaces, and other
named declarations:

```
count
user_name
Int
Array
Printable
```

Lace uses the ordinary expression grammar in every syntactic position that
expects a type or another compile-time value. An expression that names a type
(such as `Int` or `Array`) is not a distinct syntactic category. Parameter and
result annotations, generic bases, and generic arguments all contain ordinary
expressions; semantic checking determines what those expressions denote and
whether they satisfy the context's compile-time requirements.

This unification is necessary for flexible generic value parameters, where the
boundary between "type arguments" and "value arguments" is not a syntactic
one.

Generic Application Expressions
-------------------------------

A generic application supplies compile-time arguments to a generic value:

```
Optional<String>
Array<4, Int32>
Tuple<>
```

Generic application is a postfix expression. Its base and every argument use
the ordinary expression grammar. The declaration of the generic value decides
which arguments must denote types and which may denote other compile-time
values. An argument list may be empty and, like other argument lists, may have
a trailing comma.

Arguments bind to generic parameters positionally and in telescope order. Each
parameter must receive exactly one argument unless the declaration supplies a
default; Lace does not currently provide default generic arguments. Every
argument must be available as a compile-time term, and its type must be usable
as the parameter's declared type after substituting all earlier arguments in
the same application. These rules apply uniformly to type-valued and
ordinary-value arguments.

An integer argument is contextual. Semantic checking first identifies the
corresponding telescope slot and then materializes the mathematical source
value at that slot's integer type. Thus the same spelling may supply `N: Int`
or `N: Int32`, with the selected type's exact range and concrete identity; it
does not first default to `Int32` or another provisional type. A rigid value
parameter may likewise be forwarded through a nominal application when its
checked type satisfies the destination slot.

Requirements declared by the generic are not additional source arguments.
After checking the written arguments, semantic checking instantiates every
required proposition and supplies its conformance witness implicitly. A call
inside another generic body may forward an abstract witness already assumed by
that body; a concrete call selects a visible conformance implementation. A
missing or ambiguous witness makes the application invalid.

Generic application composes from left to right with member access, calls, and
other postfix operations:

```
Foo<Int32>.Bar<4>.someFunc
factory<Result<Int32>>()
```

The first example is a sequence of ordinary generic-application and
member-access expressions; it is not parsed as a special qualified type path.
Whitespace around angle brackets does not select a different grammar.

The symbolic spellings `<`, `>`, and longer operators containing those code
points create a syntactic overlap between generic application and infix
operators. A generic-application candidate is *committable* when the parser can
recognize a complete angle-delimited argument suffix through its closing `>`
and the completed postfix expression can then legally end or continue. An
adjacent ordinary operand or prefix operator is not such a continuation; calls,
member access, infix or postfix operators, and the delimiters and separators of
the surrounding grammar are. Commitment contextually splits only the delimiter
fragments. If the candidate is not committable, the original maximal-munch
token remains intact for operator parsing.

The viability test covers the complete enclosing candidate rather than greedily
committing each nested angle pair in isolation. It may therefore revisit an
inner generic/`<` choice or a closing-delimiter/`>` choice when the greedy form
would consume a delimiter needed by an enclosing list. This permits ordinary
operator expressions inside generic arguments, including:

```
Outer<Foo<left < right>>
Outer<Middle<Inner<T>> > right>
```

For focused error recovery, a conservatively closed angle shell with malformed
arguments may also commit to generic parsing. That diagnostic commitment does
not make the malformed form valid; it ensures, for example, that
`Array<, Int32>` reports the unexpected comma rather than reinterpreting `<`.
Recovery never crosses an unmatched parenthesis, bracket, brace, or statement
boundary to borrow a closing `>` from an outer construct.

When both interpretations are viable, postfix generic application wins over
infix parsing. Whitespace never changes that decision:

```
Foo<Arg>              // generic application
Foo < Arg >           // the same generic application
left < right          // infix: there is no complete generic suffix
left < middle > right // infix: `right` cannot directly follow `left<middle>`
```

Consequently an unclosed expression-shaped form such as `Foo<Bar` is parsed as
an infix sequence, just like `Foo < Bar`. Those two forms are intentionally
indistinguishable at the syntax layer. A checker that knows `Foo` denotes a
generic value may provide a missing-delimiter suggestion, but the parser must
not use name lookup, capitalization, or trivia to guess the author's intent.

Operator Expressions
--------------------

### Prefix Operator Expressions

A prefix operator token precedes its operand:

```
-x
!condition
```

The standard `-` immediately followed by an integer literal is a
language-defined signed-integer source form. Its concrete syntax preserves the
operator and unsigned magnitude as separate tokens, while semantic checking
combines them under the contextual integer type. This admits the asymmetric
minimum of a signed type, and `-0` denotes the same mathematical value as `0`.
Parenthesized or computed operands such as `-(1)` are not part of this narrow
form.

The general declaration-backed prefix-operator feature is reserved but not yet
specified for execution. Every other symbolic token classified as prefix,
including `-` before a non-literal operand and `!`, therefore receives a
targeted unsupported-fixity diagnostic rather than acquiring meaning from a
familiar spelling.

The keyword form `not condition` is separate, dedicated syntax for logical
negation. It is not an operator token and does not resolve a `prefix operator`
declaration. A future standard symbolic `!` may provide the same value-level
operation, but it must do so through the metadata-backed prefix feature.

### Infix Operator Expressions

An infix operator appears between two operands:

```
a + b
x * y
left < right
```

The logical keyword forms `and` and `or` are a deliberate built-in exception.
They short-circuit: the right operand is not evaluated when the left operand
determines the result. They are not symbolic operator tokens, are not
user-definable, and do not resolve operator metadata. Their complete
association contract, including how an unparenthesized use mixes with symbolic
operators, remains deferred; source must use explicit parentheses whenever
more than one association would otherwise be possible.

### Operator Precedence

Operator precedence in Lace is defined using named *precedence groups* with a partial ordering, rather than numeric precedence levels.
Operators and precedence groups are declared using the `operator` and
`precedence` declaration syntax described in the
[Declarations](./declarations.md#operator-declarations) chapter. Lexing a
symbol or recognizing familiar punctuation supplies no precedence.

Before type checking or overload selection, each classified infix occurrence
must resolve exactly one visible operator declaration for its `(infix,
spelling)` key. That declaration supplies one exact precedence-group identity.
An absent declaration is an unknown-operator error; multiple distinct visible
metadata providers are a duplicate-metadata error. Neither condition is an
operator-function overload failure.

Each flat, unparenthesized infix sequence is then associated by iterative
neighboring reduction:

1. Compare only operator occurrences that currently neighbor one another,
   using the transitive closure of the precedence-group graph.
2. A strictly higher group reduces before its lower neighbor. For identical
   groups, `left` associativity selects the left occurrence, `right` selects
   the right occurrence, and `none` diagnoses the unparenthesized chain.
   An occurrence can reduce only when no remaining neighbor binds more tightly;
   otherwise it waits for that neighbor.
3. Reduction combines that occurrence and its adjacent operands into one
   expression node. Continue with the newly neighboring occurrences until one
   expression remains.
4. If two neighboring groups are incomparable when their relative binding is
   required, diagnose both occurrences rather than selecting by declaration
   order, table order, spelling, or source order.

Independent local reductions may commute. In particular, suppose groups `A`
and `C` are both higher than `B`, while `A` and `C` are incomparable:

```
a ^^ b %% c &&& d
```

For `^^` in `A`, `%%` in `B`, and `&&&` in `C`, the expression uniquely means
`(a ^^ b) %% (c &&& d)`. The `A` and `C` occurrences never compete as
neighbors, so their missing relation is not an error. By contrast, the shorter
sequence `a ^^ b &&& c` directly requires a choice between `A` and `C` and is
invalid. Either `(a ^^ b) &&& c` or `a ^^ (b &&& c)` supplies that choice.

Parentheses create a nested expression whose interior is associated
independently. They can therefore resolve incomparability and
non-associativity, but they do not invent missing operator metadata. Ordinary
type checking may still accept or reject the calls in the explicitly selected
tree.

Only after association does each occurrence enter ordinary overload
resolution as a positional two-argument call. The operands, expected result,
generic substitutions, conversions, conformance witnesses, and ambiguity
rules are exactly those of an ordinary function call. The selected declaration
is retained by stable identity with its conversion and conformance evidence for
later lowering; an operator-specific overload engine or a second selection by
spelling would change the program's meaning and is not permitted.

The left and right operand positions implicitly satisfy every external label
on the corresponding operator-function parameters. Those labels remain part of
the declarations' canonical callable identities and of exact interface
requirement matching, but are neither viability tests nor ranking evidence at
operator syntax. Consequently two operator-function overloads that differ only
in labels are equally viable and ambiguous at an operator occurrence; Lace
does not choose one by label spelling, declaration order, or operand side.

Consequently, declared metadata with no applicable implementation produces an
ordinary no-applicable-overload error, while two equally good implementations
produce the ordinary ambiguity diagnostic.

### Standard Operators and Precedence Groups

The currently normative standard symbolic graph contains only these groups and
operator declarations:

| Group | Associativity | Operators |
|-------|---------------|-----------|
| `MultiplicationPrecedence` | left | `*`, `/`, `%` |
| `AdditionPrecedence` | left | `+`, `-` |
| `ComparisonPrecedence` | none | `<` |

The declared edges are exactly
`MultiplicationPrecedence > AdditionPrecedence` and
`AdditionPrecedence > ComparisonPrecedence`; transitivity also makes
`MultiplicationPrecedence` higher than `ComparisonPrecedence`. Row order has no
semantic force. For example, `a + b * c < d` means
`(a + (b * c)) < d`, while `a < b < c` is invalid because comparison
associativity is `none`.

The standard shift, range, equality, other relational, logical, bitwise, and
compound-update operators are intended future library surface, but the
selected executable graph does not yet install their metadata or group
relationships. Value-level APIs described elsewhere remain future library
contracts until that metadata exists. Adding rows to a presentation table
cannot create such relationships; declarations must do so explicitly.

A single `=` is punctuation belonging to assignment-statement syntax, never an
operator, and has no precedence-group row. A spelling such as `+=` is an
operator token and can eventually have its own ordinary metadata and function
implementations. The place-consuming behavior expected of standard compound
updates remains deferred; it is not inferred from a spelling ending in `=`.

Function Call Expressions
------------------------

A function call applies a function to a list of arguments enclosed in parentheses:

```
greeting(for: "World")
move(from: origin, to: destination)
add(1, 2)
```

### Argument Labels

When a parameter has an external label, the corresponding argument at the call site *must* use that label.
When a parameter has no external label, the argument is positional and must not use a label.
The label is the identifier-shaped word immediately before `:`; it does not
denote a value or expression. Label position is classified before ordinary
keyword, literal, or word-operator meaning, so any [identifier-shaped
word](./lexical-syntax.md#identifier-shaped-words-in-label-positions) other
than exactly `_` is valid:

```
classify(in: 1, true: true, not: false)
```

Here `in`, `true`, and `not` are labels. The `_` spelling, punctuation, and
symbolic operators cannot be call labels.

There are two exceptions where labeled parameters do not require labels at the call site:

* **Operator expressions**: arguments to prefix, infix, and postfix operators are always positional, regardless of the parameter labels declared on the operator function.
* **The `this` argument in dot-call syntax**: when a function is called in the `x.f(...)` form, the receiver `x` is matched to the `this` parameter implicitly; no label is written for it.

### Argument Ordering

Before considering any callee candidate, a call rejects a label that is written
more than once in its argument list. For each candidate, the remaining
arguments are then matched to parameter slots by a greedy, monotonic
declaration-order walk. Compare the next written argument with the earliest
remaining parameter. If they are label-compatible, match them; a compatible
parameter is never skipped. If they are incompatible, skip that parameter only
when it has a default value, then compare the same argument with the next
parameter. An incompatible required parameter makes that candidate fail.
Consequently:

* A positional argument matches only an unlabeled parameter.
* A labeled argument matches only a parameter with the identical external
  label.
* A parameter may be left unmatched only when it has a default value and is
  incompatible with the next written argument, or when no written arguments
  remain.
* Every written argument must match exactly one parameter, and every remaining
  parameter without a default value is missing.

The correspondence preserves the order of both sequences. Labels identify
slots but never reorder arguments. Equivalently, when no parameter is omitted,
a call needs the same arity as the candidate and the exact same ordered pattern
of absent or present labels.

The greedy rule makes omission unambiguous even when adjacent parameters could
accept the same argument:

```
func choose(first: Int32 = 0, second: Int32 = 0) { ... }

choose(1) // matches `first`; it does not skip to `second`
```

Parameters with default values may be omitted, but the relative ordering of all non-omitted arguments must match the parameter order:

```
func connect(to host: String, port: Int = 443, using protocol: String = "https")

connect(to: "example.com")
connect(to: "example.com", port: 8080)
connect(to: "example.com", using: "http")
```

Label diagnostics describe distinct contract failures:

```
func move(from source: Point, to destination: Point) { ... }
func add(left: Int32, right: Int32) -> Int32 { ... }

move(origin, to: destination)
// error: missing label `from` on the first argument

add(left: 1, 2)
// error: unexpected label `left`; `add`'s first slot is positional

move(from: origin, from: destination)
// error: duplicate written label `from`

move(to: destination, from: origin)
// error: labels are out of declaration order

move(from: origin)
// error: missing argument for `to`, not a missing-label error
```

A *missing label* is an unlabeled argument occupying a labeled slot.
An *unexpected label* is written at a required positional slot or names no remaining labeled slot reachable through this call notation.
A required positional slot owns that classification even when the spelling also belongs to a later labeled parameter; labels cannot skip the positional argument that must occupy it.
A parameter already supplied implicitly, such as a dot-call receiver, is not a remaining slot.
A *duplicate label* is rejected at the call boundary, independently of overload candidates.
An *out-of-order label* names an otherwise reachable labeled slot that the monotonic walk has not reached yet or has already passed.
When the current required labeled slot expects a different label, this classification takes precedence over treating the known spelling as merely unexpected.
Failure to supply a required parameter remains a missing-argument diagnostic.
Calls with more than one defect may require more than one diagnostic; these categories do not reinterpret an arity error as punctuation.

### Overload Resolution

External-label compatibility is a binary candidate-viability condition. Lace
checks it before candidate-local type inference, conversions, and conformance
selection. An incompatible label vector eliminates a candidate; a compatible
one contributes no quality or other evidence to overload ranking. Thus
label-distinguished overloads can be selected by an ordinary direct call, but
one exact label match is not "better" than another when both candidates are
otherwise viable.

Candidate matching is diagnostic-free while declarations remain speculative.
If exactly one callable candidate exists and its argument vector does not
match, Lace reports the focused missing-label, unexpected-label,
out-of-order-label, or arity diagnostic described above. If multiple callable
candidates exist and none matches, Lace emits exactly one call-site overload
diagnostic with one candidate-specific mismatch explanation per declaration;
candidate multiplicity does not duplicate one source defect. Once at least one
candidate matches, mismatching declarations are discarded completely and do
not contribute inference state, ranking evidence, or later diagnostics. The
candidate-independent duplicate-written-label diagnostic remains the earlier
exception to this aggregation rule.

When lookup and contextual checking leave more than one viable function, Lace
compares the candidates using the evidence visible at the call site. Argument
conversions are the primary comparison stage. Candidate `A` is better than
candidate `B` at that stage only when `A` is no worse for every corresponding
argument and is strictly better for at least one. If one candidate is better
than every alternative by argument evidence, it wins even when another viable
candidate would require a better conversion to the expected result. The
callee's operand contract is selected from the expressions written as its
arguments; result adaptation does not override a stronger operand match.

An expected result type may eliminate candidates before comparison. Among
candidates whose argument evidence is equal, result-conversion evidence then
acts as a tie-breaker. If the argument evidence is incomparable rather than
equal, a better result conversion does not manufacture a winner. Other
applicable comparisons include whether the call must supply omitted parameters
from default arguments.

Expected-type propagation follows the associated expression tree rather than
stopping at an overloaded infix boundary. For example, an `Int32` expectation
on `(0 - 2147483647) - 1` supplies that context to the nested subtraction as
well as the outer subtraction. Implementations must preserve candidate
isolation while propagating this context; they must not eagerly default and
commit the nested call before the enclosing overload has been resolved.

Each enclosing candidate completes a nested call under that candidate's ground
parameter type. If different viable enclosing candidates impose different
types and neither complete interpretation is better, the enclosing call is
ambiguous; Lace does not first default the nested call to manufacture a winner.
An expected type that is still an unsolved generic question likewise cannot
contextualize the nested call. Context-free literal defaults apply only after
the surrounding inference and overload evidence has genuinely been exhausted.

Failures discovered during that nested completion remain silent while the
enclosing candidate is speculative. If the terminal call has no selectable
interpretation and every relevant failed candidate identifies the same nested
ambiguity, indeterminacy, or no-applicable failure, Lace reports that ordinary
failure at the nested call exactly once. If candidate-specific contexts produce
different nested causes, or any competing failure has no such explanation,
Lace instead reports the enclosing call failure. A successful enclosing
interpretation suppresses every nested failure discovered only in rejected
candidates. Declaration order does not prioritize one explanation over
another.

For ranking the enclosing call, the nested expression contributes the quality
of adapting its selected result to the enclosing parameter. For example, a
nested call that natively returns `Int32` supplies identity evidence to an
`Int32` parameter and user-defined widening evidence to an `Int` parameter.
That argument distinction is considered before conversion of the enclosing
call's result. The conversions among the nested call's own operands are used
only to select its callee and are not copied into the enclosing evidence vector.
If the nested selection ultimately depended on a language literal default, that
weak provenance follows the completed expression only for the final default
tie-break; it does not weaken or improve the expression's primary conversion
quality.

At one argument or result site, identity evidence is better than a proper,
representation-preserving true-subtype conversion or a compiler-defined
conversion, and either of those is better than a user-defined conversion.
Equivalent evidence has equal quality. This ordering is applied per site; it
is not summed across a call. Thus a candidate that uses identity for one
argument and a user conversion for another does not automatically beat one
with those qualities reversed.

The compiler-defined conversion tier is reserved but uninhabited in the
currently specified standard environment. A prelude conversion remains
user-defined for this comparison even when its implementation invokes a
compiler intrinsic.

Contextual materialization of a literal is a separate kind of evidence from
conversion of an independently typed value. When otherwise-equal candidates
would each materialize an integer literal at a different integer type, an
expected result may first distinguish their equal argument matches. Without
such distinguishing context, materialization at the integer literal's default
`Int` type is preferred. This final default preference gives an unannotated
literal its specified context-free meaning without letting that weak default
override either a stronger argument conversion or an expected result.

When every other comparison is tied, a candidate that avoids a default another
candidate needs is the better match. Within any one comparison stage, no single
advantage is sufficient if that candidate is worse by another criterion in the
same stage. If each candidate is better for a different argument, neither wins:
the call is ambiguous. The compiler does not combine unrelated comparisons into
a scalar score, use source declaration order as a tie-breaker, or otherwise
choose without contextual evidence that a reader could recognize.

Generic inference and conformance selection obey the same candidate boundary.
Each overload candidate infers its compile-time arguments, instantiates its
requirements, and tests the required witnesses in isolated inference state.
Only the selected candidate contributes constraints or publishes concrete
conformance or conversion evidence. Consequently a rejected candidate cannot
change the meaning, specialization identity, or conversion-witness inventory
of the winning call.

Explicit generic arguments follow the same isolation boundary. After a
candidate validates and substitutes its written generic clause, the resulting
parameter types are ordinary expected contexts for corresponding value
arguments. This rule applies even when substitution produces a fresh Array or
tuple type that has not previously acquired canonical identity elsewhere in
the program:

```
func first<Value>(values: Array<1, Value>) -> Value { return values[0] }

let value = first<Int32>([43])
```

Here `[43]` is checked directly as `Array<1, Int32>`; a prior type annotation
or typed local is not required. Pending structural identities and their
element-conversion plans remain private to the candidate until selection, so a
rejected explicit specialization cannot prime a later candidate by
materializing its parameter types. Nested Array and tuple literals receive
their expected child types recursively. A literal cardinality must still be
provably equal to an expected Array count; substituting a rigid symbolic count
does not itself prove that equality.

### Parameter-Passing Modes

When a parameter uses a non-default passing mode (such as `inout`, `out`, or `ref`), the argument expression must be preceded by the corresponding keyword:

```
sort(inout my_array)
read(into: out buffer)
swap(inout a, inout b)
```

This makes the passing mode visible at the call site, so that a reader can see which arguments may be mutated or borrowed without consulting the function signature.

The direct `inout` subset requires the marker even when only one overload could possibly be selected:

```
func reset(value: inout Int32) { value = 0 }

var count: Int32 = 4
reset(inout count) // valid
reset(count)       // error: the `inout` marker is missing
```

Conversely, an `inout` marker is invalid for a value parameter.
The marker belongs to the complete argument record after its optional external label, so `reset(value: inout count)` preserves `value:`, `inout`, and `count` as three distinct pieces of source syntax.

For a selected `inout` parameter, the operand must designate an existing writable place whose stored type is identical to the parameter type.
Literals, call results, other temporary values, immutable places, and places that require a conversion are invalid arguments.
The compiler prepares arguments from left to right exactly once.
Preparing an `inout` place begins its exclusive access, which remains active while every later argument is evaluated and through the duration of the direct synchronous call.
Consequently a later argument cannot read or write an earlier `inout` argument's place unless the accesses can be proven not to overlap.
Two borrows, at least one of which is mutable, may coexist only when the compiler proves them disjoint in space or in time.
Spatial disjointness means that the places designate non-overlapping storage locations.
Temporal disjointness means that their access intervals cannot overlap in execution.
Failure to prove either form of disjointness rejects the program; it does not introduce undefined behavior or a general runtime-exclusivity fallback.
Sequential calls may reuse the same place after the earlier call returns because their access intervals are disjoint.

Each local binding, by-value parameter, and `inout` parameter establishes a unique storage root: that root cannot overlap a place not derived from it.
Projections retain their root and path evidence so that the compiler can prove finer-grained spatial relationships.
For fixed arrays, unequal element indices prove the corresponding element places disjoint.
The current fixed-array subset recognizes unequal compile-time constant indices; flow-sensitive inequality and more general borrow proofs remain deferred.

The [direct `inout` function contract](./declarations.md#direct-inout-functions) defines the callable forms to which these rules apply and the forms deliberately excluded from this initial subset.

### Constructor Calls

When the callee of a function-call expression denotes a `struct` type, the call
is a *constructor call*. The nominal type selects its own synthesized
memberwise constructor directly; construction does not add an unrelated
ordinary function overload set or dot-call candidates:

```
let origin = Point(x: 0, y: 0)
let empty = Empty()
```

Each constructor parameter has the corresponding field name as its required
external label, and parameters occur in field declaration order. Constructor
arguments use the same [argument-label](#argument-labels) and [monotonic
ordering](#argument-ordering) rules as an ordinary call. In particular, labels
do not reorder arguments, and each argument must match exactly one field:

```
Point(x: 1, y: 2)        // valid
Point(1, y: 2)           // error: missing label `x`
Point(x: 1)              // error: missing argument for field `y`
Point(x: 1, x: 2)        // error: duplicate label `x`
Point(z: 1, y: 2)        // error: unexpected label `z`; `Point` has no field `z`
Point(y: 2, x: 1)        // error: labels are out of declaration order
Point(x: true, y: 2)     // error: `Bool` does not match field type `Int32`
```

Label compatibility is established before argument types are inferred or
converted. After the field mapping is fixed, each initializer is checked
against its field type using identity evidence or the ordinary single
contextual conversion. Diagnostics retain both the argument location and the
field declaration that supplied the expected label and type. An unknown field
label is the ordinary unexpected-label error presented with struct context; an
omitted required field is the ordinary missing-argument error. Construction
does not introduce separate label semantics or change those diagnostic
categories.

At runtime, initializer arguments are evaluated exactly once from left to right
in field declaration order. The result of one initializer is not observable as
a partially constructed value while later initializers run. Only after every
initializer and required conversion continues normally does the fully
initialized struct value exist. If an initializer or conversion does not
continue normally, no partial or uninitialized struct value is produced.

The constructor is available only when the type and all of its required fields
are visible at the call site. Field defaults, omitted fields, user-defined
constructors, and record construction are deferred; none changes this matching
or completion rule.

### Enum Case Construction

Calling a qualified enum case invokes that case's stable construction
operation:

```
let shape = Shape.Rectangle(width: 4.0, height: 3.0)
let segment = Shape.Segment(start, end)
```

The arguments must reproduce the case declaration's exact ordered sequence of
labeled and unlabeled payload slots. A label validates its position; it never
permits reordering. Each payload expression and required conversion evaluates
exactly once from left to right. The owning enum value exists only after every
payload initializer continues normally.

Case construction returns the owning enum specialization, not a case-specific
subtype. It selects the case identity directly rather than searching an
unrelated function overload set. The case operation is not itself a
first-class `Func` value; code that needs one must write an anonymous `func`
wrapper.

Tuple, array, struct, and enum-payload construction all follow reading order.
A future construct that evaluates operands conditionally, lazily, repeatedly,
or in another order must document that exception explicitly.

Member Access Expressions
------------------------

The dot operator (`.`) accesses a member of a value:

```
point.x
name.length
```

### Stored-Field Access

For a base whose static type is a struct, `base.field` first looks for a visible
stored field with that spelling in the nominal struct. A successful access
retains that exact field of that exact struct; another struct using the same
field spelling is unrelated. If the static struct has no visible field with
the written name, the stored-field lookup fails at the member name rather than
choosing a similarly shaped struct:

```
let x = point.x
let missing = point.z // error: `Point` has no visible field `z`
```

The expression has two related meanings according to context:

* In a value-required context, it reads the selected field and produces that
  field's data value.
* In a place-required context, it designates a field place only when its base
  already designates a place. Its read and write capabilities are derived from
  the complete projection path as specified under [Places and Stored
  Types](./types.md#places-and-stored-types) and [Assignment
  Statements](./statements.md#assignment-statements).

A temporary struct value therefore permits a field read but cannot become an
assignment destination:

```
let x = Point(x: 1, y: 2).x
Point(x: 1, y: 2).x = 3 // error: the temporary base is not a place
```

### Tuple Element Access

Tuple elements are accessed by their zero-based index using dot syntax:

```
let pair = (10, "hello")
let first = pair.0
let second = pair.1
```

Tuple element indices are integer literals, not identifiers.
They are not subject to member lookup rules---the compiler resolves them directly from the tuple type.

As with stored fields, the expression's value-versus-place meaning depends on
its consumer:

* In a value-required context, `base.n` evaluates or reads `base` exactly once
  and produces element `n`'s data value.
* In a place-required context, it designates tuple element `n` only when
  `base` already designates a place. The tuple edge preserves that place's
  capabilities; tuple elements have no separate `let`/`var` mutability.

Tuple-element and stored-field projections may be mixed in one place path.
See [Assignment Statements](./statements.md#assignment-statements) for the
complete-path writability and evaluation-order rules.

### Property Access

When `x.p` does not resolve to a field of the static type of `x`, the compiler also considers `property` declarations with the name `p` that have a `this` parameter accepting `x`.
In that case, `x.p` behaves like a call to the property's getter, as if written `p(x)`, but lookup is restricted to `property` declarations only---ordinary `func` declarations are not considered.

See [Properties](./declarations.md#properties) in the Declarations chapter for how properties are declared.

### Borrowing and Context Sensitivity

The context in which a member-access expression appears influences overload resolution.
In a read context such as `let v = a.p`, the compiler selects a getter.
In a mutation context such as `f(inout a.p)`, the compiler requires an overload that yields a mutable borrow.

When a property returns a borrow (read-only or mutable), the base expression `a` remains borrowed for the duration that the result is live.
For example, in `f(inout a.p)`, the mutable borrow of `a` extends until `f` returns.

The ability to return borrows---and in particular mutable borrows---is exclusive to `property` and `subscript` declarations.
Ordinary `func` declarations cannot return mutable references, because doing so would violate a programmer's intuition about what can be lurking behind ordinary function-call syntax.

Implicit Member Expressions
---------------------------

When an expression appears in a context where the expected type is known, a leading dot may be used to access a member of that type without naming it explicitly:

```
let dir: Direction = .North
```

Here `.North` is equivalent to `Direction.North`, with the type `Direction` inferred from the context of the assignment.

This syntax is not specific to enums.
In any context where an expression is expected to have type `X`, the expression `.y` is treated as equivalent to `X.y`.
The only requirement is that the expected type can be determined from the surrounding context---for example, from a type annotation, a parameter type, or the return type of a function.

### Chained Implicit Member Expressions

An implicit member expression may appear as the innermost expression in a chain of postfix operations (member access, function calls, subscripting, etc.):

```
let color: Color = .from_hex("FF8000").with_alpha(0.5)
```

In this case, the expected type `Color` is inferred from the context where the *entire chain* appears, not from the first element of the chain.
The compiler uses `Color` to resolve `.from_hex`, but `Color.from_hex("FF8000")` does not itself need to return a `Color`---it only matters that the final result of the full chain has the expected type.

Member Call Expressions
-----------------------

When the callee of a function call is syntactically a member-access expression---that is, the call has the form `x.f(...)`---special rules apply that go beyond the combination of member-access and function-call semantics.

### Lookup

Lookup for `f` in `x.f(...)` considers:

* All declarations that would be found if `x.f` appeared on its own (for example, a field of a `struct` that holds a callable value).
* Any `func` declaration with the name `f` that has a `this` parameter whose type could accept `x` as an argument. This includes declarations in `implement` blocks as well as declarations at module scope or in imported modules.

This broader search is what makes dot-call syntax work uniformly: a function does not need to be nested inside a type to be callable with dot syntax, as long as it has a suitable `this` parameter.

### Evaluation Order

The receiver expression `x` is evaluated before the remaining arguments.
Order of evaluation is generally left-to-right within expressions, and the receiver is always evaluated first, even if the `this` parameter is not the first parameter in the callee's declaration.

### Argument Matching

The receiver `x` is matched to the `this` parameter regardless of where `this` appears in the parameter list.
The usual checks for external labels and parameter-passing mode keywords are waived for the receiver---no label or mode keyword is written for `x` at the call site.
Receiver recognition is based on that internal name: an external label named
`this` does not create a receiver, while a receiver may have any external
label. The waived label and parameter-mode syntax are neither
candidate-viability tests nor overload-ranking evidence.

For the purpose of matching the remaining arguments (the `(...)` portion), the `this` parameter is treated as if it were defaulted: its position is skipped, and the remaining arguments are matched against the remaining parameters in order, following the normal rules for [argument labels](#argument-labels), [argument ordering](#argument-ordering), and [parameter-passing modes](#parameter-passing-modes).

```
func distance(from this: Point, to other: Point) -> Float
{
    // ...
}

let d = p.distance(to: q)
```

In this example, `p` is matched to the `this` parameter (labeled `from`), and `q` is matched to the `other` parameter (labeled `to`).
The `from` label is not written at the call site for `p`.

The receiver occupies its declared parameter position; dot syntax does not
move it to the first parameter. The receiver expression is still evaluated
first as specified above, while the callee receives it in the declared slot.

If overloads differ only in the receiver's external label, direct calls can
distinguish them but dot calls cannot:

```
func store(into this: Box, value: Int32) { ... }
func store(on this: Box, value: Int32) { ... }

store(into: box, 1) // selects the first declaration
store(on: box, 1)   // selects the second declaration
box.store(1)        // error: ambiguous
```

Both receiver labels are implicitly satisfied in the last call, and neither
candidate gains a ranking advantage from its label.

Subscript Access Expressions
----------------------------

A subscript expression `a[x, y, z]` accesses an element of a value by index or key:

```
items[0]
dictionary["key"]
matrix[row, col]
```

A subscript expression is checked much like a function-call expression to a function named `[]` with arguments `(a, x, y, z)`.
The base expression `a` is matched to the `this` parameter of the subscript declaration, and the bracket arguments are matched to the remaining parameters following the normal rules for [argument labels](#argument-labels) and [argument ordering](#argument-ordering).

See [Subscripts](./declarations.md#subscripts) in the Declarations chapter for how subscripts are declared.

### Fixed-Array Indexing

For `Array<N, T>`, a one-index subscript produces a `T` value in value context
and projects the corresponding element place in a place context. The base and
index expressions each evaluate exactly once, in that order.

An index proven to be out of range whenever execution reaches the expression is
a compile-time error. Otherwise the operation performs a dynamic bounds check
and traps or panics before any read or write when the index is invalid.
Ordinary indexing is never unchecked, undefined, or implicitly
optional/`Result`-returning.

Element places for unequal indices are non-overlapping, which permits
simultaneous mutable access when inequality can be proved and the other
exclusivity rules are satisfied. This rule is logical rather than
address-based: unequal elements of an `Array<N, Unit>` need not have distinct
addresses or memory locations. For example,
`swap(inout units[0], inout units[1])` is valid for
`units: Array<2, Unit>` even when both elements have the same zero-extent
physical realization.

When an Array element is used as an assignment destination or `inout`
argument, the complete base place is designated first and the index is
evaluated and bounds-checked exactly once before the element access begins.
For assignment, this preparation precedes evaluation and conversion of the
right-hand side. A dynamic bounds failure therefore occurs before any part of
the write, and successful writeback updates the already-selected element
without evaluating the base or index again.

These rules are structural behavior of fixed arrays and do not depend on the
future general property/subscript accessor-overload design.

### Borrowing and Context Sensitivity

As with [property access](#borrowing-and-context-sensitivity), the context in which a subscript expression appears influences overload resolution.
In `let e = a[i]`, the compiler selects a getter.
In `f(inout a[i])`, the compiler requires an overload that yields a mutable borrow.

When a subscript returns a borrow, the base expression `a` remains borrowed for the duration that the result is live.
For example, in `f(inout a[i])`, the mutable borrow of `a` extends until `f` returns.

As noted under [property access](#borrowing-and-context-sensitivity), the ability to return borrows---particularly mutable borrows---is exclusive to `property` and `subscript` declarations.

Type Check and Conversion Expressions
-------------------------------------

### Is Expressions

An `is` expression tests a value against a *predicate*, producing a `Bool`:

```
<expression> is <predicate>
```

Predicates are a syntactic category specific to the right-hand side of `is`.
They describe a condition that a value might satisfy, and they can optionally introduce variable bindings when used in a conditional context (such as the condition of an `if` or `while` statement).

When an `is` expression appears as a condition, the compiler uses the predicate to derive *propositions*---facts about the tested value that are known to hold on the true path and the false path of the condition.
These propositions enable [type narrowing](./statements.md#type-narrowing) and other downstream refinements.

The subsections below describe the predicate forms that Lace supports.

#### Value Predicates

A value used as a predicate tests for identity (for reference types) or equality (for value types):

```
if x is null { ... }
if token is EOF { ... }
```

The most common value predicate is `null`, used to test whether an optional value is null.

#### Negated Predicates

A predicate can be negated with prefix `not`:

```
if x is not null { ... }
if token is not EOF { ... }
```

When a negated predicate appears in a condition, the propositions for the true and false paths are swapped relative to the inner predicate.
For example, `if x is not null` narrows `x` to its non-null type on the true path and to `Null` on the false path.

#### Type Predicates

The keywords `a` and `an` introduce a type predicate, testing whether the value is an instance of the given type:

```
if expr is an AddExpr { ... }
if shape is a Circle { ... }
```

`a` and `an` are interchangeable; the choice between them is purely cosmetic and is not enforced by the compiler.

A type predicate produces a proposition that narrows the tested value to the specified type on the true path.

#### Membership Predicates

The keyword `in` introduces a membership predicate, testing whether the value is contained in a collection:

```
if c is in vowels { ... }
if status_code is in 200 ..< 300 { ... }
```

The expression after `in` must evaluate to a type that supports a membership test (the precise interface will be defined later).

#### Pattern Predicates

A [matching pattern](./patterns.md) can be used directly as a predicate.
When the pattern matches, the predicate succeeds and any bindings introduced by the pattern become available:

```
if expr is AddExpr(left: let l, right: let r) { ... }
if point is (0, let y) { ... }
```

This subsumes the type-predicate case: `expr is AddExpr()` tests that `expr` is an `AddExpr` via pattern matching, which achieves the same effect as `expr is an AddExpr`.
The `a`/`an` form may be preferred when no destructuring is needed, for readability; the pattern form is necessary when bindings are desired.

A pattern predicate produces propositions based on what the pattern implies about the value's type and structure.
Any bindings introduced by the pattern are available on the true path of the enclosing condition.

Enum case patterns, record subtype patterns, tuple patterns, and literal
patterns are supported as predicates.
Predicate expressions remain a conditional feature and are not initial
`match` arms.

> **Open design question**
>
> The exact set of additional pattern forms, if any, that should be accepted as
> predicates has not been selected.

#### Compound Predicates

Predicates can be combined with `and` and `or`:

```
if x is not null and not 0 { ... }
if x is a Circle or a Rectangle { ... }
```

For `and`, both sub-predicates must hold; the resulting propositions are the conjunction of those from each sub-predicate.
For `or`, at least one sub-predicate must hold; the resulting propositions are limited to those that hold under *both* alternatives.

> **Provisional rule**
>
> A predicate extends as far to the right as the predicate grammar allows.
> When combining separate `is` expressions, use expression-level `and`/`or` with explicit grouping:
>
> ```
> if (x is not null) and (y is not null) { ... }
> ```
>
> The precise scoping and precedence rules for compound predicates will be refined as the design matures.

> **Evaluation concern**
>
> Compound predicates require readers and the parser to distinguish `and`/`or`
> within a predicate from `and`/`or` at expression level.
> If compound predicates prove to create too much ambiguity in practice, they may be restricted or removed in favor of expression-level combinators.

#### Predicates in Match Arms

The `case is` form is reserved for a possible future extension:

```
match value
{
case is a Circle:
    // ...
case is a Rectangle:
    // ...
case is null:
    // ...
}
```

It is not currently valid. Initial `match` arms must be statically comparable
under unique-best-match semantics, while arbitrary predicates and guards are
written as an `if`/`else` cascade. A future design must explain both specificity
and exhaustiveness before admitting predicates as match arms.

> **Provisional rule**
>
> The forms described in this section are the normative predicate grammar for
> now. It is intentionally conservative; additional forms, such as comparison
> predicates like `>= 0`, may be added later if the need is clear.
> The goal is for conditions involving `is` to read as natural English predicates, reducing reliance on less intuitive idioms like `if case` or `if let`.

### As Expressions (Type Ascription)

The contextual-keyword form `as` is a *type ascription*: the expression `x as
T` checks `x` against the type `T`, and the resulting expression has type `T`.
Despite the conventional name “cast operator,” `as` is dedicated grammar, not
a symbolic operator token. The same is true of `as?` and `as!`; no
`operator` declaration gives these forms authority. All three have the same
language-defined, non-associative precedence below symbolic infix operators;
they do not obtain that precedence from the symbolic graph. Thus `a + b as T`
ascribes the result of `a + b`, while `value as T as U` is an error. Separate
conversions must be written as explicitly grouped expressions or statements.

```
let value = 42 as Int64
let base = my_circle as Shape
```

A type ascription can serve several purposes:

* **Clarifying the expected type** for the benefit of the type checker or readers of the code (e.g., selecting a specific numeric type for a literal).
* **Widening to a supertype**: when `x` would otherwise have a more specific type, `x as T` explicitly gives it the supertype `T`.
* **Triggering implicit conversions**: in cases where the language would assign `x` the type `U`, but an implicit conversion from `U` to `T` is available.

The expression `some_expr as T` is comparable in meaning to `let tmp: T = some_expr` followed by using `tmp`.
An `as` expression may be preferred over a temporary when naming the intermediate value wouldn't add clarity.

If `T` is not a valid type for `x`---that is, if `x` cannot be typed as `T` through the above mechanisms---the compiler reports an error.

### As? Expressions (Conditional Dynamic Cast)

The `as?` form performs a dynamic cast, returning a value of type `Optional<T>`:

```
let add = expr as? AddExpr
```

If the runtime value of `expr` can be treated as type `T`, the result is the value wrapped in an optional.
If the cast fails, the result is `null`.

> **Provisional rule**
>
> In the initial version of Lace, `as?` applies only when `T` is a `record` type and the type of `x` is either `R` or `Optional<R>`, where `R` is a supertype of `T`.
> Whether `as?` will be extended to other type relationships is still being considered.

### As! Expressions (Forced Dynamic Cast)

The `as!` form performs a dynamic cast that panics if the cast fails at runtime:

```
let add = expr as! AddExpr
```

If the runtime value of `expr` can be treated as type `T`, the result is the value of type `T`.
If the cast fails, the program panics.

> **Evaluation concern**
>
> The `as!` form is included speculatively.
> Forced dynamic casts are a known source of fragile code, and this syntax is likely to be removed or restricted if there is any sign that it is encouraging unsafe patterns.
> Developers are strongly encouraged to prefer `as?` with explicit error handling over `as!`.

Parenthesized Expressions
-------------------------

A single expression enclosed in parentheses is a parenthesized expression, which overrides precedence or clarifies grouping:

```
(a + b) * c
```

A parenthesized expression is not a tuple; `(x)` has exactly the same type and value as `x`.
The operators inside the parentheses form an independently associated infix
sequence. The completed parenthesized expression is one operand when the
surrounding sequence is associated.
For tuple expressions (two or more comma-separated elements, or zero elements), see [Tuple Expressions](#tuple-expressions) under Literals.

If-Else Expressions
-------------------

An `if`-`else` construct may be used in expression context, where each branch produces a value:

```
let label = if count == 1 { "item" } else { "items" }
```

When the `then` keyword is used after the condition, the braces around the branches may be elided:

```
let label = if count == 1 then "item" else "items"
```

Both branches must be present and produce values of the same type.

Match Expressions
------------------

Similarly, a `match` may be used as an expression:

```
let name = match direction
{
case .North: "North"
case .South: "South"
case .East: "East"
case .West: "West"
}
```

Each arm must produce a value, and the `match` must be exhaustive.
Match expressions use the same inhabitation-aware exhaustiveness,
positional enum-payload patterns, and unique-best-match semantics as [match
statements](./statements.md#match-statements). Arm order and scrap contribution
order do not select the result.

Unsafe Expressions
------------------

An `unsafe` expression authorizes one call whose function type carries the
unsafe effect:

```
let result = unsafe foreign_operation(argument)
```

The marker applies to that exact call and does not disable other language or
ABI checks. The initial surface has no unsafe block, and a marker on a safe call
is diagnosed as misleading. Argument evaluation otherwise follows the ordinary
left-to-right call rules. See [Unsafe Callable Contracts And
Calls](./foreign-interoperation.md#unsafe-callable-contracts-and-calls) for the
complete initial contract.

Try Expressions
----------------

A `try` expression marks a sub-expression that may raise an error:

```
let data = try read_file(path)
let parsed = try parse(try read_file(path))
```

If the expression raises an error, the error propagates to the nearest enclosing `catch` clause (see [Statements](./statements.md#error-handling)).
The `try` keyword makes it visible at the call site which operations may raise, in contrast to a `try` *statement* block where the raising operations are not individually marked.

> **Open design question**
>
> The error-handling model (checked vs. unchecked exceptions, error types, etc.) is still being refined.
> The relationship between `try` expressions, `try` statement blocks, and any future error-handling mechanisms (such as `try?` for converting to optionals) will be specified as the design solidifies.

Closure Expressions
-------------------

A closure expression creates an anonymous function value.
Closures use the `func` keyword in expression position, with the same parameter and result syntax as a function declaration but without a name:

```
let increment = func (x: Int) -> Int { return x + 1 }
```

The type of `increment` in this example is `Func (Int) -> Int`.

### Parameter Type Inference

When the expected type of a closure is known from context, the types of its parameters may be elided:

```
let numbers = [3, 1, 4, 1, 5]
let sorted = numbers.sorted(by: func (a, b) -> Bool { return a < b })
```

Here, the parameter types are inferred from the expected type of the `by` argument.

### Result Type Inference

The result-type clause (`-> T`) may also be elided when the result type can be inferred from the surrounding context or from the type of the value returned in the body:

```
let sorted = numbers.sorted(by: func (a, b) { return a < b })
```

### Braced Closure Completion

A braced closure body obeys the same [completion and reachability rules](./statements.md#function-completion) as an ordinary function body.
After its result type is resolved, the body may reach its closing brace only when that result is definitionally equal to `Unit`; doing so implicitly returns `()`.

When the result-type clause is omitted, surrounding context or explicit returned expressions may determine the result type.
A reachable path to the closing brace fixes the closure's inferred result itself as `Unit`.
It is not an explicit `Unit` result that may be converted to a different expected result type, so a conversion from `Unit` to a non-`Unit` type never authorizes silent fallthrough.
The expected callable result must therefore be definitionally equal to `Unit`; values explicitly returned on other paths are checked against that result using the ordinary conversion rules:

```
let notify = func ()
{
    // The reachable closing brace infers Unit.
}

let invalid: Func () -> Int = func ()
{
    // error: the expected result is not definitionally equal to Unit
}

let also_invalid = func (condition: Bool)
{
    if condition
    {
        return 1 // error: Int is not compatible with the inferred Unit result
    }
    // The false path reaches the closing brace.
}
```

If no path reaches the closing brace, the result may instead be inferred from the explicit returned expressions and surrounding context in the ordinary way.

### Expression-Body Closures

When a closure's body is a single expression, the `=>` form may be used instead of a braced body with an explicit `return`:

```
let increment = func (x: Int) => x + 1
let sorted = numbers.sorted(by: func (a, b) => a < b)
```

The expression after `=>` is an implicit `return` operand and is checked or inferred under the ordinary result-type rules.
An expression-body closure has no fallthrough path, even when that expression has type `Unit`.
This form combines naturally with parameter and result type inference to yield compact closures in common cases.

> **Note**
>
> The `=>` syntax for expression-body closures is adopted as a clear, readable shorthand.
> Alternative forms (such as `func (x) { x + 1 }` or `func (x) -> { x + 1 }`) were considered but risk visual ambiguity between statement bodies and expression bodies.
> If experience shows that even shorter closure syntax is desirable, additional forms may be explored in a future revision.

### Closures and Captures

A closure may reference bindings from its enclosing scope.
These *captured* bindings remain accessible for the lifetime of the closure value:

```
let offset = 10
let add_offset = func (x: Int) => x + offset
add_offset(5)  // 15
```

> **Open design question**
>
> The precise capture semantics (capture by value vs. by reference, explicit capture lists, and the interaction with mutable bindings) are still being designed.

### Restrictions

Closures do not support generic parameters or `where` clauses.
A closure that needs to be generic should be factored out into a named `func` declaration.

Scrap Reference Expressions
----------------------------

In limited contexts, a scrap reference may appear where a single expression is expected:

```
let config = <<default configuration>>
```

This usage is constrained; see the [Scraps](../literate/scraps.md) chapter for details.

> **Note**
>
> Developers should carefully scrutinize any use of a scrap reference in expression position.
> In many cases, a named function, variable, or constant is a better choice.
>
> For example, `let config = <<default configuration>>` is just as readable as `let config = DEFAULT_CONFIGURATION`, and the latter requires less cognitive effort for most developers.
> A case like `let entity = <<deserialize the entity from the json_data>>` is practically calling for a helper function, so that one can write `let entity = deserialize_entity(from: json_data)` instead.
>
> A function or constant has a clear advantage over a scrap reference/definition pair: the reader does not need to remember which variable names are in scope (and what they mean) across distant reference and definition sites.
> The function's signature makes its inputs and outputs explicit.
>
> Whenever practical, developers using Lace should consider solving problems *without* scraps, and only leverage scraps when they are truly the best tool for the job.
> This guidance may eventually be expanded in the [Scraps](../literate/scraps.md) chapter or in a user's guide.
