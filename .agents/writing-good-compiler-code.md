# Writing Good Code for a Compiler

This document describes guidelines and techniques for writing robust and high-quality code for a compiler.

We assume that you are already following the guidance in [writing-good-code.md](./writing-good-code.md) and, in particular, are making use of the *core loop* as an approach to problem decomposition.

For any non-trivial compiler change, instantiate that loop with compiler-specific
questions before writing code:

- Which program representation does this code consume?
- Which representation does it produce, and how does that representation make
  the next stage easier?
- Which conditions are user-language validation errors, and which are compiler
  structural invariants?
- Which construct owns each diagnostic?
- Which public behavior should tests protect, and which internal dumps are only
  observation points?

## Pick the Right Representation

Writ large, a compiler is a pipeline of stages where each one accepts some representation of a program as input, and produces some representation of the same program as output.
The beginning and end of that pipeline are constrained, being the source language and target machine code language, respectively.
For all the other stages of the pipeline, we are free to choose the representation for ourselves.

Program representations can be ASTs, DAGs, CFGs, etc.
They can be typed, untyped, have explicit use-def information or not, etc.
There are too many options for one to stumble upon the right representation by chance, or merely by following what another compiler has done.

A key insight to apply is that, all other factors being equal, the best representation for a pipeline stage to output is whatever format makes the *next* stage's job as easy as possible.

As a concrete example, suppose that:

- the source language allows for some amount of implicit type conversion/coercion, including user-defined implicit conversion functions

- the semantic checking stage is responsible for validating cases where an expression of some type `Source` is used in a context that expects a value of type `Destination`, and issuing a diagnostic when this implicit conversion is not allowed/possible

- the next stage is a lowering pass that must emit code in a format *without* support for implicit conversions; all of the operations needed for conversion (including possible calls to user-defined conversion functions) need to be explicit

In this scenario, it would be a bad implementation choice for the semantic checking stage to merely make a yes/no determination of whether an implicit conversion should be allowed and, in the case where it is, have the output representation encode the expression as something like `ImplicitConversionExpression(destination_type: Type, source_expression: Expression)`.
In order to know that the conversion was valid, the semantic-checking stage must have identified what compiler-defined conversion rule, user-defined conversion function, etc. was available, so that the conversion should be allowed.
However, with the simple representation of `ImplicitConversionExpression`, that information on the provenance of the validity decision is lost.
The lowering stage would thus know that a conversion of the `source_expression` to the `destination_type` is allowed/valid, but in order to determine *how* to perform the conversion (what code to emit in the lowered representation), it would seemingly need to repeat work that the semantic-checking stage already did.

For this specific example, a better representation would be to have the `ImplicitConversionExpression` produced by semantic checking include an additional field `witness: TypeConvertibilityWitness`.
The `TypeConvertibilityWitness` type encodes the information the semantic-checking stage identifies that shows implicit conversion is possible (identifying the built-in rule or user-defined function to apply).
Given an `ImplicitConversionExpression`, the lowering pass can then trivially find the information it needs in order to do its job, because it was already bundled in the representation it received as input.

When working in some stage of a compiler seems frustrating, or even impossible, it is quite often because the intermediate representations or other data structures being used are not modeling the task in the right way.
Conversely, if you design the right internal/intermediate representations, it will often feel like compiler passes just "write themselves."

## Favor Orthogonality

Favor orthogonal mechanisms over long checklists of special cases.
The behavior of the system for a special case should usually fall out of a general rule.
For example, once Lace has a `Unit` type and a HIR-level unit literal, a bare `return` can be modeled as returning an implicit unit literal.
Ordinary coercion can then decide whether that is valid for the surrounding function result type, instead of semantic checking of `return` needing to introspect whether the function returns the `Unit` type (implicitly or explicitly).

### But Be Willing to Specialize for Diagnostics

For the purpose of UX things like diagnostics, users will often benefit from messages that are tailored to the specific scenario.
For example, while the above description of how to check a function with bare (no operand) `return` in a function that expects a non-`Unit` result type is clean and orthogonal for the compiler *implementers*, a compiler user might strongly prefer to see a tailored message for "return without an expression in a function with result type `Foo`" sort of message.

Techniques that can improve the ability to provide such tailoring include:

- Pass a structured representation of the surrounding context down the call stack, and into operations that might need to diagnose an error (e.g., type coercion).
  This structured representation should be an ADT that can pass along data about the context (e.g., in a "return" context, pass along the AST `return` statement itself).

- Rather than directly emit a diagnostic when a problem is detected, instead factor the diagnostic emission logic out into a subroutine that receives the information about the condition being diagnosed, along with the representation of context described above.
  That subroutine can then be embellished to pattern-match on the context or other information, to implement any desired policy for how to emit tailored diagnostic messages, without affecting the code site(s) that detect the condition to be diagnosed.

  For things like lint or warning diagnostics, the subroutine might even implement policy choices that affect whether or not a diagnostic is emitted at all.

This kind of strategy decouples the orthogonal mechanism for detecting conditions that should (possibly) be diagnosed, from the policy choices about how to tailor diagnostic messages to the surrounding context.

## Know What is Public Interface vs. Debugging/Testing Support

Most compilers have a large number of internal/intermediate representations and data structures, and in order to aid in both debugging and testing it is common to provide the ability to dump these intermediate representations during command-line compilation, even in release builds of a compiler.
It is important to understand when a given representation and its textual dump format is part of the stable public interface of the compiler (such that it should be documented and have directed tests to avoid regressions), vs. when it is just a non-stable implementation detail.

For example, in the Lace compiler, all formats aside from the textual input language and any target-specific machine-code formats are strictly internal implementation details.
This includes the textual formats for dumps of AST, HIR, LIR, etc.

It is important to note that while test cases may rely on these internal representations (e.g., dumping the AST as part of a test case for the parser), such tests should only be authored to validate the public/documented behavioral contract of the compiler.
Tests that exist only to constrain/enforce the particulars of one or more intermediate representations and their textual dump format are harmful rather than helpful.

## Know What is a Structural Invariant vs. a Semantic Check

Users of a compiler are allowed to feed it bad code.
If a user crafts a file such that feeding it to the compiler causes a crash *in the compiler*, then that is a compiler bug, independent of whether the user's program was valid or not, according to the rules of the language.

Handling code with syntax, semantic, or logic errors is just a specific instance of the general case of handling untrusted and potentially-invalid input.
The rules of the programming language being compiled are not invariants to be asserted on an input program, but validation checks to be performed.

The story is completely different, though, for the in-memory intermediate representations that flow between compiler stages.
Each intermediate representation may have structural invariants/requirements, whether they are enforced by the data type itself, or are just documented rules.
Similarly, a given stage that produces an intermediate representation as output should document any additional guarantees/postconditions it claims will be upheld in code it produces.
Stages should aggressively check for / assert these kinds of structural rules and assumptions, because when an intermediate program violates the compiler's assumptions, it indicates a bug in some upstream stage/pass (or a bug in the assumptions being made).

If a stage of the compiler, such as semantic checking, produces *structurally* invalid code in an intermediate representation, when given particular input code that is invalid according to the language's rules, that represents a bug in the semantic checker; it should have detected and diagnosed the invalid program according to the language rules, and refused to produce an output program for the next stage.

## Using "Error Values" to Simplify Semantic Checking

When writing semantic checking, there are a few main ways that a subroutine (e.g., to check/validate a particular kind of expression) can handle input that violates the rules of the language:

- Panic, throw an exception, etc.: these are all inappropriate because they treat invalid input data (from an untrusted source) more like a violation of a structural invariant.

- Return a wrapped type like `Option` or `Result`, that can encode either success (with a value) or failure / absence of a value: this is on the face of it more appropriate, but often results in a glut of boilerplate code as every semantic-checking rule for a kind of expressions must handle the presence or absence of a valid/checked result for each of its sub-expressions.
  In addition this approach is, in effect, lossy: an entire expression tree or statement can easily be reduced to a single `None` value, with everything about the structure of the original syntax lost.

- Use some kind of "error value" (a specific take on the "null value" design pattern).
  This is often the right choice.

An example of an error value would be giving an ADT like `Expression` a case `Expression::Error` to serve as a placeholder to stand in for a sub-expression that had errors in it.
Unlike an `Optional<Expression>`, the error value is a *structurally* valid `Expression` instance, even if it represents an invalid expression in the input program.

Because an error value is a structurally valid instance of its type, it allows a lot of code to focus on the "happy path" and abstract over whether or not things like sub-expressions, sub-statements, etc. passed all validity checks.
By pattern-matching for and handling the error value in appropriate places, it is possible to ensure that cascading errors are avoided, while also allowing semantic checking to recover from errors in, e.g., a single sub-expression, and still produce additional non-cascading diagnostics for errors in other parts of the code.

In order to avoid problems in downstream stages, whenever a stage like semantic checking produces an error value it should also emit an error diagnostic, and guarantee that it will not produce an output program for downstream consumption that contains any error values (e.g., by not producing output in the case where any errors were diagnosed).

## Diagnostics

A dedicated "diagnostic sink" abstraction is an invaluable utility.
Bottlenecking all diagnostic emission through a sink abstraction enables both:

- Centralizing certain key services such as silencing certain warnings/lints or promoting them to errors, as well as ensuring that as soon as some piece of code diagnoses an error with "fatal" severity the entire compiler is terminated.

- Plugging in distinct implementations of diagnostic handling, including capturing and buffer up diagnostics, or immediately streaming them to `stderr`.

Using a diagnostic sink implementation that immediately streams diagnostics to `stderr` is invaluable during development, when a compiler might still crash without going through its intended "internal compiler error" path.

Using a diagnostic sink that buffers up diagnostics is invaluable for any cases where the simplest (or only) way to determine how to handle a situation (e.g., whether to call overload A or B of a function at a given call site) is to just *try* things and see how it goes (try each of A and B with a buffered sub-diagnostics-sink and see which of them, if any, is found to be valid).
