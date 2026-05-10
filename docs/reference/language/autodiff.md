Automatic Differentiation
=========================

Lace intends to support automatic differentiation (autodiff) as a first-class language feature.
The design will build on the autodiff system in the [Slang shading language](https://shader-slang.com/), which itself draws heavily from the design work done on [Swift for TensorFlow](https://github.com/tensorflow/swift).
Full specification is deferred until the feature is closer to implementation; this chapter captures the intended scope and the key points at which autodiff intersects the surface language.

Key Language Touchpoints
------------------------

The following is an overview of the language-level concepts that autodiff support is expected to require.
Specific syntax, naming, and semantics are all subject to change.

### The `Differentiable` Interface

Types that support differentiation will conform to a `Differentiable` interface.
Conformance requires specifying an associated `Tangent` type (which must itself conform to `Differentiable`) representing the space of infinitesimal perturbations of values of the conforming type.

Standard scalar numeric types (`Float`, `Double`, etc.) will conform, with `Tangent` equal to the type itself.
Aggregate types (structs, records) whose fields are all `Differentiable` will be able to derive conformance automatically, with the `Tangent` type being a struct of the tangent types of the fields.

### Function Differentiability Annotations

A mechanism---likely a modifier keyword or attribute on function declarations---will indicate that a function is intended to be differentiable.
This annotation will also need a representation in function *types*, so that higher-order functions can require differentiable callables.
Whether differentiability appears as an effect clause (like `raises` or `async`), a type-level attribute, or some other form is still to be determined.

### Parameter Annotations

A `no_diff` annotation (or similar) on individual parameters will allow the author to exclude those parameters from differentiation.
This is useful for parameters that serve as configuration (loop counts, indices, mode flags, etc.) and should be treated as constants for the purposes of computing derivatives.

### Derivative-Requesting Operations

Built-in operations or standard-library functions will allow a programmer to request the derivative of a differentiable function.
The expected set includes at least:

* `fwd_diff(f)` --- forward-mode (tangent-linear) derivative of `f`
* `bwd_diff(f)` --- reverse-mode (adjoint) derivative of `f`
* Higher-level wrappers such as `gradient(of: f)` for the common case of computing the gradient of a scalar-valued function

Whether these are compiler built-ins with special syntax or ordinary generic functions is to be determined.

### `DifferentialPair` Type

A standard-library type `DifferentialPair<T>` (where `T: Differentiable`) will bundle a value of type `T` with a corresponding value of type `T.Tangent`.
This type is the natural return type of forward-mode differentiation: evaluating `fwd_diff(f)(x, dx)` would produce a `DifferentialPair` containing both the primal result and its tangent.

### Custom Derivative Declarations

A mechanism will allow authors to provide hand-written derivatives for specific functions.
Use cases include:

* Providing numerically stable derivatives for functions whose automatically derived derivatives would suffer from precision issues
* Bridging non-differentiable operations (FFI calls, hardware intrinsics, etc.) into the differentiable world
* Optimizing performance-critical derivative computations

In Slang, this is accomplished via attributes that associate a function with its custom forward or backward derivative.
The Lace equivalent will aim for a syntax that integrates naturally with the rest of the declaration system, but the specifics are deferred.

Design Status
-------------

None of the above constitutes a commitment to specific syntax or semantics.
The Slang implementation will provide a working baseline, and the Lace design will refine the surface syntax to be consistent with the rest of the language---for example, using Lace-style interfaces and declaration modifiers rather than Slang-style decorator attributes where appropriate.

Autodiff is a cross-cutting feature that touches the type system (the `Differentiable` interface, `DifferentialPair`), declarations (differentiability annotations, custom derivatives), function types (differentiability as a type-level property), and expressions (derivative-requesting operations).
As the design matures, the relevant details will be integrated into the appropriate chapters of this reference.
