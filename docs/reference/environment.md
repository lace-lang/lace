Language And Build Environments
===============================

The Lace language specifies what a program means, while an **environment**
supplies declarations and services that a particular build may use. Keeping
those concerns separate lets the same language support a small freestanding
artifact, an application with a full standard environment, and an explicitly
hosted program without making any one host library part of every Lace program.

This chapter names the layers and dependency relationships used throughout the
reference. It deliberately does not choose how the compiler physically loads
its trusted declarations. Compiler synthesis, compiler-owned Lace source, and
a dedicated kernel module are implementation alternatives so long as they
preserve the authority and dependency contracts below.

Environment Layers
------------------

The layers below describe semantic roles, not necessarily separate packages,
files, or binaries:

* A **kernel facility** is an irreducible, compiler-trusted part of the
  language implementation. Examples include universe machinery, primitive
  runtime representations, and operations that cannot bootstrap from ordinary
  Lace definitions. A kernel facility is not automatically a source name,
  module member, runtime function, or native symbol.
* A **compiler intrinsic** is behavior that a compiler implements specially for
  one exact semantic identity. An intrinsic may operate during compile-time
  evaluation or expand during runtime lowering. Familiar spelling or a
  matching signature never grants intrinsic behavior to an ordinary
  declaration.
* A **privileged declaration** is a declaration whose compiler-owned provenance
  permits a role that ordinary package source cannot claim. It still has one
  stable declaration identity, a source location suitable for diagnostics, and
  a checked contract. Privilege is attached by trusted provenance and exact
  identity, not by recognizing a reserved-looking name.
* The **prelude** is the smallest ordinary Lace source layer present in every
  language environment. It may define language-facing operators, literal
  behavior, protocols, and conversions on top of the kernel. It does not
  depend on an operating system, a C library, or another optional native
  provider.
* A **core module** is an ordinary module that supplies familiar language-level
  facilities beyond the prelude, such as collections or text. A profile may
  import a core module automatically. Automatic import does not make that
  module part of the prelude or authorize an undeclared native dependency.
* A **runtime contract** describes a service needed to implement source
  semantics, such as allocation or retained storage. A **runtime provider** is
  a selected implementation of such a contract. Source code depends on the
  contract; the build profile chooses a provider and therefore any native
  dependencies used by that implementation.
* A **platform module** exposes facilities associated with an operating system,
  execution platform, or other hosted environment. A **foreign module**
  exposes declarations implemented outside Lace through a specified foreign
  interface. Such modules are ordinary dependencies even when distributed
  with the compiler.
* A **native input** is an object file, archive, shared library, search path, or
  comparable build input named for native linking. Native inputs belong to an
  artifact build request; they are not implied merely because the compiler
  understands the corresponding calling convention.

The word *built-in* is otherwise qualified in this reference. A built-in
literal is reserved syntax, a built-in type is a language-provided semantic
type, and a core module is an environment layer. Those uses do not
by themselves imply that Rust code synthesized a declaration or that generated
object code needs a host library.

### Precondition Termination

The prelude provides the ordinary operation
`func precondition(condition: Bool) -> Unit`. Its implementation may cross one
irreducible unconditional-termination boundary supplied by the kernel. That
boundary is privileged only for the exact compiler-authenticated declaration;
an ordinary declaration with the same spelling or signature remains an
ordinary callable and does not gain termination semantics.

The kernel operation is implemented directly by the compiler and requires no
runtime provider, C library, foreign symbol, or native input. The prelude
wrapper is the language-facing contract: higher-level library code uses
`precondition`, not the hidden kernel declaration. This initial facility
carries no message, unwinding, exception, recovery, logging, or general
contract-system behavior.

### Aggregate Placement

The structural tuple family's irreducible variable-arity representation role
is a kernel facility attached to one authenticated, source-backed `Tuple`
declaration identity. Structural tuple construction and positional projection
are part of that compiler-owned role because ordinary source has no general
variadic mechanism with which to express them. Higher-level tuple operations
that do not require structural privilege belong in ordinary core or library
source. This narrow boundary does not introduce general generic packs.

`Result` and array declarations and their ordinary operations are core-module
facilities. A profile may import them automatically, but that policy grants no
kernel or prelude authority and introduces no native dependency by itself.
Fixed `Array<N, T>` requires neither an allocator nor a runtime provider;
future unknown-count storage may add a separately selected runtime contract.

`Byte` and `String` are also Core-owned ordinary data identities. The initial
literal-backed `String` representation and fixed `Array<N, Byte>` storage
require no allocator or runtime provider. Their authenticated lowering hooks
belong beneath the Core declarations and do not make text or byte buffers
kernel types. C/POSIX bridge operations remain optional low-level module
facilities rather than methods smuggled into Core.

Independent Dependency Axes
---------------------------

Each environment component has independent answers to the following
questions:

* **Catalog knowledge** --- does the compiler recognize the component's exact
  source-facing module name, even when the selected profile does not provide
  it?
* **Availability** --- is the component present in the selected language
  environment?
* **Activation and loading** --- has this request demanded and prepared the
  component's source and semantic identity?
* **Visibility** --- can this source module name its declarations through the
  ordinary module and import rules?
* **Automatic import** --- does the environment make those declarations
  visible without a written import?
* **Bootstrap necessity** --- must the compiler load the component before it
  can check later environment layers?
* **Runtime necessity** --- can using the component require a selected runtime
  contract or provider?
* **Native-link necessity** --- does this artifact refer to native symbols or
  require startup and linker inputs supplied outside Lace?

These are independently represented policy and dependency axes; one must not
be inferred merely from another. Their explicit validity relationships still
apply: an automatic import requires an available, activated target, and a
checked import edge requires an exact loaded module identity. Beyond those
relationships, an automatically imported core module need not be part of the
compiler bootstrap, and a compiler-known C calling convention does not link a C
library. Conversely, a hosted executable can use native startup objects even
when its Lace source contains no foreign call.

For an explicit import, successfully parsed module-scope syntax first names a
catalog entry. Profile availability then permits the environment component to
be activated, and activation closes transitively over imports written in each
newly loaded compiler component. First-demand order is deterministic; repeated
demands load a component once, and component-import cycles terminate. Unknown,
unavailable, malformed, and nested import syntax creates no activation demand.

### Compiler-Distributed Component Parts

A compiler-distributed environment component may explicitly comprise a public
interface part and an implementation-only part. Both parts are checked as
ordinary Lace source in one logical module, share one internal declaration
namespace, and may use imports written in either part. A public wrapper may
therefore call an implementation-only helper without inventing a second module
or making the helper client vocabulary.

Only declarations originating in the public part enter the module's exported
declaration inventory. Qualified lookup, overload formation, and future
selective-import lookup operate on that inventory, so a client behaves as if an
implementation-only declaration did not exist. A failed client lookup must not
reveal its name, signature, count, or source location. Public and private
declarations still share one internal namespace: ordinary duplicate and
overload rules apply while checking the component itself.

The initial boundary admits private functions, foreign functions, types, and
aliases needed to implement public operations. It does not admit private
implementation/conformance declarations, operator declarations, or precedence
groups, because those forms contribute provider semantics to importing modules
without named lookup. Such provider contributions must remain public until the
language has a general visibility-aware provider model.

Component-part roles are explicit catalog metadata, never inferred from a
virtual filename. The checked module and HIR/LIR presentations retain each
physical source part, allowing diagnostics and dumps to identify private
implementation provenance truthfully. Catalog knowledge and availability still
do not load either part. Activation prepares the parts together, and an unused
private foreign declaration creates no executable root, reachable native
symbol, or native input; ordinary reachability applies when a public body calls
it.

An explicit or automatic import becomes an ordinary checked module edge only
after the target is known, available, and loaded with an exact semantic
identity. Automatic policy does not make a module part of the kernel or
prelude, and availability or activation alone contributes neither a namespace
nor provider semantics. The current one-primary-source prototype applies
profile automatic imports to that primary source; compiler-distributed modules
declare their own imports.

Environment Profiles
--------------------

An **environment profile** is an explicit build contract that selects:

* which independently selected compilation targets it admits and which
  target-specific provider facts apply after compatibility is established;
* the kernel, prelude, core, platform, and foreign components available to
  source;
* which available modules, if any, are imported automatically;
* the runtime contracts and concrete providers used by the artifact;
* the entry, startup, linker, and host facilities assumed by the artifact; and
* the native inputs that the profile contributes independently of inputs named
  by the artifact itself.

Selecting a profile does not change the meaning of a declaration that exists in more than one profile.
It changes which declarations and providers are available and which build dependencies are authorized.
A diagnostic for a missing facility should therefore distinguish an unavailable source component, an unsupported target capability, a missing runtime provider, and a missing native link input.

The build request selects its compilation target and environment profile as independent inputs.
Environment resolution validates the profile against that already-selected target; it does not replace the target, derive one from the requested artifact kind, or become a competing source of target identity.

Prototype Test Profiles
-----------------------

The prototype represents two deliberately test-scoped profiles.
Both admit only the compiler-neutral `host` target, supply the compiler-owned Lace kernel source for later semantic authentication, supply the ordinary Lace prelude, and make the compiler-distributed `Core` and `UTF8` modules available and automatically imported.
`Core` is Lace source containing target-independent language vocabulary.
Most Core declarations remain ordinary declarations. A declaration headed by
`core(role)` is instead a compiler claim whose authority requires both a
recognized role and exact activated Core-component provenance; copying the same
text into another module grants no compiler-known meaning.
Its automatic import is ordinarily a checked namespace edge: source may write qualified names such as `Core.Result`, but automatic policy does not make `Result` visible without qualification or grant the module kernel authority or prelude membership.
The implemented fixed-array family, Byte scalar, and String value are narrow exceptions:
automatic Core policy projects the exact authenticated `Core.Array` and
`Core.Byte`, and `Core.String` bindings into the primary module under the bare
names `Array`, `Byte`, and `String`. These projections create no second
declarations and flatten no other Core vocabulary. In particular, the
String-observation functions remain Core-qualified operations rather than
becoming unqualified primary-module vocabulary.
Both profiles leave their runtime-contract, runtime-provider, profile-prefix-native-input, and profile-suffix-native-input inventories empty.

| Axis | `minimal-host-test` | `hosted-native-test` |
|---|---|---|
| Known module catalog | `Core`, `UTF8`, `C`, `POSIX` | `Core`, `UTF8`, `C`, `POSIX` |
| Available modules | `Core`, `UTF8` | `Core`, `UTF8`, plus `C` and `POSIX` when the selected target publishes their ABI capabilities |
| Automatic imports | `Core`, `UTF8` | `Core`, `UTF8` |
| Initial activation without written imports | `Core`, `UTF8` | `Core`, `UTF8` |
| Runtime contracts and providers | none | none |
| Profile native inputs | none | none |
| Executable-link provider | none | hosted compiler driver |

The prototype compiler command requires `--environment-profile PROFILE` for every compilation.
It accepts the two names below without supplying a default or deriving one from the requested artifact kind.
Compilation target selection remains a separate request decision even though the current CLI exposes only the host target.

The `minimal-host-test` profile has no executable-link provider.
It can compile language-only HIR, LIR, LLVM IR, and object artifacts, but a request for an executable fails as a missing environment capability before source loading or native linking.

The `hosted-native-test` profile additionally selects the prototype's audited host compiler-driver executable provider.
Environment resolution uses the exact `LACE_LINKER` operating-system string when that variable is present and otherwise selects `cc`; it pairs that executable with the GNU-compatible driver dialect without checking whether the tool exists.
Native-input preflight and process creation later produce the corresponding link evidence.
The provider may use the toolchain's ordinary startup and system-library defaults, but it contributes no typed native input and creates no source-level C or libc dependency.

The initial `Core` source is `stdlib/core.lace`.
It declares the generic enum `Result<Value, Error>` with the positional cases
`Success(Value)` and `Failure(Error)`, claims the structural family
`core(array_type) type Array<N: Int, T>;`, the ordinary scalar identity
`core(byte_type) type Byte;`, and the permanent ordinary value identity
`core(string_type) type String;`. It also claims the exact compiler operations
`core(utf8_code_unit_count)` and `core(utf8_code_unit)` described under
[String](./language/types.md#the-string-type).
Core also declares the ordinary public operation
`remaining_byte_region_bounds` described under
[Bounded Foreign Byte Regions](./language/foreign-interoperation.md#bounded-foreign-byte-regions).
That function is Lace source, not a `core(role)` claim: it composes the standard
checked `Int` operations and `precondition` without acquiring a compiler-only
representation or lowering rule.
The `Result` cases use ordinary enum construction and matching; that declaration
receives no compiler-only checking or lowering behavior. Semantic checking
authenticates every claim's exact declaration and callable signature against
Core provenance. Array
applications denote the fixed-array type described under
[Array](./language/types.md#array), while Byte denotes the target-independent
unsigned octet described under [Byte](./language/types.md#byte), and String
denotes the copyable length-bearing value described under
[The String Type](./language/types.md#the-string-type). None of these claims
declares allocation behavior or a runtime provider. A same-spelled user
declaration remains unrelated and cannot acquire compiler-owned meaning.
It adds no runtime contract or provider, native input, foreign symbol, executable-link capability, or source-level libc dependency.
The driver loads it because automatic-import policy places its role in the initial activation set, not merely because the compiler knows its catalog name or the profile makes it available.
Primary source may consequently qualify `Core` declarations without writing an
import, while the checked import graph still records the exact automatic Core
edge.
It may additionally write either `Array<N, T>` or `Core.Array<N, T>` for the
same canonical structural type, and either `Byte` or `Core.Byte` for the same
scalar identity, and either `String` or `Core.String` for the same text-value
identity. No comparable implemented bare binding is introduced for `Result`,
the String-observation functions, or other Core declarations.

The initial `UTF8` source is `stdlib/utf8.lace`. It is an ordinary,
target-independent Core-kind namespace imported automatically by both profiles.
Its transparent `alias CodeUnit = Core.Byte` makes `UTF8.CodeUnit` exactly the
same semantic identity as `Core.Byte`; it introduces no decoder, text runtime,
integer operations, C identity, or foreign-boundary admission.
Checking an unused `Core.Result` template may retain ordinary semantic or Generic-LIR metadata, but availability alone does not make any closed application, monomorphic definition, LLVM type, runtime dependency, foreign symbol, or native input reachable.

`C` is an ordinary foreign module and `POSIX` is an ordinary platform module.
`hosted-native-test` makes each available for explicit import only when the independently selected target publishes the corresponding audited ABI capability, and imports neither automatically.
The current prototype publishes both capabilities for its x86-64 GNU/Linux
default-LP64 host configuration and publishes neither on other host
configurations, including the distinct x32 ABI.
A valid import activates the exact component; pure source activates neither, and importing one does not load the other unless an activated component explicitly imports it.
The POSIX catalog entry explicitly pairs its public `stdlib/posix.lace` source
with `stdlib/posix-implementation.lace` as an implementation-only contribution.
That private source is initially empty infrastructure for repository-owned
wrappers; its filename carries no semantic authority.
The compiler-owned sources declare the authenticated carrier identities `C.Int`,
`C.Size`, `C.RawPtr`, and `POSIX.SSize`, together with the authenticated
`C.Ptr<T>` constructor and the safe target operation `C.equal`. Their physical
ABI facts remain solely in the resolved target description rather than being
copied into source. `C.equal` is a compiler-lowered operation identity, not a
foreign callable, libc symbol, or operator overload. Merely importing these
facilities introduces no runtime requirement, native symbol, or link input;
only an executable use requires a lowering representation.

The compiler-owned sources also declare the exact integer boundary operations
specified under [Explicit Integer Boundary
Operations](./language/types.md#explicit-integer-boundary-operations).
Within an authenticated bodyless Core, C, or POSIX operation claim, the
contextual term `builtin(Int)` denotes the ordinary Lace `Int` identity without
requiring that component to acquire it through an import. This spelling is not
a general source-level type term: it is accepted only while authenticating the
closed expected role, provenance, and signature together. Copying the
declaration, role prefix, or `builtin(Int)` spelling into user source grants no
compiler authority.

The compiler-owned C source also declares the immutable and mutable
fixed-`Array<N, Byte>` region capabilities under later implementation. Their constructors are
authenticated only after imports against the exact `Core.Array`, `Core.Byte`,
ordinary Lace `Int`, and region-result identities; they do not enter ordinary
callable lookup or produce values. The active epoch's remaining component
contract adds the immutable static-String source under later implementation, checked
advancement under later implementation, raw provider operations and outcomes under later implementation, and
the explicitly unsafe stronger `read_into` and `write_all` families under
later implementation. Those future source APIs remain inert without reachable calls and do not
cause their private provider symbols or native inputs to be selected merely by
import.

The initial buffered POSIX proof uses a repository-owned C shim, but that shim
is not a hidden part of `POSIX` availability or `hosted-native-test`. Each
artifact that executes the provider names the shim object and the C dynamic
library in its ordered native-input request. Pure source, static text that
never reaches I/O, and imports that do not call the provider acquire neither
dependency. A future standard hosted provider may contribute equivalent
inputs only through a distinct explicitly selected provider contract.

Environment provenance is selected from the physical compiler component
catalog. Equal source bytes, a matching module spelling, or a virtual-looking
filename cannot forge it, and environment provenance does not grant kernel
privilege. Unactivated component bytes cannot fail a compilation. Once a
component is activated, its lexing, parsing, or semantic failure is an internal
compiler failure with exact virtual-source spans. A user-primary diagnostic
remains a source failure when only a secondary label points into compiler-
distributed source.

The prototype's `hosted-native-test` profile is an implementation and test
profile, not the definition of Lace execution. Its currently audited host
startup and linker behavior is recorded in the [compiler and development-
environment principles](../../.agents/compiler-and-environment-design-principles.md#current-test-profiles-and-hosted-native-contract).
Neither that convenience profile nor a future hosted profile makes libc a
language-level dependency.

Conversions And Lowering Adaptations
------------------------------------

A source-level implicit conversion exists only when semantic checking records
conversion evidence. Implementing the selected conversion operation with a
compiler intrinsic does not change the evidence into a compiler-defined
conversion. For example, the prelude's `Int32`-to-`Int` conversion is a
user-defined conversion even though its current body delegates to a
compiler-known widening operation.

The language reserves room for a distinct **compiler-defined conversion**
category, but the currently specified environment supplies no conversion in
that category. The first facility that introduces one must specify its exact
source and destination types, evidence identity, and overload-ranking
behavior; it must not impersonate a prelude or user-defined conversion.

Representation changes at a lowering boundary are not implicit conversions.
In particular, direct `Unit` values remain present through semantic checking
and Lace IR even though native lowering erases their parameters and maps their
results to `void`. Foreign calling-convention adaptation is likewise governed
by the checked foreign signature rather than by ordinary Lace convertibility.
