# Compiler Pipeline Ownership

This document explains the current implementation architecture of the Lace
compiler: which subsystem owns each program representation, which operation is
allowed to construct it, and which later stages may consume it. It is a map for
maintainers, not a language specification or a delivery plan.

The [language reference](../docs/reference/README.md) remains authoritative for
what Lace programs mean. [Compiler And Development-Environment Design
Principles](compiler-and-environment-design-principles.md) records durable design
rules. This document is narrower: it records how the checked-in compiler
currently carries source meaning through its pipeline, including transitional
boundaries whose long-term owner is already clear.

Crate boundaries are useful parts of this map, but crate names do not determine
architecture by themselves. In several stages the representation and its sole
constructor intentionally share a crate so private fields can enforce the
representation's invariants. That co-location is a design choice, not evidence
that data and algorithms have been confused.

## Production Dependency And Data Flow

At the process boundary, the CLI constructs a request and passes it to the
driver. The diagram below follows compiler data after that handoff and ends
where the driver returns structured results for CLI presentation:

```text
source paths and compile options
    |
    v
lace-driver
    |
    +-- lace-target -------- selected target and resolved neutral ABI facts
    |
    +-- environment -------- selected profile and resolved build dependencies
    |
    +-- lace-source -------- immutable text, source identity, spans
    |
    +-- lace-markdown ------ Markdown nodes and Lace code-block spans
    |       |
    |       +-------------- plain .lace and Markdown blocks converge
    |                       as source-backed code chunks
    |
    +-- lace-lex ----------- raw lexemes, tokens, trivia
    |
    +-- lace-literate ------ module/scrap token ranges and resolved scraps
    |
    +-- lace-syntax -------- source-faithful concrete syntax
    |
    +-- lace-sema ---------- CheckedProgram, semantic stores, checked HIR
    |
    +-- lace-ir ------------ generic LIR
    |       |
    |       +-------------- specialization planning and monomorphization
    |                       produce sealed monomorphic LIR
    |
    +-- lace-codegen-llvm -- LLVM IR or target object bytes
    |
    +-- lace-link ---------- typed native request, preflight, process result
    |
    v
lace-cli ------------------- command policy and human/JSON presentation
```

`lace-driver` is the orchestration owner. It is allowed to depend on every
production stage because it chooses the requested stopping point, retains the
source manager that gives diagnostics meaning, and prevents partial results
from being published as successful compilation. A transformation crate does
not depend back upward on the driver or CLI.

[`lace-diagnostics`](../crates/lace-diagnostics/src/lib.rs) is a cross-cutting
leaf above `lace-source`. Compiler stages construct structured diagnostic data;
they do not render command-line JSON or choose process exit policy. The CLI is
the final presentation boundary.

### Source ingestion and front-end construction

[`lace-source`](../crates/lace-source/src/lib.rs) owns immutable source files,
line maps, and source coordinates. The driver creates one `SourceManager` for a
compile attempt. It registers each explicit or compiler-owned source before
that source's own front-end work borrows it; optional components are not
registered before activation demand exists. A diagnostic span is meaningful
only with that same manager.

Plain `.lace` input becomes one whole-file code chunk. For `.lace.md` input,
[`lace-markdown`](../crates/lace-markdown/src/lib.rs) parses the Markdown source,
retains an owned Markdown model, and identifies the original-source body span of
each Lace code block. The driver then treats those spans exactly like plain
source chunks. Markdown nodes and section structure remain available to
documentation clients, but the compiler path needs only the extracted code-block
spans after ingestion.

[`lace-lex`](../crates/lace-lex/src/lib.rs) constructs one `LexedCodeBlock` for
each code-chunk span. That value owns its lexeme pool, raw occurrence stream,
parser-facing token stream, trivia attachment, and exact source spans. Later
stages may query lexical information, but they cannot manufacture a token or
attach it to another block's pool.

[`lace-literate`](../crates/lace-literate/src/lib.rs) performs the
document-level work between lexing and parsing. `chunk_code_block` partitions a
block into an optional module range and scrap definitions. The driver then
groups the matching lexed/chunked blocks for one source document and calls
`resolve_scraps_in_document`, producing a graph from each reference to its
ordered definitions. Scraps remain source-backed ranges; resolution does not
copy or macro-expand their tokens.

[`lace-syntax`](../crates/lace-syntax/src/lib.rs) owns the concrete syntax tree
and the private recursive-descent parser that constructs it. Public parse entry
points select the grammar for module, declaration-scrap, struct-body-scrap, or
statement-scrap ranges. CST nodes preserve source-faithful tokens and spans while
deliberately leaving name meaning, operator association, overload selection,
and type interpretation to semantic analysis.

### Checked semantics and Lace IR

[`lace-sema`](../crates/lace-sema/src/lib.rs) consumes parsed syntax and owns
semantic identity. A `CheckedProgram` contains its program-owned type,
declaration, struct, protocol, operator-metadata, and compile-time-term stores
together with its memoized `SemanticDatabase` and checked HIR. Stable
owner-qualified IDs connect those values. The checker indexes declarations
before demanding their signatures and bodies, resolves semantic queries under
explicit cycle policies, and publishes the program only after its diagnostics
are clear, the source-backed kernel registry is complete, and all requested
compiler-prelude roles have been validated.

HIR is checked meaning, not a second source tree. Calls retain the selected
declaration and evidence; control flow retains typed destinations and summaries;
generic wrappers remain explicit; places and assignments retain the capabilities
proved during checking. Later lowering consumes those facts rather than
repeating lookup, overload resolution, conversion search, or conformance search.
The `--emit hir` text is a debugging presentation, not a stable interchange
format.

[`lace-ir`](../crates/lace-ir/src/lib.rs) owns two distinct backend-independent
runtime representations and the transformations between them:

- `GenericLIRProgram` preserves generic binders, substitution environments,
  conformance evidence, complete nominal enum and struct definitions, function
  templates, and typed control-flow graphs. Enum definitions retain complete
  source cases, exact owner-qualified payload slots, and a distinct
  source-ordered runtime-possible subset. Construction retains exact slot/value
  pairs without choosing a physical tag or payload representation. Exhaustive
  enum matches lower to logical switches whose nonempty case groups partition
  the complete runtime-possible inventory by destination. Each incoming edge
  operand explicitly distinguishes a predecessor-owned SSA value from a
  payload slot produced by selecting one exact case. Only singleton exact-case
  groups may produce payloads; named positional patterns become typed arm-block
  parameters in declaration-slot order, while wildcard positions and
  multi-case fallback groups produce none. This edge contract represents
  logical extraction without inventing payload layout, tag encoding, or a
  standalone projection instruction. Empty-enum paths end in an
  evidence-bearing unreachable terminator.
  `lower_checked_program` is the representation's production constructor.
- Specialization planning discovers the finite reachable closure of concrete
  function instances without asking semantic analysis to re-resolve a call. It
  closes each reachable nominal instance by source definition and canonical
  applied type. A planned enum retains its complete ordered source payloads,
  runtime-possible case subset, and exact case-construction and logical-switch
  closures while still making no tag or layout decision. A switch closure also
  preserves each destination operand's value-or-payload provenance, so
  specialization can rehome exact payload identities instead of reconstructing
  them from ordinal coincidence. Complete payload types close as
  representational metadata, but by-value reachability follows only
  runtime-possible cases. The plan records separate runtime-layout evidence on
  every retained enum, struct, and tuple shape, so metadata needed to type an
  impossible case cannot accidentally become a backend layout request.
  Closing a generic struct reconstructs its binder context from the
  application. One aggregate-containment proof follows runtime-possible enum
  payloads, struct fields, and transparent tuples by value, and rejects any
  reachable enum-or-struct source-template re-entry as an infinite layout.
  Unused enum and struct definitions, unused templates, and pointer pointees do
  not become runtime instances.
- Monomorphization then constructs `MonomorphicLIRProgram`, whose separate
  runtime-only vocabulary makes residual symbolic generics unrepresentable to
  the native backend. Reachable enums, complete payload products, and distinct
  runtime-possible case inventories are rehomed under fresh program identities;
  construction retains exact slot/value pairs and exhaustive switches remain
  logical with sealed value-or-payload incoming operands and no physical tag or
  payload layout. Runtime-layout evidence survives type specialization and
  sealing as an explicit backend contract while complete metadata and exact
  identities remain available independently. The vocabulary also retains
  target integers by exact carrier identity and opaque C pointers by raw
  identity or recursive `C.Ptr` depth and terminal carrier; physical ABI
  layouts remain in the program's selected target description rather than in
  those logical types.

Both forms own independent identity arenas. Equal numeric indexes in different
program owners are unrelated. Generic LIR and monomorphic LIR dumps are
developer-facing diagnostics and tests, not serialized compiler contracts.

### Backend, artifact composition, and presentation

[`lace-codegen-llvm`](../crates/lace-codegen-llvm/src/lib.rs) accepts only sealed
monomorphic LIR. It predeclares reachable LLVM functions and nominal types,
lowers typed CFG and SSA operations, verifies the LLVM module, and materializes
either textual LLVM IR or object bytes. Only definitions carrying sealed
runtime-layout evidence receive physical carriers; metadata retained solely to
type impossible cases remains backend-invisible. Each runtime-required enum
receives a backend-private identified sum-of-products carrier: cases use tags
packed densely over the runtime-possible inventory, while every payload-bearing
case receives one typed product that preserves its exact logical slots,
including zero-sized Unit positions. Construction inserts the selected product
after its operands have already evaluated once in source order. A logical
switch extracts the private tag, sends every case group through one private
trampoline to preserve its single LIR/phi edge, and lets an exact-case
trampoline extract only the requested payload slots. Direct Unit payloads
remain logical edge values without LLVM SSA payloads. A separate unreachable
physical default covers invalid tags. Empty enums use a distinct internal
carrier but have no constructor; their evidence-bearing LIR termination becomes
LLVM `unreachable` without a replacement value.

For both artifact formats the backend maps the selected compiler-neutral target
through one LLVM adapter and installs that target machine's triple and data
layout on the module before materialization. LLVM values, types, tag widths and
storage, triples, and target machines belong entirely to this backend; no
earlier representation or foreign-ABI check may use one as semantic or ABI
evidence. The selected target adapter maps every admitted logical C pointer to
LLVM's opaque default-address-space `ptr` and validates that representation
against the retained C pointer layout; the backend does not infer pointee
access or optimizer promises from physical type equality.

The driver owns environment resolution and artifact composition.
`CompileOptions` requires the explicit compiler-neutral target, environment profile, and emit kind, then optionally carries an output path and ordered artifact-provided native inputs.
Structural request validation runs before the profile is resolved against the already-selected target.
The driver retains the resolved dependencies in a successful result and retains the requested target and profile in every failure.
For executable output the driver writes generated object bytes to an isolated temporary directory, places that object before artifact-provided native inputs, and retains distinct profile-prefix and profile-suffix positions supplied by the resolved environment even though both current profiles contribute no explicit entries to either side.

[`lace-link`](../crates/lace-link/src/lib.rs) owns the lower-level native
invocation. `NativeLinkInput` preserves kind and order; path-bearing inputs also
preserve their written spelling and lexical resolution base.
`LinkExecutableRequest` owns the selected compiler driver, driver-argument
dialect, output, typed inputs, and their exact flattened arguments. Before
spawn, `link_executable` performs deterministic structural and path preflight;
after spawn, the compiler driver's status and byte-exact separated streams are
authoritative. `lace-link` does not decide which inputs semantically belong to
an artifact.

The driver wraps a link failure with the selected Lace target, profile/artifact
layer boundaries, and compiler-known symbol inventories. The CLI then renders
driver-owned failure meaning as human text or the versioned JSON wire format.
CLI argument parsing, output-file writes for non-executable artifacts, exit
codes, and serialization belong to
[`lace-cli`](../crates/lace-cli/src/lib.rs); no compiler stage depends on those
presentation decisions.

## Representation Ownership Summary

“Workspace API” below means a Rust boundary used between Lace crates. It does
not promise a stable third-party API. Debug presentations may be asserted by
tests but are not stable interchange formats.

| Representation | Invariant owner and constructor | Legitimate production clients | Contract status |
|---|---|---|---|
| `SourceManager`, `SourceFile`, `SourceText`, `Span` | `lace-source`; manager insertion and bounded span constructors | Every source-aware stage, driver, diagnostic renderers | Workspace API; source coordinates are durable compiler vocabulary |
| `MarkdownDocument`, nodes, sections, code blocks | `lace-markdown`; `parse_markdown_document` | Driver for code-block spans; documentation tooling for the richer model | Workspace API, not compiler IR |
| `LexedCodeBlock`, `LexemePool`, `RawLexeme`, `Token` | `lace-lex`; `lex_code_block` | Literate chunking, syntax parsing, driver inspection | Workspace API; token/debug shape is internal |
| `CodeBlockChunks`, `TokenRange`, `ResolvedScrapGraph` | `lace-literate`; `chunk_code_block` and `resolve_scraps_in_document` | Driver and syntax scrap parsers | Workspace API with owner-local pairing discipline |
| CST roots and `SyntaxToken` | `lace-syntax`; private parser reached through grammar-specific parse functions | Semantic checking and driver inspection | Workspace API; source-faithful internal representation |
| `Diagnostic`, `Label`, severity, human renderer | Producing stage owns meaning; `lace-diagnostics` owns shared structure and generic human rendering | Driver aggregation and CLI presentation | Structured compiler contract; CLI JSON is a separate wire contract |
| `CheckedProgram`, semantic stores, HIR | `lace-sema`; semantic checker and query system | Generic LIR lowering, driver inspection and HIR dump | Workspace API; HIR dump is debug-only |
| `GenericLIRProgram` | `lace-ir`; `lower_checked_program` plus private builders and validators | Specialization planning, monomorphization, driver LIR dump | Workspace API; dump is debug-only |
| Specialization plan | `lace-ir`; reachability and specialization planner | Monomorphization and planning diagnostics | Internal transformation evidence |
| `MonomorphicLIRProgram` | `lace-ir`; monomorphization and sealed validation | Native backends and driver inspection | Sealed workspace boundary; dump is debug-only |
| `Target`, `TargetDescription` | `lace-target`; explicit request identity plus one compiler-neutral resolution operation | Driver environment policy, semantic checking and checked-program evidence; selected identity also reaches LLVM and link-failure context | Compiler-neutral workspace API; no LLVM types or Rust host-layout inference |
| `TargetArtifact` | `lace-codegen-llvm`; LLVM artifact materializer | Driver | Requested build product; LLVM-specific construction |
| `EnvironmentProfile`, `ResolvedEnvironment` | `lace-driver::environment`; target compatibility and typed environment resolution, including hosted compiler-driver selection | Driver orchestration, compiler-library clients, later semantic component loading and native linking | Public driver contract; retains accepted target evidence but does not select a competing target identity or own source |
| `CompilerEnvironmentModuleSources`, component catalog | `lace-driver::environment_components`; exact role/name plus explicit public-interface and optional private-implementation source descriptors | Driver activation and source registration | Private physical compiler inventory; catalog membership is not activation |
| Request-local activated environment modules | `lace-driver`; first-demand fixed point from automatic and valid available explicit roots | Semantic-input construction, compile results, failure ownership | Private orchestration state with public retained component products |
| `CompileOptions`, `CompileResult`, `CompileFailure` | `lace-driver`; CLI options plus driver orchestration | CLI and compiler-library clients | Public compiler facade within the workspace |
| `CompilerDriverSelection`, `NativeInputPath`, `NativeLinkInput`, `LinkExecutableRequest` | `lace-link`; immutable execution vocabulary, typed input flattening, and request validation | Environment tool selection, driver composition, and link diagnostics | Workspace API with an explicit executable/dialect pair, exact input order, and OS-string preservation |
| Human/JSON failure projections and process exit | `lace-cli`; command dispatch and private wire types | People and external CLI automation | Human output is presentation; versioned JSON is the stable wire contract |

## Owner-Local Handles And Pairing Discipline

Not every early-pipeline handle encodes its owner in its Rust type:

- `SourceID` is a raw index local to one `SourceManager`.
- `LexemeInfoID` is local to one `LexemePool`, and a `RawLexeme` must remain
  paired with its originating `LexedCodeBlock`.
- `TokenRange` and lexical token indexes are meaningful only in one lexed code
  block. `SyntaxTokenOrigin` retains such an index plus the byte range of a
  contextual token fragment.
- Scrap reference and definition code-block indexes are local to the ordered
  block slice supplied for one document. Parsed scrap records preserve the same
  ordering convention.

The driver and stage constructors currently maintain those pairings, while
range-consuming APIs perform the bounds checks they can honestly perform. The
types cannot prove that independently supplied values came from the same owner.
That is latent representation debt, but not a present pipeline blocker: the
production driver establishes one unambiguous owner and tests exercise the same
construction path.

Strengthen a handle when a touched feature causes values to outlive their owner,
cross an ambiguous API, or produce a real class of pairing failures. Do not
replace every local index merely to make all stages look alike. Semantic and
Lace-IR identities already use owner-qualified handles because those graphs are
copied, specialized, and compared across broader boundaries where accidental
cross-program equality would be materially dangerous.

## Production And Test-Support Dependencies

Production dependencies point from a transformation to the representation it
consumes, never backward from an earlier stage to a later one. Here `A -> B`
means that crate `A` has a production dependency on crate `B`:

```text
lace-target       -> (no Lace workspace crate)
lace-markdown     -> lace-source
lace-diagnostics  -> lace-source
lace-lex          -> lace-source + lace-diagnostics
lace-literate     -> lace-source + lace-diagnostics + lace-lex
lace-syntax       -> lace-source + lace-diagnostics + lace-lex + lace-literate
lace-sema         -> lace-source + lace-diagnostics + lace-syntax + lace-target
lace-ir           -> lace-source + lace-diagnostics + lace-sema
lace-codegen-llvm -> lace-ir + lace-target
lace-link         -> (no Lace workspace crate)
lace-driver       -> lace-source + lace-diagnostics + lace-markdown + lace-lex
                  + lace-literate + lace-syntax + lace-sema + lace-ir
                  + lace-codegen-llvm + lace-link + lace-target
lace-cli          -> lace-source + lace-diagnostics + lace-driver + lace-target
```

The list emphasizes direction rather than exhaustively reproducing every Cargo
edge. Direct source and diagnostic dependencies preserve spans and structured
failures; they are shared foundations, not alternate pipeline routes.

Development dependencies do not reverse this architecture:

- `lace-frontend-test-support` depends only on `lace-source`, `lace-lex`,
  `lace-literate`, and `lace-syntax`. It registers and parses plain-module
  fixtures through a caller-owned `SourceManager`, returning owned front-end
  products without assigning semantic roles or constructing checker inputs.
- Semantic and IR tests may run lexing, literate chunking, and parsing to build
  realistic upstream inputs.
- `lace-ir`'s `cfg-test-support` feature exposes sealed CFG fixture builders for
  downstream black-box tests. It is not enabled by the production driver.
- `lace-codegen-llvm` tests depend on semantic and front-end crates and enable
  IR test support so they can construct representative monomorphic programs.
  The production backend depends only on `lace-ir`.
- CLI compiler fixtures spawn the built executable, auxiliary host tools, and
  generated artifacts. Each `PROFILE` directive becomes the driver-owned
  `EnvironmentProfile` identity, and every Lace compile RUN passes its stable
  name through the typed `%{profile}` substitution and public CLI option.
  Fixture target/tool requirements and linker overrides remain separate test-
  execution contracts rather than properties inferred from that profile.

Test helpers may bypass the driver to isolate a stage, but such a path is a
construction fixture, not a second production architecture.

## Target, Environment, And Build Boundaries

These concepts are related but have different owners. Calling convention
knowledge does not select a library; an available module does not imply an
automatic import; and choosing a compiler driver does not define a source type.

### Target identity and facts

[`lace-target`](../crates/lace-target/src/lib.rs) owns the checked-in target
identity, currently the fieldless `Target::Host`, and its stable `"host"` name.
The CLI chooses that identity explicitly when constructing `CompileOptions`; there is no driver or backend default.
After validating request structure, the driver resolves that selection once
into a compiler-neutral `TargetDescription` before environment or source
processing. Environment resolution validates the identity, derives module
availability from the description's capabilities, and retains the exact
description passed to semantic checking. Successful checked programs and
compile results retain that evidence; failures, artifact generation, and native
link context continue to retain the selected `Target` identity.

The LLVM backend adapts `Target::Host` to LLVM's default host triple, host CPU
and features, data layout, and target machine. Both textual-IR and object
materialization configure their module through that one adapter. Those LLVM
objects remain backend-private; the neutral identity does not acquire LLVM
fields merely because its current implementation has one backend.

Target identity and resolved target evidence remain distinct types.
`TargetDescription` now owns the audited pointer and C/POSIX scalar layouts and
supported foreign calling conventions. Semantic input consumes and republishes
that evidence, while the current C and POSIX modules declare authenticated
carrier identities whose layouts remain exclusively in the description. Those
modules do not yet declare foreign symbols. The neutral description deliberately
does not own LLVM types, link inputs, runtime policy, or external-symbol
declarations; those remain in their proper later layers.

### Environment inputs

The driver resolves one explicit `EnvironmentProfile` before registering any compiler or user source.
`minimal-host-test` and `hosted-native-test` both admit only the separately
selected `Target::Host`, choose the compiler-owned kernel source and ordinary
prelude, and know the compiler component catalog entries `Core`, `UTF8`, `C`,
and `POSIX`. Both make `Core` and `UTF8` available and automatic. On targets with their
audited ABI capabilities, only the hosted profile makes the C and POSIX modules
available, and neither optional module is automatic.
The Core and UTF8 descriptors load `stdlib/core.lace` and `stdlib/utf8.lace`
as source. Automatic policy contributes namespace edges, so source reaches Core's ordinary generic
`Result<Value, Error>` declaration through `Core.Result` rather than an
unqualified prelude-like binding. The exact `core(array_type)` declaration is
separately authenticated by Core provenance and declaration identity.
Automatic policy projects that same binding as bare `Array`, and the
authenticated `Core.Byte` binding as bare `Byte` and the authenticated
`Core.String` binding as bare `String`, in the primary root without
flattening other Core names. `UTF8.CodeUnit` is an ordinary alias to that exact
Byte identity. Array applications enter semantic
checking as compact structural array types; they do not enter the nominal
struct inventory or imply an executable representation.
Automatic policy forms the initial environment-component activation set; known
or merely available components are not registered or parsed.
Embedding source bytes in the compiler binary is not semantic loading: only an activated descriptor enters the request source manager and front-end pipeline.
Both profiles leave their runtime-contract, runtime-provider, and profile-native-input inventories empty.
Only the hosted profile selects an executable-link provider; the minimal profile rejects an executable request as a missing capability before source loading.
An activated but unused Core `Result` remains semantic and Generic-LIR
declaration metadata: the specialization plan, monomorphic program, LLVM
module, reachable-symbol inventory, and native-input layers receive no root
from module activation alone.

Environment preparation is staged:

1. Resolve the profile and artifact capability, then register and prepare the
   kernel, prelude, and automatic Core root.
2. Load and parse primary inputs completely enough to obtain source-faithful
   module declarations and resolved declaration scraps.
3. Ask sema's syntax-discovery boundary for only effective module-scope imports;
   malformed syntax and imports preserved inside nested declaration scraps are
   not activation demands.
4. Map those exact names through catalog knowledge and profile availability.
   Unknown and unavailable imports remain for semantic diagnostics.
5. Register and prepare every explicitly cataloged public/private source part
   of newly demanded components in deterministic first-demand order. Direct
   imports in either part append more roles until duplicates are suppressed and
   cycles reach a fixed point.
6. Pass the complete activated set and the independent known, available, and
   automatic axes into the atomic semantic check.

Kernel, prelude, and activated-environment products remain distinct. Automatic
components precede explicit inputs in the current request source order;
explicitly demanded components may register afterward, so numeric `SourceID`
order is not module precedence or visibility. Compiler-source failures are
classified by the exact manager-local IDs registered by the time a failure
occurs. An activated product carries its `EnvironmentModuleRole`, logical name,
physical descriptor, explicit public and optional private source identities,
and their ordinary parsed modules into structured semantic input; neither a
virtual filename nor copied source text authenticates an ordinary input.
Parsed component syntax may be reused across multiple primary programs, while
each semantic check allocates fresh `ModuleID`s, scopes, declarations, and HIR
ownership.

Every public semantic checking entry point requires a `KernelSyntaxInput` as
its first dependency. Sema first validates the trusted component's complete
primitive, structural-family, and callable role inventory, declaration kinds,
names, and callable shape before constructing semantic-program state.
`DeclarationIndex::new` then creates only program-owned storage and scopes.
Bootstrap binds the written `Type`, `Unit`, `Bool`, `Int`, and `Int32`
declarations to the `TypeStore`'s pre-existing canonical terms and binds the
written `Tuple` family to its exact source declaration identity before
resolving every callable's written parameter and result types through those
bindings. The checked source signature is compared with the independent
contract owned by its exhaustive `KernelIntrinsic` identity.

Only a complete, valid bootstrap publishes `CheckedKernel`. Its primitive,
structural-family, and callable registries map compiler roles to exact
`DeclRef`s whose `DeclOrigin::Kernel(SyntaxID)` retains declaration and name
spans. Prelude lookup can see intrinsic content while ordinary module roots
hide it; visibility, structural-family recognition, and lowering test exact
declaration content or registry identity rather than underscore prefixes or
names. Declarationless universes and `Protocol` remain procedural semantic
machinery rather than fictitious source declarations. The ordinary prelude
remains a later typed `PreludeSyntaxInput`, with distinct provenance, checked
HIR, and validated compiler-known roles published before ordinary modules.
This hybrid changes declaration provenance without introducing raw/wrapper
type pairs or making source spelling an authority mechanism.

Primitive and structural-family binding is provisional inside an unpublished
checker because those declarations are required before the callable source
signatures are resolved. A signature diagnostic discards that checker and its
declaration graph. Callable bindings and `CheckedKernel` are constructed only
after every source signature matches its identity-owned contract, which is the
atomic boundary observable to compiler clients.

The completed kernel inventory and its downstream authority are:

| Facility | Named source declaration | Irreducible authority | Downstream use |
|---|---|---|---|
| `Type`, `Unit`, `Bool`, `Int`, `Int32` | Five authenticated `kernel(role) type` declarations | `KernelPrimitiveTypeRole` selects the canonical program-owned `TypeStore` term | Semantic lookup authenticates the exact source-backed declaration and resolves it to the canonical checked term used by HIR; generic LIR projects primitive terms into its phase-owned builtin identity, and later phases decide the represented runtime subset |
| Structural `Tuple` family | One authenticated `kernel(tuple_type) type Tuple` declaration | `KernelStructuralTypeRole::Tuple` authenticates the exact source-backed `DeclRef`; the family is not a primitive or a closed `TypeStore` term | Tuple application recognizes only the registered declaration identity, so an ordinary same-spelled declaration cannot acquire compiler privilege; canonical tuple applications and executable lowering are separate downstream responsibilities |
| Widening, checked `Int32` arithmetic, and signed `Int32`/`Int` comparison | Eight authenticated bodyless `kernel(role) func` declarations | `KernelIntrinsic` owns the independent label-and-primitive-role contract | HIR retains the selected declaration; generic and monomorphic LIR project the exhaustive identity; LLVM dispatches the identity rather than a name and obtains ordinary `Int` width only from the retained Lace data layout |
| `Protocol`, universes, type values, propositions, witnesses, and compile-time integer addition | None | Semantic stores and compile-time intrinsic identities | Compile-time semantic and generic-LIR machinery only; no fictitious kernel declaration is synthesized |

The semantic and LIR callable contracts are intentionally separate phase
vocabularies. Generic LIR revalidates its own runtime contract instead of
depending back on semantic representation types, and monomorphic LIR delegates
to that generic-LIR contract. This duplication is an explicit cross-phase
boundary, not a second source of semantic declaration authority.

### Logical module ownership

`lace-sema` distinguishes logical modules from physical source contributions.
`ModuleSyntaxInput` is one parsed chunk with a document-local code-block index;
`LogicalModuleSyntaxInput` groups any number of those chunks under one
source-facing `ModuleName`. Chunk boundaries preserve provenance and operator
provider paths, but they do not create namespaces or output modules. All chunks
in one logical input are indexed into one unordered declaration scope and
aggregate into one `HIRModule`.

One atomic semantic check allocates a fresh, program-owned `ModuleID` for the
kernel, optional prelude, each activated environment role, and primary source.
Each ordinary module owns one root `ScopeID`; descendant scopes inherit that
exact `ModuleID`, and every `DeclBinding` records the module selected at
indexing. Kernel intrinsic visibility is an explicit scope property inherited
only from the authenticated kernel and prelude path, never inferred from a
spelling or from reaching a module boundary. Environment and primary roots are
siblings beneath the prelude root, so neither can resolve the other's
declarations without a checked direct import and qualified lookup.

Provider-sensitive semantics use a second, explicit module relation rather
than reconstructing visibility from that lexical-parent shape. The checked
module layer owns program-qualified `ModuleProviderClosureID` values and maps
each exact `ModuleID` to one closure. Its import-free base contains the prelude
and owner; checked direct imports then add every transitively reachable provider
module exactly once. Focused kernel-only semantic test seams that supply no
prelude give the primary module an owner-only base. The kernel is never a
provider member. Multiple physical chunks remain contributions to one module
and do not become closure nodes.

Every provider-sensitive use first resolves its `ScopeID`, reads the scope's
owning `ModuleID`, and selects that module's closure. The same closure identity
governs operator metadata, matching operator callables, automatic conformance
candidates, and concrete implicit-conversion graphs. Conformance and conversion
visibility additionally overlays nested declaration scopes between the use
site and its owning module root. Other modules in the closure contribute only
their root provider inventories; their nested scopes remain private to their
own lexical uses. Ordinary unqualified declaration lookup continues to follow
the lexical scope graph and does not consume this provider closure.

Operator indexing separately retains physical-provider records for exact chunk
provenance. Sealing projects those records through each shared module closure;
the projection never maps modules to a second operator-specific closure
identity. Exact-key lookup, callable candidates, and precedence reachability
are indexed by `ModuleProviderClosureID`. Precedence edges and cycles are
validated independently in each closure, so a relation path or opposing edge
from a sibling module cannot affect another sibling's association.

Successful checking publishes a dense `CheckedModuleInventory`. Each
`CheckedModule` couples its `ModuleID`, `CheckedModuleProvenance`, root scope,
ordered physical chunks with explicit environment part roles, a public export
inventory, and optional `HIRModule`. An environment module indexes its public
and private parts into one internal root, but forms its export inventory only
from public bindings. Kernel declarations use the
authenticated kernel registry and therefore have no ordinary HIR; prelude,
environment, and primary records each own HIR whose `module()` equals the
enclosing record. `CheckedProgram::primary_hir_module()` is deliberately the
only output/root presentation. Dependency HIR remains reachable through the
complete inventory and does not become an executable root merely because it was
checked in the same program.

Driver and semantic inputs retain the environment axes under exact names:

- `KnownEnvironmentModule` is the complete role-to-`ModuleName` catalog.
- `available_environment_modules` / `available_module_roles` select known roles
  admitted by the resolved profile without loading syntax.
- The driver-owned activation closure selects physical descriptors, registers
  sources, and prepares ordinary syntax only after exact demand.
- `EnvironmentModuleSyntaxInput` carries an already-activated public logical
  input plus explicit private implementation chunks for one available
  `EnvironmentModuleRole` into semantic checking.
- `automatic_environment_imports` / `automatically_imported_module_roles`
  request visibility without a source import.

Validation enforces activated and automatic roles as subsets of available
roles, automatic roles as activated targets, and available roles as a subset of
the known catalog. Availability does not itself activate source. The physical
catalog, profile policy, request-local activation closure, structured semantic
input, and fresh checked module identity are deliberately separate
representations. Semantic
indexing resolves explicit spelling and primary automatic policy into a
canonical `CheckedModuleImportGraph`: each edge keeps exact importer and target
`ModuleID`s plus every provenance contribution. Direct edges own namespaces;
they do not flatten declarations or reexport transitive imports. The same graph
expands the shared provider closure atomically for operator metadata and
callables, conformances, and implicit conversions. Environment components are plain
parsed modules: resolved literate scrap inventories belong only to the primary
logical input, and an environment scrap reference is rejected rather than
paired with primary-document definitions.

Qualified type and direct-call elaboration first resolves a visible namespace
to the graph's exact target `ModuleID`, obtains that target's module-root scope,
and performs exported-only direct lookup. Same-module checking retains raw
direct lookup over both public and private parts. Client lookup never forms an
overload set containing a private binding and therefore cannot expose private
signatures or source locations in diagnostics. It never calls ordinary lexical
lookup on the target scope, so target-prelude declarations and transitively
imported namespaces cannot leak into the result. Unique functions reuse direct
call matching; exact overload buckets reuse contextual overload selection; HIR
records the selected target-owned declaration. Body type resolution carries
the active local prefix recursively so a local value cannot fall through to an
outer module merely because it occurs at the head of a member expression.

Overloaded calls retain expected-result evidence and candidate-local
transactions, but the current implementation cannot yet propagate one outer
expected type recursively through a nested tree in which both the outer and
inner calls are overloaded. It diagnoses indeterminate overload resolution
rather than eagerly defaulting and committing the inner call, because that
would discard semantically relevant outer context. Correct recursive
propagation requires each candidate to retain an isolated view of that context.
Fixtures whose intent is to exercise a later pipeline phase use typed
intermediate bindings at this boundary.

`Unit` remains a logical typed value through HIR, generic LIR, and monomorphic
LIR. LLVM alone erases direct Unit results, parameters, arguments, call results,
constants, and control-flow payloads; stored Unit uses a legal zero-sized
non-`void` slot. A pointer or reference to an addressable Unit place remains
semantically meaningful, while its eventual physical pointer representation and
zero-sized address identity remain memory-model work.

As the environment grows, ownership divides by responsibility:

- A driver-side environment layer selects a profile and loads compiler-owned
  source components, target facts, runtime providers, host tools, and
  profile-contributed native inputs.
- Semantic analysis owns checked component and module identity, trusted
  provenance, visibility, import and auto-import behavior, bootstrap order, and
  the exact declarations made available to source.
- Runtime providers and native inputs remain build dependencies selected by the
  profile; they do not become semantic dependencies merely because the compiler
  understands their source declarations or ABI.

Kernel, prelude, core, runtime, platform, and foreign roles therefore need
focused representations as those facilities appear. They should not be encoded
as more booleans on `CompileOptions`, inferred from source spelling, or added to
the CLI as parallel semantic authority.

### Compile, artifact, and native-link requests

The CLI currently translates process arguments into source paths plus
`CompileOptions`.
The options require three independent decisions: the compiler-neutral target, environment profile, and emit stage.
Output paths and ordered artifact-provided native inputs remain artifact intent.
The command requires `--environment-profile` and maps its two test-scoped values to the driver identity; neither the CLI nor the driver supplies a default or derives one from the emit stage.
The CLI still selects the prototype's only compiler-neutral target explicitly and independently.

For executable output, the driver is the composition authority.
Profile prefix, generated Lace object, artifact inputs, and profile suffix form one ordered sequence with retained layer boundaries.
The hosted environment provider resolves `LACE_LINKER`, or `cc` when the variable is absent, into an immutable executable-and-dialect selection.
The driver combines that selection with the ordered inputs and output path.
`lace-link` then owns only typed input preflight, argument flattening for the selected dialect, and execution of that complete request; it neither reads environment variables nor invents a tool default.

The compiler-library facade may eventually package source inputs, compile
options, and the selected environment into a single build request. The target
is already an explicit compile-option property; environment resolution may
validate or refine it but must not become a competing target authority. Whether
the inputs become one public struct is less important than preserving the
ownership rule: clients state artifact intent, environment resolution supplies
authorized dependencies, the driver composes them, and `lace-link` invokes an
explicit native request.

External callables follow a similar rule. Checked foreign identity,
calling-convention evidence, exact symbol bytes, and logical plus ABI-normalized
signatures belong in semantic HIR and each Lace IR that preserves them. LLVM
owns their backend declarations and calls. The driver may inventory reachable
symbols for diagnostics, while native inputs remain independent artifact or
profile requests. Neither the driver nor linker should reconstruct a foreign
signature from a symbol spelling.

## Audit Dispositions

The ownership audit leads to the following durable dispositions:

- Keep source storage, Markdown ingestion, lexing, literate resolution, syntax,
  semantic checking, and Lace IR in their current dependency order.
- Keep a representation beside its invariant-preserving constructor when it has
  private fields and one natural construction algorithm. In particular, lexer
  and parser co-location do not justify representation-only crates.
- Do not split crates or large source files by size, declaration count, or a
  desire for superficially symmetric names. A split must remove a real
  dependency inversion, define a reusable client boundary, or make a touched
  feature's invariants materially clearer.
- Keep compiler-neutral target identity in the dependency-free `lace-target`
  crate. Add resolved target facts there or in another neutral layer only when
  semantic analysis and multiple later stages have a concrete contract for
  them; never move LLVM types into that boundary.
- Add focused environment, build-request, and link-composition modules as those
  concepts acquire real data. Do not continue expanding the driver's single
  facade file with unrelated representations, and do not move low-level process
  mechanics upward into the driver.
- Preserve the existing separation between compiler-owned diagnostic meaning,
  driver-owned source context, and CLI-owned human/JSON presentation.

## Subsystem Reading Order

For the environment and module boundary specifically, read in this order:

1. [`lace-driver/src/environment.rs`](../crates/lace-driver/src/environment.rs)
   for profile policy and the independent known, available, automatic, runtime,
   native-input, and linker axes.
2. [`environment_components.rs`](../crates/lace-driver/src/environment_components.rs)
   for the physical role/name/source catalog, then
   [`lace-driver/src/lib.rs`](../crates/lace-driver/src/lib.rs) for demand
   discovery, component activation, registration, and preparation.
3. Import CSTs in [`lace-syntax`](../crates/lace-syntax/src/lib.rs), followed by
   [`lace-sema/src/modules.rs`](../crates/lace-sema/src/modules.rs) for placement-
   aware demand discovery, semantic identities, provenance, checked edges, and
   provider closures.
4. Follow `ProviderVisibilityContext` into operator metadata, overload
   selection, conformance resolution, and implicit conversions to see the one
   shared visibility closure consumed by every provider-sensitive subsystem.

For an architectural tour rather than a feature-specific investigation:

1. Read this document and the top-level narrative in
   [`lace-driver`](../crates/lace-driver/src/lib.rs). In the driver, sample
   `CompileOptions`, `CompileResult`, `CompileFailure`, and
   `compile_validated_source_files` to see the orchestration skeleton; do not
   begin by reading the entire facade linearly.
2. Read [`lace-target`](../crates/lace-target/src/lib.rs) for target identity and
   the resolved compiler-neutral ABI description, then follow `Target::Host`
   into the driver request boundary, environment availability, checked semantic
   programs, and the LLVM adapter. LLVM-specific machine facts remain private
   to that final adapter.
3. Read [`lace-source`](../crates/lace-source/src/lib.rs) in its documented order:
   coordinate handles, text and files, then `SourceManager`.
4. Read [`lace-markdown`](../crates/lace-markdown/src/lib.rs), focusing first on
   `MarkdownDocument`, `MarkdownCodeBlock`, and `parse_markdown_document`. Then
   inspect the driver's plain/Markdown loading paths to see where they converge.
5. Read [`lace-lex`](../crates/lace-lex/src/lib.rs) from `LexedCodeBlock` through
   tokens, lexeme pooling, lexical kinds, and finally the lexer implementation.
6. Read [`lace-literate`](../crates/lace-literate/src/lib.rs) in two passes:
   token-range chunking, then document-wide scrap resolution.
7. Read [`lace-syntax`](../crates/lace-syntax/src/lib.rs) from tokens and root CST
   enums to parse errors and public parse entry points, then the registry,
   recursive-descent parser, generic-angle probing, and cursor helpers.
8. Enter [`lace-sema`](../crates/lace-sema/src/lib.rs) through `CheckedProgram`
   and HIR. Read `modules.rs` for logical ownership and imports, then declaration
   and type identity, semantic queries and database, solver worlds,
   elaboration/overload resolution, protocol and struct stores, kernel
   contracts, and prelude role validation. The crate facade is an inventory,
   not the best linear explanation of every subsystem.
9. Read [`lace-ir`](../crates/lace-ir/src/lib.rs) as generic representation,
   checked-HIR lowering, generic validation, specialization planning,
   monomorphic sealing, and only then the dump and test-support modules.
10. Read [`lace-codegen-llvm`](../crates/lace-codegen-llvm/src/lib.rs) as module
   predeclaration and LIR lowering first, then target artifact materialization
   and target-machine adaptation.
11. Read [`lace-link`](../crates/lace-link/src/lib.rs) from typed inputs and
    request construction through preflight, invocation, and failure evidence.
    Return to the driver's executable-link composition to see the higher-level
    provenance layers.
12. Finish with [`lace-cli`](../crates/lace-cli/src/cli.rs) for command policy and
    [`diagnostics.rs`](../crates/lace-cli/src/diagnostics.rs) for the human and
    JSON presentation boundary.

For a narrow feature, begin at the first representation that ought to know the
feature's meaning, then follow its legitimate clients forward. Starting in LLVM
or the CLI and working backward usually indicates that an earlier checked fact
or request representation has not yet been given an owner.
