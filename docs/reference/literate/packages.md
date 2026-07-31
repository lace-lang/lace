Packages
========

A **package** is a unit of software suitable for independent installation or deployment.
This chapter describes how a Lace package is configured, how its source code is organized into build artifacts and modules, and how the relationships between documents are declared and discovered.

Package Configuration
---------------------

A package is defined by its **package directory**, which must contain a **package configuration document** named `package.lace.md`.

The `lace package init <path>` command creates a package configuration document in the specified directory (or the current directory if no path is given).

### Configuration Settings

The package configuration document is parsed as a Lace Markdown document, and [structured metadata](./structured-metadata.md) is extracted from it.
The following settings are recognized:

* **Name** (required) --- the name of the package, used for distribution and registry purposes
* **Version** --- the version of the package (semantic versioning)
* **Description** --- a human-readable description
* **Author** / **Authors** --- one or more author names
* **Source** --- the path to the source root directory (see [Source Root](#source-root))
* **Artifacts** --- an explicit list of build artifacts (see [Build Artifacts](#build-artifacts))
* **Dependencies** --- a list of external dependencies

Only **Name** is required.

### Dependencies

Each dependency is specified as:

* The package name (plain text or code span, optionally as a Markdown link to a canonical URL)
* An optional version specification (a version number or comma-separated version constraints using `>`, `>=`, `<`, `<=`, `==`, `!=`)

Source Root
-----------

A package's source code lives under a **source root** directory within the package directory.

If the package configuration specifies a **Source** setting, that path (relative to the package directory) is used as the source root.
Otherwise, the Lace toolset searches for a directory named `src/` or `source/` in the package directory.
It is an error if both names exist and the configuration does not disambiguate.

Build Artifacts
---------------

A **build artifact** is an independently buildable unit of software: a library, an executable, or another deliverable type.

Each immediate subdirectory of the source root that contains `.lace.md` files is treated as a build artifact.
The name of the artifact is the name of its directory.

If the package configuration provides an explicit **Artifacts** list, that list is used instead of automatic discovery.

Each artifact is built under an explicit [environment
profile](../environment.md#environment-profiles). The build request selects its
target independently; environment resolution validates that target against the
profile, then supplies available components, runtime providers, startup, and
link policy. Both choices are independent of the artifact type below. The
prototype's direct compiler command accepts an explicit
`--environment-profile` option, while package syntax for selecting profiles and
naming additional native inputs remains to be specified. A build tool must not
infer those dependencies merely from the presence of a foreign declaration or
a calling convention the compiler understands.

### Native Inputs

An artifact build request may name native inputs explicitly. The initial typed
inventory distinguishes object-file paths, static-library paths, dynamic-
library names, and library-search paths. Paths originating in package metadata
are resolved relative to the package directory; command-line and programmatic
requests must state their own path base. All entries occupy one ordered typed
sequence rather than parallel per-kind collections, preserving relative object,
archive, library, and search-path placement wherever the selected linker gives
it meaning.

Native inputs supplied by an environment profile are recorded separately from
inputs supplied by the artifact or command. A profile may provide an ordered
startup prefix and support-library suffix; the final link sequence is that
prefix, followed by the artifact's ordered inputs, followed by the profile
suffix. This merge rule retains provenance while making archive placement
deterministic. A foreign declaration never adds a native input by itself, and
the C calling convention never implies libc. A reachable unresolved symbol may
remain in an object artifact; an executable request that cannot resolve it
produces a structured link failure containing the selected environment profile,
executable-link provider, linker, target, typed inputs, captured diagnostics,
and reachable foreign-symbol inventory. It names a particular unresolved
symbol when the linker or a portable inspection step identifies one. See
[Environment And Link Dependencies](../language/foreign-interoperation.md#environment-and-link-dependencies).

The structured-metadata spelling for these typed entries remains to be
specified alongside package build implementation. This is not permission for
an implementation to replace the typed inventory with one unstructured shell
command or an implicit host search.

### Artifact Type

The type of a build artifact is declared via the **Type** setting in the [structured metadata](./structured-metadata.md) of its primary document.
If no type is specified, the default is Library.

Standard artifact types include:

* **Library** --- a loadable or linkable library (the default)
* **Executable** --- a runnable program

### Artifact Names and Imports

The name of a build artifact is determined by its directory name under the source root.
This is also the top-level identifier by which code in other packages imports the artifact.

The package name (from `package.lace.md`) serves as the identity of the package for distribution and registry purposes, but does not appear as a prefix in artifact or module qualified names.
By convention, a single-artifact package typically names its artifact the same as the package.

> Note:
>
> Because artifact names are top-level identifiers in the import namespace, two packages that are used together cannot provide artifacts with the same name.
> Preventing such conflicts is the responsibility of the package manager.

### Example Layout

A package named `my_compiler` with two build artifacts:

```
my_compiler/
  package.lace.md
  src/
    my_compiler/
      my_compiler.lace.md        # library artifact
      parser/
        parser.lace.md
      codegen/
        codegen.lace.md
    my_compiler_cli/
      my_compiler_cli.lace.md    # executable artifact
```

The library is imported as `my_compiler`; the executable is built as `my_compiler_cli`.

Modules
-------

A build artifact is itself a module---the top-level module of the artifact---and may contain child modules forming a hierarchy.

### Filesystem Layout

A module named `foo` corresponds to a directory `.../foo/` containing a **primary document** named `foo.lace.md`.
The primary document declares the module's purpose, its child modules, and its part documents.

All `.lace.md` files within a module's directory belong to that module.
The primary document is the root of the document hierarchy within the module; all other documents in the directory are connected to it (directly or indirectly) through **Parts** relationships.

Child modules are represented by subdirectories.
A child module named `bar` within module `foo` lives at `.../foo/bar/bar.lace.md`.

### Qualified Names

A module's **qualified name** is formed by joining the names of all modules from the artifact root to the module, separated by dots.
The artifact itself uses its directory name as its qualified name.

For example, given the layout above:

* `my_compiler` --- the library artifact (top-level module)
* `my_compiler.parser` --- the parser module
* `my_compiler.codegen` --- the codegen module

Document Relationships
----------------------

Documents within a module are connected by explicit relationships declared in their [structured metadata](./structured-metadata.md).
Every relationship is declared in both directions: the parent document lists its children, and each child document names its parent.

There are two kinds of child relationships:

* **Parts** --- additional documents that help define the same module, without creating a new entry in the module namespace.
* **Child Modules** --- sub-modules with their own identity in the module namespace.

### Declaring Parts

A document declares its parts using the **Parts** metadata key.
Each item is a Markdown link to the part document, followed by a parenthesized tag indicating the relationship type:

* `(public)` --- The part contributes to the module's outward-facing interface.
  Its top-level declarations and scrap definition contents are visible to clients of the module.

* `(private)` --- The part provides implementation details hidden from clients.
  It may author scrap definitions for scrap references in ancestor documents within the same module.

* `(tests)` --- The part provides test code.
  It is hidden from clients, may not author scrap definitions for ancestor documents, and is only compiled and linked for test builds.

Example using an inline record entry:

```markdown
- **Parts**:
  - [API](./foo-api.lace.md) (public)
  - [Implementation](./foo-impl.lace.md) (private)
  - [Tests](./foo-tests.lace.md) (tests)
```

Or equivalently, using a metadata section:

```markdown
## **Parts**

- [API](./foo-api.lace.md) (public)
- [Implementation](./foo-impl.lace.md) (private)
- [Tests](./foo-tests.lace.md) (tests)
```

### Declaring Child Modules

A document declares its child modules using the **Modules** metadata key.
Each item is a Markdown link to the child module's primary document, followed by a visibility tag:

* `(public)` --- The child module is part of the parent module's exported namespace, visible to clients.

* `(private)` --- The child module is an internal implementation detail, not visible to external clients.

```markdown
- **Modules**:
  - [Parser](./parser/parser.lace.md) (public)
  - [Utilities](./utilities/utilities.lace.md) (private)
```

### Back-References

Every document other than a build artifact's primary document declares its logical parent using the **Parent** metadata key:

```markdown
- **Parent**: [Foo](./foo.lace.md)
```

The parent document is the source of truth for the relationship type (the tag on the **Parts** or **Modules** entry).
The back-reference serves as a consistency check and a navigation aid: it allows tools to walk from any document up to the root of its module hierarchy.

### Nesting

Any document may declare its own parts and child modules---not just a module's primary document.
Parts may have their own parts, creating a document hierarchy of arbitrary depth within a single module.

For example, a BDD-style testing approach might use:

* `foo-features.lace.md` as a `(tests)` part of `foo.lace.md`, containing feature and scenario definitions
* `foo-steps.lace.md` as a `(private)` part of `foo-features.lace.md`, providing concrete step implementations

This nesting allows `foo-steps.lace.md` to author scrap definitions for scrap references in `foo-features.lace.md` (filling in step code), while `foo-features.lace.md` itself cannot inject scrap definitions into `foo.lace.md` (because it is a `(tests)` part).

### Ordering

The order in which parts are listed in a document's **Parts** metadata is significant: it determines the combination order when multiple scrap definitions use `+=` to contribute to the same scrap reference.

The order of items in a **Modules** listing is not significant.

Visibility
----------

The visibility of code in a Lace codebase is determined by the structure of document and module relationships---not by keywords like `public` or `private` in the code itself.

### Document Visibility

Code within a document D can see declarations from another document E if E is reachable from D by:

1. Traversing zero or more child-to-parent links, then
2. Traversing zero or more `(public)` part links

In other words, a document can see its own content, its parent's content and public parts, its grandparent's content and public parts, and so on up the chain.
Private and tests siblings are not visible through this path.

Semantic checking of code respects these visibility boundaries.
Code generation, however, may need to incorporate code from private parts (e.g., scrap definitions that fill in references visible in the public interface) even though that code is not visible at the semantic-checking level.

Syntax contributed by a scrap definition keeps the declaration visibility of
its original document even though its lexical environment comes from the
reference's expansion position. This two-axis rule is specified under [Scrap
Compilation](./scraps.md#compilation); it allows a definition to use an active
reference-site local without exposing declarations that its document could not
otherwise see.

### The Public Interface

The **public interface** of a document D is defined by the set D+: the transitive closure of D and all its `(public)` parts.

Clients of the module see:

* All top-level declarations in D+
* All `(public)` child modules declared in D+
* The contents of scrap definitions within D+ that fill scrap references visible in D+, transitively

Scrap definitions from documents outside D+ (reachable only via `(private)` or `(tests)` edges) are **opaque** to clients.
The scrap reference is visible, but the code filling it is not.

This provenance rule applies to declarations contributed inside a type body as
well as to top-level declarations. A struct field supplied by a scrap
definition in a `(private)` part remains invisible to clients even when the
scrap reference and owning struct are public. Client member lookup behaves as
if that field were absent; expanding the scrap into a public document does not
promote the field's visibility.

The [synthesized memberwise
constructor](../language/declarations.md#constructors) is available at a call
site only when the owning struct and every required field are visible there.
If even one field comes from an opaque private definition, clients receive no
memberwise constructor candidate at all. Lace does not synthesize a reduced
constructor that omits private fields, because doing so would expose a
partially initialized value and make document placement silently change
construction semantics. Code that can see all fields may still use the
complete constructor, and a public associated function may deliberately
provide a narrower construction API.

The same provenance rule applies to enum cases contributed by opaque private
definitions. The implementation still knows one closed case inventory, but a
client cannot name or inspect a hidden case. A client match therefore requires
a wildcard or `default` arm unless every inhabited case is visible. Diagnostics
must account for hidden cases without revealing their names, payload shapes,
count, source text, or source locations.

Compiler-distributed environment components use the same public-interface and
private-implementation distinction at their explicit physical catalog
boundary. That specialized loader does not infer roles from filenames and does
not constitute general package-part discovery; it supplies typed source-part
roles directly to semantic checking.

### Module Visibility

Code in module A can see code in module B (within the same package) if B is reachable from A by:

1. Traversing zero or more child-to-parent links in the module hierarchy, then
2. Traversing at most one `(private)` module link downward, then
3. Traversing zero or more `(public)` module links downward

This means a module can always see its ancestors and their public children.
It can also see the private children of any of its ancestors---but not the private grandchildren, since only one private step is permitted.

> Note:
>
> The Lace toolset checks that declarations forming part of a module's public interface do not reference types or symbols from modules that would not be visible to the module's clients.

Scrap Scope
-----------

Scrap definitions and scrap references are resolved within the boundaries of a single module: the set of `.lace.md` files in one directory.
Scrap definitions do not cross module boundaries.

A scrap definition in document A can resolve to a scrap reference in document B if:

* B is an ancestor of A in the document hierarchy (following **Parent** links)
* A and B are within the same module
* The path from A to B does not pass through a `(tests)` edge

Scrap reference names must be unique within a module: it is an error for two scrap references with matching names to appear anywhere within the documents of the same module.

The detailed rules for scrap syntax, matching, and resolution are covered in the [Scraps](./scraps.md) chapter.

Discovery
---------

The Lace toolset uses a combination of explicit declarations (in structured metadata) and filesystem conventions to identify the components of a package.

### Ignored Paths

Discovery ignores:

* Files and directories whose names begin with a dot (`.`)
* Paths specified in `.gitignore` files in the package directory

### Build Artifact Discovery

If the package configuration does not list artifacts explicitly, the Lace toolset identifies build artifacts automatically: each immediate subdirectory of the source root that contains `.lace.md` files (directly or in subdirectories) is treated as a build artifact.

### Module and Document Discovery

Within a build artifact, the Lace toolset identifies modules by finding directories that contain a primary document (a file whose name matches the directory name with a `.lace.md` extension).

The explicit **Parts** and **Modules** declarations in each document's structured metadata define the intended document hierarchy.
The Lace toolset traverses these declarations and verifies them against the filesystem.

### Consistency Checking

The Lace toolset reports errors for:

* `.lace.md` files in the source tree that are not referenced by any document's **Parts** or **Modules** metadata (orphaned documents)
* **Parent** back-references that do not match the parent document's declaration of the child
* Missing primary documents in directories that appear to be modules
* Mismatches between the declared document hierarchy and the filesystem layout
