Testing
=======

Lace provides built-in support for authoring and discovering tests as part of the literate programming model.
Tests live alongside the code they validate, embedded in the same Markdown documents or in dedicated test documents, and are discovered automatically by the Lace toolset.

This chapter describes the forms of testing supported by Lace: testable examples, test cases, behavior-driven scenarios, and dedicated test documents.

Testable Examples
-----------------

A **testable example** is a code sample embedded in a document that the Lace toolset can compile and execute to verify that it works as described.
Testable examples serve a dual purpose: they are documentation (showing readers how to use an API or algorithm) and they are tests (validating that the documented behavior is correct).

A testable example is introduced using a callout with the type **Example**:

```markdown
> Example: Adding two numbers
>
> The `add` function returns the sum of its arguments:
>
> ```
> let result = add(left: 2, right: 3)
> assert(result == 5)
> ```
```

The Lace toolset extracts the code from example callouts, compiles it in a context where the surrounding module's declarations are available, and executes it.
A testable example passes if it runs to completion without error; it fails if an assertion fails or an unhandled error is raised.

### Scope

The code in a testable example can access any declarations that would be visible to top-level code blocks in the same document.
An example embedded in the primary document for module `foo` can use the declarations of `foo` without an explicit import.

Importantly, this means that if an example appears inside a `(private)` part document, the example code has access to the private declarations in that part---even though those declarations would not be accessible to code outside the module.
This makes it straightforward to write examples that exercise internal implementation details alongside the code that defines them.

Test Cases
----------

A **test case** is similar to a testable example but is intended to be a more focused unit test rather than documentation.
Test cases are introduced using a callout with the type **Test**:

```markdown
> Test: Negative numbers
>
> ```
> let result = add(left: -1, right: -2)
> assert(result == -3)
> ```
```

Test cases and testable examples differ primarily in intent:

* **Examples** are documentation-first: they should be written to be readable and instructive, illustrating typical usage.
* **Tests** are validation-first: they may exercise edge cases, error conditions, or internal details that would not be helpful as documentation.

Both are compiled and executed by the Lace toolset during testing.

Test Callout Semantics
----------------------

Test and example callouts share a common set of semantic rules, described here.

### Relationship to the Document

A test or example callout behaves semantically like a separate `(tests)` part of the document in which it appears.
The callout is a child of its containing document in the document hierarchy, and the same visibility, scrap, and structural rules that apply to `(tests)` part documents apply to the callout.

In particular, because test callouts have the `(tests)` relationship to their containing document, they cannot author scrap definitions for scrap references in that document.
Including or excluding test code should never change the meaning of the code being tested.

### Code Blocks in Callouts

The code blocks inside a test or example callout are parsed as **statements**, not declarations.
This reflects their nature as executable test code rather than module-level definitions.

Code blocks within a callout may use scrap references and scrap definitions, subject to the same rules around uniqueness and ordering that apply to other documents in a module.
In practice, most tests and examples will not use scraps.

### Structured Metadata

A test or example callout may include structured metadata, following the same conventions described in the [Structured Metadata](./structured-metadata.md) chapter.
To use structured metadata, the callout body should begin with a heading (rather than an ordinary paragraph), followed by the metadata.

Recognized metadata for test callouts includes:

* **Tags** --- arbitrary labels that can be used to categorize tests (e.g., `(slow)`, `(integration)`, `(smoke)`), enabling filtering during test execution.

> **Deferred design**
>
> Additional metadata keys---such as test fixtures, target-platform filters, and build-configuration constraints---are planned but not yet specified.
> Tags are expected to cover many of these filtering use cases in the interim.

### Parameterized Tests

A future extension of the testing model will add support for **parameterized tests**, where a single test or example can be executed many times over a space of parameter values.

This extension will allow a programmer to define Markdown tables within a test callout, where each row represents a configuration to be tested and column headers name the parameters.
If multiple tables are defined, the test is instantiated over the cross-product of all table rows.

> **Open design question**
>
> The exact details of the parameterized test feature---including how table columns bind to parameters in the test code---are still being designed.

Behavior-Driven Development
----------------------------

Lace provides structured support for behavior-driven development (BDD) through **Feature** and **Scenario** callouts, along with a mechanism for connecting scenario steps to executable code.

### Features

A **Feature** callout introduces a named feature and contains zero or more **Scenario** callouts:

```markdown
> Feature: User authentication
>
> Users can log in with valid credentials and are rejected with invalid ones.
>
> > Scenario: Successful login
> >
> > ...
>
> > Scenario: Failed login with wrong password
> >
> > ...
```

A feature has a name (from the callout title), an optional prose description, and its contained scenarios.

Feature and scenario names must be unique within a module, so that they can be unambiguously referenced by step implementations and test runners.

### Scenarios

A **Scenario** callout defines a single behavioral test case using a structured `Given`/`When`/`Then` format.
The steps of a scenario are declared as structured metadata, where **Given**, **When**, and **Then** are metadata keys whose values are provided as code blocks:

```markdown
> Scenario: Successful login
>
> **Given**:
>
> ```
> <<a registered user with username "alice" and password "secret">>
> ```
>
> **When**:
>
> ```
> <<the user submits the login form>>
> ```
>
> **Then**:
>
> ```
> <<the response indicates success>>
> <<the user is redirected to the dashboard>>
> ```
```

Each step code block is parsed as statements.
By convention, the statements in a step should be scrap references whose names follow natural-language step naming conventions in the style of Cucumber/Gherkin (e.g., `<<a registered user with username "alice" and password "secret">>`).

Step names within a scenario need only be unique within that scenario, not
within the entire module.
This relaxes the usual module-wide uniqueness requirement for scrap references,
since steps are scoped to the scenario that contains them.

Nothing prevents a programmer from writing executable code directly in the step blocks instead of using scrap references.
The scrap-reference convention is encouraged because it cleanly separates the *specification* of behavior (in the scenario) from the *implementation* of that behavior (in step definitions), but enforcing this separation is a policy choice, not a language rule.

### Scenario Steps

A **Scenario Steps** callout provides the executable implementations for the steps of a corresponding scenario.
The callout is matched to a **Scenario** callout by name, using matching rules similar to those used for scrap resolution: the Scenario Steps callout looks for a Scenario with a matching name in its own document or an ancestor document within the same module.

```markdown
> Scenario Steps: Successful login
>
> ```
> <<a registered user with username "alice" and password "secret">>=
>     create_user("alice", "secret")
>
> <<the user submits the login form>>=
>     response = submit_login("alice", "secret")
>
> <<the response indicates success>>=
>     assert(response.status == 200)
>
> <<the user is redirected to the dashboard>>=
>     assert(response.redirect_url == "/dashboard")
> ```
```

A Scenario Steps callout behaves semantically like a `(private)` part of the corresponding Scenario: it can provide scrap definitions for the scrap references in the scenario's steps, but its contents are not part of the outward-facing description of the feature.

It is an error if a Scenario Steps callout cannot find a matching Scenario.

> **Note**
>
> The Scenario/Scenario Steps pattern reuses the same mental model as Lace scraps more broadly: named pieces of code (`<<...>>`) are referenced in one place and defined in another.
> The alignment is intentional---a developer who understands how scraps work already understands how BDD step implementations are connected to their scenarios.

### Sections as an Alternative to Callouts

> **Deferred design**
>
> It would be desirable to allow features and scenarios to be defined as document sections rather than callouts---for example, a section with the heading `Feature: User authentication` or `Scenario: Successful login`.
> This would reduce the level of block-quote nesting required and integrate more naturally with the document's heading structure.
>
> Defining the rules for how the Lace toolset would extract structure from section headings with typed prefixes is a planned extension.
> Section-based feature and scenario definitions are not yet specified.

Callouts remain the normative mechanism.

### Data Tables

A callout with the type **Table** introduces a named data table that can be referenced by scenarios or test code:

```markdown
> Table: Sample users
>
> | Username | Role    |
> |----------|---------|
> | alice    | admin   |
> | bob      | member  |
> | carol    | guest   |
```

Data tables are identified by their callout title and can be used to parameterize scenarios or provide structured test data.

> **Open design question**
>
> The mechanism for referencing data tables from test code is still being defined.

Test Document Organization
--------------------------

### Inline Tests

Examples and test cases may appear inline in any Lace document---including public interface, design, and implementation documents.
Inline examples are especially encouraged in public interface documents, where they serve as both documentation and regression tests for the API.

### Dedicated Test Documents

For more extensive testing, a module may have one or more dedicated test documents declared as `(tests)` parts (see [Packages](./packages.md)).
A test document may contain:

* Prose describing what is being tested and why
* Example and Test callouts
* Top-level code blocks with helper functions, setup code, etc.
* Scrap references and definitions, following the same rules as other documents in the module

Because `(tests)` parts cannot author scrap definitions for their parent document, the presence or absence of test documents never affects the compiled behavior of the module itself.

The naming and organization of test documents within a module is a policy choice left to the developer.
A common convention is to use names like `foo-tests.lace.md` for a module `foo`, but Lace does not prescribe this.

### Features Documents

A **features document** is a test document that collects the BDD features for a module.
It is declared as a `(tests)` part of the module and contains one or more **Feature** callouts, each defining a named feature with its scenarios.

A features document typically has a companion **steps document** declared as a `(private)` part of the features document.
The steps document contains **Scenario Steps** callouts that provide the executable implementations for the scenarios defined in the features document.
Because the steps document is a `(private)` part, its step implementations can author scrap definitions for scrap references in the features document, but are not part of the outward-facing description of the features.

This organization mirrors the BDD convention of separating feature specifications (readable by non-technical stakeholders) from step implementations (authored by developers).

### Individual Feature Documents

For modules with many features, each feature may be given its own document rather than grouping all features into a single file.
An individual feature document contains a single **Feature** callout (or, in the future, uses a `Feature:` section heading) and is declared as a `(tests)` part of the module.

Each feature document may have its own steps document as a `(private)` part, or steps may be provided by a shared steps document that is a `(private)` part of a common ancestor.

The choice between a single features document and multiple individual feature documents is a policy decision left to the developer.

Test Execution
--------------

The Lace toolset collects all testable examples, test cases, and scenarios during the build process.
Tests are compiled and (optionally) executed as part of the standard build-and-test workflow.

Tests are identified by their callout title (if present) and their location in the document hierarchy, providing a natural way to refer to and filter tests.

> **Deferred design**
>
> The command-line interface for running tests, filtering by name or location, and reporting results is still being designed.
> The intent is that `lace test` (or a similar command) provides a unified entry point for running all forms of tests in a package.
