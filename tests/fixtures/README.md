# Compiler Fixtures

Compiler fixtures live under [`compiler`](compiler). They are ordinary Lace
source files or literate Lace Markdown files with embedded process and output
contracts. The complete directive vocabulary, isolation guarantees, and rules
for adding new proofs are documented in the [compiler fixture
contract](compiler/README.md).

Lace uses the `litcheck-filecheck` library from its Rust harness rather than
requiring developers to install a standalone `litcheck` binary.

Run all compiler fixtures with:

```sh
cargo test -p lace-cli --test compiler_fixtures
```

Filter by fixture path with:

```sh
LACE_FIXTURE_FILTER=hir cargo test -p lace-cli --test compiler_fixtures
```
