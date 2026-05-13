# Compiler Fixtures

Compiler fixtures live under [`compiler`](compiler). They are ordinary Lace
source files or literate Lace Markdown files with embedded `RUN:` and `CHECK:`
directives.

The current harness is intentionally small:

- `RUN:` commands may use `%{lace}` for the just-built `lace` executable and
  `%s` for the fixture path.
- `RUN:` commands must pipe compiler stdout to `%{filecheck} %s`.
- `RUN:` commands may prefix the compiler command with `not` to require failure.
  Redirect stderr with `2>&1` when checking diagnostics.
- `CHECK:`, `CHECK-LABEL:`, `CHECK-NEXT:`, and `CHECK-NOT:` directives are
  evaluated by `litcheck-filecheck`.

For now, Lace uses the `litcheck-filecheck` library from a small Rust harness
rather than requiring developers to install a standalone `litcheck` binary.
`trycmd`/`snapbox` remain available later for broader CLI snapshot tests if this
FileCheck-oriented shape stops fitting compiler behavior tests.

Run all compiler fixtures with:

```sh
cargo test -p lace-cli --test compiler_fixtures
```

Filter by fixture path with:

```sh
LACE_FIXTURE_FILTER=hir cargo test -p lace-cli --test compiler_fixtures
```
