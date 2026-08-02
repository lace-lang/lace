---
name: build-lace
description: Build and run the Lace Rust workspace. Use when Codex needs to compile the current repository, confirm the `lace` executable builds, inspect build output, or explain the generated version string.
---

# Build Lace

## Quick Workflow

1. Work from the repository root.
2. If `cargo` is missing from `PATH`, run `. "$HOME/.cargo/env"` in the shell command before invoking Cargo.
3. The workspace builds the LLVM backend by default.
   If `llvm-sys` cannot discover LLVM 18, prefix Cargo commands with `LLVM_SYS_181_PREFIX=/usr/lib/llvm-18`.
4. Run `cargo build --workspace` for the normal build.
5. Run `cargo run -p lace-cli --quiet` when the executable output matters.
6. Report the exact command that failed and the relevant error text if the build does not pass.

## Notes

- The current binary package is `lace-cli`, but it emits an executable named `lace`.
- Build-time version text comes from `crates/lace-cli/build.rs`.
- `LACE_VERSION` overrides Git-derived version text.
- Untagged Git builds should print only the short commit hash, with `.dirty` when the working tree is dirty.
- Diagnose current build behavior from the implementation. The reference
  defines intended semantics and includes surface the compiler may not yet
  implement.
