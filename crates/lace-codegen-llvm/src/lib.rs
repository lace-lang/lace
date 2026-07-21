#![allow(
    clippy::upper_case_acronyms,
    reason = "LLVM, LIR, and IR are repository-wide spellings for compiler acronyms."
)]

//! LLVM code generation for the Lace compiler.
//!
//! This crate consumes one sealed, program-owned monomorphic LIR graph and
//! produces target artifacts through LLVM. Generic readiness is established
//! before this boundary, so backend code cannot observe or reinterpret symbolic
//! substitutions, evidence, or compile-time materialization.
//! The sealed vocabulary can nevertheless grow ahead of this particular
//! backend. A lightweight readiness check therefore rejects valid-but-unlowered
//! LIR before an LLVM context, module, or target machine is created.
//!

// # Generating Target Artifacts With LLVM
//
// The process of translating a program into target-specific code is called
// **code generation**. A compiler **backend** takes a program that has already
// been semantically validated and generates code for some target machine. Code
// generation, like lowering, is translation from one program representation to
// another; the choice of term says where the translation sits in a particular
// compiler pipeline.
//
// This crate implements a backend for the Lace compiler using the
// [LLVM](https://llvm.org/) library. LLVM provides code generation
// infrastructure for many target processors, operating systems, and object-file
// formats. Using LLVM keeps Lace from needing its own machine-code generator for
// every target and leaves room for later LLVM optimization passes.
//
// The core operation of this crate is encapsulated in the
// `generate_target_artifact_with_llvm` function:

/// Generates one target artifact from a sealed monomorphic LIR program.
///
/// The backend lowers the whole sealed program to LLVM IR, then materializes
/// that module in the requested target format.
pub fn generate_target_artifact_with_llvm(
    lir_program: &MonomorphicLIRProgram,
    target: Target,
    target_artifact_format: TargetArtifactFormat,
) -> Result<TargetArtifact, LLVMCodeGenerationError> {
    // A valid monomorphic program can intentionally contain runtime forms whose
    // LLVM representation belongs to a later compiler increment. Keep that
    // capability boundary distinct from malformed LIR and LLVM failures, and
    // check it before allocating any LLVM-owned state.
    //
    lir_backend_readiness::validate_llvm_lir_readiness(lir_program)?;

    // We can decompose generation of the requested artifact into two steps:
    //
    // - Generating a module of LLVM IR from the sealed LIR program, using LLVM
    //   via the Inkwell library.

    let context = Context::create();
    let llvm_module = lower_lir_to_llvm::lower_lir_to_llvm(&context, lir_program);

    // - Materializing the requested target artifact from the generated LLVM
    //   module.

    target_artifact::materialize_target_artifact(&llvm_module, target, target_artifact_format)
}

// The two steps are implemented as separate submodules so their contracts
// remain explicit at the orchestration boundary:

mod lir_backend_readiness;
mod lower_lir_to_llvm;
mod target_artifact;
pub use target_artifact::{Target, TargetArtifact, TargetArtifactFormat};

// The `generate_target_artifact_with_llvm` depends on the LIR representation in its signature,
// and relies on an Inkwell code-generation context in its implementation:

use inkwell::context::Context;
use lace_ir::MonomorphicLIRProgram;

// ## Error Handling
//
// The errors that can arise during code generation are defined in their own module,
// to factor away the logic for creation, classification, and formatting of these
// errors from the core logic for the task itself:
//

mod error;
pub use error::{LLVMCodeGenerationError, LLVMCodeGenerationErrorKind};
