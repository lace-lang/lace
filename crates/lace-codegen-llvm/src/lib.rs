#![allow(
    clippy::upper_case_acronyms,
    reason = "LLVM, LIR, and IR are repository-wide spellings for compiler acronyms."
)]

//! LLVM code generation for the Lace compiler.
//!
//! This crate consumes one program-owned LIR graph and produces target artifacts
//! through LLVM.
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
// The core operation of this create is encapsulated in the `generate_target_artifact_with_llvm` function:

/// Generates the requested target artifact from one lowered LIR program using LLVM.
///
pub fn generate_target_artifact_with_llvm(
    lir_program: &GenericLIRProgram,
    target: Target,
    target_artifact_format: TargetArtifactFormat,
) -> Result<TargetArtifact, LLVMCodeGenerationError> {
    // Prove that the program belongs to the concrete subset before creating an
    // LLVM context or module. Symbolic generic state must be consumed by
    // monomorphization rather than interpreted opportunistically by a backend.
    let llvm_ready_program = ordinary_subset::prepare_ordinary_subset(lir_program)?;

    // We can decompose the process of generating the requested artifact into two steps:
    //
    // - Generating a module of LLVM IR from the LIR program, using LLVM via the Inkwell library:

    let context = Context::create();
    let llvm_module = lower_lir_to_llvm::lower_lir_to_llvm(&context, &llvm_ready_program);

    // - Materializing the requested target artifact from the generated LLVM module:

    target_artifact::materialize_target_artifact(&llvm_module, target, target_artifact_format)
}

// The two steps - `lower_lir_to_llvm` and `materialize_target_artifact` - are implemented as
// sub-modules:

mod lower_lir_to_llvm;
mod ordinary_subset;
mod target_artifact;
pub use target_artifact::{Target, TargetArtifact, TargetArtifactFormat};

// The `generate_target_artifact_with_llvm` depends on the LIR representation in its signature,
// and relies on an Inkwell code-generation context in its implementation:

use inkwell::context::Context;
use lace_ir::GenericLIRProgram;

// ## Error Handling
//
// The errors that can arise during code generation are defined in their own module,
// to factor away the logic for creation, classification, and formatting of these
// errors from the core logic for the task itself:
//

mod error;
pub use error::{LLVMCodeGenerationError, LLVMCodeGenerationErrorKind};
