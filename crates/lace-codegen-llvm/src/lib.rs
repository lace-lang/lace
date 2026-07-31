#![allow(
    clippy::upper_case_acronyms,
    reason = "LLVM, LIR, and IR are repository-wide spellings for compiler acronyms."
)]

//! LLVM code generation for the Lace compiler.
//!
//! This crate consumes one sealed, program-owned monomorphic LIR graph and
//! produces target artifacts through LLVM. Generic readiness is established
//! before this boundary, so backend code cannot observe or reinterpret symbolic
//! substitutions, evidence, or compile-time materialization. The physically
//! supported sealed vocabulary—Bool, Int32, erased direct Unit, tuples, closed
//! nominal structs and enums, target-owned C/POSIX integers and pointers,
//! authenticated compiler operations, and explicit scalar boundaries—has a
//! complete lowering here. Enum tag values, case-product storage, padding,
//! widths, and invalid physical defaults are backend-private choices rather
//! than source or foreign-ABI promises.
//! Target integer widths and foreign calling conventions come only from the
//! compiler-neutral target description retained by monomorphic LIR; neither
//! Rust carrier sizes, LLVM defaults, nor unrelated Lace built-ins participate
//! in those choices. Foreign declarations remain unresolved until an explicit
//! later link request supplies their native implementations.
//!
//! Compiler-neutral target identity comes from `lace-target`. The adapter in
//! this crate owns the LLVM-specific mapping from that identity to a target
//! triple, CPU and feature strings, data layout, and target machine.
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
/// The backend lowers the whole sealed program to LLVM IR and materializes that
/// module in the requested target format.
pub fn generate_target_artifact_with_llvm(
    lir_program: &MonomorphicLIRProgram,
    target_artifact_format: TargetArtifactFormat,
) -> Result<TargetArtifact, LLVMCodeGenerationError> {
    // Check the current adapter's fixed-array cardinality capacity before
    // allocating LLVM state. Layout code may then convert each runtime count
    // to Inkwell's u32 input without truncation or a backend panic.
    array_readiness::validate_array_readiness(lir_program)?;

    // Scalar conversion semantics admit wider future targets, while the
    // current comparison-bound adapter is explicitly limited to 64 bits.
    // Reject unsupported evidence before constructing LLVM state.
    scalar_boundary_readiness::validate_scalar_boundary_readiness(lir_program)?;

    // First join the separately sealed Lace and foreign inventories under
    // LLVM's one global namespace. Failure here is a structured unsupported
    // request, never an assertion inside private declaration lowering.

    llvm_global_namespace::validate_llvm_global_namespace(lir_program)?;

    // We decompose generation of the requested artifact into three
    // target-coherent steps:
    //
    // - Adapt the target description retained by sealed LIR into the request's
    //   sole LLVM target machine and scalar-layout authority.

    let context = Context::create();
    let backend_target =
        backend_target::LLVMBackendTarget::new(&context, lir_program.target_description())?;

    // - Generate an LLVM module already configured by that adapter.

    let llvm_module = lower_lir_to_llvm::lower_lir_to_llvm(&context, lir_program, &backend_target);

    // - Materialize the requested artifact with the exact same target machine.

    target_artifact::materialize_target_artifact(
        &llvm_module,
        backend_target.target_machine(),
        target_artifact_format,
    )
}

// The three responsibilities are implemented as separate submodules so their
// contracts remain explicit at the orchestration boundary:

mod array_readiness;
mod backend_target;
mod llvm_global_namespace;
mod lower_lir_to_llvm;
mod scalar_boundary_readiness;
mod target_artifact;
pub use target_artifact::{TargetArtifact, TargetArtifactFormat};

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
