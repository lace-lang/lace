#![allow(
    clippy::upper_case_acronyms,
    reason = "LLVM, LIR, and IR are repository-wide spellings for compiler acronyms."
)]

//! LLVM backend for the Lace compiler.
//!
//! This crate consumes lowered LIR modules and produces textual LLVM IR or
//! host-target object code.
//!

// # Generating Code With LLVM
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
// This backend receives Lace programs that have already been lowered into LIR.
// It breaks target-specific code generation into two main steps:
//
// - Translate LIR into **LLVM IR**, LLVM's (mostly) target-independent intermediate
//   representation.
// - Use LLVM to generate target-specific code from the LLVM IR, producing the
//   requested **artifact**.
//
// An **artifact** is an externally consumable result of code generation.
// Textual LLVM IR emission stops after the translation step and returns the
// generated module as text. **Object code** is target-specific relocatable
// machine code suitable for a linker. A **target** is the machine and ABI
// environment object code is generated for. The only target exposed today is the
// **host**, the machine running this compiler process.

// ## Dependencies
//
// Integrating LLVM into our Lace compiler implementation in Rust comes with a
// few complications: LLVM is a large library that can take a long time to build,
// and its API is primarily exposed through (unsafe) C++.
// We address the language mismatch by using the [Inkwell] package, which
// provides a set of safe Rust APIs that wrap the core functionality of LLVM.
//
// [Inkwell]: https://github.com/TheDan64/inkwell

use lace_ir::LIRModule;

mod emission;
mod error;
mod llvm_ir;
mod target;

pub use error::{LLVMBackendError, LLVMBackendErrorKind};

// ## Requesting Generated Artifacts
//
// Clients of this crate do not need to know how Inkwell represents LLVM modules,
// target machines, or object buffers.
// They describe the artifact they want in Lace backend terms, and this crate
// translates that request through LLVM.

/// Compilation target accepted by the LLVM backend.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LLVMTarget {
    /// The machine and ABI environment running this compiler process.
    ///
    Host,
}

/// Request for a code artifact from the LLVM backend.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LLVMArtifactRequest {
    /// Textual LLVM IR for the translated LIR modules.
    ///
    LLVMIR,
    /// Target-specific relocatable object code.
    ///
    ObjectCode { target: LLVMTarget },
}

/// Code artifact produced by the LLVM backend.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LLVMArtifact {
    /// Textual LLVM IR.
    ///
    LLVMIR(String),
    /// Relocatable object-code bytes.
    ///
    ObjectCode(Vec<u8>),
}

/// Emits lowered modules as the requested LLVM artifact.
///
pub fn emit_llvm_artifact(
    modules: &[LIRModule],
    artifact_request: LLVMArtifactRequest,
) -> Result<LLVMArtifact, LLVMBackendError> {
    emission::emit_llvm_artifact(modules, artifact_request)
}

/// Emits lowered modules as one textual LLVM IR artifact.
///
pub fn emit_llvm_ir_modules(modules: &[LIRModule]) -> Result<String, LLVMBackendError> {
    match emit_llvm_artifact(modules, LLVMArtifactRequest::LLVMIR)? {
        LLVMArtifact::LLVMIR(llvm_ir) => Ok(llvm_ir),
        LLVMArtifact::ObjectCode(_) => {
            unreachable!("LLVM IR artifact request returned object code")
        }
    }
}

/// Emits one lowered module as textual LLVM IR.
///
pub fn emit_llvm_ir_module(module: &LIRModule) -> Result<String, LLVMBackendError> {
    emit_llvm_ir_modules(std::slice::from_ref(module))
}

/// Emits lowered modules as host-target object code.
///
pub fn emit_host_object_modules(modules: &[LIRModule]) -> Result<Vec<u8>, LLVMBackendError> {
    match emit_llvm_artifact(
        modules,
        LLVMArtifactRequest::ObjectCode {
            target: LLVMTarget::Host,
        },
    )? {
        LLVMArtifact::ObjectCode(object_code) => Ok(object_code),
        LLVMArtifact::LLVMIR(_) => {
            unreachable!("host object artifact request returned LLVM IR")
        }
    }
}

/// Emits one lowered module as host-target object code.
///
pub fn emit_host_object_module(module: &LIRModule) -> Result<Vec<u8>, LLVMBackendError> {
    emit_host_object_modules(std::slice::from_ref(module))
}
