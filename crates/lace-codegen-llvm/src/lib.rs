#![allow(
    clippy::upper_case_acronyms,
    reason = "LLVM, LIR, and IR are repository-wide spellings for compiler acronyms."
)]

//! LLVM backend for the Lace compiler.
//!
//! This crate consumes lowered LIR modules and produces textual LLVM IR or
//! host-target object code. The public API remains available in builds without
//! LLVM support so the compile driver can report a stable backend-unavailable
//! error.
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
// We address the problem of LLVM being a rather large dependency by making that
// dependency *optional*.
//
// [Inkwell]: https://github.com/TheDan64/inkwell
//
// The Lace compiler can be built with or without the LLVM dependency included.
// This crate's [Cargo configuration](../Cargo.toml) defines a feature named
// `llvm`, and all of the code in this crate that depends on LLVM is defined in
// modules which are only included via Rust's `#[cfg(feature = "llvm")]` feature
// when the `llvm` feature is enabled.

use lace_ir::LIRModule;

mod error;

#[cfg(feature = "llvm")]
mod emission;
#[cfg(feature = "llvm")]
mod llvm_ir;
#[cfg(feature = "llvm")]
mod target;

pub use error::{LLVMBackendError, LLVMBackendErrorKind};

// The rest of the code in this file is a *facade* API that is always available
// with or without the `llvm` feature. While the facade API is always available,
// the operations also always *fail* if built without LLVM enabled. To allow
// client code to avoid calling into operations that will always fail, we provide
// a helper routine that tests whether the LLVM backend is *actually* available:

/// Is the LLVM backend available in this build?
///
pub fn is_llvm_backend_available() -> bool {
    cfg!(feature = "llvm")
}

// ## Artifact Requests
//
// The public request shape names the artifact being produced and, for
// target-specific artifacts, the target selected by the caller. Convenience
// functions keep common call sites direct while preserving that central
// contract.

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
    emit_llvm_artifact_with_available_backend(modules, artifact_request)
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

// ## Dispatching to the LLVM Implementation
//
// The dispatch point is deliberately small. Builds without LLVM produce the
// stable unavailable error for every artifact request; LLVM-enabled builds pass
// the already-named request to the implementation modules.

#[cfg(not(feature = "llvm"))]
fn emit_llvm_artifact_with_available_backend(
    _modules: &[LIRModule],
    _artifact_request: LLVMArtifactRequest,
) -> Result<LLVMArtifact, LLVMBackendError> {
    Err(LLVMBackendError::backend_unavailable())
}

#[cfg(feature = "llvm")]
fn emit_llvm_artifact_with_available_backend(
    modules: &[LIRModule],
    artifact_request: LLVMArtifactRequest,
) -> Result<LLVMArtifact, LLVMBackendError> {
    emission::emit_llvm_artifact(modules, artifact_request)
}
