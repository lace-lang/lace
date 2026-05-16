#![allow(
    clippy::upper_case_acronyms,
    reason = "LLVM, LIR, and IR are repository-wide spellings for compiler acronyms."
)]

//! LLVM backend for the Lace compiler.
//!
//! This crate consumes lowered LIR modules and produces LLVM-backed code
//! artifacts. The public API remains available in builds without LLVM support
//! so the compile driver can report a stable backend-unavailable error.
//!

// # LLVM Backend
//
// **Backend** means the compiler component that consumes LIR and produces code
// artifacts for one backend technology. This crate is Lace's LLVM backend.
// **Code generation** means the backend work of turning backend-facing compiler
// representations into external code artifacts.
//
// The backend decomposes into two compiler steps:
//
// 1. Translate LIR into **LLVM IR**, LLVM's target-independent intermediate
//    representation.
// 2. Perform **emission**, which materializes a requested **artifact** from that
//    LLVM IR.
//
// Textual LLVM IR emission stops after the translation step and prints the
// generated module. **Object code** emission chooses a **target**, configures the
// module for that target, and asks LLVM's target machinery for relocatable
// machine-code bytes. The only target exposed today is the **host**, the machine
// running this compiler process.

// ## Dependencies
//
// The always-compiled layer depends only on LIR and backend failure reporting.
// Inkwell and LLVM target machinery stay behind the `llvm` Cargo feature so
// non-LLVM builds preserve the same Rust API surface.

use lace_ir::LIRModule;

mod error;

#[cfg(feature = "llvm")]
mod emission;
#[cfg(feature = "llvm")]
mod llvm_ir;
#[cfg(feature = "llvm")]
mod target;

pub use error::{LLVMBackendError, LLVMBackendErrorKind};

// ## Backend Availability
//
// Callers can check whether the LLVM implementation is compiled in before they
// perform unrelated work. Emission entry points still return the same
// backend-unavailable error if callers skip this query.

/// Returns whether this build includes the LLVM backend implementation.
///
pub fn llvm_backend_available() -> bool {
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

/// Emits lowered modules as the requested LLVM-backed artifact.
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
