// # Target Artifacts (`target_artifact.rs`)
//
// A **target artifact** is output code for a particular target machine/environment,
// in a particular format. For our purposes, a target artifact is just the data (e.g., bytes)
// that make up the code, rather than a specific file on disk. Writing artifacts
// to disk is an orthogonal concern.
//
// The `TargetArtifact` type represents a target artifact, in one of the formats
// we support:

/// Target artifact produced by the LLVM code generator.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TargetArtifact {
    /// Textual LLVM IR.
    ///
    TextualLLVMIR(String),
    /// Relocatable object-code bytes.
    ///
    ObjectCode(Vec<u8>),
}

// ## Target Artifact Formats
//
// We support a few different **formats** of target artifacts,
// represented by the `TargetArtifactFormat` enumeration:

/// Format for a target artifact.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TargetArtifactFormat {
    /// Textual LLVM IR for the lowered LIR program.
    ///
    TextualLLVMIR,
    /// Target-specific relocatable object code.
    ///
    ObjectCode,
}

mod materialize_target_artifact;
mod target;

use lace_target::Target;

pub(super) use materialize_target_artifact::materialize_target_artifact;
