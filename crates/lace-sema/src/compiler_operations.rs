//! Closed semantic identity for compiler-implemented bodyless operations.
//!
//! Some ordinary Lace callables are declared by compiler-distributed source
//! but cannot be implemented in Lace at the point where they introduce their
//! own primitive behavior. Their provenance-specific authenticators remain
//! separate: target-facility checking owns `C.equal`, scalar-boundary checking
//! owns the explicit integer conversion matrix, and later Core families own
//! their own closed vocabularies. Once authenticated, all share this honest
//! bodyless-callable identity and declaration representation.
//!
//! The distinction between [`CompilerOperation`] and a family registry is
//! intentional. A declaration does not become compiler-implemented merely by
//! using `core(role)` or `target(role)` syntax; one of the closed variants must
//! have been minted by its owning authenticator.

use crate::{
    string_literals::StringOperation, target_facilities::TargetOperation, DeclRef,
    ScalarBoundaryOperation, SemanticProgramID,
};

/// Closed meaning of one compiler-implemented callable operation.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum CompilerOperation {
    /// A callable authenticated by the selected target-component contract.
    Target(TargetOperation),
    /// One explicit crossing between logically distinct integer scalar types.
    ScalarBoundary(ScalarBoundaryOperation),
    /// One exact observation of the initial immutable `Core.String` value.
    String(StringOperation),
}

impl CompilerOperation {
    /// Returns the stable reader-facing name of this exact operation.
    pub const fn qualified_name(self) -> &'static str {
        match self {
            Self::Target(operation) => operation.qualified_name(),
            Self::ScalarBoundary(operation) => operation.qualified_name(),
            Self::String(operation) => operation.qualified_name(),
        }
    }
}

/// Program-owned identity of one authenticated compiler operation.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct CompilerOperationID {
    operation: CompilerOperation,
    declaration: DeclRef,
}

impl CompilerOperationID {
    pub(crate) const fn new(operation: CompilerOperation, declaration: DeclRef) -> Self {
        Self {
            operation,
            declaration,
        }
    }

    /// Returns the closed operation represented by this identity.
    pub const fn operation(self) -> CompilerOperation {
        self.operation
    }

    /// Returns the exact authenticated source declaration.
    pub const fn declaration(self) -> DeclRef {
        self.declaration
    }

    /// Returns whether this identity belongs to one semantic program revision.
    pub fn belongs_to_program(self, program: SemanticProgramID) -> bool {
        self.declaration.belongs_to_program(program)
    }

    /// Returns the stable reader-facing name of this exact operation.
    pub const fn qualified_name(self) -> &'static str {
        self.operation.qualified_name()
    }
}
