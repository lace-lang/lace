//! Opaque identities owned by one semantic-program revision.
//!
//! Every handle carries both a program identity and an append-only table
//! index.  The program component prevents an ID copied from one compile input
//! or checking request from accidentally resolving to an unrelated entry at
//! the same numeric index in another declaration store.  These identities are
//! process-local and deliberately do not persist across compiler invocations.

use std::sync::atomic::{AtomicU64, Ordering};

static NEXT_SEMANTIC_PROGRAM_ID: AtomicU64 = AtomicU64::new(1);

/// Identifies one semantic-program revision within the current compiler process.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct SemanticProgramID(u64);

impl SemanticProgramID {
    pub(crate) fn fresh() -> Self {
        Self(NEXT_SEMANTIC_PROGRAM_ID.fetch_add(1, Ordering::Relaxed))
    }
}

/// Identifies one syntax occurrence in a semantic program's syntax inventory.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct SyntaxID {
    program: SemanticProgramID,
    index: usize,
}

impl SyntaxID {
    pub(crate) fn new(program: SemanticProgramID, index: usize) -> Self {
        Self { program, index }
    }

    pub(crate) fn belongs_to(self, program: SemanticProgramID) -> bool {
        self.program == program
    }

    /// Returns the table index used for diagnostics and directed debugging.
    pub fn index(self) -> usize {
        self.index
    }
}

/// Identifies one lexical declaration scope.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ScopeID {
    program: SemanticProgramID,
    index: usize,
}

impl ScopeID {
    pub(crate) fn new(program: SemanticProgramID, index: usize) -> Self {
        Self { program, index }
    }

    pub(crate) fn belongs_to(self, program: SemanticProgramID) -> bool {
        self.program == program
    }

    /// Returns the table index used for diagnostics and directed debugging.
    pub fn index(self) -> usize {
        self.index
    }
}

/// Identifies the logical declaration that binds a name.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct DeclBindingID {
    program: SemanticProgramID,
    index: usize,
}

impl DeclBindingID {
    pub(crate) fn new(program: SemanticProgramID, index: usize) -> Self {
        Self { program, index }
    }

    pub(crate) fn belongs_to(self, program: SemanticProgramID) -> bool {
        self.program == program
    }

    /// Returns the table index used for diagnostics and directed debugging.
    pub fn index(self) -> usize {
        self.index
    }
}

/// Identifies one semantic-content layer of a declaration.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct DeclContentID {
    program: SemanticProgramID,
    index: usize,
}

impl DeclContentID {
    pub(crate) fn new(program: SemanticProgramID, index: usize) -> Self {
        Self { program, index }
    }

    pub(crate) fn belongs_to(self, program: SemanticProgramID) -> bool {
        self.program == program
    }

    /// Returns the table index used for diagnostics and directed debugging.
    pub fn index(self) -> usize {
        self.index
    }
}

/// Identifies one interned declaration-specialization environment.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct SubstitutionEnvironmentID {
    program: SemanticProgramID,
    index: usize,
}

impl SubstitutionEnvironmentID {
    pub(crate) fn new(program: SemanticProgramID, index: usize) -> Self {
        Self { program, index }
    }

    pub(crate) fn belongs_to(self, program: SemanticProgramID) -> bool {
        self.program == program
    }

    /// Returns the table index used for diagnostics and directed debugging.
    pub fn index(self) -> usize {
        self.index
    }
}
