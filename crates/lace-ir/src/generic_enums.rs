//! Nominal payload-free enum definitions in generic LIR.
//!
//! Enum identity is nominal: equal case spellings do not make two definitions
//! interchangeable. Cases use their owning enum and flattened source ordinal
//! as identity, preserving semantic indexing through scrap expansion without
//! creating a second global arena.
//!
//! This representation is deliberately logical. It neither chooses a tag
//! width nor promises that a native backend can represent the enum. Those
//! decisions belong after specialization, where the complete reachable case
//! set is still available.

use lace_source::Span;

use crate::{GenericLIRDeclarationID, GenericLIRProgramID, GenericLIRType};

/// Identifies one nominal enum definition owned by a generic-LIR program.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct GenericLIREnumID {
    pub(crate) owner: GenericLIRProgramID,
    index: usize,
}

impl GenericLIREnumID {
    /// Creates the identity for one exact enum arena slot.
    pub(crate) const fn new(owner: GenericLIRProgramID, index: usize) -> Self {
        Self { owner, index }
    }

    /// Returns the stable arena index within the owning program.
    pub const fn index(self) -> usize {
        self.index
    }
}

/// Identifies one case by nominal owner and flattened declaration ordinal.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct GenericLIREnumCaseID {
    enumeration: GenericLIREnumID,
    ordinal: usize,
}

impl GenericLIREnumCaseID {
    /// Creates one case identity at an already validated owner-local position.
    pub(crate) const fn new(enumeration: GenericLIREnumID, ordinal: usize) -> Self {
        Self {
            enumeration,
            ordinal,
        }
    }

    /// Returns the nominal enum that owns this case operation.
    pub const fn enumeration(self) -> GenericLIREnumID {
        self.enumeration
    }

    /// Returns the zero-based flattened declaration position.
    pub const fn ordinal(self) -> usize {
        self.ordinal
    }
}

/// One complete payload-free case in a generic-LIR enum definition.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericLIREnumCase {
    pub(crate) id: GenericLIREnumCaseID,
    pub(crate) name: String,
    pub(crate) source_span: Span,
    pub(crate) name_span: Span,
}

impl GenericLIREnumCase {
    /// Returns the case's exact nominal owner and ordinal.
    pub const fn id(&self) -> GenericLIREnumCaseID {
        self.id
    }

    /// Returns the owner-local case spelling.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns the complete source extent of this case occurrence.
    pub const fn source_span(&self) -> Span {
        self.source_span
    }

    /// Returns the source extent of the case name.
    pub const fn name_span(&self) -> Span {
        self.name_span
    }
}

/// One complete nominal payload-free enum definition in generic LIR.
///
/// `declaration` and `type_` join semantic declaration and canonical type
/// meaning to the enum-owned case inventory. The separately retained indexed
/// count lets publication validation detect a dropped case suffix.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericLIREnumDefinition {
    pub(crate) id: GenericLIREnumID,
    pub(crate) declaration: GenericLIRDeclarationID,
    pub(crate) type_: GenericLIRType,
    pub(crate) source_span: Span,
    pub(crate) name_span: Span,
    pub(crate) indexed_case_count: usize,
    pub(crate) cases: Vec<GenericLIREnumCase>,
}

impl GenericLIREnumDefinition {
    /// Returns this definition's owner-qualified nominal identity.
    pub const fn id(&self) -> GenericLIREnumID {
        self.id
    }

    /// Returns the exact declaration-content layer denoting this enum.
    pub const fn declaration(&self) -> GenericLIRDeclarationID {
        self.declaration
    }

    /// Returns the canonical nominal type used by runtime values.
    pub const fn type_(&self) -> GenericLIRType {
        self.type_
    }

    /// Returns the source extent of the enum declaration itself.
    pub const fn source_span(&self) -> Span {
        self.source_span
    }

    /// Returns the source extent of the enum's declared name.
    pub const fn name_span(&self) -> Span {
        self.name_span
    }

    /// Returns all cases in flattened semantic declaration order.
    pub fn cases(&self) -> &[GenericLIREnumCase] {
        &self.cases
    }

    /// Resolves one exact owner-qualified case in this definition.
    pub fn case(&self, case: GenericLIREnumCaseID) -> Option<&GenericLIREnumCase> {
        (case.enumeration() == self.id)
            .then(|| self.cases.get(case.ordinal()))
            .flatten()
            .filter(|stored| stored.id() == case)
    }
}
