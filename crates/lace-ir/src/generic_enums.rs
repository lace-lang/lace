//! Nominal sum definitions and payload products in generic LIR.
//!
//! Enum identity is nominal: equal case spellings do not make two definitions
//! interchangeable. Cases use their owning enum and flattened source ordinal
//! as identity, preserving semantic indexing through scrap expansion without
//! creating a second global arena.
//!
//! A case payload is an ordered product whose slots belong to that exact case.
//! Slots are not fields: their external labels constrain construction, but no
//! payload slot is independently projectable from an enum value. Construction
//! therefore retains explicit slot/value pairs, giving publication validation
//! enough redundancy to reject an omitted, reordered, foreign, or mistyped
//! operand before specialization observes it.
//!
//! This representation is deliberately logical. It neither chooses a tag
//! width nor promises that a native backend can represent the enum. The
//! complete source cases remain separate from `runtime_possible_cases`. For a
//! direct enum that source-ordered subset records checked inhabitation; for a
//! generic template it conservatively retains every source case because the
//! template's rigid payload types do not yet select one application. Exact SSA
//! occurrences are re-evaluated against their applied type before
//! construction or control flow relies on availability. An item's position in
//! either inventory is not a tag value; source case identity always retains
//! the original declaration ordinal.

use lace_source::Span;

use crate::{GenericLIRDeclarationID, GenericLIRProgramID, GenericLIRType, GenericLIRValueID};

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

/// Identifies one payload position by its exact case and declaration ordinal.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct GenericLIREnumPayloadSlotID {
    case: GenericLIREnumCaseID,
    ordinal: usize,
}

impl GenericLIREnumPayloadSlotID {
    /// Creates one slot identity at an already validated case-local position.
    pub(crate) const fn new(case: GenericLIREnumCaseID, ordinal: usize) -> Self {
        Self { case, ordinal }
    }

    /// Returns the exact enum case that owns this slot.
    pub const fn case(self) -> GenericLIREnumCaseID {
        self.case
    }

    /// Returns the slot's zero-based position within its case payload.
    pub const fn ordinal(self) -> usize {
        self.ordinal
    }
}

/// One exact operand supplied to an enum case's ordered payload product.
///
/// Slot identity is intentionally redundant with vector position. The value is
/// an ordinary typed SSA operand, including when a later physical backend can
/// erase its storage work.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct GenericLIREnumPayloadInitializer {
    pub(crate) slot: GenericLIREnumPayloadSlotID,
    pub(crate) value: GenericLIRValueID,
}

impl GenericLIREnumPayloadInitializer {
    /// Returns the exact declaration slot initialized by this operand.
    pub const fn slot(self) -> GenericLIREnumPayloadSlotID {
        self.slot
    }

    /// Returns the typed SSA value supplied for this slot.
    pub const fn value(self) -> GenericLIRValueID {
        self.value
    }
}

/// One checked payload slot retained below semantic analysis.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericLIREnumPayloadSlot {
    pub(crate) id: GenericLIREnumPayloadSlotID,
    pub(crate) external_label: Option<String>,
    pub(crate) declaration_evidence_span: Span,
    pub(crate) type_expression_span: Span,
    pub(crate) declared_type: GenericLIRType,
}

impl GenericLIREnumPayloadSlot {
    /// Returns the exact case-local slot identity.
    pub const fn id(&self) -> GenericLIREnumPayloadSlotID {
        self.id
    }

    /// Returns the construction label, or `None` for a positional slot.
    pub fn external_label(&self) -> Option<&str> {
        self.external_label.as_deref()
    }

    /// Returns the source evidence that introduces this payload position.
    pub const fn declaration_evidence_span(&self) -> Span {
        self.declaration_evidence_span
    }

    /// Returns the source extent of the slot's written type expression.
    pub const fn type_expression_span(&self) -> Span {
        self.type_expression_span
    }

    /// Returns the alias-normalized logical type stored in this slot.
    pub const fn declared_type(&self) -> GenericLIRType {
        self.declared_type
    }
}

/// One complete source case in a generic-LIR enum definition.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericLIREnumCase {
    pub(crate) id: GenericLIREnumCaseID,
    pub(crate) name: String,
    pub(crate) source_span: Span,
    pub(crate) name_span: Span,
    pub(crate) payload: Vec<GenericLIREnumPayloadSlot>,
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

    /// Returns payload slots in declaration and construction order.
    pub fn payload(&self) -> &[GenericLIREnumPayloadSlot] {
        &self.payload
    }

    /// Resolves one exact owner-qualified slot in this case.
    pub fn payload_slot(
        &self,
        slot: GenericLIREnumPayloadSlotID,
    ) -> Option<&GenericLIREnumPayloadSlot> {
        (slot.case() == self.id)
            .then(|| self.payload.get(slot.ordinal()))
            .flatten()
            .filter(|stored| stored.id() == slot)
    }
}

/// One complete nominal enum definition in generic LIR.
///
/// `declaration` and `type_` join semantic declaration and canonical type
/// meaning to the enum-owned case inventory. The separately retained indexed
/// count lets publication validation detect a dropped case suffix.
/// `runtime_possible_cases` is an ordered subset of `cases`; it records exact
/// static availability for a direct enum and a conservative upper bound for a
/// generic template. Exact generic applications refine that upper bound at
/// each SSA use without assigning physical tags or changing source identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericLIREnumDefinition {
    pub(crate) id: GenericLIREnumID,
    pub(crate) declaration: GenericLIRDeclarationID,
    pub(crate) type_: GenericLIRType,
    pub(crate) source_span: Span,
    pub(crate) name_span: Span,
    pub(crate) indexed_case_count: usize,
    pub(crate) cases: Vec<GenericLIREnumCase>,
    pub(crate) runtime_possible_cases: Vec<GenericLIREnumCaseID>,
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

    /// Returns the definition-level source-ordered availability inventory.
    ///
    /// A direct enum excludes statically uninhabited cases. A generic template
    /// retains every source case because only an exact application can prove
    /// one impossible. Positions in this slice have no tag or ABI meaning;
    /// each element keeps its ordinal from the complete source sequence.
    pub fn runtime_possible_cases(&self) -> &[GenericLIREnumCaseID] {
        &self.runtime_possible_cases
    }

    /// Resolves one exact owner-qualified case in this definition.
    pub fn case(&self, case: GenericLIREnumCaseID) -> Option<&GenericLIREnumCase> {
        (case.enumeration() == self.id)
            .then(|| self.cases.get(case.ordinal()))
            .flatten()
            .filter(|stored| stored.id() == case)
    }

    /// Resolves one exact owner-qualified payload slot in this definition.
    pub fn payload_slot(
        &self,
        slot: GenericLIREnumPayloadSlotID,
    ) -> Option<&GenericLIREnumPayloadSlot> {
        self.case(slot.case())?.payload_slot(slot)
    }
}
