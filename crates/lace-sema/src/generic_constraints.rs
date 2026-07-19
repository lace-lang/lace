//! Stable identities for generic conformance requirements and their evidence.
//!
//! A generic parameter's declared type answers what compile-time values may
//! occupy that telescope slot. A conformance requirement instead states a
//! proposition that every application must prove. Keeping those concepts in
//! separate types prevents `T: Printable` from becoming a special flavor of
//! parameter and gives implicit evidence an identity that can survive into
//! specialization frames and HIR.

use lace_source::Span;

use crate::{ConformanceWitnessID, DeclRef, ProtocolPropositionID};

/// Stable identity of one conformance requirement in a generic signature.
///
/// Requirements have no source-visible names and do not enter lexical lookup.
/// Their exact contextual generic declaration and source-order ordinal provide
/// the identity needed to refer to an abstract proof while checking a generic
/// body or forwarding that proof to another generic application.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct GenericConformanceRequirementRef {
    generic: DeclRef,
    ordinal: usize,
}

impl GenericConformanceRequirementRef {
    pub(crate) fn new(generic: DeclRef, ordinal: usize) -> Self {
        Self { generic, ordinal }
    }

    /// Returns the exact generic declaration whose signature owns this slot.
    pub fn generic(self) -> DeclRef {
        self.generic
    }

    /// Returns the slot's zero-based position in its owning signature.
    pub fn ordinal(self) -> usize {
        self.ordinal
    }
}

/// One checked conformance proposition required by a generic declaration.
///
/// The proposition may mention rigid parameters from the owning telescope.
/// `source_span` is retained because a failed application must connect its
/// call-site diagnostic to the declaration contract that could not be met.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericConformanceRequirement {
    reference: GenericConformanceRequirementRef,
    proposition: ProtocolPropositionID,
    source_span: Span,
}

impl GenericConformanceRequirement {
    pub(crate) fn new(
        reference: GenericConformanceRequirementRef,
        proposition: ProtocolPropositionID,
        source_span: Span,
    ) -> Self {
        Self {
            reference,
            proposition,
            source_span,
        }
    }

    /// Returns this requirement's stable owner-and-ordinal identity.
    pub fn reference(&self) -> GenericConformanceRequirementRef {
        self.reference
    }

    /// Returns the parametric protocol proposition that must be proved.
    pub fn proposition(&self) -> ProtocolPropositionID {
        self.proposition
    }

    /// Returns the source range that introduced this requirement.
    pub fn source_span(&self) -> Span {
        self.source_span
    }
}

/// One implicit proof supplied to a generic application.
///
/// Abstract evidence names a requirement already assumed by an enclosing
/// parametric body. Concrete evidence names a canonical witness selected from
/// visible conformance implementations. Both forms are durable, hashable
/// specialization arguments; neither needs to masquerade as an ordinary
/// source-level generic argument.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum ConformanceEvidence {
    /// Forward a proof assumed by an enclosing generic declaration.
    Abstract(GenericConformanceRequirementRef),
    /// Supply a committed proof selected for a concrete proposition.
    Concrete(ConformanceWitnessID),
}
