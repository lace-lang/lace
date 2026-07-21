//! Current semantic-checking adapter for nominal member visibility.
//!
//! The struct store owns the normative operation: it asks an injected
//! [`DeclarationVisibility`] policy whether original struct/field syntax is
//! visible at a use site. The current single-input checker does not yet carry
//! the package/document edge graph needed to answer that question. Until later implementation
//! supplies it, this adapter proves only that syntax belongs to the active
//! indexed semantic revision.
//!
//! Construction and projection deliberately share this visibly incomplete
//! adapter. Keeping one boundary prevents either operation from inventing a
//! conflicting approximation or silently claiming that all declarations are
//! normatively public.

use super::{DeclarationIndex, DeclarationVisibility, SyntaxID};

/// Availability policy for declarations indexed by the current checker.
///
/// This type is intentionally named for the weaker fact it establishes. It is
/// an implementation of the store's visibility interface, but it is not a
/// package-aware implementation of Lace visibility. later implementation will replace
/// this adapter at semantic use sites once the checker receives package edges.
pub(super) struct IndexedDeclarationAvailability<'index> {
    declarations: &'index DeclarationIndex,
}

impl<'index> IndexedDeclarationAvailability<'index> {
    /// Borrows the declaration inventory defining the active semantic revision.
    pub(super) fn new(declarations: &'index DeclarationIndex) -> Self {
        Self { declarations }
    }
}

impl DeclarationVisibility for IndexedDeclarationAvailability<'_> {
    fn is_declaration_visible(&self, syntax: SyntaxID) -> bool {
        self.declarations.syntax(syntax).is_some()
    }
}
