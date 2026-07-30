//! Visibility seam and current indexed-declaration availability adapter.
//!
//! Nominal stores ask an injected [`DeclarationVisibility`] policy whether
//! original declaration syntax is visible at a use site. The current
//! single-input checker does not yet carry the package/document edge graph
//! needed to answer that question. Until later implementation supplies it, this adapter proves
//! only that syntax belongs to the active indexed semantic revision.
//!
//! Struct construction/projection and enum-case lookup deliberately share this
//! visibly incomplete boundary, keeping package policy out of nominal stores.

use super::{DeclarationIndex, SyntaxID};

/// Answers whether declaration syntax is visible from one semantic use site.
///
/// Implementations interpret a program-owned [`SyntaxID`] using the document
/// and module graph appropriate to the use site. Stores invoke the same seam
/// for owning declarations and member leaf syntax contributed by literate
/// scraps.
pub trait DeclarationVisibility {
    /// Reports whether the declaration introduced by `syntax` is visible.
    fn is_declaration_visible(&self, syntax: SyntaxID) -> bool;
}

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
