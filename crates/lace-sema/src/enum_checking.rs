//! Exact checked declaration and type associations for nominal enums.
//!
//! [`crate::EnumStore`] owns declaration-independent enum and case identity.
//! Consumers that lower a checked enum also need the exact declaration
//! selection and canonical type term authenticated by semantic checking.
//! [`EnumSignature`] joins those facts without teaching the enum store about
//! declaration graphs or type interning.
//!
//! The signature is a memoized semantic fact rather than data embedded in an
//! [`crate::EnumDefinition`]. A future generic enum can therefore keep one
//! source template signature and derive applied views under substitutions,
//! following the existing struct-signature model, without redefining nominal
//! case storage or asking lowering to scan declaration content.

use crate::{
    semantic_database, CheckedTypeTerm, DeclContentKind, DeclRef, EnumDefinition, EnumID,
    EnumStore, SemanticChecker, SemanticFact, SemanticQuery, TypeData, TypeStore,
};

/// Checked declaration and canonical type meaning for one nominal enum.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EnumSignature {
    enumeration: EnumID,
    declaration: DeclRef,
    checked_type: CheckedTypeTerm,
}

impl EnumSignature {
    pub(crate) fn new(
        enums: &EnumStore,
        types: &TypeStore,
        definition: &EnumDefinition,
        declaration: DeclRef,
        checked_type: CheckedTypeTerm,
    ) -> Self {
        let enumeration = definition.id();
        assert_eq!(
            enums
                .definition(enumeration)
                .expect("a checked signature selects a completely indexed local enum"),
            definition,
            "an enum signature derives from the authoritative indexed definition"
        );
        assert!(
            declaration.content().belongs_to(enums.program())
                && declaration.substitutions().belongs_to(enums.program()),
            "a checked enum declaration reference belongs to its nominal owner"
        );
        assert!(
            checked_type.contains_error()
                || matches!(
                    types.data(checked_type.type_id()),
                    Some(TypeData::Enum(data))
                        if data.enum_id() == enumeration && data.declaration() == declaration
                ),
            "a healthy enum signature denotes its exact selected nominal type"
        );
        Self {
            enumeration,
            declaration,
            checked_type,
        }
    }

    /// Returns the nominal enum whose checked contract this represents.
    pub fn enum_id(&self) -> EnumID {
        self.enumeration
    }

    /// Returns the exact declaration-content selection checked for this enum.
    pub fn declaration(&self) -> DeclRef {
        self.declaration
    }

    /// Returns the checked term denoting this nominal enum type.
    pub fn checked_type(&self) -> CheckedTypeTerm {
        self.checked_type
    }

    pub(crate) fn contains_error(&self) -> bool {
        self.checked_type.contains_error()
    }
}

impl SemanticChecker<'_> {
    /// Demands the exact declaration/type association for one indexed enum.
    pub(super) fn query_enum_signature(&mut self, enumeration: EnumID) -> EnumSignature {
        let query = SemanticQuery::EnumSignature(enumeration);
        match self.semantic_database.begin(query) {
            semantic_database::SemanticQueryEvaluation::Cached(fact) => {
                let SemanticFact::EnumSignature(signature) = *fact else {
                    panic!("an enum-signature query must cache an enum signature");
                };
                signature
            }
            semantic_database::SemanticQueryEvaluation::Start => {
                let signature = self.compute_enum_signature(enumeration);
                self.semantic_database
                    .finish(query, SemanticFact::EnumSignature(signature.clone()));
                signature
            }
            semantic_database::SemanticQueryEvaluation::Cycle(cycle) => {
                panic!(
                    "enum-signature queries are acyclic by construction, but observed {:?}",
                    cycle.path()
                );
            }
        }
    }

    fn compute_enum_signature(&self, enumeration: EnumID) -> EnumSignature {
        let indexed = self
            .indexed_enums
            .iter()
            .find(|indexed| indexed.enumeration == enumeration)
            .expect("an enum-signature query targets indexed enum syntax");
        let definition = self
            .enums
            .definition(enumeration)
            .expect("signature checking requires a structurally complete enum definition");
        let declaration = self.declarations.reference_to_content(indexed.content);
        let content = self
            .declarations
            .content(indexed.content)
            .expect("an indexed enum retains declaration content");
        let DeclContentKind::Enum(enum_content) = content.kind() else {
            panic!("an indexed enum retains nominal enum content");
        };
        assert_eq!(
            enum_content.enum_id(),
            enumeration,
            "an enum signature query retains its indexed nominal owner"
        );
        let checked_type = self
            .types
            .enum_type_for_declaration(enumeration, declaration)
            .expect("an indexed enum retains its canonical non-generic type");
        EnumSignature::new(
            &self.enums,
            &self.types,
            definition,
            declaration,
            checked_type,
        )
    }
}
