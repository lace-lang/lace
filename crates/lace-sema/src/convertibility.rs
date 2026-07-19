//! Pure classification of already-known implicit type convertibility.
//!
//! This module lifts identity and true-subtype evidence from the semantic type
//! store into explicit convertibility evidence. [`TypeStore::classify_type_convertibility`]
//! is deliberately a closed, diagnostic-free classification of two already
//! checked type terms: it neither infers constraints nor searches declarations.
//!
//! Future solver operations have different contracts. An enforcing `get`
//! operation may constrain its world, while a probing `find` operation must
//! isolate tentative constraints and return a commit-ready delta. Those
//! operations may use this classifier as their ground-type base case, but they
//! must not hide their effects behind it. Likewise, the built-in and
//! user-defined conversion search planned by later implementation will add evidence and
//! search policy outside this classifier rather than turning classification
//! into implicit solver work.

use crate::compile_time::CheckedTypeTerm;
use crate::types::{
    TrueSubtypeRelation, TrueSubtypeWitness, TypeIdentityWitness, TypeStore, TypeStoreError,
};

/// Evidence that one checked source type is implicitly convertible to a destination type.
///
/// Identity and true subtyping remain distinct cases because downstream HIR
/// and lowering must retain the semantic reason that satisfied convertibility.
/// Each nested witness is the sole source of its endpoints, so this wrapper
/// cannot disagree with the relation evidence it carries.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TypeConvertibilityWitness {
    /// The source and destination denote the identical semantic type.
    Identity(TypeIdentityWitness),
    /// The source is a proper, representation-preserving true subtype of the destination.
    TrueSubtype(TrueSubtypeWitness),
}

impl TypeConvertibilityWitness {
    /// Returns the checked type supplied as the source of the conversion.
    pub fn source_type(&self) -> CheckedTypeTerm {
        match self {
            Self::Identity(witness) => witness.type_term(),
            Self::TrueSubtype(witness) => witness.subtype(),
        }
    }

    /// Returns the checked type required as the destination of the conversion.
    pub fn destination_type(&self) -> CheckedTypeTerm {
        match self {
            Self::Identity(witness) => witness.type_term(),
            Self::TrueSubtype(witness) => witness.supertype(),
        }
    }
}

/// The result of pure convertibility classification without inference or search.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TypeConvertibilityClassification {
    /// The relation holds for the preserved semantic evidence.
    Convertible(TypeConvertibilityWitness),
    /// No identity or supported true-subtype relation connects the endpoints.
    Unrelated,
    /// An earlier diagnostic poisoned at least one endpoint.
    Poisoned,
}

impl TypeStore {
    /// Classifies implicit convertibility using only already-known type evidence.
    ///
    /// This operation is pure and diagnostic-free. It validates ownership and
    /// preserves the outcomes of [`TypeStore::classify_true_subtyping`], mapping
    /// identity and proper-subtype evidence to their corresponding
    /// convertibility witnesses. It does not infer constraints, inspect solver
    /// worlds, or search for built-in or user-defined conversions.
    pub fn classify_type_convertibility(
        &self,
        source_type: CheckedTypeTerm,
        destination_type: CheckedTypeTerm,
    ) -> Result<TypeConvertibilityClassification, TypeStoreError> {
        let true_subtyping = self.classify_true_subtyping(source_type, destination_type)?;

        Ok(match true_subtyping {
            TrueSubtypeRelation::Identity(witness) => {
                TypeConvertibilityClassification::Convertible(TypeConvertibilityWitness::Identity(
                    witness,
                ))
            }
            TrueSubtypeRelation::ProperSubtype(witness) => {
                TypeConvertibilityClassification::Convertible(
                    TypeConvertibilityWitness::TrueSubtype(witness),
                )
            }
            TrueSubtypeRelation::Unrelated => TypeConvertibilityClassification::Unrelated,
            TrueSubtypeRelation::Poisoned => TypeConvertibilityClassification::Poisoned,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::{TypeConvertibilityClassification, TypeConvertibilityWitness};
    use crate::identity::SemanticProgramID;
    use crate::types::{TypeStore, UniverseLevel};

    #[test]
    fn classification_maps_each_true_subtyping_outcome_without_losing_evidence() {
        let store = TypeStore::new(SemanticProgramID::fresh());
        let type_classifier = store.type_classifier();
        let universe_one = store.universe(UniverseLevel::new(1));
        let poison = store.error();

        let TypeConvertibilityClassification::Convertible(identity) = store
            .classify_type_convertibility(type_classifier, type_classifier)
            .expect("the endpoints belong to this store")
        else {
            panic!("identity should satisfy convertibility");
        };
        assert!(matches!(
            &identity,
            TypeConvertibilityWitness::Identity(witness)
                if witness.type_term() == type_classifier
        ));

        let TypeConvertibilityClassification::Convertible(true_subtype) = store
            .classify_type_convertibility(type_classifier, universe_one)
            .expect("the endpoints belong to this store")
        else {
            panic!("true subtyping should satisfy convertibility");
        };
        assert!(matches!(
            &true_subtype,
            TypeConvertibilityWitness::TrueSubtype(witness)
                if witness.subtype() == type_classifier
                    && witness.supertype() == universe_one
        ));

        assert_eq!(
            store
                .classify_type_convertibility(universe_one, type_classifier)
                .expect("the endpoints belong to this store"),
            TypeConvertibilityClassification::Unrelated
        );
        assert_eq!(
            store
                .classify_type_convertibility(poison, type_classifier)
                .expect("the endpoints belong to this store"),
            TypeConvertibilityClassification::Poisoned
        );
    }
}
