//! Pure classification of already-known implicit type convertibility.
//!
//! This module lifts identity and true-subtype evidence from the semantic type
//! store into explicit convertibility evidence. [`TypeStore::classify_type_convertibility`]
//! is deliberately a closed, diagnostic-free classification of two already
//! checked type terms: it neither infers constraints nor searches declarations.
//!
//! Solver operations have different contracts. An enforcing `get`
//! operation may constrain its world, while a probing `find` operation must
//! isolate tentative constraints and return a commit-ready delta. Those
//! operations may use this classifier as their ground-type base case, but they
//! must not hide their effects behind it. User-defined conversion search and
//! conformance commitment likewise live outside this classifier: after that
//! semantic work succeeds, [`UserDefinedTypeConversionWitness`] preserves the
//! selected executable evidence without changing this module's pure
//! [`TypeStore`] operation.

use crate::compile_time::CheckedTypeTerm;
use crate::types::{
    TrueSubtypeRelation, TrueSubtypeWitness, TypeIdentityWitness, TypeStore, TypeStoreError,
};
use crate::{ConformanceWitnessID, RequirementImplementation};

/// Durable evidence for one language-defined implicit conversion.
///
/// A user-defined conversion is executable rather than
/// representation-preserving. The conformance witness identifies the unique
/// proof of `Source: ImplicitlyConvertibleTo<Destination>`, while the exact
/// requirement mapping identifies the selected `convert_implicitly`
/// implementation under that proposition's substitutions. Preserving both
/// identities lets HIR lowering apply the checked implementation without
/// repeating either conformance search or requirement selection.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UserDefinedTypeConversionWitness {
    source_type: CheckedTypeTerm,
    destination_type: CheckedTypeTerm,
    conformance_witness: ConformanceWitnessID,
    requirement_implementation: RequirementImplementation,
}

impl UserDefinedTypeConversionWitness {
    /// Constructs evidence after conformance and requirement validation.
    ///
    /// The semantic checker is the only producer. Its caller must have
    /// committed `conformance_witness` from the exact source/destination
    /// proposition and selected `requirement_implementation` from that
    /// committed witness. The local assertions protect the endpoint invariants
    /// this value can validate without repeating protocol-store lookup.
    pub(crate) fn new(
        source_type: CheckedTypeTerm,
        destination_type: CheckedTypeTerm,
        conformance_witness: ConformanceWitnessID,
        requirement_implementation: RequirementImplementation,
    ) -> Self {
        assert!(
            !source_type.contains_error() && !destination_type.contains_error(),
            "user-defined conversion evidence requires valid checked endpoints"
        );
        assert!(
            source_type
                .type_id()
                .shares_program_with(destination_type.type_id()),
            "user-defined conversion endpoints must belong to one checked program"
        );
        assert_ne!(
            source_type, destination_type,
            "type identity must use identity evidence rather than a user-defined conversion"
        );

        Self {
            source_type,
            destination_type,
            conformance_witness,
            requirement_implementation,
        }
    }

    /// Returns the checked source type consumed by the conversion.
    pub fn source_type(&self) -> CheckedTypeTerm {
        self.source_type
    }

    /// Returns the checked destination type produced by the conversion.
    pub fn destination_type(&self) -> CheckedTypeTerm {
        self.destination_type
    }

    /// Returns the committed proof of the implicit-convertibility proposition.
    pub fn conformance_witness(&self) -> ConformanceWitnessID {
        self.conformance_witness
    }

    /// Returns the exact conversion-requirement implementation selected by the proof.
    pub fn requirement_implementation(&self) -> RequirementImplementation {
        self.requirement_implementation
    }

    /// Returns the exact selected conversion requirement implementation.
    ///
    /// This vocabulary-oriented alias keeps call sites that discuss the
    /// prelude's conversion role readable while returning the same complete
    /// requirement-to-implementation mapping as
    /// [`Self::requirement_implementation`].
    pub fn conversion_requirement(&self) -> RequirementImplementation {
        self.requirement_implementation()
    }
}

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
    /// A checked language-level conversion must be invoked to produce the destination value.
    UserDefined(Box<UserDefinedTypeConversionWitness>),
}

impl TypeConvertibilityWitness {
    /// Returns the checked type supplied as the source of the conversion.
    pub fn source_type(&self) -> CheckedTypeTerm {
        match self {
            Self::Identity(witness) => witness.type_term(),
            Self::TrueSubtype(witness) => witness.subtype(),
            Self::UserDefined(witness) => witness.source_type(),
        }
    }

    /// Returns the checked type required as the destination of the conversion.
    pub fn destination_type(&self) -> CheckedTypeTerm {
        match self {
            Self::Identity(witness) => witness.type_term(),
            Self::TrueSubtype(witness) => witness.supertype(),
            Self::UserDefined(witness) => witness.destination_type(),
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
