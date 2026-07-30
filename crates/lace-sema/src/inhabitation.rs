//! Central static inhabitation analysis over checked data-type meaning.
//!
//! Inhabitation is a language-semantic property, not a consequence of a
//! backend layout. An enum case can occur exactly when every value in its
//! ordered payload product can occur; an enum can occur when at least one case
//! can; a tuple or struct can occur when every component can. This module owns
//! that recursion so match coverage, expression control flow, and public
//! checked-program queries cannot drift into separate approximations.
//!
//! The analysis asks whether a finite value can be constructed. It first
//! closes the reachable type-dependency graph, then computes the least fixed
//! point of nodes not disproved as inhabited. Concrete base values and
//! conservative unknowns enter immediately; products enter when every element
//! does, and sums enter when one complete alternative does. A closed recursive
//! enum therefore needs some finite base alternative to enter. Memoizing every
//! completed result makes shared product graphs linear to collect instead of
//! recursively expanding the same subtree once per field.
//!
//! Rigid parameters and semantic forms whose concrete value space is not
//! statically closed are conservatively treated as potentially inhabited.
//! Generic enum specialization is not yet admitted; a generic struct
//! application whose substituted field signature has not been materialized
//! follows the same conservative rule rather than being misclassified from its
//! rigid template.

use std::{
    cell::RefCell,
    collections::{HashMap, HashSet},
};

use crate::{
    CheckedTypeTerm, EnumCaseID, EnumSignature, EnumStore, SemanticDatabase, SemanticFact,
    SemanticQuery, StructSignature, StructStore, TypeData, TypeStore,
};

/// One immutable view of all checked facts needed to classify value spaces.
pub(crate) struct InhabitationAnalysis<'program> {
    types: &'program TypeStore,
    semantic_database: &'program SemanticDatabase,
    completed: RefCell<HashMap<CheckedTypeTerm, bool>>,
}

impl<'program> InhabitationAnalysis<'program> {
    /// Joins stores from one checked semantic owner.
    pub(crate) fn new(
        types: &'program TypeStore,
        enums: &'program EnumStore,
        structs: &'program StructStore,
        semantic_database: &'program SemanticDatabase,
    ) -> Self {
        assert_eq!(
            enums.program(),
            structs.program(),
            "inhabitation analysis joins nominal stores from one checked program",
        );
        Self {
            types,
            semantic_database,
            completed: RefCell::new(HashMap::new()),
        }
    }

    /// Reports whether the checked type may have at least one finite value.
    ///
    /// `false` is a proof of static uninhabitation. `true` includes both a
    /// concrete construction witness and a conservative unknown, which is the
    /// safe answer for exhaustiveness and reachability.
    pub(crate) fn type_may_be_inhabited(&self, checked_type: CheckedTypeTerm) -> bool {
        if let Some(result) = self.completed.borrow().get(&checked_type) {
            return *result;
        }

        let mut rules = HashMap::new();
        self.collect_reachable_rules(checked_type, &mut rules);
        let mut potentially_inhabited = self
            .completed
            .borrow()
            .iter()
            .filter_map(|(checked_type, potentially_inhabited)| {
                potentially_inhabited.then_some(*checked_type)
            })
            .collect::<HashSet<_>>();

        loop {
            let newly_possible = rules
                .iter()
                .filter_map(|(checked_type, rule)| {
                    (!potentially_inhabited.contains(checked_type)
                        && rule.may_have_construction(&potentially_inhabited))
                    .then_some(*checked_type)
                })
                .collect::<Vec<_>>();
            if newly_possible.is_empty() {
                break;
            }
            potentially_inhabited.extend(newly_possible);
        }

        let mut completed = self.completed.borrow_mut();
        for checked_type in rules.keys() {
            completed.insert(*checked_type, potentially_inhabited.contains(checked_type));
        }
        completed[&checked_type]
    }

    /// Reports whether one exact case's complete payload product may occur.
    pub(crate) fn enum_case_may_be_inhabited(&self, case: EnumCaseID) -> bool {
        self.enum_signature(case.owner())
            .and_then(|signature| signature.payload_for_case(case))
            .is_none_or(|payload| {
                payload
                    .iter()
                    .all(|slot| self.type_may_be_inhabited(slot.checked_type()))
            })
    }

    /// Closes every dependency before fixed-point evaluation begins.
    ///
    /// The explicit worklist avoids tying source nesting depth to the Rust
    /// stack. Inserting each direct rule before its dependencies are processed
    /// breaks recursive cycles, and every reachable node is collected at most
    /// once even when many fields share it.
    fn collect_reachable_rules(
        &self,
        checked_type: CheckedTypeTerm,
        rules: &mut HashMap<CheckedTypeTerm, InhabitationRule>,
    ) {
        let mut pending = vec![checked_type];
        while let Some(checked_type) = pending.pop() {
            if rules.contains_key(&checked_type)
                || self.completed.borrow().contains_key(&checked_type)
            {
                continue;
            }

            let rule = self.rule_for_type(checked_type);
            pending.extend(rule.dependencies());
            rules.insert(checked_type, rule);
        }
    }

    /// Converts one checked type into its monotone productivity equation.
    fn rule_for_type(&self, checked_type: CheckedTypeTerm) -> InhabitationRule {
        if checked_type.contains_error() {
            return InhabitationRule::ConservativePossibility;
        }

        match self.types.data(checked_type.type_id()) {
            Some(TypeData::Tuple(tuple)) => {
                let tuple = self
                    .types
                    .tuple_type(tuple)
                    .expect("a checked tuple type belongs to this semantic owner");
                InhabitationRule::Product(tuple.elements().into())
            }
            Some(TypeData::Struct(application)) => self
                .struct_signature(application.structure())
                .filter(|signature| signature.checked_type() == checked_type)
                .map_or(InhabitationRule::ConservativePossibility, |signature| {
                    InhabitationRule::Product(
                        signature
                            .fields()
                            .iter()
                            .map(|field| field.checked_type())
                            .collect(),
                    )
                }),
            Some(TypeData::Enum(enumeration)) => self.enum_signature(enumeration.enum_id()).map_or(
                InhabitationRule::ConservativePossibility,
                |signature| {
                    InhabitationRule::Sum(
                        signature
                            .cases()
                            .iter()
                            .map(|case| {
                                case.payload()
                                    .iter()
                                    .map(|slot| slot.checked_type())
                                    .collect()
                            })
                            .collect(),
                    )
                },
            ),
            // Every currently admitted built-in data type, function type, and
            // authenticated target carrier has potential values. Meta-level
            // or poisoned forms do not occur as healthy payload types; treating
            // them conservatively here prevents recovery from deleting cases.
            Some(
                TypeData::Error
                | TypeData::Builtin(_)
                | TypeData::Universe(_)
                | TypeData::ProtocolProposition(_)
                | TypeData::Function(_)
                | TypeData::TargetCarrier(_)
                | TypeData::TargetPointer(_)
                | TypeData::RigidParameterType(_),
            )
            | None => InhabitationRule::ConservativePossibility,
        }
    }

    fn enum_signature(&self, enumeration: crate::EnumID) -> Option<&EnumSignature> {
        let record = self
            .semantic_database
            .record(SemanticQuery::EnumSignature(enumeration))?;
        let SemanticFact::EnumSignature(signature) = record.fact() else {
            unreachable!("an enum-signature query stores its matching fact")
        };
        (!signature.contains_error()).then_some(signature)
    }

    fn struct_signature(&self, structure: crate::StructID) -> Option<&StructSignature> {
        let record = self
            .semantic_database
            .record(SemanticQuery::StructSignature(structure))?;
        let SemanticFact::StructSignature(signature) = record.fact() else {
            unreachable!("a struct-signature query stores its matching fact")
        };
        (!signature.contains_error()).then_some(signature)
    }
}

/// One monotone equation in the finite-construction fixed point.
#[derive(Clone)]
enum InhabitationRule {
    /// A concrete base value exists, or uncertainty prevents disproving one.
    ConservativePossibility,
    /// Every ordered component must remain potentially inhabited.
    Product(Box<[CheckedTypeTerm]>),
    /// At least one complete ordered alternative must remain possible.
    Sum(Box<[Box<[CheckedTypeTerm]>]>),
}

impl InhabitationRule {
    /// Collects direct type dependencies without recursively expanding them.
    fn dependencies(&self) -> Vec<CheckedTypeTerm> {
        match self {
            Self::ConservativePossibility => Vec::new(),
            Self::Product(elements) => elements.to_vec(),
            Self::Sum(alternatives) => alternatives
                .iter()
                .flat_map(|alternative| alternative.iter())
                .copied()
                .collect(),
        }
    }

    /// Evaluates this equation against types not yet disproved as inhabited.
    fn may_have_construction(&self, potentially_inhabited: &HashSet<CheckedTypeTerm>) -> bool {
        match self {
            Self::ConservativePossibility => true,
            Self::Product(elements) => elements
                .iter()
                .all(|element| potentially_inhabited.contains(element)),
            Self::Sum(alternatives) => alternatives.iter().any(|alternative| {
                alternative
                    .iter()
                    .all(|element| potentially_inhabited.contains(element))
            }),
        }
    }
}
