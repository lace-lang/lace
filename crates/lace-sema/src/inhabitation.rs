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
//! enum therefore needs some finite base alternative to enter. Exact recursive
//! applications form ordinary equation cycles. A same-source recurrence whose
//! application changes, such as `Expand<T> -> Expand<(T, Unit)>`, is detected
//! on one dependency path and closes the repeated equation node
//! conservatively, so a finite program cannot induce an unbounded family of
//! analysis shapes. Memoizing every completed result makes shared product
//! graphs linear to collect instead of recursively expanding the same subtree
//! once per field.
//!
//! Rigid parameters and semantic forms whose concrete value space is not
//! statically closed are conservatively treated as potentially inhabited.
//! When the caller supplies the compile-time normalization context, a generic
//! enum application derives each case product by substituting the rigid source
//! signature through its exact selected declaration environment. Source-owned
//! case identities remain stable; only their payload equations vary by
//! application. Generic struct applications remain conservative until their
//! own application-indexed field analysis is available.

use std::{
    cell::RefCell,
    collections::{HashMap, HashSet},
};

use crate::{
    CheckedTypeTerm, CompileTimeNormalizer, CompileTimeTermStore, DeclarationIndex, EnumCaseID,
    EnumSignature, EnumStore, ProtocolStore, SemanticDatabase, SemanticFact, SemanticQuery,
    StructSignature, StructStore, TypeData, TypeStore,
};

/// One immutable view of all checked facts needed to classify value spaces.
pub(crate) struct InhabitationAnalysis<'program> {
    types: &'program TypeStore,
    semantic_database: &'program SemanticDatabase,
    normalizer: Option<CompileTimeNormalizer<'program>>,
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
            normalizer: None,
            completed: RefCell::new(HashMap::new()),
        }
    }

    /// Creates an application-aware view over one complete semantic program.
    ///
    /// Exact generic enum payload types are normalized from the rigid template
    /// through the application declaration retained by [`TypeData::Enum`].
    /// Failure to project a healthy normalized type remains conservative rather
    /// than erasing a case; semantic clients that must materialize nested
    /// nominal types do so before constructing this immutable analysis.
    pub(crate) fn with_applications(
        types: &'program TypeStore,
        declarations: &'program DeclarationIndex,
        enums: &'program EnumStore,
        structs: &'program StructStore,
        protocols: &'program ProtocolStore,
        semantic_database: &'program SemanticDatabase,
        terms: &'program CompileTimeTermStore,
    ) -> Self {
        assert_eq!(
            enums.program(),
            structs.program(),
            "inhabitation analysis joins nominal stores from one checked program",
        );
        Self {
            types,
            semantic_database,
            normalizer: Some(CompileTimeNormalizer::new(
                types,
                declarations,
                protocols,
                semantic_database,
                terms,
            )),
            completed: RefCell::new(HashMap::new()),
        }
    }

    /// Reports whether the checked type may have at least one finite value.
    ///
    /// `false` is a proof of static uninhabitation. `true` includes both a
    /// concrete construction witness and a conservative unknown, which is the
    /// safe answer for exhaustiveness and reachability. Exact recursive
    /// applications participate in the least fixed point; a changing
    /// same-source enum recurrence becomes conservatively possible when a
    /// dependency path detects that repeated source under a changed
    /// application.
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

    /// Reports whether one exact case may occur in one exact enum type.
    ///
    /// The case keeps its source identity while `enumeration_type` selects the
    /// payload substitution. A mismatched, poisoned, or currently unprojectable
    /// request remains conservatively possible.
    pub(crate) fn enum_case_may_be_inhabited(
        &self,
        enumeration_type: CheckedTypeTerm,
        case: EnumCaseID,
    ) -> bool {
        self.enum_case_payload_operands(enumeration_type, case)
            .is_none_or(|payload| {
                payload.iter().all(|slot| match slot {
                    InhabitationOperand::Type(slot) => self.type_may_be_inhabited(*slot),
                    InhabitationOperand::ConservativePossibility => true,
                })
            })
    }

    /// Closes every dependency before fixed-point evaluation begins.
    ///
    /// The explicit worklist avoids tying source nesting depth to the Rust
    /// stack. Inserting each direct rule before its dependencies are processed
    /// breaks exact recursive cycles, and every reachable node is collected at
    /// most once even when many fields share it. A path-sensitive nominal
    /// ledger detects application-changing recursion; the repeated equation
    /// node is then shared as one conservative leaf. Distinct tuple elements
    /// and enum payload alternatives retain their own exact equations.
    fn collect_reachable_rules(
        &self,
        checked_type: CheckedTypeTerm,
        rules: &mut HashMap<CheckedTypeTerm, InhabitationRule>,
    ) {
        let mut pending = vec![(checked_type, Vec::new())];
        while let Some((checked_type, mut enum_expansion_path)) = pending.pop() {
            if rules.contains_key(&checked_type)
                || self.completed.borrow().contains_key(&checked_type)
            {
                continue;
            }

            if let Some(TypeData::Enum(application)) = self.types.data(checked_type.type_id()) {
                let changes_a_repeated_application =
                    enum_expansion_path
                        .iter()
                        .any(|(ancestor_enum, ancestor_type)| {
                            *ancestor_enum == application.enum_id()
                                && *ancestor_type != checked_type
                        });
                if changes_a_repeated_application {
                    rules.insert(checked_type, InhabitationRule::ConservativePossibility);
                    continue;
                }
                enum_expansion_path.push((application.enum_id(), checked_type));
            }

            let rule = self.rule_for_type(checked_type);
            pending.extend(
                rule.dependencies()
                    .into_iter()
                    .map(|dependency| (dependency, enum_expansion_path.clone())),
            );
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
            Some(TypeData::Array(array)) => {
                let array = self
                    .types
                    .array_type(array)
                    .expect("a checked array type belongs to this semantic owner");
                let concrete_count = match array.count() {
                    crate::CompileTimeNormalForm::Concrete(value) => {
                        value.as_signed_integer().map(|(_, _, value)| value)
                    }
                    crate::CompileTimeNormalForm::Neutral(_)
                    | crate::CompileTimeNormalForm::Poisoned { .. } => None,
                };
                match concrete_count {
                    Some(0) => InhabitationRule::Product(Box::new([])),
                    Some(_) => InhabitationRule::Product(Box::new([array.element()])),
                    None => InhabitationRule::ConservativePossibility,
                }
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
            Some(TypeData::Enum(enumeration)) => self
                .enum_signature(enumeration.enum_id())
                .and_then(|signature| {
                    signature
                        .cases()
                        .iter()
                        .map(|case| self.enum_case_payload_operands(checked_type, case.case()))
                        .collect::<Option<Box<[_]>>>()
                })
                .map_or(InhabitationRule::ConservativePossibility, |cases| {
                    InhabitationRule::Sum(cases)
                }),
            // Every currently admitted built-in data type, authenticated Core
            // scalar, function type, and authenticated target carrier has
            // potential values. Meta-level or poisoned forms do not occur as
            // healthy payload types; treating them conservatively here prevents
            // recovery from deleting cases.
            Some(
                TypeData::Error
                | TypeData::Builtin(_)
                | TypeData::CoreByte
                | TypeData::CoreString
                | TypeData::Universe(_)
                | TypeData::ProtocolProposition(_)
                | TypeData::Function(_)
                | TypeData::TargetCarrier(_)
                | TypeData::TargetPointer(_)
                | TypeData::ForeignByteRegion(_)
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

    /// Derives one case product under the exact selected enum application.
    ///
    /// A direct source type uses its checked signature unchanged. A distinct
    /// application requires the optional normalization authority; absence or
    /// an unsupported normalized child becomes one conservative operand. The
    /// uncertainty cannot mask a different payload slot that is provably
    /// impossible, because product inhabitation examines every operand.
    fn enum_case_payload_operands(
        &self,
        checked_type: CheckedTypeTerm,
        case: EnumCaseID,
    ) -> Option<Box<[InhabitationOperand]>> {
        let Some(TypeData::Enum(application)) = self.types.data(checked_type.type_id()) else {
            return None;
        };
        if application.enum_id() != case.owner() {
            return None;
        }
        let signature = self.enum_signature(case.owner())?;
        let payload = signature.payload_for_case(case)?;
        if signature.checked_type() == checked_type {
            return Some(
                payload
                    .iter()
                    .map(|slot| InhabitationOperand::Type(slot.checked_type()))
                    .collect(),
            );
        }

        let Some(normalizer) = self.normalizer.as_ref() else {
            return Some(
                (0..payload.len())
                    .map(|_| InhabitationOperand::ConservativePossibility)
                    .collect(),
            );
        };
        let Ok(environment) = normalizer.environment_for(application.declaration().substitutions())
        else {
            return Some(
                (0..payload.len())
                    .map(|_| InhabitationOperand::ConservativePossibility)
                    .collect(),
            );
        };
        Some(
            payload
                .iter()
                .map(|slot| {
                    normalizer
                        .normalize_checked_type(slot.checked_type(), &environment)
                        .map_or(
                            InhabitationOperand::ConservativePossibility,
                            InhabitationOperand::Type,
                        )
                })
                .collect(),
        )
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

/// One payload component in an application-derived productivity equation.
#[derive(Clone)]
enum InhabitationOperand {
    /// One canonical checked type participates in the shared fixed point.
    Type(CheckedTypeTerm),
    /// Projection could not disprove a value for this one component.
    ConservativePossibility,
}

/// One monotone equation in the finite-construction fixed point.
#[derive(Clone)]
enum InhabitationRule {
    /// A concrete base value exists, or uncertainty prevents disproving one.
    ConservativePossibility,
    /// Every ordered component must remain potentially inhabited.
    Product(Box<[CheckedTypeTerm]>),
    /// At least one complete ordered alternative must remain possible.
    Sum(Box<[Box<[InhabitationOperand]>]>),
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
                .filter_map(|operand| match operand {
                    InhabitationOperand::Type(checked_type) => Some(*checked_type),
                    InhabitationOperand::ConservativePossibility => None,
                })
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
                alternative.iter().all(|element| match element {
                    InhabitationOperand::Type(element) => potentially_inhabited.contains(element),
                    InhabitationOperand::ConservativePossibility => true,
                })
            }),
        }
    }
}
