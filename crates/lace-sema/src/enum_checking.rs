//! Exact checked declaration and type associations for nominal enums.
//!
//! [`crate::EnumStore`] owns declaration-independent enum and case identity.
//! Consumers that lower a checked enum also need the exact declaration
//! selection and canonical type term authenticated by semantic checking.
//! [`EnumSignature`] joins those facts with the checked label/type contract for
//! every payload slot without teaching the enum store about declaration graphs,
//! type interning, or construction shape.
//!
//! The signature is a memoized semantic fact rather than data embedded in an
//! [`crate::EnumDefinition`]. A generic enum therefore keeps one rigid source
//! template and derives applied payload views under exact substitutions,
//! following the struct-signature model without redefining nominal case
//! storage or asking consumers to recheck source annotations. Matching and
//! inhabitation consume that derived application view; runtime lowering remains
//! an explicit later boundary.

use std::collections::{hash_map::Entry, HashMap};

use lace_diagnostics::{format_diagnostic_display, Diagnostic, Label, Severity};
use lace_source::Span;

use crate::{
    nominal_instantiation::{
        AppliedNominalInstantiationError, AppliedNominalInstantiationInvariant,
    },
    semantic_database,
    solver::ActiveInferenceRoot,
    specialization, CheckedTypeTerm, CompileTimeNormalizer, ConformanceEvidence, DeclContentKind,
    DeclRef, EnumCaseID, EnumCasePayloadSlotID, EnumDefinition, EnumID, EnumStore,
    InferenceRootBoundary, SemanticChecker, SemanticFact, SemanticQuery, SpecializationArgument,
    TypeData, TypeStore,
};

/// Checked meaning of one ordered enum-case payload slot.
///
/// A slot is not a field and cannot be projected from the resulting enum. Its
/// identity exists so construction HIR can retain the exact declaration
/// position that supplied an external label and expected type.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EnumCasePayloadSlot {
    id: EnumCasePayloadSlotID,
    external_label: Option<String>,
    declaration_evidence_span: Span,
    type_expression_span: Span,
    checked_type: CheckedTypeTerm,
}

impl EnumCasePayloadSlot {
    fn new(
        id: EnumCasePayloadSlotID,
        external_label: Option<String>,
        declaration_evidence_span: Span,
        type_expression_span: Span,
        checked_type: CheckedTypeTerm,
    ) -> Self {
        Self {
            id,
            external_label,
            declaration_evidence_span,
            type_expression_span,
            checked_type,
        }
    }

    /// Returns the owner-qualified declaration position.
    pub fn id(&self) -> EnumCasePayloadSlotID {
        self.id
    }

    /// Returns the exact external construction label, when present.
    pub fn external_label(&self) -> Option<&str> {
        self.external_label.as_deref()
    }

    /// Returns the source evidence identifying this required slot.
    pub fn declaration_evidence_span(&self) -> Span {
        self.declaration_evidence_span
    }

    /// Returns the type-expression source extent used for contextual checking.
    pub fn type_expression_span(&self) -> Span {
        self.type_expression_span
    }

    /// Returns the checked data type required by this slot.
    pub fn checked_type(&self) -> CheckedTypeTerm {
        self.checked_type
    }
}

/// Checked ordered payload contract for one exact enum case.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EnumCaseSignature {
    case: EnumCaseID,
    payload: Box<[EnumCasePayloadSlot]>,
}

impl EnumCaseSignature {
    /// Returns the owner-qualified case construction operation.
    pub fn case(&self) -> EnumCaseID {
        self.case
    }

    /// Returns payload slots in declaration and evaluation order.
    pub fn payload(&self) -> &[EnumCasePayloadSlot] {
        &self.payload
    }
}

/// Checked declaration and canonical type meaning for one nominal enum.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EnumSignature {
    enumeration: EnumID,
    declaration: DeclRef,
    checked_type: CheckedTypeTerm,
    cases: Box<[EnumCaseSignature]>,
}

impl EnumSignature {
    pub(crate) fn new(
        enums: &EnumStore,
        types: &TypeStore,
        definition: &EnumDefinition,
        declaration: DeclRef,
        checked_type: CheckedTypeTerm,
        cases: Vec<EnumCaseSignature>,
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
        assert_eq!(
            cases.len(),
            definition.cases().len(),
            "an enum signature covers the complete flattened case sequence",
        );
        for (expected_case, checked_case) in definition.cases().iter().zip(&cases) {
            assert_eq!(
                checked_case.case,
                expected_case.id(),
                "checked enum cases retain store-owned declaration order",
            );
            for (ordinal, slot) in checked_case.payload.iter().enumerate() {
                assert_eq!(
                    (slot.id.case(), slot.id.ordinal()),
                    (checked_case.case, ordinal),
                    "checked payload slots retain exact case-local order",
                );
                assert!(
                    slot.id.belongs_to(enums.program()),
                    "checked payload slots belong to the enum store's program",
                );
            }
        }
        Self {
            enumeration,
            declaration,
            checked_type,
            cases: cases.into_boxed_slice(),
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

    /// Returns checked cases in the enum's flattened declaration order.
    pub fn cases(&self) -> &[EnumCaseSignature] {
        &self.cases
    }

    /// Returns the payload contract only when `case` belongs to this enum.
    pub fn payload_for_case(&self, case: EnumCaseID) -> Option<&[EnumCasePayloadSlot]> {
        if case.owner() != self.enumeration {
            return None;
        }
        self.cases
            .get(case.ordinal())
            .filter(|signature| signature.case == case)
            .map(EnumCaseSignature::payload)
    }

    pub(crate) fn contains_error(&self) -> bool {
        self.checked_type.contains_error()
            || self
                .cases
                .iter()
                .flat_map(EnumCaseSignature::payload)
                .any(|slot| slot.checked_type.contains_error())
    }
}

impl SemanticChecker<'_> {
    /// Demands the exact declaration/type/payload contract for one indexed enum.
    pub(super) fn query_enum_signature(
        &mut self,
        parent_root: Option<&ActiveInferenceRoot>,
        enumeration: EnumID,
    ) -> EnumSignature {
        let query = SemanticQuery::EnumSignature(enumeration);
        let query_span = self.declaration_query_span(query);
        match self.semantic_database.begin(query) {
            semantic_database::SemanticQueryEvaluation::Cached(fact) => {
                let SemanticFact::EnumSignature(signature) = *fact else {
                    panic!("an enum-signature query must cache an enum signature");
                };
                signature
            }
            semantic_database::SemanticQueryEvaluation::Start => {
                let root = self
                    .solver
                    .begin_inference_root(
                        &self.types,
                        parent_root,
                        InferenceRootBoundary::Declaration(
                            query_span.expect("an enum signature retains its declaration span"),
                        ),
                    )
                    .expect("a cold enum-signature query begins one inference root");
                let signature = self.compute_enum_signature(&root, enumeration);
                let signature = self.finish_declaration_inference(root, query_span, signature);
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

    /// Resolves all payload annotations while retaining independent failures.
    fn compute_enum_signature(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        enumeration: EnumID,
    ) -> EnumSignature {
        let indexed = self
            .indexed_enums
            .iter()
            .find(|indexed| indexed.enumeration == enumeration)
            .cloned()
            .expect("an enum-signature query targets indexed enum syntax");
        let definition = self
            .enums
            .definition(enumeration)
            .expect("signature checking requires a structurally complete enum definition")
            .clone();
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
        let (declaration, checked_type, generic_parameters) = if let Some(generic_content) =
            indexed.generic_content
        {
            let generic = self.declarations.reference_to_content(generic_content);
            let generic_signature = self.query_generic_signature(Some(inference_root), generic);
            if generic_signature.contains_error() {
                (
                    generic_signature.inner_declaration(),
                    self.types.error(),
                    generic_signature.parameters().to_vec(),
                )
            } else {
                let arguments = generic_signature
                    .parameters()
                    .iter()
                    .map(|parameter| SpecializationArgument::CompileTime(parameter.term()))
                    .collect::<Vec<_>>();
                let evidence = generic_signature
                    .requirements()
                    .iter()
                    .map(|requirement| ConformanceEvidence::Abstract(requirement.reference()))
                    .collect::<Vec<_>>()
                    .into_boxed_slice();
                let prepared = specialization::prepare_generic_specialization_with_signature(
                    self.specialization_context(),
                    generic,
                    &generic_signature,
                    arguments,
                )
                .expect("a generic enum's rigid parameters satisfy its telescope")
                .with_evidence(self.specialization_context(), evidence)
                .expect("abstract requirements prove the enum's rigid application");
                let declaration = prepared
                    .commit(&mut self.declarations)
                    .expect("a rigid generic enum application remains committable");
                let selection = self
                    .declarations
                    .select_enum_type(enumeration, declaration)
                    .expect("the rigid frame selects this enum's exact inner content");
                let canonical_name =
                    self.type_presentation
                        .enum_name(&self.types, &self.declarations, &selection);
                let checked_type = self.types.intern_enum_type(
                    selection,
                    canonical_name,
                    &mut self.compile_time_terms,
                );
                (
                    declaration,
                    checked_type,
                    generic_signature.parameters().to_vec(),
                )
            }
        } else {
            let declaration = self.declarations.reference_to_content(indexed.content);
            let checked_type = self
                .types
                .enum_type_for_declaration(enumeration, declaration)
                .expect("an indexed non-generic enum retains its canonical type");
            (declaration, checked_type, Vec::new())
        };

        let mut cases = Vec::with_capacity(indexed.cases.len());
        for (case_ordinal, indexed_case) in indexed.cases.iter().enumerate() {
            assert_eq!(
                (indexed_case.id.owner(), indexed_case.id.ordinal()),
                (enumeration, case_ordinal),
                "checker-local case syntax retains store-owned flattened order",
            );
            let syntax_slots = indexed_case
                .syntax
                .payload()
                .map_or(&[][..], |payload| payload.slots());
            let mut payload = Vec::with_capacity(syntax_slots.len());
            let mut first_label_spans = HashMap::new();
            for (ordinal, syntax_slot) in syntax_slots.iter().enumerate() {
                let expression = syntax_slot.type_expression();
                if let Some(label) = syntax_slot.external_label() {
                    match first_label_spans.entry(label.text().to_owned()) {
                        Entry::Vacant(entry) => {
                            entry.insert(label.span());
                        }
                        Entry::Occupied(first) => {
                            self.emit_inference_diagnostic(
                                inference_root,
                                Diagnostic::new(
                                    Severity::Error,
                                    format!("duplicate enum payload label `{}`", label.text()),
                                    Label::new(
                                        label.span(),
                                        "this construction label is already used by the same case",
                                    ),
                                )
                                .with_secondary_label(Label::new(
                                    *first.get(),
                                    "first declared here",
                                )),
                            );
                        }
                    }
                }
                let mut checked_slot_type = self.resolve_rigid_type_expression(
                    inference_root,
                    expression,
                    indexed.signature_scope,
                    &generic_parameters,
                );
                if !checked_slot_type.contains_error()
                    && !self.types.is_data_type(checked_slot_type)
                {
                    let written_type =
                        format_diagnostic_display(&self.types.display(checked_slot_type));
                    self.emit_inference_diagnostic(
                        inference_root,
                        Diagnostic::new(
                            Severity::Error,
                            "enum payload annotation must denote a data type",
                            Label::new(
                                expression.span(),
                                format!("`{written_type}` is not a data type"),
                            ),
                        ),
                    );
                    checked_slot_type = self.types.error();
                }
                let external_label = syntax_slot
                    .external_label()
                    .map(|label| label.text().to_owned());
                let declaration_evidence_span = syntax_slot
                    .external_label()
                    .map_or_else(|| expression.span(), |label| label.span());
                payload.push(EnumCasePayloadSlot::new(
                    EnumCasePayloadSlotID::new(indexed_case.id, ordinal),
                    external_label,
                    declaration_evidence_span,
                    expression.span(),
                    checked_slot_type,
                ));
            }
            cases.push(EnumCaseSignature {
                case: indexed_case.id,
                payload: payload.into_boxed_slice(),
            });
        }
        EnumSignature::new(
            &self.enums,
            &self.types,
            &definition,
            declaration,
            checked_type,
            cases,
        )
    }

    /// Derives one applied payload view from the rigid source signature.
    ///
    /// The semantic database owns only the template. This operation substitutes
    /// the selected declaration environment through payload types while
    /// preserving every source case and slot identity, label, and span.
    pub(super) fn instantiate_enum_signature(
        &mut self,
        parent_root: Option<&ActiveInferenceRoot>,
        checked_type: CheckedTypeTerm,
    ) -> Result<EnumSignature, AppliedNominalInstantiationError> {
        let Some(TypeData::Enum(application)) = self.types.data(checked_type.type_id()) else {
            return Err(AppliedNominalInstantiationError::invariant(
                AppliedNominalInstantiationInvariant::ExpectedEnumType { checked_type },
            ));
        };
        let template = self.query_enum_signature(parent_root, application.enum_id());
        if template.checked_type() == checked_type {
            return Ok(template);
        }

        let environment = CompileTimeNormalizer::new(
            &self.types,
            &self.declarations,
            &self.protocols,
            &self.semantic_database,
            &self.compile_time_terms,
        )
        .environment_for(application.declaration().substitutions())
        .map_err(|source| {
            AppliedNominalInstantiationError::invariant(
                AppliedNominalInstantiationInvariant::NormalizationEnvironment { source },
            )
        })?;
        let mut cases = Vec::with_capacity(template.cases().len());
        for case in template.cases() {
            let mut payload = Vec::with_capacity(case.payload().len());
            for slot in case.payload() {
                payload.push(EnumCasePayloadSlot::new(
                    slot.id(),
                    slot.external_label().map(str::to_owned),
                    slot.declaration_evidence_span(),
                    slot.type_expression_span(),
                    self.instantiate_checked_type(parent_root, slot.checked_type(), &environment)?,
                ));
            }
            cases.push(EnumCaseSignature {
                case: case.case(),
                payload: payload.into_boxed_slice(),
            });
        }
        let definition = self
            .enums
            .definition(application.enum_id())
            .expect("an applied enum retains its source definition")
            .clone();
        Ok(EnumSignature::new(
            &self.enums,
            &self.types,
            &definition,
            application.declaration(),
            checked_type,
            cases,
        ))
    }
}
