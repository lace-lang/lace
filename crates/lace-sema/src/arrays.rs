//! Checked meaning for fixed-array values and their structural count.
//!
//! Array syntax has two elaboration modes. An expected `Array<N, T>` fixes both
//! cardinality and element contract: the written initializer count must equal
//! `N`, and every element is checked against `T` in source order. Without an
//! expected type, a nonempty literal synthesizes every child independently and
//! admits the result only when all children have one canonical data type. This
//! avoids making the first element silently dictate conversions for its peers.
//! Empty literals retain their existing element-type question until context
//! supplies `T`.
//!
//! HIR keeps the ordered checked children and compact authenticated Array type.
//! It neither expands the type into `N` fields nor selects storage layout.
//! Likewise, `.count` retains its evaluated base together with the normalized
//! compile-time count; later lowering can produce the `Int` result without
//! erasing side effects in an expression such as `make_array().count`.

use lace_diagnostics::{format_diagnostic_display, Diagnostic, Label, Severity};
use lace_source::Span;
use lace_syntax::{ArrayLiteralExpressionSyntax, MemberAccessExpressionSyntax};

use super::{
    elaboration::{
        CheckedExpressionDraft, CoercionPreparation, DeferredExpression, PrecheckedExpression,
        PreparedCoercion,
    },
    solver::{
        ActiveInferenceRoot, GroundCandidateInferenceWorld, InferenceConstraintOutcome,
        InferenceOrigin, InferenceTerm,
    },
    CheckedTypeTerm, CompileTimeNormalForm, FunctionBodyEnvironment, HIRErrorExpression,
    HIRExpression, HIRPlace, ProviderVisibilityContext, SemanticChecker, TypeStore,
};

/// One checked fixed-array value.
///
/// The vector is the semantic evaluation sequence, not a physical field list.
/// Its length agrees with the concrete count in `checked_type`, and every child
/// has the exact canonical element type after contextual conversions.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRArrayExpression {
    span: Span,
    elements: Vec<HIRExpression>,
    checked_type: CheckedTypeTerm,
}

/// Completion state shared by contextual and context-free child checking.
enum CheckedArrayChildren {
    /// Every written child has durable checked HIR in source order.
    Ready(Vec<HIRExpression>),
    /// At least one child still belongs to the active inference root.
    Unresolved,
}

/// Result of offering a written `count` member to structural Array semantics.
pub(super) enum ArrayCountMemberResolution {
    /// Array semantics claimed the member or owned failed base synthesis.
    Claimed(PrecheckedExpression),
    /// The checked non-Array base must continue to nominal member lookup.
    ContinueNominal(PrecheckedExpression),
}

impl HIRArrayExpression {
    /// Forms one array after cardinality and every initializer are checked.
    pub(super) fn new(
        types: &TypeStore,
        span: Span,
        elements: Vec<HIRExpression>,
        checked_type: CheckedTypeTerm,
    ) -> Self {
        let array = types
            .array_type_data(checked_type)
            .expect("a checked array expression has an authenticated Array type");
        let count = concrete_array_count(types, array.count())
            .expect("a source array literal always has a concrete element count");
        assert_eq!(
            count,
            elements.len(),
            "the checked Array count equals the written initializer count",
        );
        assert!(
            elements
                .iter()
                .all(|element| element.checked_type() == array.element()),
            "every checked array initializer has the canonical element type",
        );

        Self {
            span,
            elements,
            checked_type,
        }
    }

    /// Returns the complete source extent of the literal.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns checked initializers in exact evaluation order.
    pub fn elements(&self) -> &[HIRExpression] {
        &self.elements
    }

    /// Returns the compact canonical fixed-array type.
    pub fn checked_type(&self) -> CheckedTypeTerm {
        self.checked_type
    }
}

/// The evaluated base retained by an Array count projection.
///
/// A value expression must execute before its count is produced. A place,
/// however, need only be designated: obtaining type-level cardinality never
/// reads, copies, or moves the aggregate stored there.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HIRArrayCountBase {
    /// One value-producing expression evaluated for its ordinary effects.
    Value(Box<HIRExpression>),
    /// One storage designation retained without loading its stored value.
    Place(HIRPlace),
}

impl HIRArrayCountBase {
    /// Returns the source extent that designates or produces the Array.
    pub fn span(&self) -> Span {
        match self {
            Self::Value(expression) => expression.span(),
            Self::Place(place) => place.span(),
        }
    }

    /// Returns the exact authenticated Array type of this base.
    pub fn checked_type(&self) -> CheckedTypeTerm {
        match self {
            Self::Value(expression) => expression.checked_type(),
            Self::Place(place) => place.stored_type(),
        }
    }

    /// Returns the retained value expression, when evaluation produces a value.
    pub fn as_value(&self) -> Option<&HIRExpression> {
        match self {
            Self::Value(expression) => Some(expression),
            Self::Place(_) => None,
        }
    }

    /// Returns the retained place, when no aggregate read is required.
    pub fn as_place(&self) -> Option<&HIRPlace> {
        match self {
            Self::Value(_) => None,
            Self::Place(place) => Some(place),
        }
    }

    /// Reports recovery nested beneath a value-producing base.
    pub(super) fn contains_error(&self) -> bool {
        match self {
            Self::Value(expression) => expression.contains_error(),
            Self::Place(_) => false,
        }
    }
}

/// Structural projection of an Array base's compile-time count as runtime Int.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRArrayCountExpression {
    span: Span,
    member_span: Span,
    base: HIRArrayCountBase,
    count: CompileTimeNormalForm,
    checked_type: CheckedTypeTerm,
}

impl HIRArrayCountExpression {
    /// Forms count projection from a value-producing base.
    pub(super) fn from_value(
        types: &TypeStore,
        span: Span,
        member_span: Span,
        base: HIRExpression,
    ) -> HIRArrayCountExpression {
        Self::new(
            types,
            span,
            member_span,
            HIRArrayCountBase::Value(Box::new(base)),
        )
    }

    /// Forms count projection from a place without introducing a read.
    pub(super) fn from_place(
        types: &TypeStore,
        span: Span,
        member_span: Span,
        base: HIRPlace,
    ) -> HIRArrayCountExpression {
        Self::new(types, span, member_span, HIRArrayCountBase::Place(base))
    }

    /// Validates the shared source and type invariants of either base form.
    fn new(
        types: &TypeStore,
        span: Span,
        member_span: Span,
        base: HIRArrayCountBase,
    ) -> HIRArrayCountExpression {
        let array = types
            .array_type_data(base.checked_type())
            .expect("a checked count projection has an Array base");
        assert_eq!(
            span.source_id(),
            member_span.source_id(),
            "an Array count projection and its member belong to one source",
        );
        assert!(
            span.start() <= member_span.start() && span.end() >= member_span.end(),
            "an Array count projection covers its written member",
        );
        Self {
            span,
            member_span,
            base,
            count: array.count().clone(),
            checked_type: types.int(),
        }
    }

    /// Returns the complete source extent of `base.count`.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the exact source extent of the written `count` identifier.
    pub fn member_span(&self) -> Span {
        self.member_span
    }

    /// Returns the base evaluated or designated before count is produced.
    pub fn base(&self) -> &HIRArrayCountBase {
        &self.base
    }

    /// Returns the normalized count retained by the Array type.
    pub fn count(&self) -> &CompileTimeNormalForm {
        &self.count
    }

    /// Returns Lace's target-selected `Int` type.
    pub fn checked_type(&self) -> CheckedTypeTerm {
        self.checked_type
    }
}

impl<'syntax> SemanticChecker<'syntax> {
    /// Claims a named `count` projection only when its base is an Array.
    ///
    /// The named-member dispatcher calls this before nominal field lookup.
    /// `ContinueNominal(base)` means the already-checked base still belongs to
    /// the nominal tier. `Claimed(result)` means Array semantics owns the
    /// member, or base synthesis already failed and owns recovery.
    pub(super) fn precheck_array_count_member(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &MemberAccessExpressionSyntax,
        base: PrecheckedExpression,
    ) -> ArrayCountMemberResolution {
        debug_assert_eq!(expression.member().text(), "count");

        match base {
            PrecheckedExpression::Place(place) => {
                if self.types.array_type_data(place.stored_type()).is_none() {
                    return ArrayCountMemberResolution::ContinueNominal(
                        PrecheckedExpression::Place(place),
                    );
                }
                ArrayCountMemberResolution::Claimed(PrecheckedExpression::Checked(
                    HIRExpression::ArrayCount(Box::new(HIRArrayCountExpression::from_place(
                        &self.types,
                        expression.span(),
                        expression.member().span(),
                        place,
                    ))),
                ))
            }
            value => {
                // Named projection supplies no expected type. Synthesis
                // resolves literals and deferred calls exactly once before
                // either the structural or nominal tier inspects the result.
                let value = self.synthesize_expression(inference_root, value);
                let Some(base) = value.known_expression() else {
                    return ArrayCountMemberResolution::Claimed(PrecheckedExpression::Checked(
                        HIRExpression::Error(HIRErrorExpression::new(
                            expression.span(),
                            self.types.error(),
                        )),
                    ));
                };
                if base.contains_error() {
                    return ArrayCountMemberResolution::Claimed(PrecheckedExpression::Checked(
                        HIRExpression::Error(HIRErrorExpression::new(
                            expression.span(),
                            self.types.error(),
                        )),
                    ));
                }
                if self.types.array_type_data(base.checked_type()).is_none() {
                    return ArrayCountMemberResolution::ContinueNominal(
                        PrecheckedExpression::Checked(
                            value.into_subexpression(self, inference_root),
                        ),
                    );
                }
                let base = value.into_subexpression(self, inference_root);
                ArrayCountMemberResolution::Claimed(PrecheckedExpression::Checked(
                    HIRExpression::ArrayCount(Box::new(HIRArrayCountExpression::from_value(
                        &self.types,
                        expression.span(),
                        expression.member().span(),
                        base,
                    ))),
                ))
            }
        }
    }

    /// Prechecks every literal child without prematurely selecting its type.
    pub(super) fn precheck_array_literal(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &ArrayLiteralExpressionSyntax,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> PrecheckedExpression {
        let elements = expression
            .elements()
            .iter()
            .map(|element| self.precheck_expression(inference_root, element, environment))
            .collect();
        let element_type_question = expression.elements().is_empty().then(|| {
            let classifier = self
                .solver
                .import_checked_type(&self.types, inference_root, self.types.type_classifier())
                .expect("the Type classifier belongs to this semantic program");
            self.solver
                .introduce_existential(
                    inference_root,
                    classifier,
                    super::solver::SolutionPreference::Least,
                    InferenceOrigin::empty_array_element(expression.span()),
                )
                .expect("an empty-array element question belongs to the active statement")
        });

        PrecheckedExpression::Deferred(DeferredExpression::Array {
            span: expression.span(),
            elements,
            element_type_question,
        })
    }

    /// Synthesizes a context-free nonempty array with one exact element type.
    pub(super) fn synthesize_array_expression(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        span: Span,
        elements: Vec<PrecheckedExpression>,
        element_type_question: Option<InferenceTerm>,
    ) -> CheckedExpressionDraft {
        let owner = self
            .solver
            .draft_owner(inference_root)
            .expect("array synthesis occurs inside the active inference root");
        if let Some(element_type_question) = element_type_question {
            debug_assert!(elements.is_empty());
            return CheckedExpressionDraft::UnresolvedArray {
                owner,
                span,
                element_type_question: Some(element_type_question),
            };
        }
        debug_assert!(!elements.is_empty());

        let CheckedArrayChildren::Ready(checked_elements) =
            self.synthesize_array_children(inference_root, elements)
        else {
            return CheckedExpressionDraft::UnresolvedArray {
                owner,
                span,
                element_type_question: None,
            };
        };
        let Some(element_type) =
            self.validate_inferred_array_elements(inference_root, &checked_elements)
        else {
            return CheckedExpressionDraft::durable(
                owner,
                HIRExpression::Error(HIRErrorExpression::new(span, self.types.error())),
            );
        };

        let Some(checked_type) = self.form_literal_array_type(
            inference_root,
            span,
            checked_elements.len(),
            element_type,
        ) else {
            return CheckedExpressionDraft::durable(
                owner,
                HIRExpression::Error(HIRErrorExpression::new(span, self.types.error())),
            );
        };
        CheckedExpressionDraft::durable(
            owner,
            self.publish_array_expression(span, checked_elements, checked_type),
        )
    }

    /// Checks a literal against one required destination type.
    ///
    /// An Array destination supplies contextual cardinality and element types.
    /// Every other destination receives the independently synthesized nonempty
    /// Array through the language's ordinary conversion policy. Empty literals
    /// cannot take that path because they have no context-free element type.
    pub(super) fn coerce_array_expression(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        span: Span,
        elements: Vec<PrecheckedExpression>,
        element_type_question: Option<InferenceTerm>,
        expected_type: CheckedTypeTerm,
        visibility: ProviderVisibilityContext,
    ) -> CheckedExpressionDraft {
        let Some(expected_array) = self.types.array_type_data(expected_type) else {
            if elements.is_empty() {
                return self.diagnose_failed_coercion(
                    inference_root,
                    PrecheckedExpression::Deferred(DeferredExpression::Array {
                        span,
                        elements,
                        element_type_question,
                    }),
                    expected_type,
                    None,
                );
            }
            let synthesized = self.synthesize_array_expression(
                inference_root,
                span,
                elements,
                element_type_question,
            );
            let Some(_) = synthesized.known_expression() else {
                return synthesized;
            };
            return self.coerce_expression(
                inference_root,
                PrecheckedExpression::Checked(synthesized.into_subexpression(self, inference_root)),
                expected_type,
                visibility,
            );
        };

        if !self.literal_count_matches(inference_root, span, elements.len(), expected_array.count())
        {
            self.recover_array_questions(inference_root, &elements, element_type_question);
            let owner = self
                .solver
                .draft_owner(inference_root)
                .expect("array count recovery belongs to the active inference root");
            return CheckedExpressionDraft::durable(
                owner,
                HIRExpression::Error(HIRErrorExpression::new(span, expected_type)),
            );
        }
        if let Some(question) = element_type_question {
            self.constrain_empty_array_element(
                inference_root,
                span,
                question,
                expected_array.element(),
            );
        }

        let owner = self
            .solver
            .draft_owner(inference_root)
            .expect("array coercion occurs inside the active inference root");
        let CheckedArrayChildren::Ready(checked_elements) = self.coerce_array_children(
            inference_root,
            elements,
            expected_array.element(),
            visibility,
        ) else {
            return CheckedExpressionDraft::UnresolvedArray {
                owner,
                span,
                element_type_question: None,
            };
        };
        CheckedExpressionDraft::durable(
            owner,
            self.publish_array_expression(span, checked_elements, expected_type),
        )
    }

    /// Synthesizes all children without letting one provide context to another.
    fn synthesize_array_children(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        elements: Vec<PrecheckedExpression>,
    ) -> CheckedArrayChildren {
        let mut unresolved = false;
        let mut checked_elements = Vec::with_capacity(elements.len());
        for element in elements {
            let checked = self.synthesize_expression(inference_root, element);
            if checked.known_expression().is_none() {
                unresolved = true;
                continue;
            }
            checked_elements.push(checked.into_subexpression(self, inference_root));
        }
        if unresolved {
            CheckedArrayChildren::Unresolved
        } else {
            CheckedArrayChildren::Ready(checked_elements)
        }
    }

    /// Checks all children against the one contextual Array element contract.
    fn coerce_array_children(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        elements: Vec<PrecheckedExpression>,
        expected_element: CheckedTypeTerm,
        visibility: ProviderVisibilityContext,
    ) -> CheckedArrayChildren {
        let mut unresolved = false;
        let mut checked_elements = Vec::with_capacity(elements.len());
        for element in elements {
            let checked =
                self.coerce_expression(inference_root, element, expected_element, visibility);
            if checked.known_expression().is_none() {
                unresolved = true;
                continue;
            }
            checked_elements.push(checked.into_subexpression(self, inference_root));
        }
        if unresolved {
            CheckedArrayChildren::Unresolved
        } else {
            CheckedArrayChildren::Ready(checked_elements)
        }
    }

    /// Validates the exact homogeneous data contract of inferred elements.
    fn validate_inferred_array_elements(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        checked_elements: &[HIRExpression],
    ) -> Option<CheckedTypeTerm> {
        let first = checked_elements
            .first()
            .expect("the empty literal returns before inferred child validation");
        if checked_elements.iter().any(HIRExpression::contains_error) {
            return None;
        }

        let element_type = first.checked_type();
        if !self.types.is_data_type(element_type) {
            let name = format_diagnostic_display(&self.types.display(element_type));
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "array literals require data-valued elements",
                    Label::new(
                        first.span(),
                        format!("this element denotes non-data type `{name}`"),
                    ),
                ),
            );
            return None;
        }
        let Some((ordinal, different)) = checked_elements
            .iter()
            .enumerate()
            .skip(1)
            .find(|(_, element)| element.checked_type() != element_type)
        else {
            return Some(element_type);
        };

        let first_name = format_diagnostic_display(&self.types.display(element_type));
        let different_name =
            format_diagnostic_display(&self.types.display(different.checked_type()));
        self.emit_inference_diagnostic(
            inference_root,
            Diagnostic::new(
                Severity::Error,
                "cannot infer one element type for this array literal",
                Label::new(
                    different.span(),
                    format!(
                        "element {} synthesizes as `{different_name}`, not `{first_name}`",
                        ordinal + 1
                    ),
                ),
            )
            .with_secondary_label(Label::new(
                first.span(),
                format!("the first element independently synthesizes as `{first_name}`"),
            ))
            .with_note(
                "add an Array type annotation to select one element type and its contextual conversions",
            ),
        );
        None
    }

    /// Probes one contextual array shape without mutating candidate or parent state.
    pub(super) fn prepare_candidate_array_coercion(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        candidate: &GroundCandidateInferenceWorld,
        elements: &[PrecheckedExpression],
        expected_type: CheckedTypeTerm,
        visibility: ProviderVisibilityContext,
    ) -> Result<CoercionPreparation, super::solver::SolverError> {
        let Some(expected_array) = self.types.array_type_data(expected_type) else {
            // A nonempty literal can synthesize an Array and then use ordinary
            // conversion. Candidate-local structural synthesis is not yet
            // available, so later implementation owns this honest indeterminate result rather
            // than silently refuting a potentially viable candidate.
            return Ok(if elements.is_empty() {
                CoercionPreparation::Refuted
            } else {
                CoercionPreparation::Indeterminate
            });
        };
        if concrete_array_count(&self.types, expected_array.count()) != Some(elements.len()) {
            return Ok(CoercionPreparation::Refuted);
        }

        let mut plans = Vec::with_capacity(elements.len());
        for element in elements {
            match self.prepare_candidate_coercion(
                inference_root,
                candidate,
                element,
                expected_array.element(),
                visibility,
            )? {
                CoercionPreparation::Ready(plan) => plans.push(plan),
                failure => return Ok(failure),
            }
        }
        Ok(CoercionPreparation::Ready(PreparedCoercion::Array {
            checked_type: expected_type,
            elements: plans,
        }))
    }

    /// Applies one selected contextual plan and publishes exact Array HIR.
    pub(super) fn apply_prepared_array_coercion(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        span: Span,
        elements: Vec<PrecheckedExpression>,
        element_type_question: Option<InferenceTerm>,
        checked_type: CheckedTypeTerm,
        plans: Vec<PreparedCoercion>,
    ) -> HIRExpression {
        assert_eq!(
            elements.len(),
            plans.len(),
            "a selected contextual Array plan covers every written initializer",
        );
        let array = self
            .types
            .array_type_data(checked_type)
            .expect("a prepared Array plan retains an authenticated Array type");
        if let Some(question) = element_type_question {
            self.constrain_empty_array_element(inference_root, span, question, array.element());
        }
        let checked_elements = elements
            .into_iter()
            .zip(plans)
            .map(|(element, plan)| {
                self.apply_prepared_coercion(inference_root, element, plan)
                    .into_subexpression(self, inference_root)
            })
            .collect();
        self.publish_array_expression(span, checked_elements, checked_type)
    }

    /// Discharges all contextual questions beneath a rejected Array meaning.
    pub(super) fn recover_array_questions(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        elements: &[PrecheckedExpression],
        element_type_question: Option<InferenceTerm>,
    ) {
        if let Some(question) = element_type_question {
            self.solver
                .poison_existential(inference_root, question)
                .expect("the empty-array question belongs to this inference root");
        }
        self.recover_deferred_argument_questions(inference_root, elements);
    }

    /// Forms a compact literal type from authenticated Core authority.
    fn form_literal_array_type(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        span: Span,
        count: usize,
        element: CheckedTypeTerm,
    ) -> Option<CheckedTypeTerm> {
        if self.checked_core.array_constructor().is_none() {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "array literals require the authenticated Core.Array family",
                    Label::new(
                        span,
                        "the active compiler environment does not provide fixed-array authority",
                    ),
                ),
            );
            return None;
        }
        let count = self.literal_count_normal_form(inference_root, span, count)?;
        Some(self.intern_authenticated_array_type(count, element))
    }

    /// Converts a source arity into the target-selected compile-time Int domain.
    fn literal_count_normal_form(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        span: Span,
        count: usize,
    ) -> Option<CompileTimeNormalForm> {
        let count = match i128::try_from(count) {
            Ok(count) => count,
            Err(_) => {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "array literal contains too many elements for the compiler",
                        Label::new(span, "this initializer count exceeds the compiler carrier"),
                    ),
                );
                return None;
            }
        };
        let Some(layout) = self.target_description.lace_data_layout() else {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "array literal count requires a target-selected `Int` layout",
                    Label::new(
                        span,
                        "the active target has no authenticated Lace data layout",
                    ),
                ),
            );
            return None;
        };
        let Some(count) = self.types.int_value(count, layout.int()) else {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "array literal contains too many elements for target `Int`",
                    Label::new(
                        span,
                        "this initializer count is not representable on the target",
                    ),
                ),
            );
            return None;
        };
        Some(CompileTimeNormalForm::Concrete(count))
    }

    /// Checks concrete literal arity against one expected normalized count.
    fn literal_count_matches(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        span: Span,
        actual: usize,
        expected: &CompileTimeNormalForm,
    ) -> bool {
        let Some(expected) = concrete_array_count(&self.types, expected) else {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "array literal count cannot be proven equal to this symbolic Array count",
                    Label::new(
                        span,
                        format!(
                            "the literal has {actual} elements, but the expected count remains generic"
                        ),
                    ),
                )
                .with_note(
                    "a future compile-time proof may establish this equality; the current checker requires a concrete expected count",
                ),
            );
            return false;
        };
        if expected == actual {
            return true;
        }
        self.emit_inference_diagnostic(
            inference_root,
            Diagnostic::new(
                Severity::Error,
                "array literal has the wrong number of elements",
                Label::new(
                    span,
                    format!("expected {expected} elements, but this literal contains {actual}"),
                ),
            ),
        );
        false
    }

    /// Answers the empty literal's type question only after context commits.
    fn constrain_empty_array_element(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        span: Span,
        question: InferenceTerm,
        element: CheckedTypeTerm,
    ) {
        let expected = self
            .solver
            .import_type_value(&self.types, inference_root, element)
            .expect("the contextual Array element belongs to this semantic program");
        match self
            .solver
            .enforce_type_identity(
                &self.types,
                inference_root,
                question,
                expected,
                InferenceOrigin::empty_array_element(span),
            )
            .expect("the contextual element question belongs to this inference root")
        {
            InferenceConstraintOutcome::Accepted => {}
            InferenceConstraintOutcome::Refuted
            | InferenceConstraintOutcome::Indeterminate
            | InferenceConstraintOutcome::Poisoned => {
                unreachable!("a fresh Type-valued empty-array question accepts one checked type")
            }
        }
    }

    /// Publishes one checked value and its honest runtime-readiness occurrence.
    fn publish_array_expression(
        &mut self,
        span: Span,
        elements: Vec<HIRExpression>,
        checked_type: CheckedTypeTerm,
    ) -> HIRExpression {
        self.checked_array_values
            .push(super::CheckedArrayValueOccurrence { span, checked_type });
        HIRExpression::Array(Box::new(HIRArrayExpression::new(
            &self.types,
            span,
            elements,
            checked_type,
        )))
    }
}

/// Projects one concrete, nonnegative Array count into the host index carrier.
///
/// This is a checked semantic projection, not a choice of runtime layout.
fn concrete_array_count(types: &TypeStore, count: &CompileTimeNormalForm) -> Option<usize> {
    let CompileTimeNormalForm::Concrete(count) = count else {
        return None;
    };
    let (type_id, _, value) = count.as_signed_integer()?;
    if type_id != types.int().type_id() || value < 0 {
        return None;
    }
    usize::try_from(value).ok()
}
