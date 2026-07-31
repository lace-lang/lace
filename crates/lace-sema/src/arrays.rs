//! Checked meaning for fixed-array values and structural operations.
//!
//! Ordinary Array literals have two elaboration modes. An expected
//! `Array<N, T>` fixes both cardinality and element contract: the written
//! initializer count must equal `N`, and every element is checked against `T`
//! in source order. Without an expected type, a nonempty literal synthesizes
//! every child independently and admits the result only when all children have
//! one canonical data type. This avoids making the first element silently
//! dictate conversions for its peers. Empty literals retain their existing
//! element-type question until context supplies `T`.
//!
//! Repeated construction `[element; N]` is a deliberately different operation.
//! It checks and evaluates one element, requires that element type to be
//! copyable, and initializes `N` pairwise-disjoint logical places from the one
//! value. `N` uses the same normalized nonnegative compile-time language as an
//! Array type and must equal a contextual count definitionally. The operation
//! remains compact in HIR, including for zero and symbolic counts, so no phase
//! can accidentally reinterpret it as repeated source evaluation.
//!
//! HIR keeps the ordered checked children and compact authenticated Array type.
//! It neither expands the type into `N` fields nor selects storage layout.
//! Likewise, `.count` retains its evaluated base together with the normalized
//! compile-time count; later lowering can produce the `Int` result without
//! erasing side effects in an expression such as `make_array().count`.
//! Indexing retains one fully checked target-`Int` expression and the exact
//! compile-time evidence still needed to discharge bounds. A value base keeps
//! that recipe in a value-selection expression. A place base moves the same
//! recipe into its flattened projection path, so a later read, assignment, or
//! mutable borrow cannot reconstruct or repeat index meaning from syntax.

use lace_diagnostics::{format_diagnostic_display, Diagnostic, Label, Severity};
use lace_source::Span;
use lace_syntax::{
    ArrayLiteralExpressionSyntax, MemberAccessExpressionSyntax, RepeatedArrayExpressionSyntax,
    SubscriptAccessExpressionSyntax,
};

use super::{
    callable_instantiation::PreparedArrayType,
    elaboration::{
        CheckedExpressionDraft, CoercionPreparation, ContextFreeSourceType,
        ContextFreeSourceTypeProvenance, ContextFreeSynthesis, ContextFreeSynthesisRejection,
        DeferredExpression, PrecheckedExpression, PreparedCoercion, PreparedMaterializationType,
    },
    solver::{
        ActiveInferenceRoot, GroundCandidateInferenceWorld, InferenceConstraintOutcome,
        InferenceOrigin, InferenceTerm,
    },
    CheckedTypeTerm, CompileTimeNormalForm, DeclContentKind, FunctionBodyEnvironment,
    HIRErrorExpression, HIRExpression, HIRPlace, NeutralCompileTimeTerm, ProviderVisibilityContext,
    SemanticChecker, TypeExpressionResolutionEnvironment, TypeStore,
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

/// One checked `[element; count]` fixed-array value.
///
/// Unlike an ordinary literal, the source contributes one evaluation followed
/// by value copies. The normalized count remains explicit even though it also
/// appears in `checked_type`: downstream lowering can preserve the operation
/// without expanding it into `count` independent initializer evaluations.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRRepeatedArrayExpression {
    span: Span,
    element: HIRExpression,
    count: CompileTimeNormalForm,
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

impl HIRRepeatedArrayExpression {
    /// Forms one repeated Array after count, element, and copyability checking.
    pub(super) fn new(
        types: &TypeStore,
        span: Span,
        element: HIRExpression,
        count: CompileTimeNormalForm,
        checked_type: CheckedTypeTerm,
    ) -> Self {
        let array = types
            .array_type_data(checked_type)
            .expect("a repeated Array has an authenticated Array type");
        assert_eq!(
            array.count(),
            &count,
            "the repeated operation count agrees with its Array type",
        );
        assert_eq!(
            array.element(),
            element.checked_type(),
            "the sole evaluated element has the Array element type",
        );
        Self {
            span,
            element,
            count,
            checked_type,
        }
    }

    /// Returns the complete source extent of the repeated construction.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the expression evaluated exactly once before any copies.
    pub fn element(&self) -> &HIRExpression {
        &self.element
    }

    /// Returns the normalized number of pairwise-disjoint element places.
    pub fn count(&self) -> &CompileTimeNormalForm {
        &self.count
    }

    /// Returns the authenticated fixed-Array result type.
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

/// Whether checked Array indexing has discharged its bounds obligation.
///
/// This evidence is deliberately separate from the optional normalized source
/// index. A known nonnegative index can still require specialization before a
/// rigid Array count proves it in range, while a runtime expression against a
/// concrete count requires a dynamic guard. The obligation applies only along
/// a normal continuation that reaches the selection; when base or index
/// evaluation diverges, the retained classification is vacuous.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HIRArrayBoundsEvidence {
    /// Semantic checking proved `0 <= index < count`.
    KnownInBounds,
    /// The concrete count is known, but the runtime index must be guarded.
    RuntimeGuardRequired,
    /// A rigid count or normalized rigid index defers the final decision.
    DeferredToSpecialization,
}

/// Reusable checked meaning for selecting one fixed-Array element.
///
/// This recipe owns every fact shared by a value read and a place projection:
/// exact Array type, normalized count term, canonical element type, full
/// target-`Int` index expression, an optional normalized compile-time index,
/// and the current bounds proof. It is intentionally not `Copy`; the checked
/// index expression has one semantic evaluation site and moves with the
/// selection that consumes it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRArrayElementSelection {
    span: Span,
    array_type: CheckedTypeTerm,
    index: Box<HIRExpression>,
    count: CompileTimeNormalForm,
    element_type: CheckedTypeTerm,
    normalized_known_index: Option<CompileTimeNormalForm>,
    bounds_evidence: HIRArrayBoundsEvidence,
}

impl HIRArrayElementSelection {
    /// Forms one selection recipe from already validated source components.
    fn new(
        types: &TypeStore,
        span: Span,
        array_type: CheckedTypeTerm,
        index: HIRExpression,
        normalized_known_index: Option<CompileTimeNormalForm>,
        bounds_evidence: HIRArrayBoundsEvidence,
    ) -> Self {
        let array = types
            .array_type_data(array_type)
            .expect("a checked Array index base has authenticated Array type");
        assert_eq!(
            index.checked_type(),
            types.int(),
            "a checked Array index uses target-selected Int",
        );
        assert_eq!(
            span.source_id(),
            index.span().source_id(),
            "an Array element selection and its index belong to one source",
        );
        assert!(
            span.start() <= index.span().start() && span.end() >= index.span().end(),
            "an Array element selection covers its written index",
        );

        Self {
            span,
            array_type,
            index: Box::new(index),
            count: array.count().clone(),
            element_type: array.element(),
            normalized_known_index,
            bounds_evidence,
        }
    }

    /// Returns the complete source extent of `base[index]`.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the exact authenticated Array type consumed by this selection.
    pub fn array_type(&self) -> CheckedTypeTerm {
        self.array_type
    }

    /// Returns the full target-`Int` expression evaluated as the index.
    pub fn index(&self) -> &HIRExpression {
        &self.index
    }

    /// Returns the normalized count term from the exact Array type.
    pub fn count(&self) -> &CompileTimeNormalForm {
        &self.count
    }

    /// Returns the one logical element type selected by every valid index.
    pub fn element_type(&self) -> CheckedTypeTerm {
        self.element_type
    }

    /// Returns a normalized source index when compile-time evaluation found one.
    pub fn normalized_known_index(&self) -> Option<&CompileTimeNormalForm> {
        self.normalized_known_index.as_ref()
    }

    /// Returns the current semantic or specialization-time bounds obligation.
    pub fn bounds_evidence(&self) -> HIRArrayBoundsEvidence {
        self.bounds_evidence
    }

    /// Returns the value type produced by an ordinary Array read.
    pub fn checked_type(&self) -> CheckedTypeTerm {
        self.element_type
    }
}

/// One checked value selection from an authenticated fixed Array.
///
/// This node is reserved for value-producing bases. Place-rooted indexing
/// instead forms a [`super::HIRPlaceProjection::ArrayElement`] edge and becomes
/// an ordinary place read only when its surrounding context requires a value.
/// Neither representation promises physical addressing.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRArrayIndexExpression {
    span: Span,
    base: Box<HIRExpression>,
    selection: HIRArrayElementSelection,
}

impl HIRArrayIndexExpression {
    /// Forms a checked value selection from one evaluated base.
    fn new(span: Span, base: HIRExpression, selection: HIRArrayElementSelection) -> Self {
        assert_eq!(
            base.checked_type(),
            selection.array_type(),
            "an Array value selection consumes its retained base's exact type",
        );
        assert_eq!(
            span.source_id(),
            base.span().source_id(),
            "an Array selection and its base belong to one source",
        );
        assert_eq!(
            span.source_id(),
            selection.index().span().source_id(),
            "an Array selection and its index belong to one source",
        );
        assert!(
            span.start() <= base.span().start() && span.end() >= selection.index().span().end(),
            "an Array selection span covers base then index",
        );
        Self {
            span,
            base: Box::new(base),
            selection,
        }
    }

    /// Returns the complete source extent of `base[index]`.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the Array value evaluated before the index expression.
    pub fn base(&self) -> &HIRExpression {
        &self.base
    }

    /// Returns the reusable owned element-selection recipe.
    pub fn selection(&self) -> &HIRArrayElementSelection {
        &self.selection
    }

    /// Returns the full target-`Int` expression evaluated as the index.
    pub fn index(&self) -> &HIRExpression {
        self.selection.index()
    }

    /// Returns the normalized count term from the exact Array type.
    pub fn count(&self) -> &CompileTimeNormalForm {
        self.selection.count()
    }

    /// Returns the one logical element type selected by every valid index.
    pub fn element_type(&self) -> CheckedTypeTerm {
        self.selection.element_type()
    }

    /// Returns a normalized index when compile-time evaluation found one.
    pub fn normalized_known_index(&self) -> Option<&CompileTimeNormalForm> {
        self.selection.normalized_known_index()
    }

    /// Returns the current semantic or specialization-time bounds obligation.
    pub fn bounds_evidence(&self) -> HIRArrayBoundsEvidence {
        self.selection.bounds_evidence()
    }

    /// Returns the value type produced by this ordinary Array read.
    pub fn checked_type(&self) -> CheckedTypeTerm {
        self.selection.checked_type()
    }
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
    /// Prechecks count meaning while retaining contextual element syntax.
    pub(super) fn precheck_repeated_array(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &RepeatedArrayExpressionSyntax,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> PrecheckedExpression {
        let count_environment = TypeExpressionResolutionEnvironment::Body {
            starting_scope: environment.body_scope,
            generic_parameters: environment.generic_parameters,
            local_bindings: environment.local_bindings,
            match_pattern_bindings: environment.match_pattern_bindings,
        };
        let Some(count) = self.resolve_array_count_argument(
            inference_root,
            expression.count(),
            count_environment,
        ) else {
            return PrecheckedExpression::Checked(HIRExpression::Error(HIRErrorExpression::new(
                expression.span(),
                self.types.error(),
            )));
        };
        let element = self.precheck_expression(inference_root, expression.element(), environment);
        PrecheckedExpression::Deferred(DeferredExpression::RepeatedArray {
            span: expression.span(),
            element: Box::new(element),
            count,
        })
    }

    /// Prepares context-free repeated-Array type evidence for overload probing.
    pub(super) fn prepare_context_free_repeated_array_synthesis(
        &mut self,
        element: &PrecheckedExpression,
        count: &CompileTimeNormalForm,
    ) -> ContextFreeSynthesis {
        let source = match self.prepare_context_free_synthesis(element) {
            ContextFreeSynthesis::Known(source) => source,
            outcome => return outcome,
        };
        let element_type = source.checked_type();
        if !self.types.is_data_type(element_type) {
            return ContextFreeSynthesis::Rejected(ContextFreeSynthesisRejection::NonDataElement {
                collection: "repeated Array values",
                span: element.span(),
                checked_type: element_type,
            });
        }
        if !self.checked_type_is_copyable(element_type) {
            return ContextFreeSynthesis::Rejected(
                ContextFreeSynthesisRejection::NonCopyableRepeatedArrayElement {
                    span: element.span(),
                    checked_type: element_type,
                },
            );
        }
        if self.checked_core.array_constructor().is_none() {
            return ContextFreeSynthesis::NoEvidence;
        }
        let checked_type = self.intern_authenticated_array_type(count.clone(), element_type);
        ContextFreeSynthesis::Known(match source.provenance() {
            ContextFreeSourceTypeProvenance::NonDefault => {
                ContextFreeSourceType::nondefault(checked_type)
            }
            ContextFreeSourceTypeProvenance::DefaultDerived => {
                ContextFreeSourceType::default_derived(checked_type)
            }
        })
    }

    /// Synthesizes `[element; count]` without an expected Array type.
    pub(super) fn synthesize_repeated_array_expression(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        span: Span,
        element: PrecheckedExpression,
        count: CompileTimeNormalForm,
    ) -> CheckedExpressionDraft {
        let owner = self
            .solver
            .draft_owner(inference_root)
            .expect("repeated Array synthesis occurs inside the active root");
        let checked = self.synthesize_expression(inference_root, element);
        let Some(checked_element) = checked.known_expression() else {
            return CheckedExpressionDraft::UnresolvedArray {
                owner,
                span,
                element_type_question: None,
            };
        };
        if checked_element.contains_error() {
            return CheckedExpressionDraft::durable(
                owner,
                HIRExpression::Error(HIRErrorExpression::new(span, self.types.error())),
            );
        }
        let element_type = checked_element.checked_type();
        if !self.validate_repeated_array_element(
            inference_root,
            checked_element.span(),
            element_type,
        ) {
            return CheckedExpressionDraft::durable(
                owner,
                HIRExpression::Error(HIRErrorExpression::new(span, self.types.error())),
            );
        }
        if self.checked_core.array_constructor().is_none() {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "repeated arrays require the authenticated Core.Array family",
                    Label::new(
                        span,
                        "the active environment provides no fixed-Array authority",
                    ),
                ),
            );
            return CheckedExpressionDraft::durable(
                owner,
                HIRExpression::Error(HIRErrorExpression::new(span, self.types.error())),
            );
        }
        let checked_type = self.intern_authenticated_array_type(count.clone(), element_type);
        let checked_element = checked.into_subexpression(self, inference_root);
        CheckedExpressionDraft::durable(
            owner,
            self.publish_repeated_array_expression(span, checked_element, count, checked_type),
        )
    }

    /// Checks `[element; count]` against one contextual destination.
    pub(super) fn coerce_repeated_array_expression(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        span: Span,
        element: PrecheckedExpression,
        count: CompileTimeNormalForm,
        expected_type: CheckedTypeTerm,
        visibility: ProviderVisibilityContext,
    ) -> CheckedExpressionDraft {
        let Some(expected_array) = self.types.array_type_data(expected_type) else {
            let synthesized =
                self.synthesize_repeated_array_expression(inference_root, span, element, count);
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

        if expected_array.count() != &count {
            self.recover_deferred_expression_questions(inference_root, &element);
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "repeated Array count does not match its destination",
                    Label::new(
                        span,
                        "the written count is not definitionally equal to the expected Array count",
                    ),
                ),
            );
            let owner = self
                .solver
                .draft_owner(inference_root)
                .expect("count mismatch recovery belongs to the active root");
            return CheckedExpressionDraft::durable(
                owner,
                HIRExpression::Error(HIRErrorExpression::new(span, expected_type)),
            );
        }
        if !self.validate_repeated_array_element(
            inference_root,
            element.span(),
            expected_array.element(),
        ) {
            self.recover_deferred_expression_questions(inference_root, &element);
            let owner = self
                .solver
                .draft_owner(inference_root)
                .expect("copyability recovery belongs to the active root");
            return CheckedExpressionDraft::durable(
                owner,
                HIRExpression::Error(HIRErrorExpression::new(span, expected_type)),
            );
        }

        let checked = self.coerce_expression(
            inference_root,
            element,
            expected_array.element(),
            visibility,
        );
        let Some(_) = checked.known_expression() else {
            let owner = self
                .solver
                .draft_owner(inference_root)
                .expect("repeated Array coercion belongs to the active root");
            return CheckedExpressionDraft::UnresolvedArray {
                owner,
                span,
                element_type_question: None,
            };
        };
        let checked_element = checked.into_subexpression(self, inference_root);
        let owner = self
            .solver
            .draft_owner(inference_root)
            .expect("repeated Array coercion belongs to the active root");
        CheckedExpressionDraft::durable(
            owner,
            self.publish_repeated_array_expression(span, checked_element, count, expected_type),
        )
    }

    /// Requires one data-valued element whose value may be copied.
    pub(super) fn validate_repeated_array_element(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        span: Span,
        checked_type: CheckedTypeTerm,
    ) -> bool {
        if !self.types.is_data_type(checked_type) {
            let name = format_diagnostic_display(&self.types.display(checked_type));
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "repeated Array values require a data-valued element",
                    Label::new(span, format!("`{name}` does not classify runtime data")),
                ),
            );
            return false;
        }
        if self.checked_type_is_copyable(checked_type) {
            return true;
        }
        let name = format_diagnostic_display(&self.types.display(checked_type));
        self.emit_inference_diagnostic(
            inference_root,
            Diagnostic::new(
                Severity::Error,
                "repeated Array elements must be copyable",
                Label::new(
                    span,
                    format!("a value of `{name}` cannot be copied by this operation"),
                ),
            )
            .with_note(
                "write the elements individually when their type does not provide copy semantics",
            ),
        );
        false
    }

    /// Prepares one canonical nonempty Array type without candidate-local work.
    ///
    /// Each child synthesizes independently, including use of the ordinary
    /// integer default, and every resulting type must be the same canonical
    /// data type. Failure remains inert until the call boundary knows that no
    /// contextual candidate succeeded. Empty literals and an unavailable Core
    /// Array authority provide no evidence rather than inventing a type.
    pub(super) fn prepare_context_free_array_synthesis(
        &mut self,
        elements: &[PrecheckedExpression],
    ) -> ContextFreeSynthesis {
        let Some(first) = elements.first() else {
            return ContextFreeSynthesis::NoEvidence;
        };
        let mut element_types = Vec::with_capacity(elements.len());
        let mut provenance = ContextFreeSourceTypeProvenance::NonDefault;
        for element in elements {
            match self.prepare_context_free_synthesis(element) {
                ContextFreeSynthesis::Known(source) => {
                    if source.provenance() == ContextFreeSourceTypeProvenance::DefaultDerived {
                        provenance = ContextFreeSourceTypeProvenance::DefaultDerived;
                    }
                    element_types.push(source.checked_type());
                }
                outcome => return outcome,
            }
        }
        let element_type = element_types[0];
        if !self.types.is_data_type(element_type) {
            return ContextFreeSynthesis::Rejected(ContextFreeSynthesisRejection::NonDataElement {
                collection: "array literals",
                span: first.span(),
                checked_type: element_type,
            });
        }
        if let Some((ordinal, different)) = element_types
            .iter()
            .copied()
            .enumerate()
            .skip(1)
            .find(|(_, checked_type)| *checked_type != element_type)
        {
            return ContextFreeSynthesis::Rejected(
                ContextFreeSynthesisRejection::HeterogeneousArray {
                    first_span: first.span(),
                    first_type: element_type,
                    different_span: elements[ordinal].span(),
                    different_type: different,
                    different_ordinal: ordinal,
                },
            );
        }
        let Some(count) = self.context_free_literal_count_normal_form(elements.len()) else {
            return ContextFreeSynthesis::NoEvidence;
        };
        if self.checked_core.array_constructor().is_none() {
            return ContextFreeSynthesis::NoEvidence;
        }
        let checked_type = self.intern_authenticated_array_type(count, element_type);
        ContextFreeSynthesis::Known(match provenance {
            ContextFreeSourceTypeProvenance::NonDefault => {
                ContextFreeSourceType::nondefault(checked_type)
            }
            ContextFreeSourceTypeProvenance::DefaultDerived => {
                ContextFreeSourceType::default_derived(checked_type)
            }
        })
    }

    /// Converts a source arity without emitting or consulting an inference root.
    fn context_free_literal_count_normal_form(
        &self,
        count: usize,
    ) -> Option<CompileTimeNormalForm> {
        let count = i128::try_from(count).ok()?;
        let layout = self.target_description.lace_data_layout()?;
        self.types
            .int_value(count, layout.int())
            .map(CompileTimeNormalForm::Concrete)
    }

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

    /// Checks one structural fixed-Array value selection.
    ///
    /// Base checking and materialization precede index checking, matching the
    /// source evaluation contract. A value-rooted base produces the selected
    /// element value. A place-rooted base instead extends that designation, so
    /// its eventual read, mutation, or exclusive borrow shares one owned index
    /// evaluation rather than reconstructing a place from value HIR.
    pub(super) fn precheck_array_index_access(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &SubscriptAccessExpressionSyntax,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> PrecheckedExpression {
        let [index_argument] = expression.arguments() else {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "fixed Array indexing requires exactly one index",
                    Label::new(
                        expression.span(),
                        format!(
                            "this subscript supplies {} indices",
                            expression.arguments().len()
                        ),
                    ),
                ),
            );
            return self.error_array_index(expression.span());
        };

        let base = self.precheck_expression(inference_root, expression.base(), environment);
        if base.contains_error() {
            return self.error_array_index(expression.span());
        }
        let (place_base, value_base, base_type) = match base {
            PrecheckedExpression::Place(place) => {
                let base_type = place.stored_type();
                (Some(place), None, base_type)
            }
            value => {
                let value = self.synthesize_expression(inference_root, value);
                let Some(base_type) = value
                    .known_expression()
                    .filter(|base| !base.contains_error())
                    .map(HIRExpression::checked_type)
                else {
                    return self.error_array_index(expression.span());
                };
                (
                    None,
                    Some(value.into_subexpression(self, inference_root)),
                    base_type,
                )
            }
        };

        let Some(array) = self.types.array_type_data(base_type) else {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "fixed Array indexing requires an Array value",
                    Label::new(
                        expression.base().span(),
                        format!(
                            "this base has non-Array type `{}`",
                            format_diagnostic_display(&self.types.display(base_type))
                        ),
                    ),
                )
                .with_note(
                    "general user-declared subscript operations are outside the current executable subset",
                ),
            );
            return self.error_array_index(expression.span());
        };

        if let Some(passing_mode) = index_argument.passing_mode() {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "fixed Array indexing does not accept a parameter-passing marker",
                    Label::new(
                        passing_mode.span(),
                        "the index is an ordinary target-`Int` value",
                    ),
                ),
            );
            return self.error_array_index(expression.span());
        }

        if let Some(label) = index_argument.external_label() {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "fixed Array indexing does not accept argument labels",
                    Label::new(label.span(), "remove this label"),
                ),
            );
            return self.error_array_index(expression.span());
        }

        let index = self.fully_check_expression(
            inference_root,
            index_argument.expression(),
            self.types.int(),
            environment,
        );
        let Some(index_expression) = index
            .known_expression()
            .filter(|index| !index.contains_error())
        else {
            return self.error_array_index(expression.span());
        };
        let normalized_known_index = self.normalize_array_index(index_expression);
        let base_continues = match (&place_base, &value_base) {
            (None, Some(base)) => self
                .summarize_expression_control_flow(base)
                .has_normal_continuation(),
            (Some(place), None) => self
                .summarize_place_preparation_control_flow(place)
                .has_normal_continuation(),
            (None, None) | (Some(_), Some(_)) => {
                unreachable!("an Array index has exactly one checked base category")
            }
        };
        let index_continues = self
            .summarize_expression_control_flow(index_expression)
            .has_normal_continuation();
        let index = index.into_subexpression(self, inference_root);

        let Some(bounds_evidence) = self.classify_array_bounds(
            inference_root,
            index.span(),
            array.count(),
            normalized_known_index.as_ref(),
            base_continues && index_continues,
        ) else {
            return self.error_array_index(expression.span());
        };
        let selection = HIRArrayElementSelection::new(
            &self.types,
            expression.span(),
            base_type,
            index,
            normalized_known_index,
            bounds_evidence,
        );
        match (place_base, value_base) {
            (Some(place), None) => {
                PrecheckedExpression::Place(place.project_array_element(selection))
            }
            (None, Some(base)) => {
                PrecheckedExpression::Checked(HIRExpression::ArrayIndex(Box::new(
                    HIRArrayIndexExpression::new(expression.span(), base, selection),
                )))
            }
            (None, None) | (Some(_), Some(_)) => {
                unreachable!("an Array index has exactly one checked base category")
            }
        }
    }

    /// Normalizes a compile-time index without reclassifying runtime values.
    ///
    /// Literal `Int` values and rigid `I: Int` parameters can be refined during
    /// specialization. Ordinary runtime parameters intentionally return
    /// `None`, even though both categories share parameter-reference HIR.
    fn normalize_array_index(&self, expression: &HIRExpression) -> Option<CompileTimeNormalForm> {
        match expression {
            HIRExpression::IntegerLiteral(literal) => {
                let layout = self.target_description.lace_data_layout()?.int();
                self.types
                    .int_value(literal.value(), layout)
                    .map(CompileTimeNormalForm::Concrete)
            }
            HIRExpression::ParameterReference(reference)
                if matches!(
                    self.declarations
                        .content(reference.declaration().content())
                        .expect("a checked parameter reference resolves")
                        .kind(),
                    DeclContentKind::GenericParameter(_)
                ) =>
            {
                Some(CompileTimeNormalForm::Neutral(
                    NeutralCompileTimeTerm::RigidParameter(reference.declaration()),
                ))
            }
            HIRExpression::Coercion(coercion)
                if matches!(
                    coercion.witness(),
                    super::TypeConvertibilityWitness::Identity(_)
                ) =>
            {
                self.normalize_array_index(coercion.operand())
            }
            _ => None,
        }
    }

    /// Classifies a checked index without pretending either rigid term is concrete.
    fn classify_array_bounds(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        index_span: Span,
        count: &CompileTimeNormalForm,
        normalized_index: Option<&CompileTimeNormalForm>,
        selection_is_reachable: bool,
    ) -> Option<HIRArrayBoundsEvidence> {
        let concrete_count = concrete_array_count_value(&self.types, count);
        let known_index = normalized_index.and_then(concrete_int_value);
        if !selection_is_reachable {
            return Some(if concrete_count.is_some() {
                HIRArrayBoundsEvidence::RuntimeGuardRequired
            } else {
                HIRArrayBoundsEvidence::DeferredToSpecialization
            });
        }
        if concrete_count == Some(0) {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "cannot index an empty Array",
                    Label::new(index_span, "this Array has no elements"),
                ),
            );
            return None;
        }

        if let Some(index) = known_index {
            if let Some(count) = concrete_count {
                if index < 0 || index >= count {
                    let upper_bound = count - 1;
                    self.emit_inference_diagnostic(
                        inference_root,
                        Diagnostic::new(
                            Severity::Error,
                            format!("array index {index} is out of range for {count} elements"),
                            Label::new(
                                index_span,
                                format!("valid indices are 0 through {upper_bound}"),
                            ),
                        ),
                    );
                    return None;
                }
                return Some(HIRArrayBoundsEvidence::KnownInBounds);
            }
            if index < 0 {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        format!("array index {index} is necessarily out of range"),
                        Label::new(index_span, "an Array index cannot be negative"),
                    ),
                );
                return None;
            }
        }

        if concrete_count.is_some() && normalized_index.is_none() {
            Some(HIRArrayBoundsEvidence::RuntimeGuardRequired)
        } else {
            Some(HIRArrayBoundsEvidence::DeferredToSpecialization)
        }
    }

    /// Produces typed recovery after the owning Array-index diagnostic.
    fn error_array_index(&self, span: Span) -> PrecheckedExpression {
        PrecheckedExpression::Checked(HIRExpression::Error(HIRErrorExpression::new(
            span,
            self.types.error(),
        )))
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
    ///
    /// This variant consumes a ground structural recipe whose canonical Array
    /// identity does not yet exist. Cardinality and element checking remain
    /// candidate-local; the returned plan obtains its HIR type from the
    /// committed callable endpoint if this candidate wins.
    pub(super) fn prepare_candidate_array_coercion_for_expected(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        candidate: &mut GroundCandidateInferenceWorld,
        span: Span,
        elements: &[PrecheckedExpression],
        expected: &PreparedArrayType,
        visibility: ProviderVisibilityContext,
    ) -> Result<CoercionPreparation, super::solver::SolverError> {
        let Some(count) = concrete_array_count(&self.types, expected.count()) else {
            return Ok(CoercionPreparation::SymbolicArrayCount {
                span,
                actual: elements.len(),
            });
        };
        if count != elements.len() {
            return Ok(CoercionPreparation::Refuted);
        }
        let mut plans = Vec::with_capacity(elements.len());
        for element in elements {
            match self.prepare_candidate_coercion_for_expected(
                inference_root,
                candidate,
                element,
                None,
                expected.element(),
                visibility,
            )? {
                CoercionPreparation::Ready(plan) => plans.push(plan),
                failure => return Ok(failure),
            }
        }
        Ok(CoercionPreparation::Ready(PreparedCoercion::Array {
            checked_type: PreparedMaterializationType::SelectedEndpoint,
            elements: plans,
        }))
    }

    /// Probes a repeated Array against one unpublished specialized endpoint.
    pub(super) fn prepare_candidate_repeated_array_coercion_for_expected(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        candidate: &mut GroundCandidateInferenceWorld,
        element: &PrecheckedExpression,
        count: &CompileTimeNormalForm,
        expected: &PreparedArrayType,
        visibility: ProviderVisibilityContext,
    ) -> Result<CoercionPreparation, super::solver::SolverError> {
        if expected.count() != count {
            return Ok(CoercionPreparation::Refuted);
        }
        let element = self.prepare_candidate_coercion_for_expected(
            inference_root,
            candidate,
            element,
            None,
            expected.element(),
            visibility,
        )?;
        Ok(match element {
            CoercionPreparation::Ready(element) => {
                CoercionPreparation::Ready(PreparedCoercion::RepeatedArray {
                    checked_type: PreparedMaterializationType::SelectedEndpoint,
                    element: Box::new(element),
                })
            }
            failure => failure,
        })
    }

    /// Probes one already-canonical contextual Array shape.
    pub(super) fn prepare_candidate_array_coercion(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        candidate: &mut GroundCandidateInferenceWorld,
        elements: &[PrecheckedExpression],
        context_free_source: Option<CheckedTypeTerm>,
        expected_type: CheckedTypeTerm,
        visibility: ProviderVisibilityContext,
    ) -> Result<CoercionPreparation, super::solver::SolverError> {
        let Some(expected_array) = self.types.array_type_data(expected_type) else {
            let Some(source_type) = context_free_source else {
                return Ok(CoercionPreparation::Refuted);
            };
            let Some(source_array) = self.types.array_type_data(source_type) else {
                return Ok(CoercionPreparation::Refuted);
            };
            let mut plans = Vec::with_capacity(elements.len());
            for element in elements {
                match self.prepare_candidate_coercion(
                    inference_root,
                    candidate,
                    element,
                    None,
                    source_array.element(),
                    visibility,
                )? {
                    CoercionPreparation::Ready(plan) => plans.push(plan),
                    failure => return Ok(failure),
                }
            }
            let conversion = self.prepare_candidate_context_free_source_coercion(
                inference_root,
                candidate,
                source_type,
                expected_type,
                visibility,
            )?;
            return Ok(match conversion {
                CoercionPreparation::Ready(conversion) => {
                    CoercionPreparation::Ready(PreparedCoercion::SynthesizedThenConverted {
                        materialization: Box::new(PreparedCoercion::Array {
                            checked_type: PreparedMaterializationType::Canonical(source_type),
                            elements: plans,
                        }),
                        conversion: Box::new(conversion),
                    })
                }
                failure => failure,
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
                None,
                expected_array.element(),
                visibility,
            )? {
                CoercionPreparation::Ready(plan) => plans.push(plan),
                failure => return Ok(failure),
            }
        }
        let materialization = PreparedCoercion::Array {
            checked_type: PreparedMaterializationType::Canonical(expected_type),
            elements: plans,
        };
        if context_free_source == Some(expected_type) {
            let conversion = self.prepare_candidate_context_free_source_coercion(
                inference_root,
                candidate,
                expected_type,
                expected_type,
                visibility,
            )?;
            let CoercionPreparation::Ready(conversion) = conversion else {
                return Ok(conversion);
            };
            return Ok(CoercionPreparation::Ready(
                PreparedCoercion::SynthesizedThenConverted {
                    materialization: Box::new(materialization),
                    conversion: Box::new(conversion),
                },
            ));
        }
        Ok(CoercionPreparation::Ready(materialization))
    }

    /// Probes a repeated Array against one canonical candidate endpoint.
    pub(super) fn prepare_candidate_repeated_array_coercion(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        candidate: &mut GroundCandidateInferenceWorld,
        expression: &PrecheckedExpression,
        context_free_source: Option<CheckedTypeTerm>,
        expected_type: CheckedTypeTerm,
        visibility: ProviderVisibilityContext,
    ) -> Result<CoercionPreparation, super::solver::SolverError> {
        let PrecheckedExpression::Deferred(DeferredExpression::RepeatedArray {
            element,
            count,
            ..
        }) = expression
        else {
            unreachable!("repeated-Array candidate probing receives its matched source form")
        };
        let Some(expected_array) = self.types.array_type_data(expected_type) else {
            let Some(source_type) = context_free_source else {
                return Ok(CoercionPreparation::Refuted);
            };
            let Some(source_array) = self.types.array_type_data(source_type) else {
                return Ok(CoercionPreparation::Refuted);
            };
            let element_plan = self.prepare_candidate_coercion(
                inference_root,
                candidate,
                element,
                None,
                source_array.element(),
                visibility,
            )?;
            let CoercionPreparation::Ready(element_plan) = element_plan else {
                return Ok(element_plan);
            };
            let conversion = self.prepare_candidate_context_free_source_coercion(
                inference_root,
                candidate,
                source_type,
                expected_type,
                visibility,
            )?;
            return Ok(match conversion {
                CoercionPreparation::Ready(conversion) => {
                    CoercionPreparation::Ready(PreparedCoercion::SynthesizedThenConverted {
                        materialization: Box::new(PreparedCoercion::RepeatedArray {
                            checked_type: PreparedMaterializationType::Canonical(source_type),
                            element: Box::new(element_plan),
                        }),
                        conversion: Box::new(conversion),
                    })
                }
                failure => failure,
            });
        };
        if expected_array.count() != count
            || !self.checked_type_is_copyable(expected_array.element())
        {
            return Ok(CoercionPreparation::Refuted);
        }
        let element = self.prepare_candidate_coercion(
            inference_root,
            candidate,
            element,
            None,
            expected_array.element(),
            visibility,
        )?;
        Ok(match element {
            CoercionPreparation::Ready(element) => {
                CoercionPreparation::Ready(PreparedCoercion::RepeatedArray {
                    checked_type: PreparedMaterializationType::Canonical(expected_type),
                    element: Box::new(element),
                })
            }
            failure => failure,
        })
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
                self.apply_prepared_coercion_at_endpoint(
                    inference_root,
                    element,
                    plan,
                    Some(array.element()),
                )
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

    /// Publishes one checked value after cardinality and element validation.
    fn publish_array_expression(
        &mut self,
        span: Span,
        elements: Vec<HIRExpression>,
        checked_type: CheckedTypeTerm,
    ) -> HIRExpression {
        HIRExpression::Array(Box::new(HIRArrayExpression::new(
            &self.types,
            span,
            elements,
            checked_type,
        )))
    }

    /// Publishes the compact one-evaluation-plus-copies operation.
    pub(super) fn publish_repeated_array_expression(
        &mut self,
        span: Span,
        element: HIRExpression,
        count: CompileTimeNormalForm,
        checked_type: CheckedTypeTerm,
    ) -> HIRExpression {
        HIRExpression::RepeatedArray(Box::new(HIRRepeatedArrayExpression::new(
            &self.types,
            span,
            element,
            count,
            checked_type,
        )))
    }
}

/// Projects one concrete, nonnegative Array count into the host index carrier.
///
/// This is a checked semantic projection, not a choice of runtime layout.
fn concrete_array_count(types: &TypeStore, count: &CompileTimeNormalForm) -> Option<usize> {
    let value = concrete_array_count_value(types, count)?;
    usize::try_from(value).ok()
}

/// Projects one concrete, nonnegative Array count without host-width loss.
fn concrete_array_count_value(types: &TypeStore, count: &CompileTimeNormalForm) -> Option<i128> {
    let CompileTimeNormalForm::Concrete(count) = count else {
        return None;
    };
    let (type_id, _, value) = count.as_signed_integer()?;
    (type_id == types.int().type_id() && value >= 0).then_some(value)
}

/// Extracts a concrete signed integer from one normalized compile-time term.
fn concrete_int_value(normal: &CompileTimeNormalForm) -> Option<i128> {
    let CompileTimeNormalForm::Concrete(value) = normal else {
        return None;
    };
    value.as_signed_integer().map(|(_, _, value)| value)
}
