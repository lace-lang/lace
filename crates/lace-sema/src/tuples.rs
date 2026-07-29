//! Checked meaning for structural tuple construction and projection.
//!
//! A tuple is a structural product: its ordered element types determine its
//! canonical type, while no declaration, field name, or source spelling gives
//! it nominal identity. Semantic checking must therefore preserve two kinds of
//! evidence directly. Construction retains each checked element in evaluation
//! order together with the canonical structural result type. Projection
//! retains the selected logical ordinal and exact element type after checking
//! the base once. When the base designates storage, the same selection instead
//! extends that place through an exact tuple edge so assignment can preserve
//! mutability and provenance.
//!
//! These HIR nodes deliberately stop before physical layout. LLVM may choose
//! any internal aggregate representation consistent with the logical
//! sequence. Keeping layout out of both value and place projections lets
//! lowering consume already-selected semantic facts without inventing nominal
//! `FieldID`s or rediscovering a member from source spelling.

use lace_diagnostics::{format_diagnostic_display, Diagnostic, Label, Severity};
use lace_source::Span;
use lace_syntax::{CallExpressionSyntax, MemberAccessExpressionSyntax, TupleExpressionSyntax};

use super::{
    elaboration::{CheckedExpressionDraft, DeferredExpression, PrecheckedExpression},
    integer_literals::{decode_integer_literal_magnitude, IntegerLiteralMagnitudeError},
    solver::ActiveInferenceRoot,
    BuiltinType, CheckedTypeTerm, DeclRef, FunctionBodyEnvironment, HIRCallAuthorization,
    HIRErrorExpression, HIRExpression, HIRTupleElementPlaceProjection, KernelStructuralTypeRole,
    ProviderVisibilityContext, SemanticChecker, TypeStore, TypeStoreError,
};

/// A complete nonempty structural tuple value.
///
/// Empty tuple syntax uses the canonical Unit HIR node instead. Every retained
/// child is an ordinary checked value and appears in source evaluation order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRTupleExpression {
    span: Span,
    elements: Vec<HIRExpression>,
    checked_type: CheckedTypeTerm,
}

impl HIRTupleExpression {
    /// Forms a tuple after its children and structural result type are checked.
    pub(super) fn new(
        types: &TypeStore,
        span: Span,
        elements: Vec<HIRExpression>,
        checked_type: CheckedTypeTerm,
    ) -> Self {
        assert!(
            !elements.is_empty(),
            "empty tuple construction uses the canonical Unit HIR node"
        );
        let tuple = types
            .tuple_type_data(checked_type)
            .expect("a nonempty checked tuple expression has a structural tuple type");
        assert!(
            tuple
                .elements()
                .iter()
                .copied()
                .eq(elements.iter().map(HIRExpression::checked_type)),
            "a checked tuple type is keyed by its element types in evaluation order",
        );

        Self {
            span,
            elements,
            checked_type,
        }
    }

    /// Returns the complete source extent of the tuple construction.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns checked element values in their exact evaluation order.
    pub fn elements(&self) -> &[HIRExpression] {
        &self.elements
    }

    /// Returns the canonical structural tuple type.
    pub fn checked_type(&self) -> CheckedTypeTerm {
        self.checked_type
    }
}

/// A value-producing selection of one logical tuple element.
///
/// The base is a value rather than a storage place. A later place-specific
/// representation can preserve mutability and borrow evidence without
/// changing the value-projection contract established here.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRTupleElementProjectionExpression {
    span: Span,
    member_span: Span,
    base: Box<HIRExpression>,
    ordinal: usize,
    checked_type: CheckedTypeTerm,
}

impl HIRTupleElementProjectionExpression {
    /// Forms a projection from an already checked base and in-range ordinal.
    pub(super) fn new(
        types: &TypeStore,
        span: Span,
        member_span: Span,
        base: HIRExpression,
        ordinal: usize,
    ) -> Self {
        let tuple = types
            .tuple_type_data(base.checked_type())
            .expect("a checked positional projection has a structural tuple base");
        let checked_type = *tuple
            .elements()
            .get(ordinal)
            .expect("semantic tuple lookup proves the selected ordinal is in range");
        assert_eq!(
            span.source_id(),
            member_span.source_id(),
            "a tuple projection and its written ordinal belong to one source",
        );
        assert!(
            span.start() <= member_span.start() && span.end() >= member_span.end(),
            "a tuple projection span covers its written ordinal",
        );

        Self {
            span,
            member_span,
            base: Box::new(base),
            ordinal,
            checked_type,
        }
    }

    /// Returns the complete source extent of `base.ordinal`.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the source extent of the selected integer member.
    pub fn member_span(&self) -> Span {
        self.member_span
    }

    /// Returns the tuple value evaluated before element selection.
    pub fn base(&self) -> &HIRExpression {
        &self.base
    }

    /// Returns the selected zero-based logical element ordinal.
    pub fn ordinal(&self) -> usize {
        self.ordinal
    }

    /// Returns the exact selected element type.
    pub fn checked_type(&self) -> CheckedTypeTerm {
        self.checked_type
    }
}

impl<'syntax> SemanticChecker<'syntax> {
    /// Reports exact source-backed authority for the structural tuple family.
    ///
    /// Spelling is intentionally irrelevant. An ordinary declaration named
    /// `Tuple` remains an ordinary declaration and cannot acquire structural
    /// type or construction behavior by matching compiler vocabulary.
    pub(super) fn is_authenticated_tuple_family_declaration(&self, declaration: DeclRef) -> bool {
        self.declarations
            .content(declaration.content())
            .is_some_and(|content| {
                matches!(
                    content.kind(),
                    super::DeclContentKind::KernelStructuralType(structural)
                        if structural.role() == KernelStructuralTypeRole::Tuple
                )
            })
    }

    /// Prechecks compiler-owned named tuple construction at any arity.
    ///
    /// `Tuple()` follows the exact Unit value path. Every nonempty form joins
    /// the same deferred structural-product elaboration used by parenthesized
    /// syntax, so contextual children, evaluation order, and HIR identity
    /// cannot diverge between the two spellings.
    pub(super) fn precheck_named_tuple_construction(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &CallExpressionSyntax,
        authorization: HIRCallAuthorization,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> PrecheckedExpression {
        if let HIRCallAuthorization::ExplicitUnsafe { marker_span } = authorization {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "redundant `unsafe` marker on tuple construction",
                    Label::new(marker_span, "structural tuple construction is always safe"),
                ),
            );
            return self.error_tuple_expression(expression.span());
        }
        if let Some(labeled) = expression
            .arguments()
            .iter()
            .find(|argument| argument.external_label().is_some())
        {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "tuple construction arguments are positional",
                    Label::new(
                        labeled.span(),
                        "remove this external label and preserve argument order",
                    ),
                ),
            );
            return self.error_tuple_expression(expression.span());
        }
        if expression.arguments().is_empty() {
            return self.prechecked_unit_expression(expression.span());
        }

        let elements = expression
            .arguments()
            .iter()
            .map(|argument| {
                self.precheck_expression(inference_root, argument.expression(), environment)
            })
            .collect();
        PrecheckedExpression::Deferred(DeferredExpression::Tuple {
            span: expression.span(),
            elements,
        })
    }

    /// Prechecks a nonempty parenthesized tuple in exact source order.
    ///
    /// The product remains deferred even when every child already has a known
    /// type. This is the one boundary at which an expected tuple type can flow
    /// to each ordinal independently; synthesizing here would prematurely
    /// default literals before a return, binding annotation, or call parameter
    /// supplies its context.
    pub(super) fn precheck_tuple_expression(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &TupleExpressionSyntax,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> PrecheckedExpression {
        assert!(
            !expression.elements().is_empty(),
            "empty tuple syntax takes the canonical Unit elaboration path"
        );

        let elements = expression
            .elements()
            .iter()
            .map(|element| self.precheck_expression(inference_root, element, environment))
            .collect::<Vec<_>>();
        PrecheckedExpression::Deferred(DeferredExpression::Tuple {
            span: expression.span(),
            elements,
        })
    }

    /// Synthesizes an ordered tuple only after all children become durable.
    ///
    /// Child synthesis still proceeds left to right after a failure so each
    /// source defect is owned by its ordinary expression checker. Unresolved
    /// contextual children keep the enclosing draft inside the active root;
    /// a tuple is never assembled around missing semantic meaning.
    pub(super) fn synthesize_tuple_expression(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        span: Span,
        elements: Vec<PrecheckedExpression>,
    ) -> CheckedExpressionDraft {
        let owner = self
            .solver
            .draft_owner(inference_root)
            .expect("tuple synthesis occurs inside the active inference root");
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
            return CheckedExpressionDraft::UnresolvedTuple { owner, span };
        }
        if checked_elements.iter().any(HIRExpression::contains_error) {
            return CheckedExpressionDraft::durable(
                owner,
                HIRExpression::Error(HIRErrorExpression::new(span, self.types.error())),
            );
        }

        let checked_type = match self.types.intern_tuple_type(
            checked_elements
                .iter()
                .map(HIRExpression::checked_type)
                .collect::<Vec<_>>(),
        ) {
            Ok(checked_type) => checked_type,
            Err(TypeStoreError::TupleElementIsNotDataType {
                ordinal,
                element_type,
            }) => {
                let type_name = format_diagnostic_display(&self.types.display(*element_type));
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "tuple values require data-valued elements",
                        Label::new(
                            checked_elements[ordinal].span(),
                            format!("this element denotes `{type_name}`, which is not a data type"),
                        ),
                    ),
                );
                return CheckedExpressionDraft::durable(
                    owner,
                    HIRExpression::Error(HIRErrorExpression::new(span, self.types.error())),
                );
            }
            Err(error) => {
                panic!("prechecked tuple children share one semantic type store: {error}")
            }
        };
        CheckedExpressionDraft::durable(
            owner,
            HIRExpression::Tuple(Box::new(HIRTupleExpression::new(
                &self.types,
                span,
                checked_elements,
                checked_type,
            ))),
        )
    }

    /// Checks tuple children against one expected structural product shape.
    ///
    /// Shape agreement is decided before any child is consumed. When it holds,
    /// every expected element type flows to the child at the same ordinal and
    /// the checked result uses the already-canonical destination identity.
    /// Other destinations first synthesize the tuple and then use the ordinary
    /// whole-value conversion path, preserving one central conversion policy.
    pub(super) fn coerce_tuple_expression(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        span: Span,
        elements: Vec<PrecheckedExpression>,
        expected_type: CheckedTypeTerm,
        visibility: ProviderVisibilityContext,
    ) -> CheckedExpressionDraft {
        let expected_elements = self
            .types
            .tuple_type_data(expected_type)
            .map(|tuple| tuple.elements().to_vec());
        let Some(expected_elements) =
            expected_elements.filter(|expected| expected.len() == elements.len())
        else {
            let synthesized = self.synthesize_tuple_expression(inference_root, span, elements);
            let Some(_) = synthesized.known_expression() else {
                return synthesized;
            };
            let synthesized = synthesized.into_subexpression(self, inference_root);
            return self.coerce_expression(
                inference_root,
                PrecheckedExpression::Checked(synthesized),
                expected_type,
                visibility,
            );
        };

        let owner = self
            .solver
            .draft_owner(inference_root)
            .expect("tuple coercion occurs inside the active inference root");
        let mut unresolved = false;
        let mut checked_elements = Vec::with_capacity(elements.len());
        for (element, expected_element) in elements.into_iter().zip(expected_elements) {
            let checked =
                self.coerce_expression(inference_root, element, expected_element, visibility);
            if checked.known_expression().is_none() {
                unresolved = true;
                continue;
            }
            checked_elements.push(checked.into_subexpression(self, inference_root));
        }
        if unresolved {
            return CheckedExpressionDraft::UnresolvedTuple { owner, span };
        }
        CheckedExpressionDraft::durable(
            owner,
            HIRExpression::Tuple(Box::new(HIRTupleExpression::new(
                &self.types,
                span,
                checked_elements,
                expected_type,
            ))),
        )
    }

    /// Checks one integer member as a direct structural tuple selection.
    ///
    /// A value base is materialized once before projection. A place base stays
    /// a place and acquires one structural path edge, allowing assignment to
    /// rebuild the enclosing tuple without manufacturing nominal-field
    /// identity.
    pub(super) fn precheck_tuple_element_projection(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &MemberAccessExpressionSyntax,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> PrecheckedExpression {
        assert!(
            expression.member_is_positional(),
            "tuple-element checking consumes only integer member syntax"
        );

        let base = self.precheck_expression(inference_root, expression.base(), environment);
        if base.contains_error() {
            return self.error_tuple_expression(expression.span());
        }
        match base {
            PrecheckedExpression::Place(place) => {
                let base_type = place.stored_type();
                let Some((ordinal, stored_type)) =
                    self.tuple_element_selection(inference_root, expression, base_type)
                else {
                    return self.error_tuple_expression(expression.span());
                };
                let projection = HIRTupleElementPlaceProjection::new(
                    &self.types,
                    expression.span(),
                    expression.member().span(),
                    ordinal,
                    base_type,
                    stored_type,
                );
                PrecheckedExpression::Place(place.project_tuple_element(projection))
            }
            base => {
                let base = self.synthesize_expression(inference_root, base);
                let Some(base_type) = base.known_expression().map(HIRExpression::checked_type)
                else {
                    return self.error_tuple_expression(expression.span());
                };
                let Some((ordinal, _)) =
                    self.tuple_element_selection(inference_root, expression, base_type)
                else {
                    return self.error_tuple_expression(expression.span());
                };
                let base = base.into_subexpression(self, inference_root);
                PrecheckedExpression::Checked(HIRExpression::TupleElementProjection(Box::new(
                    HIRTupleElementProjectionExpression::new(
                        &self.types,
                        expression.span(),
                        expression.member().span(),
                        base,
                        ordinal,
                    ),
                )))
            }
        }
    }

    /// Resolves one integer member against an already known base type.
    ///
    /// This shared selection boundary keeps value and place projections
    /// observationally identical: both accept the same ordinals, report the
    /// same source-backed diagnostics, and retain the same exact element type.
    fn tuple_element_selection(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &MemberAccessExpressionSyntax,
        base_type: CheckedTypeTerm,
    ) -> Option<(usize, CheckedTypeTerm)> {
        if base_type.contains_error() {
            return None;
        }
        let element_count = if self.types.is_builtin(base_type, BuiltinType::Unit) {
            0
        } else if let Some(tuple) = self.types.tuple_type_data(base_type) {
            tuple.elements().len()
        } else {
            let type_name = format_diagnostic_display(&self.types.display(base_type));
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "positional member access requires a tuple value",
                    Label::new(
                        expression.base().span(),
                        format!("this base has non-tuple type `{type_name}`"),
                    ),
                ),
            );
            return None;
        };
        let ordinal = self.tuple_element_ordinal(inference_root, expression, element_count)?;
        let stored_type = self
            .types
            .tuple_type_data(base_type)
            .expect("an in-range positional member has a nonempty tuple base")
            .elements()[ordinal];
        Some((ordinal, stored_type))
    }

    /// Decodes one member literal into the implementation's ordinal carrier.
    fn tuple_element_ordinal(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &MemberAccessExpressionSyntax,
        element_count: usize,
    ) -> Option<usize> {
        let text = expression.member().text();
        let magnitude = match decode_integer_literal_magnitude(text) {
            Ok(magnitude) => magnitude,
            Err(IntegerLiteralMagnitudeError::InvalidSpelling) => {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "invalid tuple element index",
                        Label::new(
                            expression.member().span(),
                            "use a non-negative integer literal without a sign",
                        ),
                    ),
                );
                return None;
            }
            Err(IntegerLiteralMagnitudeError::ExceedsPrototypeCarrier) => {
                self.emit_tuple_index_out_of_range(inference_root, expression, text, element_count);
                return None;
            }
        };
        let Some(ordinal) = usize::try_from(magnitude)
            .ok()
            .filter(|ordinal| *ordinal < element_count)
        else {
            self.emit_tuple_index_out_of_range(inference_root, expression, text, element_count);
            return None;
        };
        Some(ordinal)
    }

    /// Reports a mathematically invalid projection independent of host width.
    fn emit_tuple_index_out_of_range(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &MemberAccessExpressionSyntax,
        written_ordinal: &str,
        element_count: usize,
    ) {
        let label = element_count.checked_sub(1).map_or_else(
            || "the empty tuple has no elements".to_owned(),
            |upper_bound| format!("this tuple has elements 0 through {upper_bound}"),
        );
        self.emit_inference_diagnostic(
            inference_root,
            Diagnostic::new(
                Severity::Error,
                format!(
                    "tuple element index {written_ordinal} is out of range for {element_count} elements"
                ),
                Label::new(expression.member().span(), label),
            ),
        );
    }

    /// Produces typed recovery after the owning tuple diagnostic.
    fn error_tuple_expression(&self, span: Span) -> PrecheckedExpression {
        PrecheckedExpression::Checked(HIRExpression::Error(HIRErrorExpression::new(
            span,
            self.types.error(),
        )))
    }
}
