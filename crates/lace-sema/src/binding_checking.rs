//! Checking local binding patterns inside one inference island.
//!
//! A binding statement evaluates one initializer and then applies an
//! irrefutable receiver shape. The introducer selects one mutability policy for
//! every named leaf; a whole-pattern ascription supplies one expected data
//! type; and identifier, wildcard, or tuple structure decides which parts of
//! the resulting value acquire local identity and storage.
//!
//! Named leaves also cross a publication boundary. Semantic traversal reserves
//! all of their identities in source order before checking the initializer, but
//! none becomes visible until the complete statement root has solved and
//! zonked. The pattern draft therefore carries the exact canonical type of each
//! leaf. A tuple draft additionally records structural element order, allowing
//! lowering to evaluate the initializer once and project it without repeating
//! type analysis.
//!
//! The first tuple-binding subset accepts one outer tuple with at least two
//! identifier or wildcard leaves. The parser preserves nested tuples and child
//! ascriptions, but this checker diagnoses those forms deliberately. This
//! boundary supplies the product decomposition needed by `divmod` without
//! introducing general pattern matching or underspecified recursive
//! bidirectional ascription rules.

use lace_diagnostics::{format_diagnostic_display, Diagnostic, Label, Severity};
use lace_source::Span;
use lace_syntax::{
    BindingIntroducerSyntax, BindingPatternKindSyntax, BindingPatternSyntax,
    BindingStatementSyntax, ExpressionSyntax,
};

use super::{
    elaboration::CheckedExpressionDraft,
    local_scope::ReservedLocalBinding,
    locals::{
        HIRBindingPattern, HIRBindingStatement, HIRLocalBinding, HIRTupleBindingPattern,
        LocalBindingMutability,
    },
    solver::{ActiveInferenceRoot, InferenceDraftOwner, SolvedInferenceRoot, SolverError},
    CheckedTypeTerm, FunctionBodyEnvironment, SemanticChecker,
};

/// Converts source binding syntax into the durable semantic access policy.
///
/// Keeping this translation at the binding-checking boundary gives successful
/// HIR and failed-binding recovery one shared account of `let` versus `var`.
pub(super) fn local_binding_mutability(
    introducer: &BindingIntroducerSyntax,
) -> LocalBindingMutability {
    match introducer {
        BindingIntroducerSyntax::Let(_) => LocalBindingMutability::Immutable,
        BindingIntroducerSyntax::Var(_) => LocalBindingMutability::Mutable,
    }
}

/// A checked pattern withheld until its initializer has zonked.
enum CheckedBindingPatternDraft {
    Named {
        reserved: ReservedLocalBinding,
        pattern_span: Span,
        stored_type: CheckedTypeTerm,
        mutability: LocalBindingMutability,
    },
    Wildcard {
        span: Span,
    },
    Tuple {
        span: Span,
        checked_type: CheckedTypeTerm,
        elements: Vec<CheckedBindingPatternDraft>,
    },
}

impl CheckedBindingPatternDraft {
    /// Appends named leaf types in source pattern order.
    fn collect_named_recovery_types(&self, types: &mut Vec<CheckedTypeTerm>) {
        match self {
            Self::Named { stored_type, .. } => types.push(*stored_type),
            Self::Wildcard { .. } => {}
            Self::Tuple { elements, .. } => {
                for element in elements {
                    element.collect_named_recovery_types(types);
                }
            }
        }
    }

    /// Converts inference-free pattern meaning into durable HIR.
    fn into_hir(self) -> HIRBindingPattern {
        match self {
            Self::Named {
                reserved,
                pattern_span,
                stored_type,
                mutability,
            } => HIRBindingPattern::Named(HIRLocalBinding::new(
                reserved,
                pattern_span,
                stored_type,
                mutability,
            )),
            Self::Wildcard { span } => HIRBindingPattern::Wildcard { span },
            Self::Tuple {
                span,
                checked_type,
                elements,
            } => HIRBindingPattern::Tuple(HIRTupleBindingPattern::new(
                span,
                checked_type,
                elements
                    .into_iter()
                    .map(CheckedBindingPatternDraft::into_hir)
                    .collect(),
            )),
        }
    }
}

/// One binding withheld from durable HIR until its statement root solves.
pub(super) struct CheckedBindingStatementDraft {
    owner: InferenceDraftOwner,
    span: Span,
    pattern: CheckedBindingPatternDraft,
    initializer: CheckedExpressionDraft,
}

impl CheckedBindingStatementDraft {
    /// Returns canonical types that may survive statement failure.
    ///
    /// Pattern checking has already related every named leaf to the complete
    /// initializer type. Retaining those types suppresses cascades after a
    /// later inference-root failure while preserving source-order alignment
    /// with the statement's reserved introductions.
    pub(super) fn named_recovery_types(&self) -> Vec<CheckedTypeTerm> {
        let mut types = Vec::new();
        self.pattern.collect_named_recovery_types(&mut types);
        types
    }

    /// Releases a binding whose initializer no longer contains inference state.
    pub(super) fn zonk(
        self,
        checker: &SemanticChecker<'_>,
        solved: &SolvedInferenceRoot,
    ) -> Result<HIRBindingStatement, SolverError> {
        checker.solver.validate_draft_owner(solved, self.owner)?;
        let initializer = self.initializer.zonk(checker, solved)?;
        let pattern = self.pattern.into_hir();
        let control_flow_summary = checker.summarize_expression_control_flow(&initializer);

        Ok(HIRBindingStatement::new(
            self.span,
            pattern,
            initializer,
            control_flow_summary,
        ))
    }
}

impl<'syntax> SemanticChecker<'syntax> {
    /// Checks one binding without publishing any named leaf.
    ///
    /// An ascription resolves to a canonical data type before it supplies the
    /// expected type to ordinary expression checking. Without an ascription,
    /// synthesis chooses contextual defaults. The resulting source type then
    /// checks the complete irrefutable pattern and assigns exact tuple element
    /// types to its leaves.
    pub(super) fn check_binding_statement_pattern(
        &mut self,
        statement_root: &ActiveInferenceRoot,
        statement: &BindingStatementSyntax,
        reserved_bindings: &[ReservedLocalBinding],
        environment: &FunctionBodyEnvironment<'_>,
    ) -> Option<CheckedBindingStatementDraft> {
        if !self.validate_initial_tuple_pattern_subset(statement_root, statement.pattern()) {
            return None;
        }

        let ascribed_type = statement.pattern().type_ascription().map(|ascription| {
            self.resolve_binding_type_ascription(
                statement_root,
                ascription.type_expression(),
                environment,
            )
        });
        if ascribed_type.is_some_and(CheckedTypeTerm::contains_error) {
            return None;
        }

        let initializer = if let Some(expected_type) = ascribed_type {
            self.fully_check_expression(
                statement_root,
                statement.initializer(),
                expected_type,
                environment,
            )
        } else {
            let initializer =
                self.precheck_expression(statement_root, statement.initializer(), environment);
            self.synthesize_expression(statement_root, initializer)
        };
        let Some(initializer_expression) = initializer.known_expression() else {
            // The root owns the missing-context or unsolved-inference
            // diagnostic. No durable pattern can be formed from an unresolved
            // source type, and every reserved name receives error recovery.
            return None;
        };
        let initializer_type = initializer_expression.checked_type();
        let mut reserved_bindings = reserved_bindings.iter().cloned();
        let mutability = local_binding_mutability(statement.introducer());
        let pattern = self.check_binding_pattern_shape(
            statement_root,
            statement.pattern(),
            initializer_type,
            statement.initializer().span(),
            mutability,
            &mut reserved_bindings,
        )?;
        assert!(
            reserved_bindings.next().is_none(),
            "pattern checking consumes every reserved named leaf exactly once"
        );

        let owner = self
            .solver
            .draft_owner(statement_root)
            .expect("a binding draft belongs to its statement root");
        Some(CheckedBindingStatementDraft {
            owner,
            span: statement.span(),
            pattern,
            initializer,
        })
    }

    /// Restricts recursively parsed syntax to one outer product of simple leaves.
    fn validate_initial_tuple_pattern_subset(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        pattern: &BindingPatternSyntax,
    ) -> bool {
        let BindingPatternKindSyntax::Tuple(tuple) = pattern.kind() else {
            return true;
        };

        for element in tuple.elements() {
            if let Some(ascription) = element.type_ascription() {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "tuple-element type ascriptions are not implemented yet",
                        Label::new(
                            ascription.span(),
                            "ascribe the complete tuple binding pattern instead",
                        ),
                    ),
                );
                return false;
            }
            if let BindingPatternKindSyntax::Tuple(nested) = element.kind() {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "nested tuple binding patterns are not implemented yet",
                        Label::new(
                            nested.span(),
                            "bind this nested tuple as one local and destructure it separately",
                        ),
                    ),
                );
                return false;
            }
        }

        true
    }

    /// Relates one source pattern to an exact, already-checked data type.
    fn check_binding_pattern_shape(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        pattern: &BindingPatternSyntax,
        checked_type: CheckedTypeTerm,
        initializer_span: Span,
        mutability: LocalBindingMutability,
        reserved_bindings: &mut impl Iterator<Item = ReservedLocalBinding>,
    ) -> Option<CheckedBindingPatternDraft> {
        match pattern.kind() {
            BindingPatternKindSyntax::Identifier(_) => {
                if !checked_type.contains_error() && !self.types.is_data_type(checked_type) {
                    self.diagnose_non_data_binding_initializer(
                        inference_root,
                        initializer_span,
                        checked_type,
                    );
                    return None;
                }
                Some(CheckedBindingPatternDraft::Named {
                    reserved: reserved_bindings
                        .next()
                        .expect("every named pattern leaf reserves stable identity"),
                    pattern_span: pattern.span(),
                    stored_type: checked_type,
                    mutability,
                })
            }
            BindingPatternKindSyntax::Wildcard(_) => Some(CheckedBindingPatternDraft::Wildcard {
                span: pattern.span(),
            }),
            BindingPatternKindSyntax::Tuple(_) => self.check_tuple_binding_pattern_shape(
                inference_root,
                pattern,
                checked_type,
                initializer_span,
                mutability,
                reserved_bindings,
            ),
        }
    }

    /// Checks product identity and assigns one canonical type to each ordinal.
    fn check_tuple_binding_pattern_shape(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        pattern: &BindingPatternSyntax,
        checked_type: CheckedTypeTerm,
        initializer_span: Span,
        mutability: LocalBindingMutability,
        reserved_bindings: &mut impl Iterator<Item = ReservedLocalBinding>,
    ) -> Option<CheckedBindingPatternDraft> {
        let BindingPatternKindSyntax::Tuple(tuple) = pattern.kind() else {
            unreachable!("only tuple binding patterns reach tuple shape checking")
        };
        if checked_type.contains_error() {
            return None;
        }
        let Some(tuple_type) = self.types.tuple_type_data(checked_type) else {
            let actual = format_diagnostic_display(&self.types.display(checked_type));
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "tuple binding pattern requires a tuple initializer",
                    Label::new(
                        tuple.span(),
                        format!("this pattern cannot decompose `{actual}`"),
                    ),
                ),
            );
            return None;
        };
        if tuple.elements().len() != tuple_type.elements().len() {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "tuple binding pattern has the wrong number of elements",
                    Label::new(
                        tuple.span(),
                        format!(
                            "this pattern has {} elements, but `{}` has {}",
                            tuple.elements().len(),
                            format_diagnostic_display(&self.types.display(checked_type)),
                            tuple_type.elements().len()
                        ),
                    ),
                ),
            );
            return None;
        }

        let elements = tuple
            .elements()
            .iter()
            .zip(tuple_type.elements())
            .map(|(element, element_type)| {
                self.check_binding_pattern_shape(
                    inference_root,
                    element,
                    *element_type,
                    initializer_span,
                    mutability,
                    reserved_bindings,
                )
            })
            .collect::<Option<Vec<_>>>()?;
        Some(CheckedBindingPatternDraft::Tuple {
            span: pattern.span(),
            checked_type,
            elements,
        })
    }

    /// Diagnoses a named local that would store a compile-time term.
    fn diagnose_non_data_binding_initializer(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        initializer_span: Span,
        checked_type: CheckedTypeTerm,
    ) {
        let checked_type = format_diagnostic_display(&self.types.display(checked_type));
        self.emit_inference_diagnostic(
            inference_root,
            Diagnostic::new(
                Severity::Error,
                "binding initializer must produce a data value",
                Label::new(
                    initializer_span,
                    format!("`{checked_type}` is not a data type"),
                ),
            ),
        );
    }

    /// Resolves a binding annotation with function-local shadowing first.
    ///
    /// Active locals categorically block declaration lookup even when an outer
    /// builtin or alias has the same spelling. Names in the current pattern are
    /// deliberately absent from the active prefix, so their annotation retains
    /// the ordinary outer meaning of those names.
    fn resolve_binding_type_ascription(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        type_expression: &ExpressionSyntax,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> CheckedTypeTerm {
        let checked_type =
            self.resolve_body_type_expression(inference_root, type_expression, environment);
        if checked_type.contains_error() {
            return checked_type;
        }
        if self.types.is_data_type(checked_type) {
            return checked_type;
        }
        if self.types.is_function_type(checked_type) {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "binding storage for function values is not implemented yet",
                    Label::new(
                        type_expression.span(),
                        "this is a valid function type, but locals cannot store first-class function values yet",
                    ),
                ),
            );
            return self.types.error();
        }

        let checked_type_display = format_diagnostic_display(&self.types.display(checked_type));
        self.emit_inference_diagnostic(
            inference_root,
            Diagnostic::new(
                Severity::Error,
                "binding type ascription must denote a data type",
                Label::new(
                    type_expression.span(),
                    format!("`{checked_type_display}` is not a data type"),
                ),
            ),
        );
        self.types.error()
    }
}
