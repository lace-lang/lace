//! Checking simple `let` and `var` binding patterns inside one inference island.
//!
//! A simple binding combines three independent decisions. Its `let` or `var`
//! introducer determines place mutability; its optional ascription supplies an
//! expected data type to ordinary expression checking; and its named or
//! wildcard atom decides whether the resulting value acquires local identity
//! and storage. Keeping those decisions orthogonal lets every combination use
//! one initializer path and one durable HIR statement.
//!
//! Named bindings also cross a publication boundary. Their identity is
//! reserved before initializer checking, but their place becomes visible only
//! after the statement root has solved, zonked, and routed diagnostics. The
//! draft retained here carries the optional canonical ascribed type needed for
//! recovery if that root fails. Wildcards carry no identity and publish no
//! lexical meaning.

use lace_diagnostics::{format_diagnostic_display, Diagnostic, Label, Severity};
use lace_source::Span;
use lace_syntax::{
    BindingIntroducerSyntax, BindingStatementSyntax, ExpressionSyntax,
    SimpleBindingPatternAtomSyntax,
};

use super::{
    elaboration::CheckedExpressionDraft,
    local_scope::ReservedLocalBinding,
    locals::{HIRBindingPattern, HIRBindingStatement, HIRLocalBinding, LocalBindingMutability},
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

/// The named or wildcard pattern withheld until its initializer has zonked.
enum CheckedBindingPatternDraft {
    Named {
        reserved: ReservedLocalBinding,
        pattern_span: Span,
        mutability: LocalBindingMutability,
    },
    Wildcard {
        span: Span,
    },
}

/// One simple binding withheld from durable HIR until its statement root solves.
pub(super) struct CheckedBindingStatementDraft {
    owner: InferenceDraftOwner,
    span: Span,
    pattern: CheckedBindingPatternDraft,
    named_recovery_type: Option<CheckedTypeTerm>,
    initializer: CheckedExpressionDraft,
}

impl CheckedBindingStatementDraft {
    /// Returns a canonical ascribed type that may survive statement failure.
    ///
    /// `None` means either that the pattern is a wildcard or that a named
    /// binding inferred its type. The statement orchestrator already knows
    /// which case owns a reserved introduction and supplies error recovery for
    /// an inferred named failure.
    pub(super) fn named_recovery_type(&self) -> Option<CheckedTypeTerm> {
        self.named_recovery_type
    }

    /// Releases a binding whose initializer no longer contains inference state.
    pub(super) fn zonk(
        self,
        checker: &SemanticChecker<'_>,
        solved: &SolvedInferenceRoot,
    ) -> Result<HIRBindingStatement, SolverError> {
        checker.solver.validate_draft_owner(solved, self.owner)?;
        let initializer = self.initializer.zonk(checker, solved)?;
        let pattern = match self.pattern {
            CheckedBindingPatternDraft::Named {
                reserved,
                pattern_span,
                mutability,
            } => {
                let stored_type = self
                    .named_recovery_type
                    .unwrap_or_else(|| initializer.checked_type());
                if !initializer.contains_error() {
                    debug_assert_eq!(
                        stored_type,
                        initializer.checked_type(),
                        "a successful ascribed initializer must have its canonical destination type"
                    );
                }
                debug_assert!(
                    checker.types.is_data_type(stored_type) || stored_type.contains_error(),
                    "a durable named local must store a data type or diagnosed recovery"
                );
                HIRBindingPattern::Named(HIRLocalBinding::new(
                    reserved,
                    pattern_span,
                    stored_type,
                    mutability,
                ))
            }
            CheckedBindingPatternDraft::Wildcard { span } => HIRBindingPattern::Wildcard { span },
        };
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
    /// Checks one simple binding without publishing named meaning.
    ///
    /// An ascription resolves to a canonical data type before it supplies the
    /// expected type to [`Self::fully_check_expression`]. Without an
    /// ascription, synthesis chooses contextual defaults and inserts a place
    /// read when needed. Only a named inferred result has the additional data
    /// requirement, because a wildcard does not create storage.
    pub(super) fn check_simple_binding_statement(
        &mut self,
        statement_root: &ActiveInferenceRoot,
        statement: &BindingStatementSyntax,
        reserved_binding: Option<ReservedLocalBinding>,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> Option<CheckedBindingStatementDraft> {
        let mutability = local_binding_mutability(statement.introducer());
        let pattern = match statement.pattern().atom() {
            SimpleBindingPatternAtomSyntax::Identifier(_) => CheckedBindingPatternDraft::Named {
                reserved: reserved_binding
                    .expect("every named binding reserves stable identity before checking"),
                pattern_span: statement.pattern().span(),
                mutability,
            },
            SimpleBindingPatternAtomSyntax::Wildcard(_) => {
                assert!(
                    reserved_binding.is_none(),
                    "a wildcard binding must not reserve local identity"
                );
                CheckedBindingPatternDraft::Wildcard {
                    span: statement.pattern().span(),
                }
            }
        };

        let ascribed_type = statement.pattern().type_ascription().map(|ascription| {
            self.resolve_binding_type_ascription(
                statement_root,
                ascription.type_expression(),
                environment,
            )
        });
        if ascribed_type.is_some_and(|checked_type| checked_type.contains_error()) {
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

        let inferred_named_pattern =
            matches!(&pattern, CheckedBindingPatternDraft::Named { .. }) && ascribed_type.is_none();
        if inferred_named_pattern {
            if let Some(initializer) = initializer.known_expression() {
                let stored_type = initializer.checked_type();
                if !stored_type.contains_error() && !self.types.is_data_type(stored_type) {
                    let stored_type = format_diagnostic_display(&self.types.display(stored_type));
                    self.emit_inference_diagnostic(
                        statement_root,
                        Diagnostic::new(
                            Severity::Error,
                            "binding initializer must produce a data value",
                            Label::new(
                                statement.initializer().span(),
                                format!("`{stored_type}` is not a data type"),
                            ),
                        ),
                    );
                    return None;
                }
            }
        }

        let owner = self
            .solver
            .draft_owner(statement_root)
            .expect("a binding draft belongs to its statement root");
        Some(CheckedBindingStatementDraft {
            owner,
            span: statement.span(),
            named_recovery_type: if matches!(&pattern, CheckedBindingPatternDraft::Named { .. }) {
                ascribed_type
            } else {
                None
            },
            pattern,
            initializer,
        })
    }

    /// Resolves a binding annotation with function-local shadowing first.
    ///
    /// Active locals categorically block declaration lookup even when an outer
    /// builtin or alias has the same spelling. The binding currently being
    /// introduced is deliberately absent from the active prefix, so its own
    /// annotation retains the ordinary outer meaning of that name.
    fn resolve_binding_type_ascription(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        type_expression: &ExpressionSyntax,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> CheckedTypeTerm {
        if let ExpressionSyntax::Identifier(identifier) = type_expression.unparenthesized() {
            let name = identifier.name().text();
            if let Some(local) = environment.find_active_local_type_shadow(name) {
                if local.stored_type.contains_error() {
                    return self.types.error();
                }
                let stored_type = format_diagnostic_display(&self.types.display(local.stored_type));
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        format!("local binding `{name}` does not denote a type"),
                        Label::new(
                            identifier.span(),
                            format!("this name resolves to a local place storing `{stored_type}`"),
                        ),
                    )
                    .with_secondary_label(Label::new(
                        local.introduction_span,
                        "the local binding is introduced here",
                    )),
                );
                return self.types.error();
            }
        }

        let checked_type = self.resolve_rigid_type_expression(
            inference_root,
            type_expression,
            environment.body_scope,
            environment.generic_parameters,
        );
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
