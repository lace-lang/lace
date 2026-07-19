//! Contextual completion of source expressions into checked HIR.
//!
//! Expression syntax does not always contain enough information to select one
//! semantic type.  Integer and string literals, for example, depend on an
//! expected type when one is available and otherwise use language-defined
//! defaults.  This module makes that intermediate state explicit:
//!
//! ```text
//! syntax -> prechecked (checked or deferred) -> checked HIR
//! ```
//!
//! A [`PrecheckedExpression`] may already contain checked HIR, but deferred
//! syntax cannot enter HIR until either coercion supplies an expected type or
//! synthesis selects an unambiguous type.  Keeping those operations as the
//! only completion boundary prevents later lowering stages from encountering
//! partially checked terms.

use lace_diagnostics::{format_diagnostic_display, Diagnostic, Label, Severity};
use lace_source::Span;
use lace_syntax::ExpressionSyntax;

use super::{
    BuiltinType, CheckedTypeTerm, FunctionBodyEnvironment, HIRErrorExpression, HIRExpression,
    HIRIntegerLiteralExpression, SemanticChecker,
};

/// The result of bottom-up expression checking before context is imposed.
///
/// Checked HIR embeds directly in this representation.  The reverse direction
/// is intentionally impossible: a [`DeferredExpression`] must pass through
/// [`SemanticChecker::coerce_expression`] or
/// [`SemanticChecker::synthesize_expression`] before it can enter HIR.
pub(super) enum PrecheckedExpression {
    /// A term whose declaration meaning and semantic type are already known.
    Checked(HIRExpression),
    /// A term that still needs an expected or default type.
    Deferred(DeferredExpression),
}

impl PrecheckedExpression {
    /// Returns the source span shared by either elaboration state.
    pub(super) fn span(&self) -> Span {
        match self {
            Self::Checked(expression) => expression.span(),
            Self::Deferred(expression) => expression.span(),
        }
    }
}

/// Source meaning that cannot yet be represented as checked HIR.
///
/// This enum contains only genuinely contextual cases.  Invalid source emits
/// its owning diagnostic during prechecking and becomes a checked HIR error
/// value, so error recovery never masquerades as a third elaboration state.
pub(super) enum DeferredExpression {
    /// An empty array literal waiting for an expected element type.
    EmptyArray { span: Span },
    /// An integer literal waiting for a contextual integer type or defaulting
    /// to Lace's platform integer type during synthesis.
    Integer { span: Span, text: String },
    /// A string literal waiting for the future bootstrap `String` type.
    String {
        span: Span,
        #[allow(
            dead_code,
            reason = "source spelling is preserved now for later String literal materialization"
        )]
        text: String,
    },
}

impl DeferredExpression {
    /// Returns the source span of the deferred syntax.
    fn span(&self) -> Span {
        match self {
            Self::EmptyArray { span } | Self::Integer { span, .. } | Self::String { span, .. } => {
                *span
            }
        }
    }
}

impl<'syntax> SemanticChecker<'syntax> {
    /// Completes one expression against an expected type.
    ///
    /// This definition is deliberately the literal composition promised by
    /// the elaboration contract.  Callers must not create a parallel path that
    /// adapts expression types without passing through coercion.
    pub(super) fn fully_check_expression(
        &mut self,
        expression: &ExpressionSyntax,
        expected_type: CheckedTypeTerm,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> HIRExpression {
        let expression = self.precheck_expression(expression, environment);

        self.coerce_expression(expression, expected_type)
    }

    /// Performs context-independent work and preserves contextual syntax.
    pub(super) fn precheck_expression(
        &mut self,
        expression: &ExpressionSyntax,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> PrecheckedExpression {
        match expression {
            ExpressionSyntax::EmptyArrayLiteral(expression) => {
                PrecheckedExpression::Deferred(DeferredExpression::EmptyArray {
                    span: expression.span(),
                })
            }
            ExpressionSyntax::IntegerLiteral(expression) => {
                PrecheckedExpression::Deferred(DeferredExpression::Integer {
                    span: expression.span(),
                    text: expression.token().text().to_owned(),
                })
            }
            ExpressionSyntax::StringLiteral(expression) => {
                PrecheckedExpression::Deferred(DeferredExpression::String {
                    span: expression.span(),
                    text: expression.token().text().to_owned(),
                })
            }
            ExpressionSyntax::Identifier(expression) => {
                self.precheck_identifier_expression(expression, environment)
            }
            ExpressionSyntax::Call(expression) => {
                self.precheck_call_expression(expression, environment)
            }
            ExpressionSyntax::GenericApplication(_) | ExpressionSyntax::MemberAccess(_) => {
                self.emit_diagnostic(Diagnostic::new(
                    Severity::Error,
                    "this postfix expression form is not implemented yet",
                    Label::new(
                        expression.span(),
                        "the parser preserves this expression, but semantic checking is not available yet",
                    ),
                ));
                PrecheckedExpression::Checked(HIRExpression::Error(HIRErrorExpression::new(
                    expression.span(),
                    self.types.error(),
                )))
            }
            ExpressionSyntax::InfixOperatorSequence(_) => {
                self.emit_diagnostic(Diagnostic::new(
                    Severity::Error,
                    "runtime operator expressions are not implemented yet",
                    Label::new(
                        expression.span(),
                        "the prototype resolves `+` only while checking compile-time generic arguments",
                    ),
                ));
                PrecheckedExpression::Checked(HIRExpression::Error(HIRErrorExpression::new(
                    expression.span(),
                    self.types.error(),
                )))
            }
        }
    }

    /// Completes a prechecked expression using a required destination type.
    ///
    /// The current prototype recognizes exact type identity and the two
    /// compiler-known integer literal targets.  Later conversion witnesses
    /// extend this single bottleneck rather than adding adaptation to callers.
    pub(super) fn coerce_expression(
        &mut self,
        expression: PrecheckedExpression,
        expected_type: CheckedTypeTerm,
    ) -> HIRExpression {
        if expected_type.contains_error() {
            return HIRExpression::Error(HIRErrorExpression::new(
                expression.span(),
                self.types.error(),
            ));
        }

        match expression {
            PrecheckedExpression::Checked(HIRExpression::Error(expression)) => {
                // Error HIR is poison even when it carries a useful recovery
                // type.  The operation that created the node already owns its
                // diagnostic; contextual completion changes only the recovery
                // type and must not manufacture a mismatch cascade.
                HIRExpression::Error(HIRErrorExpression::new(expression.span(), expected_type))
            }
            PrecheckedExpression::Checked(expression) => {
                if expression.checked_type().contains_error() {
                    // The diagnostic that poisoned this expression's type is
                    // already owned by the operation that established it.
                    // Coercion supplies a recovery type, not a second mismatch
                    // involving the internal error sentinel.
                    HIRExpression::Error(HIRErrorExpression::new(expression.span(), expected_type))
                } else if expression.checked_type() == expected_type {
                    expression
                } else {
                    self.emit_diagnostic(Diagnostic::new(
                        Severity::Error,
                        format!(
                            "expected `{}`, found `{}`",
                            format_diagnostic_display(&self.types.display(expected_type)),
                            format_diagnostic_display(
                                &self.types.display(expression.checked_type())
                            )
                        ),
                        Label::new(expression.span(), "expression has the wrong type"),
                    ));

                    HIRExpression::Error(HIRErrorExpression::new(expression.span(), expected_type))
                }
            }
            PrecheckedExpression::Deferred(DeferredExpression::EmptyArray { span }) => {
                self.emit_diagnostic(Diagnostic::new(
                    Severity::Error,
                    format!(
                        "cannot check an empty array literal against `{}` yet",
                        format_diagnostic_display(&self.types.display(expected_type))
                    ),
                    Label::new(
                        span,
                        "contextual empty-array elaboration is not implemented yet",
                    ),
                ));

                HIRExpression::Error(HIRErrorExpression::new(span, expected_type))
            }
            PrecheckedExpression::Deferred(DeferredExpression::Integer { span, text })
                if self.types.is_builtin(expected_type, BuiltinType::Int)
                    || self.types.is_builtin(expected_type, BuiltinType::Int32) =>
            {
                HIRExpression::IntegerLiteral(HIRIntegerLiteralExpression {
                    span,
                    text,
                    checked_type: expected_type,
                })
            }
            PrecheckedExpression::Deferred(DeferredExpression::Integer { span, .. }) => {
                self.emit_diagnostic(Diagnostic::new(
                    Severity::Error,
                    format!(
                        "expected `{}`, found integer literal",
                        format_diagnostic_display(&self.types.display(expected_type))
                    ),
                    Label::new(span, "expression has the wrong type"),
                ));

                HIRExpression::Error(HIRErrorExpression::new(span, expected_type))
            }
            PrecheckedExpression::Deferred(DeferredExpression::String { span, .. }) => {
                self.emit_diagnostic(Diagnostic::new(
                    Severity::Error,
                    format!(
                        "expected `{}`, found string literal",
                        format_diagnostic_display(&self.types.display(expected_type))
                    ),
                    Label::new(span, "expression has the wrong type"),
                ));

                HIRExpression::Error(HIRErrorExpression::new(span, expected_type))
            }
        }
    }

    /// Completes a prechecked expression without an expected type.
    ///
    /// Checked terms pass through unchanged.  Contextual terms use their
    /// language defaults when the bootstrap type vocabulary can express them;
    /// otherwise synthesis diagnoses the capability boundary and produces
    /// checked error recovery.
    pub(super) fn synthesize_expression(
        &mut self,
        expression: PrecheckedExpression,
    ) -> HIRExpression {
        match expression {
            PrecheckedExpression::Checked(expression) => expression,
            PrecheckedExpression::Deferred(DeferredExpression::EmptyArray { span }) => {
                self.emit_diagnostic(
                    Diagnostic::new(
                        Severity::Error,
                        "cannot infer the element type of an empty array literal",
                        Label::new(
                            span,
                            "empty array literal has no elements from which to infer a type",
                        ),
                    )
                    .with_note(
                        "add a type annotation that provides the array element type, such as `let _: Array<_, Int> = []`",
                    ),
                );

                HIRExpression::Error(HIRErrorExpression::new(span, self.types.error()))
            }
            PrecheckedExpression::Deferred(DeferredExpression::Integer { span, text }) => {
                HIRExpression::IntegerLiteral(HIRIntegerLiteralExpression {
                    span,
                    text,
                    checked_type: self.types.int(),
                })
            }
            PrecheckedExpression::Deferred(DeferredExpression::String { span, .. }) => {
                self.emit_diagnostic(Diagnostic::new(
                    Severity::Error,
                    "cannot synthesize the default type of this string literal yet",
                    Label::new(
                        span,
                        "the prototype bootstrap does not define the `String` type",
                    ),
                ));
                HIRExpression::Error(HIRErrorExpression::new(span, self.types.error()))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use lace_source::{BytePosition, SourceManager};

    use super::*;

    fn test_span(text: &str) -> Span {
        let mut sources = SourceManager::new();
        let source_id = sources.add_source("elaboration-test.lace", text);
        let source = sources.source(source_id).expect("test source should exist");

        source
            .span(BytePosition::new(0), source.text().end_position())
            .expect("the test text should form one valid span")
    }

    #[test]
    fn integer_synthesis_uses_the_documented_default_type() {
        let mut checker = SemanticChecker::new(&[], &[]);
        let span = test_span("42");
        let expression = PrecheckedExpression::Deferred(DeferredExpression::Integer {
            span,
            text: "42".to_owned(),
        });

        let HIRExpression::IntegerLiteral(expression) = checker.synthesize_expression(expression)
        else {
            panic!("integer synthesis should produce checked literal HIR");
        };

        assert_eq!(expression.span(), span);
        assert_eq!(expression.text(), "42");
        assert_eq!(expression.checked_type(), checker.types.int());
        assert!(checker.diagnostics.is_empty());
    }

    #[test]
    fn synthesis_passes_an_already_checked_expression_through_unchanged() {
        let mut checker = SemanticChecker::new(&[], &[]);
        let checked = HIRExpression::IntegerLiteral(HIRIntegerLiteralExpression {
            span: test_span("7"),
            text: "7".to_owned(),
            checked_type: checker.types.int(),
        });

        let synthesized =
            checker.synthesize_expression(PrecheckedExpression::Checked(checked.clone()));

        assert_eq!(synthesized, checked);
        assert!(checker.diagnostics.is_empty());
    }

    #[test]
    fn coercing_error_typed_hir_changes_only_its_recovery_type() {
        let mut checker = SemanticChecker::new(&[], &[]);
        let span = test_span("missing");
        let poisoned = HIRExpression::Error(HIRErrorExpression::new(span, checker.types.error()));
        let expected_type = checker.types.int32();

        let HIRExpression::Error(recovered) =
            checker.coerce_expression(PrecheckedExpression::Checked(poisoned), expected_type)
        else {
            panic!("poisoned HIR should remain checked error recovery");
        };

        assert_eq!(recovered.span(), span);
        assert_eq!(recovered.checked_type(), expected_type);
        assert!(
            checker.diagnostics.is_empty(),
            "coercion must not duplicate the diagnostic that created poison"
        );
    }
}
