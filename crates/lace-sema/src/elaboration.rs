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
    solver::{RelationEnforcement, TypeConvertibilityEvidence},
    BuiltinType, CheckedTypeTerm, FunctionBodyEnvironment, HIRCoercionExpression,
    HIRErrorExpression, HIRExpression, HIRIntegerLiteralExpression, SemanticChecker,
    TypeConvertibilityWitness,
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
    /// Already-checked operands classify identity and representation-preserving
    /// true subtyping into explicit witnesses. Deferred integer literals follow
    /// the distinct materialization path for the two compiler-known targets.
    /// Later conversion witnesses extend this single bottleneck rather than
    /// adding adaptation to callers.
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
                self.coerce_checked_expression(expression, expected_type)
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

    /// Applies contextual type convertibility to one complete checked operand.
    ///
    /// Ground enforcement is a pure observation of current type knowledge. A
    /// durable proof becomes explicit HIR evidence; refuted or indeterminate
    /// types produce the source mismatch; poison retains recovery without
    /// duplicating the diagnostic that introduced it. Deferred evidence cannot
    /// enter HIR and is reserved for later inference-island integration.
    fn coerce_checked_expression(
        &mut self,
        expression: HIRExpression,
        expected_type: CheckedTypeTerm,
    ) -> HIRExpression {
        if expression.checked_type().contains_error() {
            return HIRExpression::Error(HIRErrorExpression::new(expression.span(), expected_type));
        }

        let source_type = expression.checked_type();
        let enforcement = self
            .solver
            .enforce_checked_type_convertibility(&self.types, source_type, expected_type)
            .expect("checked coercion endpoints must belong to this semantic program");

        match enforcement {
            RelationEnforcement::Proven(TypeConvertibilityEvidence::Ground(witness)) => {
                apply_type_convertibility_witness(expression, witness)
            }
            RelationEnforcement::Proven(TypeConvertibilityEvidence::Reflexive) => {
                unreachable!("checked ground convertibility must produce durable evidence")
            }
            RelationEnforcement::Refuted | RelationEnforcement::Indeterminate => {
                self.emit_diagnostic(Diagnostic::new(
                    Severity::Error,
                    format!(
                        "expected `{}`, found `{}`",
                        format_diagnostic_display(&self.types.display(expected_type)),
                        format_diagnostic_display(&self.types.display(source_type))
                    ),
                    Label::new(expression.span(), "expression has the wrong type"),
                ));

                HIRExpression::Error(HIRErrorExpression::new(expression.span(), expected_type))
            }
            RelationEnforcement::Poisoned => {
                HIRExpression::Error(HIRErrorExpression::new(expression.span(), expected_type))
            }
            RelationEnforcement::Deferred(_) => {
                unreachable!("checked ground coercion cannot defer a solver obligation")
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

/// Records selected evidence around the checked operand it proves convertible.
///
/// Witness application is pure: ownership and relation classification have
/// already happened, and checked HIR construction verifies the remaining
/// source-type agreement.
fn apply_type_convertibility_witness(
    expression: HIRExpression,
    witness: TypeConvertibilityWitness,
) -> HIRExpression {
    HIRExpression::Coercion(Box::new(HIRCoercionExpression::new(expression, witness)))
}

#[cfg(test)]
mod tests {
    use lace_literate::TokenRange;
    use lace_source::{BytePosition, SourceManager};

    use super::*;
    use crate::{
        check_module, CheckedProgram, HIRDeclaration, HIRStatement,
        TypeConvertibilityClassification, UniverseLevel,
    };

    fn test_span(text: &str) -> Span {
        let mut sources = SourceManager::new();
        let source_id = sources.add_source("elaboration-test.lace", text);
        let source = sources.source(source_id).expect("test source should exist");

        source
            .span(BytePosition::new(0), source.text().end_position())
            .expect("the test text should form one valid span")
    }

    fn checked_test_program(text: &str) -> CheckedProgram {
        let mut sources = SourceManager::new();
        let source_id = sources.add_source("elaboration-test.lace", text);
        let source = sources.source(source_id).expect("test source should exist");
        let whole_file_span = source
            .span(BytePosition::new(0), source.text().end_position())
            .expect("the test text should form one valid span");
        let lexed =
            lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
        let module =
            lace_syntax::parse_module_chunk(&lexed, TokenRange::new(0, lexed.tokens().len()))
                .expect("test source should parse");

        check_module(&module).expect("test source should check")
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

    #[test]
    fn checked_true_subtype_coercion_records_its_witness_and_derived_endpoints() {
        let checked = checked_test_program("func selected_type<T>() -> Type { return T }\n");
        let [HIRDeclaration::Generic(generic)] = checked.modules()[0].declarations() else {
            panic!("test source should produce one generic declaration");
        };
        let HIRDeclaration::Function(function) = generic.inner_declaration() else {
            panic!("the generic should wrap one function");
        };
        let [HIRStatement::Return(return_statement)] = function.body().statements() else {
            panic!("the test function should contain one return statement");
        };
        let HIRExpression::Coercion(identity_coercion) = return_statement.expression() else {
            panic!("the source return should retain its identity coercion");
        };
        let HIRExpression::ParameterReference(_) = identity_coercion.operand() else {
            panic!("the valid Type-valued operand should be a generic parameter reference");
        };
        let checked_operand = identity_coercion.operand().clone();
        let span = checked_operand.span();
        let source_type = checked.types().type_classifier();
        assert_eq!(checked_operand.checked_type(), source_type);
        let destination_type = checked.types().universe(UniverseLevel::new(1));
        let TypeConvertibilityClassification::Convertible(witness) = checked
            .types()
            .classify_type_convertibility(source_type, destination_type)
            .expect("both test types belong to the checked program")
        else {
            panic!("Type should be convertible to Universe(1)");
        };

        let HIRExpression::Coercion(coercion) =
            apply_type_convertibility_witness(checked_operand, witness)
        else {
            panic!("a true subtype should produce explicit coercion HIR");
        };
        let TypeConvertibilityWitness::TrueSubtype(witness) = coercion.witness() else {
            panic!("Type-to-Universe(1) coercion should retain true-subtype evidence");
        };

        assert_eq!(witness.subtype(), source_type);
        assert_eq!(witness.supertype(), destination_type);
        assert_eq!(coercion.operand().checked_type(), source_type);
        assert_eq!(coercion.span(), span);
        assert_eq!(coercion.checked_type(), destination_type);
    }

    #[test]
    #[should_panic(expected = "coercion witness source type must match the checked operand type")]
    fn applying_a_witness_to_a_different_operand_type_violates_the_hir_invariant() {
        let checker = SemanticChecker::new(&[], &[]);
        let int32 = checker.types.int32();
        let TypeConvertibilityClassification::Convertible(witness) = checker
            .types
            .classify_type_convertibility(int32, int32)
            .expect("the test types belong to one semantic program")
        else {
            panic!("a type should be convertible to itself");
        };
        let mismatched_operand = HIRExpression::IntegerLiteral(HIRIntegerLiteralExpression {
            span: test_span("7"),
            text: "7".to_owned(),
            checked_type: checker.types.int(),
        });

        let _ = apply_type_convertibility_witness(mismatched_operand, witness);
    }
}
