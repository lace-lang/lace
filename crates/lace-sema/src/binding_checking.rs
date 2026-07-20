//! Inference-owned checking for immutable named bindings.
//!
//! A local binding crosses two distinct boundaries.  Its name and stable
//! identity are reserved before the initializer so self-reference cannot see a
//! half-formed local.  Its stored type and HIR are published only after the
//! statement inference root has solved, zonked the initializer, and finished
//! routing diagnostics.  This module retains the draft that bridges those
//! boundaries; [`crate::locals`] contains only durable HIR and sequential
//! lookup state.

use lace_diagnostics::{format_diagnostic_display, Diagnostic, Label, Severity};
use lace_source::Span;
use lace_syntax::BindingStatementSyntax;

use super::{
    elaboration::CheckedExpressionDraft,
    local_scope::ReservedLocalBinding,
    locals::{HIRBindingStatement, HIRLocalBinding},
    solver::{ActiveInferenceRoot, InferenceDraftOwner, SolvedInferenceRoot, SolverError},
    FunctionBodyEnvironment, SemanticChecker,
};

/// One named binding withheld from durable HIR until its statement root solves.
pub(super) struct CheckedBindingStatementDraft {
    owner: InferenceDraftOwner,
    span: Span,
    reserved_binding: ReservedLocalBinding,
    initializer: CheckedExpressionDraft,
}

impl CheckedBindingStatementDraft {
    /// Releases a binding whose initializer no longer contains inference state.
    pub(super) fn zonk(
        self,
        checker: &SemanticChecker<'_>,
        solved: &SolvedInferenceRoot,
    ) -> Result<HIRBindingStatement, SolverError> {
        checker.solver.validate_draft_owner(solved, self.owner)?;
        let initializer = self.initializer.zonk(checker, solved)?;
        let stored_type = initializer.checked_type();
        debug_assert!(
            checker.types.is_data_type(stored_type) || stored_type.contains_error(),
            "a durable named local must store a data type or diagnosed recovery"
        );
        let binding = HIRLocalBinding::new(self.reserved_binding, stored_type);
        let control_flow_summary = checker.summarize_expression_control_flow(&initializer);

        Ok(HIRBindingStatement::new(
            self.span,
            binding,
            initializer,
            control_flow_summary,
        ))
    }
}

impl<'syntax> SemanticChecker<'syntax> {
    /// Checks an inferred immutable local without publishing it to lookup.
    ///
    /// The caller reserves identity before entering this operation and commits
    /// the resulting durable binding only after the inference root finishes.
    /// Synthesis first turns places into explicit reads and chooses defaults
    /// for contextual literals.  The resulting source type must denote data
    /// before it may become a place's stored type.
    pub(super) fn check_named_binding_statement(
        &mut self,
        statement_root: &ActiveInferenceRoot,
        statement: &BindingStatementSyntax,
        reserved_binding: ReservedLocalBinding,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> Option<CheckedBindingStatementDraft> {
        let initializer =
            self.precheck_expression(statement_root, statement.initializer(), environment);
        let initializer = self.synthesize_expression(statement_root, initializer);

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

        let owner = self
            .solver
            .draft_owner(statement_root)
            .expect("a named-binding draft belongs to its statement root");
        Some(CheckedBindingStatementDraft {
            owner,
            span: statement.span(),
            reserved_binding,
            initializer,
        })
    }
}
