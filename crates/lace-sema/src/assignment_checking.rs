//! Checking local assignment as one atomic place update.
//!
//! Assignment has two semantic phases with a strict order. The left-hand side
//! must resolve to an existing writable place without reading or evaluating
//! that place. Only after that succeeds is the right-hand side checked against
//! the place's stored data type through ordinary contextual conversion. The
//! checked HIR retains both facts, which lets lowering evaluate the converted
//! value while the old local version remains visible and replace that version
//! only after evaluation continues normally.
//!
//! The current place vocabulary contains only locals. Calls and other values
//! receive category diagnostics, parameters remain an explicit future place
//! capability, and member chains are reserved for stored-field support. CFG
//! lowering does not yet merge writes from alternative arms, so assignment to
//! an enclosing local from a nested conditional scope is rejected here rather
//! than accepted and silently lost at the join.

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_source::Span;
use lace_syntax::{AssignmentStatementSyntax, ExpressionSyntax};

use super::{
    elaboration::CheckedExpressionDraft,
    local_scope::{ActiveLocalAssignmentResolution, LocalAssignmentScope},
    solver::{ActiveInferenceRoot, InferenceDraftOwner, SolvedInferenceRoot, SolverError},
    DeclContentKind, FunctionBodyEnvironment, HIRAssignmentStatement, HIRPlace, NameLookup,
    SemanticChecker,
};

/// One assignment withheld from durable HIR until its value has zonked.
pub(super) struct CheckedAssignmentStatementDraft {
    owner: InferenceDraftOwner,
    span: Span,
    destination: HIRPlace,
    value: CheckedExpressionDraft,
}

impl CheckedAssignmentStatementDraft {
    /// Releases an assignment whose converted value no longer contains inference state.
    pub(super) fn zonk(
        self,
        checker: &SemanticChecker<'_>,
        solved: &SolvedInferenceRoot,
    ) -> Result<HIRAssignmentStatement, SolverError> {
        checker.solver.validate_draft_owner(solved, self.owner)?;
        let value = self.value.zonk(checker, solved)?;
        let control_flow_summary = checker.summarize_expression_control_flow(&value);
        Ok(HIRAssignmentStatement::new(
            self.span,
            self.destination,
            value,
            control_flow_summary,
        ))
    }
}

impl<'syntax> SemanticChecker<'syntax> {
    /// Checks one assignment without reading or replacing its destination.
    pub(super) fn check_local_assignment_statement(
        &mut self,
        statement_root: &ActiveInferenceRoot,
        statement: &AssignmentStatementSyntax,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> Option<CheckedAssignmentStatementDraft> {
        let destination = self.check_assignment_destination(
            statement_root,
            statement.destination(),
            environment,
        )?;
        let value = self.fully_check_expression(
            statement_root,
            statement.value(),
            destination.stored_type(),
            environment,
        );
        let owner = self
            .solver
            .draft_owner(statement_root)
            .expect("an assignment draft belongs to its statement root");

        Some(CheckedAssignmentStatementDraft {
            owner,
            span: statement.span(),
            destination,
            value,
        })
    }

    /// Requires one existing writable local place from destination syntax.
    fn check_assignment_destination(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        destination: &ExpressionSyntax,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> Option<HIRPlace> {
        match destination.unparenthesized() {
            ExpressionSyntax::Identifier(identifier) => {
                let name = identifier.name().text();
                if let Some(local) =
                    environment.resolve_active_local_assignment(name, destination.span())
                {
                    return match local {
                        ActiveLocalAssignmentResolution::Place { place, scope } => {
                            if !place.capabilities().is_writable() {
                                self.emit_inference_diagnostic(
                                    inference_root,
                                    Diagnostic::new(
                                        Severity::Error,
                                        format!("cannot assign to immutable local `{name}`"),
                                        Label::new(
                                            destination.span(),
                                            "this place was introduced by `let` and is read-only",
                                        ),
                                    ),
                                );
                                return None;
                            }
                            if scope == LocalAssignmentScope::Enclosing {
                                self.emit_inference_diagnostic(
                                    inference_root,
                                    Diagnostic::new(
                                        Severity::Error,
                                        "assignment to an enclosing local inside a conditional body is not implemented yet",
                                        Label::new(
                                            destination.span(),
                                            "this write needs an SSA version merged at the conditional continuation",
                                        ),
                                    ),
                                );
                                return None;
                            }
                            Some(place)
                        }
                        ActiveLocalAssignmentResolution::Poisoned => {
                            // The failed introduction already owns the useful
                            // diagnostic. Its durable meaning blocks fallback
                            // without inventing a second assignment error.
                            None
                        }
                    };
                }

                // Active-local lookup has failed, so declaration and future
                // lookup can classify the spelling without repeating the
                // destination lookup or materializing a value expression.
                match self.declarations.lookup(environment.body_scope, name) {
                    NameLookup::NotFound => {
                        self.diagnose_unresolved_body_name(inference_root, identifier, environment);
                        None
                    }
                    NameLookup::Unique(candidate)
                        if matches!(
                            self.declarations
                                .content(candidate.declaration().content())
                                .expect("a destination lookup candidate resolves")
                                .kind(),
                            DeclContentKind::FunctionParameter(_)
                        ) =>
                    {
                        self.emit_inference_diagnostic(
                            inference_root,
                            Diagnostic::new(
                                Severity::Error,
                                format!("cannot assign to parameter `{name}` yet"),
                                Label::new(
                                    destination.span(),
                                    "the current assignment subset accepts only local `var` places",
                                ),
                            ),
                        );
                        None
                    }
                    NameLookup::Unique(_) | NameLookup::Overloaded(_) => {
                        self.diagnose_non_place_assignment_destination(
                            inference_root,
                            destination,
                            "this name denotes a value or declaration, not a local place",
                        );
                        None
                    }
                }
            }
            ExpressionSyntax::MemberAccess(_) => {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "stored-field assignment is not implemented yet",
                        Label::new(
                            destination.span(),
                            "member chains cannot designate places in the current compiler",
                        ),
                    ),
                );
                None
            }
            ExpressionSyntax::Call(_) => {
                self.diagnose_non_place_assignment_destination(
                    inference_root,
                    destination,
                    "a call result is a value, not a place",
                );
                None
            }
            _ => {
                self.diagnose_non_place_assignment_destination(
                    inference_root,
                    destination,
                    "this expression does not designate a local place",
                );
                None
            }
        }
    }

    /// Emits the shared category error for value-shaped destinations.
    fn diagnose_non_place_assignment_destination(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        destination: &ExpressionSyntax,
        label: impl Into<String>,
    ) {
        self.emit_inference_diagnostic(
            inference_root,
            Diagnostic::new(
                Severity::Error,
                "assignment destination must be a writable place",
                Label::new(destination.span(), label),
            ),
        );
    }
}
