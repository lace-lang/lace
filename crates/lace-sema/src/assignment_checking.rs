//! Checking assignment as one atomic update of a writable place.
//!
//! Assignment has two semantic phases with a strict order. The left-hand side
//! must resolve to an existing writable place without reading or evaluating
//! that place. Only after that succeeds is the right-hand side checked against
//! the place's stored data type through ordinary contextual conversion. The
//! checked HIR retains both facts, which lets lowering evaluate the converted
//! value while the old local version remains visible and replace that version
//! only after evaluation continues normally.
//!
//! The admitted destinations are an unprojected mutable local, a direct
//! `inout` parameter, or an aggregate path rooted at either. Projection
//! elaboration retains exact nominal-field, structural-tuple, and fixed-Array
//! element edges instead of reading the place. Array edges own their checked
//! index expressions and bounds obligations, so lowering prepares them once
//! before evaluating the replacement. Value parameters, calls, constructions,
//! and other values never acquire place meaning merely because a component can
//! be projected from their result.
//!

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_source::Span;
use lace_syntax::{AssignmentStatementSyntax, ExpressionSyntax};

use super::{
    elaboration::{CheckedExpressionDraft, PrecheckedExpression},
    local_scope::ActiveLocalAssignmentResolution,
    solver::{ActiveInferenceRoot, InferenceDraftOwner, SolvedInferenceRoot, SolverError},
    DeclContentKind, FunctionBodyEnvironment, HIRAssignmentStatement, HIRInoutParameterPlace,
    HIRPlace, NameLookup, ParameterPassingMode, SemanticChecker, StoredFieldMutability,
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
        let control_flow_summary = checker
            .summarize_place_preparation_control_flow(&self.destination)
            .then(&checker.summarize_expression_control_flow(&value));
        Ok(HIRAssignmentStatement::new(
            self.span,
            self.destination,
            value,
            control_flow_summary,
        ))
    }
}

impl<'syntax> SemanticChecker<'syntax> {
    /// Checks one assignment in destination-before-replacement order.
    ///
    pub(super) fn check_assignment_statement(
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

    /// Resolves and requires one writable local- or `inout`-rooted place.
    ///
    /// Destination failure returns before the caller even prechecks the
    /// replacement expression. Member lookup, path mutability, and category
    /// errors therefore retain diagnostic ownership over an invalid left-hand
    /// side without producing a right-hand-side cascade.
    ///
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
                        ActiveLocalAssignmentResolution::Place(place) => self
                            .require_writable_assignment_place(inference_root, destination, place),
                        ActiveLocalAssignmentResolution::Poisoned => {
                            // The failed introduction already owns the useful
                            // diagnostic. Its durable meaning blocks fallback
                            // without inventing a second assignment error.
                            None
                        }
                    };
                }

                if self
                    .visible_module_namespace(environment.body_scope, name)
                    .is_some()
                {
                    self.diagnose_bare_module_namespace(
                        inference_root,
                        identifier,
                        "an assignment destination",
                    );
                    return None;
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
                        let parameter = environment
                            .function_parameters
                            .iter()
                            .find(|parameter| {
                                parameter.declaration().content()
                                    == candidate.declaration().content()
                            })
                            .expect("a visible function parameter belongs to this body");
                        if parameter.passing_mode() == ParameterPassingMode::Inout {
                            return Some(HIRPlace::InoutParameter(HIRInoutParameterPlace::at_use(
                                parameter.declaration(),
                                destination.span(),
                                parameter.checked_type(),
                            )));
                        }
                        self.emit_inference_diagnostic(
                            inference_root,
                            Diagnostic::new(
                                Severity::Error,
                                format!("cannot assign to value parameter `{name}`"),
                                Label::new(
                                    destination.span(),
                                    "only an `inout` parameter designates writable caller storage",
                                ),
                            ),
                        );
                        None
                    }
                    NameLookup::Unique(_) | NameLookup::Overloaded(_) => {
                        self.diagnose_non_place_assignment_destination(
                            inference_root,
                            destination,
                            "this name denotes a value or declaration, not a storage place",
                        );
                        None
                    }
                }
            }
            ExpressionSyntax::MemberAccess(expression) => {
                let prechecked = if expression.member_is_positional() {
                    self.precheck_tuple_element_projection(inference_root, expression, environment)
                } else {
                    self.precheck_named_member_projection(inference_root, expression, environment)
                };
                if prechecked.contains_error() {
                    return None;
                }

                match prechecked {
                    PrecheckedExpression::Place(place) => {
                        self.require_writable_assignment_place(inference_root, destination, place)
                    }
                    PrecheckedExpression::Checked(_) => {
                        self.diagnose_non_place_assignment_destination(
                            inference_root,
                            destination,
                            "this aggregate projection starts from a value rather than a place",
                        );
                        None
                    }
                    PrecheckedExpression::Deferred(_) => unreachable!(
                        "member elaboration resolves to a place, checked value, or checked error"
                    ),
                }
            }
            ExpressionSyntax::SubscriptAccess(expression) => {
                let prechecked =
                    self.precheck_array_index_access(inference_root, expression, environment);
                if prechecked.contains_error() {
                    return None;
                }

                match prechecked {
                    PrecheckedExpression::Place(place) => {
                        self.require_writable_assignment_place(inference_root, destination, place)
                    }
                    PrecheckedExpression::Checked(_) => {
                        self.diagnose_non_place_assignment_destination(
                            inference_root,
                            destination,
                            "this Array selection starts from a value rather than a place",
                        );
                        None
                    }
                    PrecheckedExpression::Deferred(_) => unreachable!(
                        "fixed-Array elaboration resolves to a place, checked value, or checked error"
                    ),
                }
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
                    "this expression does not designate a writable storage place",
                );
                None
            }
        }
    }

    /// Verifies complete-path writability and diagnoses its first barrier.
    ///
    /// The root precedes every projection edge in semantic order. Reporting
    /// the first read-only component explains why no suffix of the same path
    /// could make the destination writable, while retaining one focused error
    /// for the complete assignment.
    ///
    fn require_writable_assignment_place(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        destination_syntax: &ExpressionSyntax,
        place: HIRPlace,
    ) -> Option<HIRPlace> {
        if place.capabilities().is_writable() {
            return Some(place);
        }

        match &place {
            HIRPlace::Local(local) => {
                let ExpressionSyntax::Identifier(identifier) = destination_syntax.unparenthesized()
                else {
                    unreachable!("an unprojected local assignment retains identifier syntax")
                };
                let name = identifier.name().text();
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        format!("cannot assign to immutable local `{name}`"),
                        Label::new(
                            local.span(),
                            "this place was introduced by `let` and is read-only",
                        ),
                    ),
                );
            }
            HIRPlace::InoutParameter(_) => {
                unreachable!("a direct inout parameter root is always writable")
            }
            HIRPlace::Projected(projected_place) => {
                if !projected_place.root().capabilities().is_writable() {
                    let root_name = Self::assignment_root_local_name(destination_syntax);
                    self.emit_inference_diagnostic(
                        inference_root,
                        Diagnostic::new(
                            Severity::Error,
                            format!("cannot assign through immutable local `{root_name}`"),
                            Label::new(
                                projected_place.root().span(),
                                "this `let` local is the first read-only component of the destination",
                            ),
                        ),
                    );
                    return None;
                }

                let projection = projected_place
                    .projections()
                    .iter()
                    .filter_map(|projection| projection.as_stored_field())
                    .find(|projection| projection.mutability() == StoredFieldMutability::Immutable)
                    .expect("a non-writable path with a writable root contains a `let` field");
                let field = self
                    .structs
                    .field(projection.field())
                    .expect("a checked projection retains its exact nominal field");

                // Only visibility-approved fields can enter a checked path.
                // Declaration evidence is therefore useful here without
                // disclosing a similarly named inaccessible field.
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        format!("cannot assign through immutable field `{}`", field.name()),
                        Label::new(
                            projection.member_span(),
                            "this `let` field is the first read-only component of the destination",
                        ),
                    )
                    .with_secondary_label(Label::new(
                        field.name_span(),
                        "field declared read-only here",
                    )),
                );
            }
        }
        None
    }

    /// Returns the written name of a local-rooted aggregate projection path.
    ///
    fn assignment_root_local_name(destination: &ExpressionSyntax) -> &str {
        let mut expression = destination.unparenthesized();
        loop {
            expression = match expression {
                ExpressionSyntax::MemberAccess(member) => member.base().unparenthesized(),
                ExpressionSyntax::SubscriptAccess(subscript) => subscript.base().unparenthesized(),
                _ => break,
            };
        }
        let ExpressionSyntax::Identifier(identifier) = expression else {
            unreachable!(
                "a non-writable projected root without a read-only field is an immutable local"
            )
        };
        identifier.name().text()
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
