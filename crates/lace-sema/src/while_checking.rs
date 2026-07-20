//! Semantic checking for condition-controlled `while` statements.
//!
//! A loop crosses two different semantic boundaries. Its condition belongs to
//! the enclosing statement inference root and receives ordinary contextual
//! conversion to canonical `Bool`. Its body is a nested statement sequence
//! with fresh lexical and reachability state, but shares the surrounding
//! function's local and control-target allocators. The resulting HIR remains
//! structured; choosing header, body, and exit blocks belongs to generic-LIR
//! lowering rather than semantic analysis.

use super::{
    solver, ActiveInferenceRoot, CheckedExpressionDraft, CheckedTypeTerm,
    EffectiveStatementSequence, FunctionBodyEnvironment, HIRBlock, HIRControlFlowSummary,
    HIRControlTransferTargetID, HIRWhileStatement, SemanticChecker, SolvedInferenceRoot, Span,
};
use lace_syntax::WhileStatementSyntax;

/// A checked loop withheld until its enclosing statement root has solved.
///
/// The nested body is already durable HIR because each of its statements owns
/// and completes a child inference root. The condition remains a draft so its
/// contextual `Bool` conversion commits atomically with the outer statement.
pub(super) struct CheckedWhileStatementDraft {
    owner: solver::InferenceDraftOwner,
    span: Span,
    target: HIRControlTransferTargetID,
    condition: CheckedExpressionDraft,
    body: HIRBlock,
}

impl CheckedWhileStatementDraft {
    /// Publishes structured loop HIR after every draft-owned type has solved.
    pub(super) fn zonk(
        self,
        checker: &SemanticChecker<'_>,
        solved: &SolvedInferenceRoot,
    ) -> Result<HIRWhileStatement, solver::SolverError> {
        checker.solver.validate_draft_owner(solved, self.owner)?;
        let condition = self.condition.zonk(checker, solved)?;
        let control_flow_summary = HIRControlFlowSummary::while_loop(
            &checker.summarize_expression_control_flow(&condition),
            self.body.control_flow_summary(),
        );

        Ok(HIRWhileStatement {
            span: self.span,
            target: self.target,
            condition,
            body: self.body,
            control_flow_summary,
        })
    }
}

impl SemanticChecker<'_> {
    /// Checks one loop without selecting a control-flow graph representation.
    ///
    /// Reserving the target before either child preserves effective source
    /// order when the body contains nested loops directly or through a literate
    /// scrap. The body is still visited after a condition error so independent
    /// diagnostics are not hidden, but no partial loop draft is published when
    /// nested checking fails.
    pub(super) fn check_while_statement(
        &mut self,
        statement_root: &ActiveInferenceRoot,
        code_block_index: usize,
        statement: &WhileStatementSyntax,
        return_type: CheckedTypeTerm,
        environment: &FunctionBodyEnvironment<'_>,
        sequence: &mut EffectiveStatementSequence,
    ) -> Option<CheckedWhileStatementDraft> {
        let owner = self
            .solver
            .draft_owner(statement_root)
            .expect("a while draft belongs to its statement root");
        let target = sequence
            .control_transfer_targets
            .allocate_statement_target();
        let condition_environment = environment.with_local_bindings(&sequence.local_bindings);
        let condition = self.fully_check_expression(
            statement_root,
            statement.condition(),
            self.types.bool_type(),
            &condition_environment,
        );
        let body = self.check_nested_statement_block(
            statement_root,
            code_block_index,
            statement.body(),
            return_type,
            environment,
            sequence,
        )?;

        Some(CheckedWhileStatementDraft {
            owner,
            span: statement.span(),
            target,
            condition,
            body,
        })
    }
}
