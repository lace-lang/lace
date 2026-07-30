//! Generic-LIR CFG construction for checked `while` statements.
//!
//! Loop lowering has to choose its SSA interface before emitting the condition
//! or body. It therefore inspects checked HIR only for exact assignment
//! destinations, intersects those identities with the preheader environment,
//! and allocates typed header parameters in function-local source order. This
//! is not a second semantic analysis: checked HIR has already resolved every
//! assignment place, lexical scope, condition conversion, and control-flow
//! outcome.

use std::collections::HashSet;

use lace_sema::{
    HIRBlock, HIRControlTransferTargetID, HIRStatement, HIRWhileStatement, LocalBindingID,
};

use crate::{
    GenericLIRBlockID, GenericLIRBranchDestination, GenericLIRTerminatorKind, GenericLIRValueID,
};

use super::{CheckedFunctionCFGLowerer, CurrentLocalValues, LoweredLocalValue};
use crate::generic_lowering::Lowerer;

/// The three stable blocks allocated before any nested loop content lowers.
#[derive(Clone, Copy)]
struct LoopSkeleton {
    header: GenericLIRBlockID,
    body: GenericLIRBlockID,
    exit: GenericLIRBlockID,
}

/// The physical destinations associated with one exact semantic loop target.
///
/// No transfer consumes this frame yet. Retaining it during body lowering makes
/// target ownership and nesting executable invariants now, while providing the
/// exact seam through which later `break` and `continue` lowering can select
/// `exit` and `header` without rediscovering source structure.
#[derive(Clone)]
struct ActiveLoopLoweringFrame {
    target: HIRControlTransferTargetID,
    header: GenericLIRBlockID,
    exit: GenericLIRBlockID,
    carried_bindings: Vec<LocalBindingID>,
}

/// Properly nested loop frames indexed by exact semantic target identity.
#[derive(Default)]
pub(super) struct ActiveLoopLoweringFrames {
    frames: Vec<ActiveLoopLoweringFrame>,
}

impl ActiveLoopLoweringFrames {
    /// Enters one loop body after rejecting a duplicate active target.
    fn enter(&mut self, frame: ActiveLoopLoweringFrame) {
        assert!(
            self.frames
                .iter()
                .all(|active| active.target != frame.target),
            "one semantic loop target cannot be active twice"
        );
        self.frames.push(frame);
    }

    /// Resolves the exact active frame reserved for a semantic loop target.
    fn get(&self, target: HIRControlTransferTargetID) -> &ActiveLoopLoweringFrame {
        self.frames
            .iter()
            .rev()
            .find(|frame| frame.target == target)
            .expect("an entered semantic loop target resolves during body lowering")
    }

    /// Leaves the innermost frame and enforces structured nesting.
    fn leave(&mut self, target: HIRControlTransferTargetID) -> ActiveLoopLoweringFrame {
        let frame = self
            .frames
            .pop()
            .expect("leaving a loop follows one matching frame entry");
        assert_eq!(
            frame.target, target,
            "checked structured loops leave in proper nesting order"
        );
        frame
    }
}

impl CheckedFunctionCFGLowerer {
    /// Lowers one checked loop to a typed header/backedge CFG.
    ///
    /// The exit has only the header's false edge in the current language, so it
    /// needs no independent merge parameters. Publishing `header_values` there
    /// is exact: those values dominate the false edge and represent both the
    /// zero-iteration case and the versions supplied by any completed backedge.
    pub(super) fn lower_while(
        &mut self,
        loop_statement: &HIRWhileStatement,
        lowerer: &mut Lowerer<'_>,
    ) {
        assert_eq!(
            loop_statement.target().owner(),
            self.semantic_function,
            "a checked loop target belongs to its enclosing function"
        );

        let preheader_values = self.local_values.fork();
        let skeleton = self.allocate_loop_skeleton(loop_statement);
        let carried_bindings = assigned_preheader_locals(loop_statement.body(), &preheader_values);
        let (header_values, header_arguments) = self.predeclare_loop_header_parameters(
            skeleton.header,
            loop_statement,
            &preheader_values,
            &carried_bindings,
            lowerer,
        );

        self.terminate_active(
            Some(loop_statement.span()),
            GenericLIRTerminatorKind::Branch(GenericLIRBranchDestination::new(
                skeleton.header,
                header_arguments,
            )),
        );

        self.local_values.reset_to(&header_values);
        self.activate_block(skeleton.header);
        let condition = self.lower_expression(loop_statement.condition(), lowerer);
        self.terminate_active(
            Some(loop_statement.condition().span()),
            GenericLIRTerminatorKind::ConditionalBranch {
                condition,
                true_destination: GenericLIRBranchDestination::new(skeleton.body, Vec::new()),
                false_destination: GenericLIRBranchDestination::new(skeleton.exit, Vec::new()),
            },
        );

        self.local_values.reset_to(&header_values);
        self.activate_block(skeleton.body);
        self.active_loop_frames.enter(ActiveLoopLoweringFrame {
            target: loop_statement.target(),
            header: skeleton.header,
            exit: skeleton.exit,
            carried_bindings: carried_bindings.clone(),
        });

        self.lower_block(loop_statement.body(), lowerer);
        if loop_statement
            .body()
            .control_flow_summary()
            .has_normal_continuation()
        {
            // Clone the small frame before mutating the CFG state. Future
            // `continue` lowering will perform the same exact-target lookup
            // at a source transfer nested anywhere inside this body.
            let active_frame = self.active_loop_frames.get(loop_statement.target()).clone();
            let backedge_arguments =
                current_values_for(&self.local_values, &active_frame.carried_bindings);
            self.terminate_active(
                Some(loop_statement.body().span()),
                GenericLIRTerminatorKind::Branch(GenericLIRBranchDestination::new(
                    active_frame.header,
                    backedge_arguments,
                )),
            );
        }

        let completed_frame = self.active_loop_frames.leave(loop_statement.target());
        assert_eq!(completed_frame.header, skeleton.header);
        assert_eq!(completed_frame.exit, skeleton.exit);
        assert_eq!(completed_frame.carried_bindings, carried_bindings);

        self.local_values = header_values;
        self.activate_block(completed_frame.exit);
    }

    /// Allocates outer loop blocks before nested content can consume identities.
    fn allocate_loop_skeleton(&mut self, loop_statement: &HIRWhileStatement) -> LoopSkeleton {
        let ordinal = self.next_while_ordinal;
        self.next_while_ordinal += 1;
        LoopSkeleton {
            header: self.function_builder.create_block(
                Some(format!("while.{ordinal}.header")),
                Some(loop_statement.condition().span()),
            ),
            body: self.function_builder.create_block(
                Some(format!("while.{ordinal}.body")),
                Some(loop_statement.body().span()),
            ),
            exit: self.function_builder.create_block(
                Some(format!("while.{ordinal}.exit")),
                Some(loop_statement.span()),
            ),
        }
    }

    /// Creates the loop-header SSA interface and its parameterized local view.
    fn predeclare_loop_header_parameters(
        &mut self,
        header: GenericLIRBlockID,
        loop_statement: &HIRWhileStatement,
        preheader_values: &CurrentLocalValues,
        carried_bindings: &[LocalBindingID],
        lowerer: &mut Lowerer<'_>,
    ) -> (CurrentLocalValues, Vec<GenericLIRValueID>) {
        let mut header_values = preheader_values.fork();
        let mut preheader_arguments = Vec::with_capacity(carried_bindings.len());

        for binding in carried_bindings {
            let old = preheader_values
                .get(*binding)
                .expect("every selected loop carrier is visible at the preheader");
            let type_ = lowerer.lower_checked_type(old.stored_type, &self.normalization);
            let parameter = self
                .function_builder
                .append_block_parameter(header, type_, Some(loop_statement.span()))
                .expect("loop header parameters precede condition instructions");
            let previous = header_values.insert(
                *binding,
                LoweredLocalValue {
                    value: parameter,
                    stored_type: old.stored_type,
                },
            );
            assert_eq!(
                previous,
                Some(old),
                "a loop header replaces exactly one preheader version per carrier"
            );
            preheader_arguments.push(old.value);
        }

        (header_values, preheader_arguments)
    }
}

/// Finds assigned locals that already exist in the loop's preheader view.
///
/// Filtering the preheader's source-ordered identities, instead of iterating
/// the discovered set, simultaneously performs the visibility intersection,
/// deduplication, deterministic ordering, and exclusion of body-local shadows.
fn assigned_preheader_locals(
    body: &HIRBlock,
    preheader_values: &CurrentLocalValues,
) -> Vec<LocalBindingID> {
    let mut assigned = HashSet::new();
    collect_assignment_destinations(body, &mut assigned);
    preheader_values
        .bindings_in_source_order()
        .into_iter()
        .filter(|binding| assigned.contains(binding))
        .collect()
}

/// Recursively records exact assignment destinations from executable body HIR.
fn collect_assignment_destinations(body: &HIRBlock, assigned: &mut HashSet<LocalBindingID>) {
    for statement in body.statements() {
        match statement {
            HIRStatement::Assignment(assignment) => {
                let destination = assignment.destination().root_local();
                assigned.insert(destination.binding());
            }
            HIRStatement::Conditional(conditional) => {
                for arm in conditional.arms() {
                    collect_assignment_destinations(arm.body(), assigned);
                }
                if let Some(else_block) = conditional.else_block() {
                    collect_assignment_destinations(else_block, assigned);
                }
            }
            HIRStatement::While(nested) => {
                collect_assignment_destinations(nested.body(), assigned);
            }
            HIRStatement::Match(_) => {
                unreachable!("enum matches stop at generic-LIR readiness preflight")
            }
            HIRStatement::ScrapReference(scrap) => {
                for definition in scrap.definition_bodies() {
                    collect_assignment_destinations(definition, assigned);
                }
            }
            HIRStatement::Expression(_) | HIRStatement::Binding(_) | HIRStatement::Return(_) => {}
        }
    }
}

/// Resolves the current SSA version for every ordered loop carrier.
fn current_values_for(
    local_values: &CurrentLocalValues,
    carried_bindings: &[LocalBindingID],
) -> Vec<GenericLIRValueID> {
    carried_bindings
        .iter()
        .map(|binding| {
            local_values
                .get(*binding)
                .expect("a loop body retains every preheader-visible carrier")
                .value
        })
        .collect()
}
