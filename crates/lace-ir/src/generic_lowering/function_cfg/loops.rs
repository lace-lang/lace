//! Generic-LIR CFG construction for checked `while` statements.
//!
//! Loop lowering has to choose its SSA interface before emitting the condition
//! or body. It therefore inventories every checked place mutation in both
//! regions: explicit assignments and writebacks from direct `inout` calls,
//! including those nested inside larger expressions. Intersecting those roots
//! with the preheader environment gives the complete typed header interface
//! without repeating semantic lookup or exclusivity analysis. Once that
//! interface exists, the condition lowers before body or exit allocation; a
//! diverging condition therefore leaves no unreachable successor blocks.

use std::collections::HashSet;

use lace_sema::{
    HIRArrayCountBase, HIRBlock, HIRCallArgument, HIRControlTransferTargetID, HIRExpression,
    HIRPlace, HIRPlaceRootIdentity, HIRStatement, HIRWhileStatement,
};

use crate::{
    GenericLIRBlockID, GenericLIRBranchDestination, GenericLIRTerminatorKind, GenericLIRValueID,
};

use super::{CheckedFunctionCFGLowerer, CurrentPlaceValues, LoweredExpression, LoweredPlaceValue};
use crate::generic_lowering::Lowerer;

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
    carried_roots: Vec<HIRPlaceRootIdentity>,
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

        let preheader_values = self.place_values.fork();
        let ordinal = self.next_while_ordinal;
        self.next_while_ordinal += 1;
        let header = self.function_builder.create_block(
            Some(format!("while.{ordinal}.header")),
            Some(loop_statement.condition().span()),
        );
        let carried_roots = mutated_preheader_roots(
            loop_statement.condition(),
            loop_statement.body(),
            &preheader_values,
        );
        let (header_values, header_arguments) = self.predeclare_loop_header_parameters(
            header,
            loop_statement,
            &preheader_values,
            &carried_roots,
            lowerer,
        );

        self.terminate_active(
            Some(loop_statement.span()),
            GenericLIRTerminatorKind::Branch(GenericLIRBranchDestination::new(
                header,
                header_arguments,
            )),
        );

        self.place_values.reset_to(&header_values);
        self.activate_block(header);
        let LoweredExpression::Continues(condition) =
            self.lower_expression(loop_statement.condition(), lowerer)
        else {
            self.place_values = header_values;
            return;
        };
        let condition_values = self.place_values.fork();

        // The condition must produce a Bool before body or exit blocks can be
        // reachable. Delaying their allocation prevents a noncontinuing
        // condition from leaving unpublished dead drafts behind.
        //
        let body = self.function_builder.create_block(
            Some(format!("while.{ordinal}.body")),
            Some(loop_statement.body().span()),
        );
        let exit = self.function_builder.create_block(
            Some(format!("while.{ordinal}.exit")),
            Some(loop_statement.span()),
        );
        self.terminate_active(
            Some(loop_statement.condition().span()),
            GenericLIRTerminatorKind::ConditionalBranch {
                condition,
                true_destination: GenericLIRBranchDestination::new(body, Vec::new()),
                false_destination: GenericLIRBranchDestination::new(exit, Vec::new()),
            },
        );

        self.place_values.reset_to(&condition_values);
        self.activate_block(body);
        self.active_loop_frames.enter(ActiveLoopLoweringFrame {
            target: loop_statement.target(),
            header,
            exit,
            carried_roots: carried_roots.clone(),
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
                current_values_for(&self.place_values, &active_frame.carried_roots);
            self.terminate_active(
                Some(loop_statement.body().span()),
                GenericLIRTerminatorKind::Branch(GenericLIRBranchDestination::new(
                    active_frame.header,
                    backedge_arguments,
                )),
            );
        }

        let completed_frame = self.active_loop_frames.leave(loop_statement.target());
        assert_eq!(completed_frame.header, header);
        assert_eq!(completed_frame.exit, exit);
        assert_eq!(completed_frame.carried_roots, carried_roots);

        self.place_values = condition_values;
        self.activate_block(completed_frame.exit);
    }

    /// Creates the loop-header SSA interface and its parameterized local view.
    fn predeclare_loop_header_parameters(
        &mut self,
        header: GenericLIRBlockID,
        loop_statement: &HIRWhileStatement,
        preheader_values: &CurrentPlaceValues,
        carried_roots: &[HIRPlaceRootIdentity],
        lowerer: &mut Lowerer<'_>,
    ) -> (CurrentPlaceValues, Vec<GenericLIRValueID>) {
        let mut header_values = preheader_values.fork();
        let mut preheader_arguments = Vec::with_capacity(carried_roots.len());

        for root in carried_roots {
            let old = preheader_values
                .get(*root)
                .expect("every selected loop carrier is visible at the preheader");
            let type_ = lowerer.lower_checked_type(old.stored_type, &self.normalization);
            let parameter = self
                .function_builder
                .append_block_parameter(header, type_, Some(loop_statement.span()))
                .expect("loop header parameters precede condition instructions");
            let previous = header_values.insert(
                *root,
                LoweredPlaceValue {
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

/// Finds mutated roots that already exist in the loop's preheader view.
///
/// Filtering the preheader's source-ordered identities, instead of iterating
/// the discovered set, simultaneously performs the visibility intersection,
/// deduplication, deterministic ordering, and exclusion of body-local shadows.
fn mutated_preheader_roots(
    condition: &HIRExpression,
    body: &HIRBlock,
    preheader_values: &CurrentPlaceValues,
) -> Vec<HIRPlaceRootIdentity> {
    let mut mutated = HashSet::new();
    collect_expression_mutations(condition, &mut mutated);
    collect_mutated_roots(body, &mut mutated);
    preheader_values
        .roots_in_stable_order()
        .into_iter()
        .filter(|root| mutated.contains(root))
        .collect()
}

/// Recursively records every checked mutation from executable statement HIR.
fn collect_mutated_roots(body: &HIRBlock, mutated: &mut HashSet<HIRPlaceRootIdentity>) {
    for statement in body.statements() {
        match statement {
            HIRStatement::Expression(statement) => {
                collect_expression_mutations(statement.expression(), mutated)
            }
            HIRStatement::Binding(binding) => {
                collect_expression_mutations(binding.initializer(), mutated)
            }
            HIRStatement::Assignment(assignment) => {
                collect_place_preparation_mutations(assignment.destination(), mutated);
                mutated.insert(assignment.destination().root_identity());
                collect_expression_mutations(assignment.value(), mutated);
            }
            HIRStatement::Conditional(conditional) => {
                for arm in conditional.arms() {
                    collect_expression_mutations(arm.condition(), mutated);
                    collect_mutated_roots(arm.body(), mutated);
                }
                if let Some(else_block) = conditional.else_block() {
                    collect_mutated_roots(else_block, mutated);
                }
            }
            HIRStatement::While(nested) => {
                collect_expression_mutations(nested.condition(), mutated);
                collect_mutated_roots(nested.body(), mutated);
            }
            HIRStatement::Match(matched) => {
                collect_expression_mutations(matched.scrutinee(), mutated);
                for arm in matched.arms() {
                    collect_mutated_roots(arm.body(), mutated);
                }
            }
            HIRStatement::Return(returned) => {
                collect_expression_mutations(returned.expression(), mutated)
            }
            HIRStatement::ScrapReference(scrap) => {
                for definition in scrap.definition_bodies() {
                    collect_mutated_roots(definition, mutated);
                }
            }
        }
    }
}

/// Recursively records hidden call writebacks from one checked expression.
///
/// Value operands may themselves contain calls. `Inout` operands directly name
/// the roots changed when their enclosing call returns; their disjointness
/// proof has already been established by semantic checking.
fn collect_expression_mutations(
    expression: &HIRExpression,
    mutated: &mut HashSet<HIRPlaceRootIdentity>,
) {
    match expression {
        HIRExpression::Error(_)
        | HIRExpression::Unit(_)
        | HIRExpression::BooleanLiteral(_)
        | HIRExpression::IntegerLiteral(_)
        | HIRExpression::ParameterReference(_) => {}
        HIRExpression::StringLiteral(_) => {}
        HIRExpression::StringCodeUnitCount(count) => {
            collect_expression_mutations(count.operand(), mutated);
        }
        HIRExpression::StringCodeUnit(code_unit) => {
            collect_expression_mutations(code_unit.operand(), mutated);
            collect_expression_mutations(code_unit.index(), mutated);
        }
        HIRExpression::PlaceRead(read) => {
            collect_place_preparation_mutations(read.place(), mutated);
        }
        HIRExpression::Coercion(coercion) => {
            collect_expression_mutations(coercion.operand(), mutated)
        }
        HIRExpression::Call(call) => {
            for argument in call.arguments() {
                match argument {
                    HIRCallArgument::Value(expression) => {
                        collect_expression_mutations(expression, mutated)
                    }
                    HIRCallArgument::Inout(argument) => {
                        collect_place_preparation_mutations(argument.place(), mutated);
                        mutated.insert(argument.place().root_identity());
                    }
                    HIRCallArgument::ForeignByteRegion(argument) => {
                        match argument.source() {
                            lace_sema::HIRForeignByteRegionSource::ReadOnlyArray(source)
                            | lace_sema::HIRForeignByteRegionSource::ReadOnlyString(source) => {
                                collect_expression_mutations(source, mutated);
                            }
                            lace_sema::HIRForeignByteRegionSource::MutableArray(source) => {
                                collect_place_preparation_mutations(source.place(), mutated);
                                mutated.insert(source.place().root_identity());
                            }
                        }
                        collect_expression_mutations(argument.start(), mutated);
                        collect_expression_mutations(argument.count(), mutated);
                    }
                }
            }
        }
        HIRExpression::StoredFieldProjection(projection) => {
            collect_expression_mutations(projection.base(), mutated)
        }
        HIRExpression::TupleElementProjection(projection) => {
            collect_expression_mutations(projection.base(), mutated)
        }
        HIRExpression::StructConstruction(construction) => {
            for initializer in construction.initializers() {
                collect_expression_mutations(initializer.value(), mutated);
            }
        }
        HIRExpression::EnumCaseConstruction(construction) => {
            for initializer in construction.initializers() {
                collect_expression_mutations(initializer.value(), mutated);
            }
        }
        HIRExpression::Tuple(tuple) => {
            for element in tuple.elements() {
                collect_expression_mutations(element, mutated);
            }
        }
        HIRExpression::Array(array) => {
            for element in array.elements() {
                collect_expression_mutations(element, mutated);
            }
        }
        HIRExpression::RepeatedArray(array) => {
            collect_expression_mutations(array.element(), mutated);
        }
        HIRExpression::ArrayCount(count) => match count.base() {
            HIRArrayCountBase::Value(base) => {
                collect_expression_mutations(base, mutated);
            }
            HIRArrayCountBase::Place(place) => {
                collect_place_preparation_mutations(place, mutated);
            }
        },
        HIRExpression::ArrayIndex(index) => {
            collect_expression_mutations(index.base(), mutated);
            collect_expression_mutations(index.index(), mutated);
        }
        HIRExpression::Match(matched) => {
            collect_expression_mutations(matched.scrutinee(), mutated);
            for arm in matched.arms() {
                collect_expression_mutations(arm.expression(), mutated);
            }
        }
    }
}

/// Records mutations performed while evaluating one place's Array indices.
///
/// A place root and its field/tuple edges are pure designations. Every Array
/// edge owns an ordinary expression, however, and that expression may contain
/// direct `inout` calls whose writebacks must become loop-carried roots.
fn collect_place_preparation_mutations(
    place: &HIRPlace,
    mutated: &mut HashSet<HIRPlaceRootIdentity>,
) {
    for projection in place.projections() {
        if let Some(array) = projection.as_array_element() {
            collect_expression_mutations(array.index(), mutated);
        }
    }
}

/// Resolves the current SSA version for every ordered loop carrier.
fn current_values_for(
    place_values: &CurrentPlaceValues,
    carried_roots: &[HIRPlaceRootIdentity],
) -> Vec<GenericLIRValueID> {
    carried_roots
        .iter()
        .map(|root| {
            place_values
                .get(*root)
                .expect("a loop body retains every preheader-visible carrier")
                .value
        })
        .collect()
}
