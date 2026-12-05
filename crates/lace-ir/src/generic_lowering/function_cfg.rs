//! Construction of one generic-LIR function CFG from checked HIR.
//!
//! # Problem
//!
//! Checked HIR preserves structured source blocks, exact local identities, and
//! semantic control-flow summaries. Generic LIR instead requires a flat graph
//! in which every reachable block has a stable function-owned identity and one
//! explicit terminator. Lowering must expose that graph without repeating Bool
//! checking or flow analysis, leaking branch-local bindings, or confusing an
//! instruction insertion point with a block that was already terminated.
//!
//! # Approach
//!
//! [`CheckedFunctionCFGLowerer`] owns the unpublished function builder and the
//! exact currently open insertion block. `None` means the path just terminated;
//! installing any terminator consumes `Some(block)`, and activating a successor
//! requires the state to be empty. This small state machine makes abandoning an
//! unterminated block or writing a second terminator an immediate invariant
//! failure before the builder's sealing backstop.
//!
//! A conditional evaluates each condition before allocating the successors it
//! can reach. Only a continuing condition receives arm and fallback blocks, and
//! a join exists only when checked HIR says normal continuation is possible.
//! This progressive allocation prevents a diverging expression from leaving
//! dead synthetic blocks behind. Every arm starts from the same forked
//! current-value environment. Continuing predecessors remain pending until all
//! paths have lowered, when differing outer-place versions become typed join
//! parameters in stable root order. Equal versions continue directly,
//! terminating paths contribute nothing, and branch-local versions escape to
//! neither siblings nor the continuation. A condition or scrutinee may itself
//! complete an `inout` call, so every successor begins from the post-expression
//! environment. Straight-line assignment first prepares any effectful Array
//! indices, then evaluates its right-hand side against the current
//! environment. Only afterward does it read the then-current root aggregate
//! and rebuild the prepared field, tuple, or Array path from the leaf upward.
//! That ordering preserves disjoint right-hand-side mutations beneath the same
//! root without reevaluating destination indices.
//!
//! A binding lowers its initializer once before applying the checked receiver
//! shape. Named leaves publish the value presented to them, tuple nodes emit
//! pure ordinal projections from the one aggregate SSA value, and wildcard
//! leaves emit nothing. This recursive walk preserves source-order local
//! identity without introducing storage or repeating initializer evaluation.
//!
//! A loop allocates its typed header before evaluating the condition, then
//! allocates body and exit only if that expression continues. Assignments and
//! nested direct-`inout` calls in its condition and complete checked body
//! identify which outer places need header parameters. The preheader supplies
//! their old versions, the condition reads the parameterized header environment,
//! and a continuing body supplies its final versions on the backedge. Body and
//! false exit both observe writebacks performed by the condition, preserving
//! the zero-iteration path without lowering source places through memory.
//!
//! A checked enum match evaluates its scrutinee exactly once, expands the sparse
//! best-match decision against the exact scrutinee application's possible case
//! inventory, and emits one logical switch group per selected source arm.
//! Named payload patterns become arm-block parameters whose incoming operands
//! retain their exact case-owned slots; wildcard positions create nothing.
//! Only singleton exact-case edges can produce payload values, while grouped
//! fallback edges remain payload-free. Each arm publishes its parameter values
//! under the checked function-local identities before lowering the body.
//! Statement and expression forms share the same join construction, with outer
//! mutable outer places followed by the optional expression result. An empty enum
//! terminates with the scrutinee as uninhabited evidence and creates no arm,
//! join, or fabricated result.
//!
//! # Expression translation
//!
//! This module translates expressions only because it owns the exact block in
//! which their runtime instructions belong. Checked HIR has already selected
//! declarations, types, conversions, callable targets, substitution frames,
//! and evidence; expression lowering preserves those decisions in source
//! evaluation order and never repeats lookup, inference, or conformance search.
//! A call to the exact kernel trap preserves that ordinary instruction order,
//! but its `Unit` result is followed by a dedicated `Trap` terminator. Other
//! noncontinuing expressions retain their evidence-bearing `Unreachable`
//! shape; spelling alone cannot choose between the two.
//! Direct `inout` call arguments prepare place values and aggregate rebuild
//! bases from left to right. The call produces one hidden tuple; only after
//! normal return does lowering project its logical result and publish all
//! writebacks as one grouped phase.
//! The parent [`Lowerer`] remains responsible for converting semantic identities
//! and normalized terms into program-owned generic-LIR identities. Keeping that
//! boundary explicit lets CFG construction decide *where* work executes without
//! acquiring a second, competing account of *what* the checked work means.

use std::collections::{HashMap, HashSet};

use lace_sema::{
    CheckedTypeTerm, DeclContentKind, DeclRef, HIRArrayBoundsEvidence, HIRArrayCountBase,
    HIRArrayCountExpression, HIRArrayElementSelection, HIRArrayExpression, HIRArrayIndexExpression,
    HIRAssignmentStatement, HIRBindingPattern, HIRBindingStatement, HIRBlock,
    HIRBooleanLiteralExpression, HIRCallArgument, HIRCallAuthorization, HIRCoercionExpression,
    HIRConditionalStatement, HIRControlTransferTargetID, HIRExpression,
    HIRForeignByteRegionBoundsEvidence, HIRForeignByteRegionSource, HIRFunctionCompletion,
    HIRIntegerLiteralExpression, HIRLocalBinding, HIRMatchDecisionPlan, HIRMatchExpression,
    HIRMatchPattern, HIRMatchStatement, HIRParameterReferenceExpression, HIRPlace,
    HIRPlaceProjection, HIRPlaceReadExpression, HIRPlaceRootIdentity, HIRRepeatedArrayExpression,
    HIRStatement, HIRStoredFieldPlaceProjection, HIRStringBoundsEvidence,
    HIRStringCodeUnitCountExpression, HIRStringCodeUnitExpression, HIRStringLiteralExpression,
    HIRTupleElementPlaceProjection, HIRTupleElementProjectionExpression, HIRTupleExpression,
    HIRUnitExpression, KernelIntrinsic, LocalBindingID, NormalizationEnvironment,
    TypeConvertibilityWitness,
};
use lace_source::Span;

use crate::generic_cfg_builder::{GenericLIRCFGConstructionError, GenericLIRFunctionBuilder};
use crate::{
    GenericLIRArrayBoundsEvidence, GenericLIRArrayElementUpdate, GenericLIRBlockID,
    GenericLIRBranchDestination, GenericLIRCallableReference, GenericLIREnumPayloadInitializer,
    GenericLIREnumSwitchCaseGroup, GenericLIRForeignByteRegionArgument,
    GenericLIRForeignByteRegionBoundsEvidence, GenericLIRForeignByteRegionSource,
    GenericLIRForeignCallArgument, GenericLIRFunction, GenericLIRFunctionID,
    GenericLIRIncomingOperand, GenericLIRInstructionKind, GenericLIRStructFieldInitializer,
    GenericLIRTerminatorKind, GenericLIRType, GenericLIRValueID, LIRCallAuthorization,
    LIRStaticUTF8Value, LIRStringBoundsEvidence,
};

use super::Lowerer;

mod loops;

use loops::ActiveLoopLoweringFrames;

/// One storage root's current function-local SSA realization.
///
/// Checked HIR preserves local and direct-`inout` roots as places, while generic
/// lowering represents their currently visible contents directly as SSA
/// values. Assignment and completed calls replace map entries rather than
/// forcing either category into address-backed storage. The canonical stored
/// type remains beside the value so every read validates the checked place
/// contract.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct LoweredPlaceValue {
    value: GenericLIRValueID,
    stored_type: CheckedTypeTerm,
}

/// Current SSA versions visible at one exact source-control-flow point.
///
/// Forking clones the complete lexical view for an alternative. Joining later
/// projects only identities that existed before the fork, so bindings created
/// inside an arm cannot escape. Loop lowering uses the same abstraction: a
/// header publishes parameter versions before its condition, each backedge
/// supplies the body's final versions, and the false exit restores the header
/// view so body-local identities cannot escape.
#[derive(Clone, Debug, Default)]
struct CurrentPlaceValues {
    by_root: HashMap<HIRPlaceRootIdentity, LoweredPlaceValue>,
}

impl CurrentPlaceValues {
    /// Forks one independent alternative from this exact control-flow point.
    fn fork(&self) -> Self {
        self.clone()
    }

    /// Resets a sibling path to the same pre-branch lexical and SSA view.
    fn reset_to(&mut self, snapshot: &Self) {
        self.clone_from(snapshot);
    }

    /// Returns the current version for one exact semantic storage root.
    fn get(&self, root: HIRPlaceRootIdentity) -> Option<LoweredPlaceValue> {
        self.by_root.get(&root).copied()
    }

    /// Publishes a first version or replaces an already-visible version.
    fn insert(
        &mut self,
        root: HIRPlaceRootIdentity,
        value: LoweredPlaceValue,
    ) -> Option<LoweredPlaceValue> {
        self.by_root.insert(root, value)
    }

    /// Lists visible roots in deterministic declaration order.
    ///
    /// Incoming places precede locals because their values exist at function
    /// entry. Each category then uses its declaration-owned source ordinal.
    ///
    fn roots_in_stable_order(&self) -> Vec<HIRPlaceRootIdentity> {
        let mut roots: Vec<_> = self.by_root.keys().copied().collect();
        roots.sort_by_key(|root| match root {
            HIRPlaceRootIdentity::InoutParameter(declaration) => (0, declaration.content().index()),
            HIRPlaceRootIdentity::Local(binding) => (1, binding.ordinal()),
        });
        roots
    }
}

/// One normally continuing path withheld until its join signature is known.
///
/// A pending predecessor owns its final block, its exact post-body place
/// versions, and the terminator that will eventually target the join. Deferral
/// preserves the CFG builder's one-shot terminator contract while allowing a
/// no-else false edge to receive arguments discovered only after arm lowering.
struct PendingJoinPredecessor {
    block: GenericLIRBlockID,
    source_span: Span,
    place_values: CurrentPlaceValues,
    result: Option<GenericLIRValueID>,
    terminator: PendingJoinTerminator,
}

/// One predeclared match arm and the payload locals defined at its entry.
///
/// The block and incoming operands form the predecessor-side edge contract.
/// Each binding/value pair forms the successor-side lexical contract. Keeping
/// both views together makes it impossible to allocate a payload parameter
/// without also seeding the checked local that consumes it.
struct PreparedMatchArm<'hir> {
    block: GenericLIRBlockID,
    incoming: Vec<GenericLIRIncomingOperand>,
    payload_bindings: Vec<(&'hir HIRLocalBinding, GenericLIRValueID)>,
}

/// Shape of a pending edge whose join destination is not complete yet.
enum PendingJoinTerminator {
    /// A continuing arm or else body branches directly to the join.
    Branch,
    /// The final condition's true edge enters its arm and false edge joins.
    NoElseCondition {
        condition: GenericLIRValueID,
        true_target: GenericLIRBlockID,
    },
}

/// Result of translating one checked expression at the active program point.
///
/// `Continues` carries the one SSA value available to an enclosing operation.
/// `DoesNotContinue` means lowering already consumed the insertion point with
/// the expression's untargeted exit, so no caller may fabricate an operand or
/// emit later source work.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum LoweredExpression {
    Continues(GenericLIRValueID),
    DoesNotContinue,
}

/// One caller place whose effectful designation has completed.
///
/// Array edges retain the checked-index SSA result produced while arguments
/// were evaluated left-to-right. Field and tuple edges need no preparation.
/// No aggregate value is captured here: after all arguments are prepared, one
/// current root value becomes the common base for grouped writeback.
struct PreparedPlace<'hir> {
    place: &'hir HIRPlace,
    projections: Vec<PreparedPlaceProjection<'hir>>,
}

/// One prepared aggregate edge in a caller place.
///
/// The semantic selection remains the authority for types and normalized
/// identity. Its checked-index value is the sole dynamic-bounds provenance
/// consumed by both a pre-call read and a post-call functional update.
enum PreparedPlaceProjection<'hir> {
    StoredField(HIRStoredFieldPlaceProjection),
    TupleElement(HIRTupleElementPlaceProjection),
    ArrayElement {
        selection: &'hir HIRArrayElementSelection,
        checked_index: GenericLIRValueID,
    },
}

/// One caller place prepared before a direct `inout` invocation.
struct PreparedInoutWriteback<'hir> {
    prepared_place: PreparedPlace<'hir>,
}

/// One hidden call outcome paired with its already-prepared caller place.
struct ReturnedInoutWriteback<'hir> {
    prepared_place: PreparedPlace<'hir>,
    value: GenericLIRValueID,
}

/// Lowers one checked function body into an explicit generic-LIR CFG.
///
/// Runtime parameters and local places reuse exact SSA values by stable
/// semantic identity. The visible `place_values` environment is forked across
/// alternatives, while `published_local_ids` is never forked and proves that a
/// semantic local identity is introduced only once anywhere in the function.
/// Statement-scrap bodies recurse through the same state because they expand
/// inline into their surrounding effective statement sequence.
pub(super) struct CheckedFunctionCFGLowerer {
    function: GenericLIRFunctionID,
    function_builder: GenericLIRFunctionBuilder,
    active_block: Option<GenericLIRBlockID>,
    semantic_function: DeclRef,
    semantic_exit_target: HIRControlTransferTargetID,
    normalization: NormalizationEnvironment,
    parameter_values: HashMap<DeclRef, GenericLIRValueID>,
    place_values: CurrentPlaceValues,
    inout_parameter_roots: Vec<HIRPlaceRootIdentity>,
    hidden_outcome_type: Option<GenericLIRType>,
    published_local_ids: HashSet<LocalBindingID>,
    next_conditional_ordinal: usize,
    next_match_ordinal: usize,
    next_while_ordinal: usize,
    active_loop_frames: ActiveLoopLoweringFrames,
}

impl CheckedFunctionCFGLowerer {
    /// Takes ownership of a signature-complete builder and its selected entry.
    #[allow(
        clippy::too_many_arguments,
        reason = "the constructor states each independent function-lowering owner and environment explicitly"
    )]
    pub(super) fn new(
        function: GenericLIRFunctionID,
        function_builder: GenericLIRFunctionBuilder,
        entry_block: GenericLIRBlockID,
        semantic_function: DeclRef,
        semantic_exit_target: HIRControlTransferTargetID,
        normalization: NormalizationEnvironment,
        parameter_values: HashMap<DeclRef, GenericLIRValueID>,
        inout_parameter_values: Vec<(DeclRef, CheckedTypeTerm, GenericLIRValueID)>,
        hidden_outcome_type: Option<GenericLIRType>,
    ) -> Self {
        let mut place_values = CurrentPlaceValues::default();
        let mut inout_parameter_roots = Vec::with_capacity(inout_parameter_values.len());
        for (declaration, stored_type, value) in inout_parameter_values {
            let root = HIRPlaceRootIdentity::InoutParameter(declaration);
            assert!(
                place_values
                    .insert(root, LoweredPlaceValue { value, stored_type })
                    .is_none(),
                "each direct inout parameter seeds one distinct storage root"
            );
            inout_parameter_roots.push(root);
        }
        assert_eq!(
            hidden_outcome_type.is_some(),
            !inout_parameter_roots.is_empty(),
            "hidden outcome presence exactly follows direct inout parameters"
        );
        Self {
            function,
            function_builder,
            active_block: Some(entry_block),
            semantic_function,
            semantic_exit_target,
            normalization,
            parameter_values,
            place_values,
            inout_parameter_roots,
            hidden_outcome_type,
            published_local_ids: HashSet::new(),
            next_conditional_ordinal: 0,
            next_match_ordinal: 0,
            next_while_ordinal: 0,
            active_loop_frames: ActiveLoopLoweringFrames::default(),
        }
    }

    /// Lowers source statements, applies checked completion, and seals the CFG.
    ///
    /// The source block deliberately excludes implicit completion. Its HIR flow
    /// summary first proves whether an insertion point remains; the completion
    /// variant then either requires no such point or consumes it with the
    /// checked implicit Unit return. Every successful path is terminated before
    /// publication.
    pub(super) fn lower_and_seal(
        mut self,
        body: &HIRBlock,
        completion: &HIRFunctionCompletion,
        lowerer: &mut Lowerer<'_>,
    ) -> GenericLIRFunction {
        self.lower_block(body, lowerer);
        match completion {
            HIRFunctionCompletion::ClosingBraceUnreachable => assert!(
                self.active_block.is_none(),
                "an unreachable checked closing brace has no generic-LIR insertion point"
            ),
            HIRFunctionCompletion::ImplicitUnitReturn(completion) => {
                assert!(
                    self.active_block.is_some(),
                    "a checked implicit completion follows one normal body path"
                );
                self.lower_return(
                    completion.target(),
                    completion.expression(),
                    completion.span(),
                    lowerer,
                );
            }
        }
        assert!(
            self.active_block.is_none(),
            "function completion consumes every remaining generic-LIR path"
        );
        self.seal_function()
    }

    /// Lowers one checked source sequence and verifies its retained flow fact.
    fn lower_block(&mut self, block: &HIRBlock, lowerer: &mut Lowerer<'_>) {
        assert!(
            self.active_block.is_some(),
            "a checked source block begins on a reachable generic-LIR path"
        );
        for statement in block.statements() {
            self.lower_statement(statement, lowerer);
        }
        assert_eq!(
            self.active_block.is_some(),
            block.control_flow_summary().has_normal_continuation(),
            "generic-LIR insertion state matches the checked block flow summary"
        );
    }

    /// Lowers one statement from an open insertion point.
    fn lower_statement(&mut self, statement: &HIRStatement, lowerer: &mut Lowerer<'_>) {
        assert!(
            self.active_block.is_some(),
            "checked HIR cannot contain a statement after a terminating predecessor"
        );
        match statement {
            HIRStatement::Expression(statement) => {
                self.lower_expression(statement.expression(), lowerer);
            }
            HIRStatement::Binding(binding) => self.lower_binding(binding, lowerer),
            HIRStatement::Assignment(assignment) => self.lower_assignment(assignment, lowerer),
            HIRStatement::Conditional(conditional) => self.lower_conditional(conditional, lowerer),
            HIRStatement::Match(matched) => self.lower_match_statement(matched, lowerer),
            HIRStatement::While(loop_statement) => self.lower_while(loop_statement, lowerer),
            HIRStatement::Return(returned) => self.lower_return(
                returned.target(),
                returned.expression(),
                returned.span(),
                lowerer,
            ),
            HIRStatement::ScrapReference(scrap) => {
                for body in scrap.definition_bodies() {
                    self.lower_block(body, lowerer);
                }
            }
        }
        assert_eq!(
            self.active_block.is_some(),
            statement.control_flow_summary().has_normal_continuation(),
            "generic-LIR insertion state matches the checked statement flow summary"
        );
    }

    /// Lowers one flat source conditional chain into explicit graph edges.
    ///
    /// Each condition is evaluated once in its false-path block. Its true body
    /// and the next condition, final else, or all-false join are distinct exact
    /// destinations. Checked body summaries identify the continuing
    /// predecessors; their post-body value environments determine the join's
    /// minimal typed parameter list without recalculating reachability.
    fn lower_conditional(
        &mut self,
        conditional: &HIRConditionalStatement,
        lowerer: &mut Lowerer<'_>,
    ) {
        assert!(
            !conditional.arms().is_empty(),
            "checked conditional HIR retains its leading condition-bearing arm"
        );
        let ordinal = self.next_conditional_ordinal;
        self.next_conditional_ordinal += 1;
        let outer_place_values = self.place_values.fork();
        let mut pending_predecessors = Vec::new();
        let mut condition_path_reaches_next_arm = true;

        for (arm_index, arm) in conditional.arms().iter().enumerate() {
            if !condition_path_reaches_next_arm {
                break;
            }
            let LoweredExpression::Continues(condition) =
                self.lower_expression(arm.condition(), lowerer)
            else {
                condition_path_reaches_next_arm = false;
                continue;
            };
            let condition_place_values = self.place_values.fork();
            let true_target = self.function_builder.create_block(
                Some(format!("conditional.{ordinal}.arm.{arm_index}")),
                Some(arm.body().span()),
            );
            let next_condition = conditional.arms().get(arm_index + 1).map(|next| {
                self.function_builder.create_block(
                    Some(format!("conditional.{ordinal}.condition.{}", arm_index + 1)),
                    Some(next.condition().span()),
                )
            });
            let else_target = (next_condition.is_none() && conditional.else_block().is_some())
                .then(|| {
                    self.function_builder.create_block(
                        Some(format!("conditional.{ordinal}.else")),
                        conditional.else_block().map(HIRBlock::span),
                    )
                });
            let final_false_edge_joins = next_condition.is_none() && else_target.is_none();
            if final_false_edge_joins {
                pending_predecessors.push(PendingJoinPredecessor {
                    block: self.suspend_active_block(),
                    source_span: arm.condition().span(),
                    place_values: condition_place_values.fork(),
                    result: None,
                    terminator: PendingJoinTerminator::NoElseCondition {
                        condition,
                        true_target,
                    },
                });
            } else {
                let false_target = next_condition
                    .or(else_target)
                    .expect("a non-final condition retains one false-path block");
                self.terminate_active(
                    Some(arm.condition().span()),
                    GenericLIRTerminatorKind::ConditionalBranch {
                        condition,
                        true_destination: empty_destination(true_target),
                        false_destination: empty_destination(false_target),
                    },
                );
            }

            self.activate_block(true_target);
            self.place_values.reset_to(&condition_place_values);
            self.lower_block(arm.body(), lowerer);
            if arm.body().control_flow_summary().has_normal_continuation() {
                pending_predecessors.push(PendingJoinPredecessor {
                    block: self.suspend_active_block(),
                    source_span: arm.body().span(),
                    place_values: self.place_values.fork(),
                    result: None,
                    terminator: PendingJoinTerminator::Branch,
                });
            }
            assert!(
                self.active_block.is_none(),
                "an arm either terminates itself or branches to the conditional join"
            );

            self.place_values = condition_place_values;
            if let Some(next_condition) = next_condition {
                self.activate_block(next_condition);
            } else if let Some(else_target) = else_target {
                self.activate_block(else_target);
                condition_path_reaches_next_arm = false;
            } else {
                condition_path_reaches_next_arm = false;
            }
        }

        if let Some(else_body) = conditional
            .else_block()
            .filter(|_| self.active_block.is_some())
        {
            self.lower_block(else_body, lowerer);
            if else_body.control_flow_summary().has_normal_continuation() {
                pending_predecessors.push(PendingJoinPredecessor {
                    block: self.suspend_active_block(),
                    source_span: else_body.span(),
                    place_values: self.place_values.fork(),
                    result: None,
                    terminator: PendingJoinTerminator::Branch,
                });
            }
            assert!(
                self.active_block.is_none(),
                "a final else either terminates itself or branches to the join"
            );
        }

        if conditional.control_flow_summary().has_normal_continuation() {
            let join = self.function_builder.create_block(
                Some(format!("conditional.{ordinal}.join")),
                Some(conditional.span()),
            );
            let joined_result = self.finish_join(
                join,
                conditional.span(),
                outer_place_values,
                pending_predecessors,
                None,
                lowerer,
            );
            assert!(
                joined_result.is_none(),
                "a statement conditional join produces no expression result"
            );
            self.activate_block(join);
        } else {
            assert!(
                pending_predecessors.is_empty(),
                "a conditional without normal continuation has no pending join predecessors"
            );
            self.place_values = outer_place_values;
        }
    }

    /// Lowers one checked statement match through runtime-possible cases.
    ///
    /// The semantic plan selects source arms sparsely because hidden case
    /// identities cannot cross a use-site visibility boundary. Generic
    /// lowering may consult compiler-private inhabitation evidence: it expands
    /// every case not disproved at runtime in canonical source order, grouping
    /// every case selected by one fallback arm under its single destination.
    fn lower_match_statement(&mut self, matched: &HIRMatchStatement, lowerer: &mut Lowerer<'_>) {
        let pre_scrutinee_values = self.place_values.fork();
        let LoweredExpression::Continues(scrutinee) =
            self.lower_expression(matched.scrutinee(), lowerer)
        else {
            assert!(
                !matched.control_flow_summary().has_normal_continuation(),
                "a noncontinuing match scrutinee leaves no statement successor"
            );
            return;
        };
        if matched.arms().is_empty() {
            self.terminate_statically_empty_match(scrutinee, matched.span(), pre_scrutinee_values);
            return;
        }
        let dispatch_place_values = self.place_values.fork();

        let ordinal = self.next_match_ordinal;
        self.next_match_ordinal += 1;
        let prepared_arms = matched
            .arms()
            .iter()
            .map(|arm| {
                self.prepare_match_arm(
                    ordinal,
                    arm.index().index(),
                    arm.span(),
                    arm.pattern(),
                    lowerer,
                )
            })
            .collect::<Vec<_>>();
        let case_groups = self.expand_match_decision(matched.decision(), &prepared_arms, lowerer);
        self.terminate_active(
            Some(matched.span()),
            GenericLIRTerminatorKind::SwitchEnum {
                scrutinee,
                case_groups,
            },
        );

        let mut pending_predecessors = Vec::new();
        for arm in matched.arms() {
            let prepared = &prepared_arms[arm.index().index()];
            self.place_values.reset_to(&dispatch_place_values);
            self.activate_block(prepared.block);
            self.publish_match_arm_payload_bindings(prepared);
            self.lower_block(arm.body(), lowerer);
            if arm.body().control_flow_summary().has_normal_continuation() {
                pending_predecessors.push(PendingJoinPredecessor {
                    block: self.suspend_active_block(),
                    source_span: arm.body().span(),
                    place_values: self.place_values.fork(),
                    result: None,
                    terminator: PendingJoinTerminator::Branch,
                });
            }
            assert!(
                self.active_block.is_none(),
                "a match arm either terminates itself or awaits the statement join"
            );
        }

        if matched.control_flow_summary().has_normal_continuation() {
            let join = self
                .function_builder
                .create_block(Some(format!("match.{ordinal}.join")), Some(matched.span()));
            let joined_result = self.finish_join(
                join,
                matched.span(),
                dispatch_place_values,
                pending_predecessors,
                None,
                lowerer,
            );
            assert!(
                joined_result.is_none(),
                "a statement match join produces no expression result"
            );
            self.activate_block(join);
        } else {
            assert!(
                pending_predecessors.is_empty(),
                "a noncontinuing match has no pending arm predecessor"
            );
            self.place_values = dispatch_place_values;
        }
    }

    /// Lowers one checked value match and joins only continuing arm results.
    ///
    /// A result block parameter forms the SSA dominance boundary between
    /// mutually exclusive arms and the enclosing expression. Diverging arms
    /// contribute no edge and no sentinel value; when every arm diverges the
    /// expression returns `DoesNotContinue` without allocating a join.
    fn lower_match_expression(
        &mut self,
        matched: &HIRMatchExpression,
        lowerer: &mut Lowerer<'_>,
    ) -> LoweredExpression {
        let pre_scrutinee_values = self.place_values.fork();
        let LoweredExpression::Continues(scrutinee) =
            self.lower_expression(matched.scrutinee(), lowerer)
        else {
            return LoweredExpression::DoesNotContinue;
        };
        if matched.arms().is_empty() {
            self.terminate_statically_empty_match(scrutinee, matched.span(), pre_scrutinee_values);
            return LoweredExpression::DoesNotContinue;
        }
        let dispatch_place_values = self.place_values.fork();

        let ordinal = self.next_match_ordinal;
        self.next_match_ordinal += 1;
        let prepared_arms = matched
            .arms()
            .iter()
            .map(|arm| {
                self.prepare_match_arm(
                    ordinal,
                    arm.index().index(),
                    arm.span(),
                    arm.pattern(),
                    lowerer,
                )
            })
            .collect::<Vec<_>>();
        let case_groups = self.expand_match_decision(matched.decision(), &prepared_arms, lowerer);
        self.terminate_active(
            Some(matched.span()),
            GenericLIRTerminatorKind::SwitchEnum {
                scrutinee,
                case_groups,
            },
        );

        let mut pending_predecessors = Vec::new();
        for arm in matched.arms() {
            let prepared = &prepared_arms[arm.index().index()];
            self.place_values.reset_to(&dispatch_place_values);
            self.activate_block(prepared.block);
            self.publish_match_arm_payload_bindings(prepared);
            if let LoweredExpression::Continues(result) =
                self.lower_expression(arm.expression(), lowerer)
            {
                pending_predecessors.push(PendingJoinPredecessor {
                    block: self.suspend_active_block(),
                    source_span: arm.span(),
                    place_values: self.place_values.fork(),
                    result: Some(result),
                    terminator: PendingJoinTerminator::Branch,
                });
            }
            assert!(
                self.active_block.is_none(),
                "a value arm either terminates itself or awaits the result join"
            );
        }

        if pending_predecessors.is_empty() {
            self.place_values = dispatch_place_values;
            return LoweredExpression::DoesNotContinue;
        }

        let join = self
            .function_builder
            .create_block(Some(format!("match.{ordinal}.join")), Some(matched.span()));
        let result = self
            .finish_join(
                join,
                matched.span(),
                dispatch_place_values,
                pending_predecessors,
                Some(matched.checked_type()),
                lowerer,
            )
            .expect("a match-expression join publishes one result parameter");
        self.activate_block(join);
        LoweredExpression::Continues(result)
    }

    /// Ends a match whose exact generic enum application has no possible case.
    ///
    /// Semantic checking proves that no source arm can be selected, while the
    /// scrutinee's ordinary SSA definition gives Generic LIR concrete evidence
    /// for the terminating path. The generic validator independently rechecks
    /// that this exact application has an empty runtime-case inventory. No arm
    /// or join block is therefore needed, and no value is fabricated for an
    /// enclosing expression.
    fn terminate_statically_empty_match(
        &mut self,
        scrutinee: GenericLIRValueID,
        span: Span,
        outer_place_values: CurrentPlaceValues,
    ) {
        self.terminate_active(
            Some(span),
            GenericLIRTerminatorKind::Unreachable { source: scrutinee },
        );
        self.place_values = outer_place_values;
    }

    /// Predeclares one arm's edge-produced values and checked local bindings.
    ///
    /// Only a named positional pattern requests a payload value. Its exact
    /// source slot becomes one incoming operand and one correspondingly typed
    /// block parameter. Wildcards deliberately allocate neither, so later
    /// phases never mistake an ignored payload for live runtime data.
    fn prepare_match_arm<'hir>(
        &mut self,
        match_ordinal: usize,
        arm_index: usize,
        arm_span: Span,
        pattern: &'hir HIRMatchPattern,
        lowerer: &mut Lowerer<'_>,
    ) -> PreparedMatchArm<'hir> {
        let block = self.function_builder.create_block(
            Some(format!("match.{match_ordinal}.arm.{arm_index}")),
            Some(arm_span),
        );
        let mut incoming = Vec::new();
        let mut payload_bindings = Vec::new();
        for payload_pattern in pattern.payload().into_iter().flatten() {
            let Some(binding) = payload_pattern.binding() else {
                continue;
            };
            let slot = lowerer.lower_enum_payload_slot(payload_pattern.slot());
            let type_ = lowerer.lower_checked_type(binding.stored_type(), &self.normalization);
            let value = self
                .function_builder
                .append_block_parameter(block, type_, Some(payload_pattern.span()))
                .expect("a freshly created match arm accepts its payload parameters");
            incoming.push(GenericLIRIncomingOperand::Payload(slot));
            payload_bindings.push((binding, value));
        }
        PreparedMatchArm {
            block,
            incoming,
            payload_bindings,
        }
    }

    /// Makes one exact arm's payload parameters available under their HIR names.
    ///
    /// Publication happens only after the outer lexical environment has been
    /// restored for this alternative. Consequently an arm-local name may
    /// shadow an outer local in source while retaining a distinct semantic
    /// identity, and cannot escape into a sibling arm or the post-match join.
    fn publish_match_arm_payload_bindings(&mut self, arm: &PreparedMatchArm<'_>) {
        for (binding, value) in &arm.payload_bindings {
            self.publish_local_value(binding, binding.stored_type(), *value);
        }
    }

    /// Expands one visibility-safe decision over runtime-possible cases.
    fn expand_match_decision(
        &self,
        decision: &HIRMatchDecisionPlan,
        arms: &[PreparedMatchArm<'_>],
        lowerer: &mut Lowerer<'_>,
    ) -> Vec<GenericLIREnumSwitchCaseGroup> {
        let definition = lowerer
            .program
            .enums()
            .definition(decision.enum_id())
            .expect("a checked match decision retains its complete local enum");
        let scrutinee_type = decision.scrutinee_type();
        assert!(
            definition.cases().iter().any(|case| {
                lowerer
                    .program
                    .enum_case_may_be_inhabited_for_type(scrutinee_type, case.id())
                    .expect("a checked match application and case share one local enum")
            }),
            "a statically uninhabited enum scrutinee cannot continue to a logical switch",
        );
        let mut cases_by_arm = vec![Vec::new(); arms.len()];
        for case in definition.cases() {
            if !lowerer
                .program
                .enum_case_may_be_inhabited_for_type(scrutinee_type, case.id())
                .expect("a checked match application and case share one local enum")
            {
                continue;
            }
            let selected = decision
                .selected_arm(case.id())
                .expect("an exhaustive checked plan selects every runtime-possible enum case");
            cases_by_arm
                .get_mut(selected.index())
                .expect("a checked match decision selects one source arm block")
                .push(lowerer.lower_enum_case(case.id()));
        }

        let mut groups = cases_by_arm
            .into_iter()
            .zip(arms)
            .map(|(cases, arm)| {
                if !arm.incoming.is_empty() {
                    let [case] = cases.as_slice() else {
                        panic!("a payload-binding arm must select one exact runtime enum case")
                    };
                    assert!(
                        arm.incoming.iter().all(|incoming| matches!(
                            incoming,
                            GenericLIRIncomingOperand::Payload(slot) if slot.case() == *case
                        )),
                        "every arm payload operand belongs to its exact selected enum case"
                    );
                }
                GenericLIREnumSwitchCaseGroup::new(
                    cases,
                    GenericLIRBranchDestination::new_with_incoming(arm.block, arm.incoming.clone()),
                )
            })
            .collect::<Vec<_>>();
        groups.sort_by_key(|group| {
            group
                .cases()
                .first()
                .expect("every checked source arm is selected by at least one case")
                .ordinal()
        });
        groups
    }

    /// Completes pending edges and publishes the exact post-join place view.
    ///
    /// Only identities visible before the joined construct participate. A
    /// version shared by every continuing predecessor already dominates the
    /// join and is reused. A differing version receives one block parameter,
    /// allocated in stable root order; every predecessor supplies
    /// arguments in that same order. With one continuing predecessor all
    /// versions are necessarily direct, so lowering does not manufacture
    /// redundant phis.
    fn finish_join(
        &mut self,
        join: GenericLIRBlockID,
        join_span: Span,
        outer_place_values: CurrentPlaceValues,
        pending_predecessors: Vec<PendingJoinPredecessor>,
        result_type: Option<CheckedTypeTerm>,
        lowerer: &mut Lowerer<'_>,
    ) -> Option<GenericLIRValueID> {
        assert!(
            !pending_predecessors.is_empty(),
            "a checked structured join has at least one continuing predecessor"
        );

        let mut continuation_values = outer_place_values.fork();
        let mut merged_roots = Vec::new();
        for root in outer_place_values.roots_in_stable_order() {
            self.assert_root_belongs_to_function(root);
            let outer = outer_place_values
                .get(root)
                .expect("a listed outer identity retains its pre-join version");
            let first = pending_predecessors[0]
                .place_values
                .get(root)
                .expect("a continuing path retains every outer place root");
            assert_eq!(
                first.stored_type, outer.stored_type,
                "an outer place preserves its canonical stored type across a structured join"
            );
            for predecessor in &pending_predecessors[1..] {
                let candidate = predecessor
                    .place_values
                    .get(root)
                    .expect("a continuing path retains every outer place root");
                assert_eq!(
                    candidate.stored_type, first.stored_type,
                    "all versions of one place preserve its canonical stored type"
                );
            }

            let all_equal = pending_predecessors
                .iter()
                .all(|predecessor| predecessor.place_values.get(root) == Some(first));
            let joined = if all_equal {
                first
            } else {
                let type_ = lowerer.lower_checked_type(first.stored_type, &self.normalization);
                let value = self
                    .function_builder
                    .append_block_parameter(join, type_, Some(join_span))
                    .expect("join parameters precede every continuation instruction");
                merged_roots.push(root);
                LoweredPlaceValue {
                    value,
                    stored_type: first.stored_type,
                }
            };
            let previous = continuation_values.insert(root, joined);
            assert!(
                previous.is_some(),
                "joining replaces one value for each pre-join place root"
            );
        }

        let joined_result = result_type.map(|result_type| {
            assert!(
                pending_predecessors
                    .iter()
                    .all(|predecessor| predecessor.result.is_some()),
                "every continuing value-producing path supplies its expression result"
            );
            let type_ = lowerer.lower_checked_type(result_type, &self.normalization);
            self.function_builder
                .append_block_parameter(join, type_, Some(join_span))
                .expect("the joined expression result precedes continuation instructions")
        });

        for predecessor in pending_predecessors {
            let mut arguments = merged_roots
                .iter()
                .map(|root| {
                    predecessor
                        .place_values
                        .get(*root)
                        .expect("every merged outer place reaches each continuing predecessor")
                        .value
                })
                .collect::<Vec<_>>();
            if joined_result.is_some() {
                arguments.push(
                    predecessor
                        .result
                        .expect("a value-producing join predecessor retains its result"),
                );
            } else {
                assert!(
                    predecessor.result.is_none(),
                    "a statement-only join predecessor carries no expression result"
                );
            }
            let destination = GenericLIRBranchDestination::new(join, arguments);
            let terminator = match predecessor.terminator {
                PendingJoinTerminator::Branch => GenericLIRTerminatorKind::Branch(destination),
                PendingJoinTerminator::NoElseCondition {
                    condition,
                    true_target,
                } => GenericLIRTerminatorKind::ConditionalBranch {
                    condition,
                    true_destination: empty_destination(true_target),
                    false_destination: destination,
                },
            };
            self.function_builder
                .terminate_block(predecessor.block, Some(predecessor.source_span), terminator)
                .expect("each pending join predecessor receives one terminator");
        }

        self.place_values = continuation_values;
        joined_result
    }

    /// Lowers the initializer once, then applies the checked binding pattern.
    ///
    /// Decomposition projects each non-wildcard child by ordinal from its
    /// immediate parent tuple and uses the child's exact checked element type.
    /// Wildcards introduce no local place and emit no projection.
    fn lower_binding(&mut self, statement: &HIRBindingStatement, lowerer: &mut Lowerer<'_>) {
        let initializer = statement.initializer();
        let LoweredExpression::Continues(value) = self.lower_expression(initializer, lowerer)
        else {
            return;
        };
        self.lower_binding_pattern(
            statement.pattern(),
            value,
            initializer.checked_type(),
            lowerer,
        );
    }

    /// Publishes named leaves by recursively projecting one checked product.
    fn lower_binding_pattern(
        &mut self,
        pattern: &HIRBindingPattern,
        value: GenericLIRValueID,
        value_type: CheckedTypeTerm,
        lowerer: &mut Lowerer<'_>,
    ) {
        match pattern {
            HIRBindingPattern::Named(binding) => {
                self.publish_local_value(binding, value_type, value)
            }
            HIRBindingPattern::Wildcard { .. } => {}
            HIRBindingPattern::Tuple(tuple) => {
                assert_eq!(
                    tuple.checked_type(),
                    value_type,
                    "a tuple pattern must match the exact checked type of the value it decomposes"
                );
                for (ordinal, element) in tuple.elements().iter().enumerate() {
                    let Some(element_type) = element.checked_type() else {
                        continue;
                    };
                    let projected = self.emit_tuple_element_projection(
                        value,
                        ordinal,
                        element_type,
                        element.span(),
                        lowerer,
                    );
                    self.lower_binding_pattern(element, projected, element_type, lowerer);
                }
            }
        }
    }

    /// Prepares a destination, evaluates its replacement, and publishes it.
    ///
    /// Array indices belong to place designation, so each is evaluated and
    /// checked before the right-hand side. After the replacement continues,
    /// the then-current complete root becomes the functional-update base,
    /// preserving disjoint mutations performed by that expression. A trap or
    /// nonreturning index prevents the right-hand side from running; a
    /// nonreturning right-hand side prevents publication. Checked HIR supplies
    /// the exact writable path and converted terminal value, so lowering never
    /// repeats lookup, index evaluation, or exclusivity reasoning.
    fn lower_assignment(&mut self, statement: &HIRAssignmentStatement, lowerer: &mut Lowerer<'_>) {
        let destination = statement.destination();
        let root = destination.root_identity();
        self.assert_root_belongs_to_function(root);
        assert!(
            destination.capabilities().is_writable(),
            "generic lowering accepts only checked writable assignment places"
        );
        assert_eq!(
            statement.value().checked_type(),
            destination.stored_type(),
            "a checked assignment value has its destination's stored type"
        );
        let previous = self
            .place_values
            .get(root)
            .expect("a checked assignment follows its place introduction on this CFG path");
        assert_eq!(
            previous.stored_type,
            destination.root().stored_type(),
            "an assignment root preserves its introduced storage type"
        );

        let Some(prepared) = self.prepare_place(destination, lowerer) else {
            return;
        };
        let LoweredExpression::Continues(value) = self.lower_expression(statement.value(), lowerer)
        else {
            return;
        };
        assert!(
            self.active_block.is_some(),
            "a value-producing assignment right-hand side retains a continuation"
        );
        assert_eq!(
            value.function(),
            self.function,
            "an assignment terminal value is owned by its lowered function"
        );

        // Resolving a destination retains its indices, not a stale copy of
        // every containing aggregate. The RHS may validly mutate a disjoint
        // place below the same root; rebuilding from the root current after
        // RHS conversion preserves that mutation while applying this write.
        let update_base = self
            .place_values
            .get(root)
            .expect("a continuing assignment RHS retains the destination root")
            .value;
        let captured_aggregates =
            self.capture_prepared_aggregates(update_base, &prepared.projections, lowerer);
        let replacement =
            self.rebuild_captured_place(captured_aggregates, &prepared.projections, value, lowerer);
        self.publish_root_replacement(destination, replacement);
    }

    /// Publishes one complete replacement for a checked place's root.
    ///
    /// Functional rebuilding happens before this boundary. Centralizing the
    /// environment update makes assignment and grouped call writeback agree on
    /// root identity, exact stored type, and one-publication semantics.
    fn publish_root_replacement(&mut self, destination: &HIRPlace, replacement: GenericLIRValueID) {
        let root = destination.root_identity();
        let previous = self
            .place_values
            .get(root)
            .expect("a checked writable place has one current root value");
        assert_eq!(
            replacement.function(),
            self.function,
            "a place-root replacement belongs to its lowered function"
        );
        let replaced = self.place_values.insert(
            root,
            LoweredPlaceValue {
                value: replacement,
                stored_type: destination.root().stored_type(),
            },
        );
        assert_eq!(
            replaced,
            Some(previous),
            "place writeback replaces exactly the previously validated root version"
        );
    }

    /// Evaluates and checks every effectful edge of one place designation.
    ///
    /// Edges are visited root-to-leaf. Array indices therefore run exactly once
    /// in source order and each successful check yields the SSA provenance used
    /// by all later reads or updates of that prepared place. `None` means an
    /// index expression already terminated the active continuation.
    fn prepare_place<'hir>(
        &mut self,
        place: &'hir HIRPlace,
        lowerer: &mut Lowerer<'_>,
    ) -> Option<PreparedPlace<'hir>> {
        self.assert_root_belongs_to_function(place.root_identity());
        let mut projections = Vec::with_capacity(place.projections().len());
        for projection in place.projections() {
            let prepared = match projection {
                HIRPlaceProjection::StoredField(projection) => {
                    PreparedPlaceProjection::StoredField(*projection)
                }
                HIRPlaceProjection::TupleElement(projection) => {
                    PreparedPlaceProjection::TupleElement(*projection)
                }
                HIRPlaceProjection::ArrayElement(selection) => {
                    let LoweredExpression::Continues(index) =
                        self.lower_expression(selection.index(), lowerer)
                    else {
                        return None;
                    };
                    let checked_index = self.emit_array_index_check(selection, index, lowerer);
                    PreparedPlaceProjection::ArrayElement {
                        selection,
                        checked_index,
                    }
                }
            };
            projections.push(prepared);
        }
        Some(PreparedPlace { place, projections })
    }

    /// Reads one prepared place from the root version current at this point.
    ///
    /// Preparation and reading are deliberately distinct. An index expression
    /// may itself update storage, and later call arguments may update disjoint
    /// storage, so the aggregate base must be selected only when the language
    /// operation actually observes it.
    fn read_prepared_place(
        &mut self,
        prepared: &PreparedPlace<'_>,
        lowerer: &mut Lowerer<'_>,
    ) -> GenericLIRValueID {
        let root = prepared.place.root_identity();
        let lowered = self
            .place_values
            .get(root)
            .expect("a prepared place follows its root on this CFG path");
        assert_eq!(
            lowered.stored_type,
            prepared.place.root().stored_type(),
            "a prepared place preserves its root's exact stored type",
        );
        let mut value = lowered.value;
        for projection in &prepared.projections {
            value = self.emit_prepared_projection(value, projection, lowerer);
        }
        value
    }

    /// Captures every aggregate base needed to rebuild one prepared path.
    ///
    /// Capture occurs after index preparation and after the replacement has
    /// continued normally. The latter point is essential: the replacement may
    /// mutate storage disjoint from the destination beneath the same root, and
    /// those changes must feed the final functional rebuild. The terminal old
    /// value is not read because assignment replaces it wholesale.
    fn capture_prepared_aggregates(
        &mut self,
        base: GenericLIRValueID,
        projections: &[PreparedPlaceProjection<'_>],
        lowerer: &mut Lowerer<'_>,
    ) -> Vec<GenericLIRValueID> {
        let mut captured = Vec::with_capacity(projections.len());
        let mut current = base;
        for (ordinal, projection) in projections.iter().enumerate() {
            captured.push(current);
            if ordinal + 1 != projections.len() {
                current = self.emit_prepared_projection(current, projection, lowerer);
            }
        }
        captured
    }

    /// Folds a prepared assignment's captured aggregates back to its root.
    fn rebuild_captured_place(
        &mut self,
        captured_aggregates: Vec<GenericLIRValueID>,
        projections: &[PreparedPlaceProjection<'_>],
        terminal_value: GenericLIRValueID,
        lowerer: &mut Lowerer<'_>,
    ) -> GenericLIRValueID {
        assert_eq!(
            captured_aggregates.len(),
            projections.len(),
            "one captured aggregate corresponds to every prepared edge",
        );
        let mut replacement = terminal_value;
        for (base, projection) in captured_aggregates.into_iter().zip(projections).rev() {
            replacement = self.emit_prepared_update(base, projection, replacement, lowerer);
        }
        replacement
    }

    /// Publishes an initializer as a local's first SSA version.
    fn publish_local_value(
        &mut self,
        binding: &HIRLocalBinding,
        value_type: CheckedTypeTerm,
        value: GenericLIRValueID,
    ) {
        assert_eq!(
            value.function(),
            self.function,
            "a local initializer produces a value owned by its lowered function"
        );
        assert_eq!(
            binding.id().owner(),
            self.semantic_function,
            "a checked local binding belongs to the function body that contains it"
        );
        assert!(
            binding.capabilities().is_readable(),
            "every initialized local place must be readable"
        );
        assert_eq!(
            binding.stored_type(),
            value_type,
            "a checked binding leaf stores its presented canonical type"
        );
        assert!(
            self.published_local_ids.insert(binding.id()),
            "one semantic local identity is published once across the complete function CFG"
        );

        let previous = self.place_values.insert(
            HIRPlaceRootIdentity::Local(binding.id()),
            LoweredPlaceValue {
                value,
                stored_type: binding.stored_type(),
            },
        );
        assert!(
            previous.is_none(),
            "a local identity is absent from its visible lexical environment before publication"
        );
    }

    /// Lowers one semantically resolved transfer to this function's exit.
    fn lower_return(
        &mut self,
        target: HIRControlTransferTargetID,
        expression: &HIRExpression,
        span: Span,
        lowerer: &mut Lowerer<'_>,
    ) {
        assert_eq!(
            target, self.semantic_exit_target,
            "a checked return targets its enclosing function exit"
        );
        let LoweredExpression::Continues(value) = self.lower_expression(expression, lowerer) else {
            return;
        };
        let returned = if let Some(outcome_type) = self.hidden_outcome_type {
            let mut elements = Vec::with_capacity(self.inout_parameter_roots.len() + 1);
            elements.push(value);
            elements.extend(self.inout_parameter_roots.iter().map(|root| {
                self.place_values
                    .get(*root)
                    .expect("every inout parameter retains a final value on a return path")
                    .value
            }));
            self.emit_instruction(
                outcome_type,
                Some(span),
                GenericLIRInstructionKind::ConstructTuple { elements },
            )
        } else {
            value
        };
        self.terminate_active(Some(span), GenericLIRTerminatorKind::Return(returned));
    }

    /// Translates one already-checked expression at the current insertion point.
    ///
    /// Recursive operands and call arguments are visited in source evaluation
    /// order. Representation-preserving expressions may reuse an existing SSA
    /// value, while materializing expressions append exactly one instruction
    /// through [`Self::emit_instruction`]. All semantic selections come from
    /// HIR; the parent lowerer only rehomes their identities into this LIR owner.
    fn lower_expression(
        &mut self,
        expression: &HIRExpression,
        lowerer: &mut Lowerer<'_>,
    ) -> LoweredExpression {
        let lowered = match expression {
            HIRExpression::Error(_) => panic!("error HIR cannot enter generic LIR"),
            HIRExpression::Unit(unit) => {
                LoweredExpression::Continues(self.lower_unit(unit, lowerer))
            }
            HIRExpression::BooleanLiteral(literal) => {
                LoweredExpression::Continues(self.lower_boolean(literal, lowerer))
            }
            HIRExpression::IntegerLiteral(literal) => {
                LoweredExpression::Continues(self.lower_integer(literal, lowerer))
            }
            HIRExpression::StringLiteral(literal) => {
                LoweredExpression::Continues(self.lower_string_literal(literal, lowerer))
            }
            HIRExpression::StringCodeUnitCount(count) => {
                self.lower_string_code_unit_count(count, lowerer)
            }
            HIRExpression::StringCodeUnit(code_unit) => {
                self.lower_string_code_unit(code_unit, lowerer)
            }
            HIRExpression::PlaceRead(read) => self.lower_place_read(read, lowerer),
            HIRExpression::ParameterReference(reference) => {
                LoweredExpression::Continues(self.lower_parameter(reference, lowerer))
            }
            HIRExpression::Coercion(coercion) => self.lower_coercion(coercion, lowerer),
            HIRExpression::Call(call) => {
                let environment = lowerer
                    .program
                    .declarations()
                    .substitution_environment(call.callee().substitutions())
                    .expect("checked call environment resolves");
                assert_eq!(
                    environment.evidence(),
                    call.evidence_arguments(),
                    "HIR call evidence equals its selected substitution-frame evidence"
                );
                let mut arguments = Vec::with_capacity(call.arguments().len());
                let mut foreign_arguments = Vec::with_capacity(call.arguments().len());
                let mut has_byte_region = false;
                let mut writebacks = Vec::new();
                for argument in call.arguments() {
                    match argument {
                        HIRCallArgument::Value(expression) => {
                            let LoweredExpression::Continues(value) =
                                self.lower_expression(expression, lowerer)
                            else {
                                return LoweredExpression::DoesNotContinue;
                            };
                            arguments.push(value);
                            foreign_arguments.push(GenericLIRForeignCallArgument::Value(value));
                        }
                        HIRCallArgument::Inout(argument) => {
                            let place = argument.place();
                            let Some(prepared_place) = self.prepare_place(place, lowerer) else {
                                return LoweredExpression::DoesNotContinue;
                            };
                            let value = self.read_prepared_place(&prepared_place, lowerer);
                            arguments.push(value);
                            writebacks.push(PreparedInoutWriteback { prepared_place });
                        }
                        HIRCallArgument::ForeignByteRegion(argument) => {
                            has_byte_region = true;
                            let source_type = lowerer
                                .lower_checked_type(argument.source_type(), &self.normalization);
                            let (source, writeback) = match argument.source() {
                                HIRForeignByteRegionSource::ReadOnlyArray(source) => {
                                    let LoweredExpression::Continues(value) =
                                        self.lower_expression(source, lowerer)
                                    else {
                                        return LoweredExpression::DoesNotContinue;
                                    };
                                    (
                                        GenericLIRForeignByteRegionSource::ReadOnlyArray {
                                            array_type: source_type,
                                            value,
                                        },
                                        None,
                                    )
                                }
                                HIRForeignByteRegionSource::ReadOnlyString(source) => {
                                    let LoweredExpression::Continues(value) =
                                        self.lower_expression(source, lowerer)
                                    else {
                                        return LoweredExpression::DoesNotContinue;
                                    };
                                    (
                                        GenericLIRForeignByteRegionSource::ReadOnlyString {
                                            string_type: source_type,
                                            value,
                                        },
                                        None,
                                    )
                                }
                                HIRForeignByteRegionSource::MutableArray(source) => {
                                    let Some(prepared_place) =
                                        self.prepare_place(source.place(), lowerer)
                                    else {
                                        return LoweredExpression::DoesNotContinue;
                                    };
                                    let value = self.read_prepared_place(&prepared_place, lowerer);
                                    (
                                        GenericLIRForeignByteRegionSource::MutableArray {
                                            array_type: source_type,
                                            value,
                                        },
                                        Some(PreparedInoutWriteback { prepared_place }),
                                    )
                                }
                            };
                            let LoweredExpression::Continues(start) =
                                self.lower_expression(argument.start(), lowerer)
                            else {
                                return LoweredExpression::DoesNotContinue;
                            };
                            let LoweredExpression::Continues(count) =
                                self.lower_expression(argument.count(), lowerer)
                            else {
                                return LoweredExpression::DoesNotContinue;
                            };
                            let bounds_evidence = match argument.bounds_evidence() {
                                HIRForeignByteRegionBoundsEvidence::KnownInBounds {
                                    start,
                                    count,
                                } => GenericLIRForeignByteRegionBoundsEvidence::KnownInBounds {
                                    start,
                                    count,
                                },
                                HIRForeignByteRegionBoundsEvidence::RuntimeGuardRequired => {
                                    GenericLIRForeignByteRegionBoundsEvidence::RuntimeGuardRequired
                                }
                                HIRForeignByteRegionBoundsEvidence::DeferredToSpecialization {
                                    start,
                                    count,
                                } => GenericLIRForeignByteRegionBoundsEvidence::DeferredToSpecialization {
                                    start,
                                    count,
                                },
                            };
                            let bounds_check = self.emit_instruction(
                                lowerer.lower_checked_type(
                                    lowerer.program.types().unit(),
                                    &self.normalization,
                                ),
                                Some(argument.span()),
                                GenericLIRInstructionKind::CheckForeignByteRegionBounds {
                                    source,
                                    start,
                                    count,
                                    bounds_evidence,
                                },
                            );
                            foreign_arguments.push(GenericLIRForeignCallArgument::ByteRegion(
                                GenericLIRForeignByteRegionArgument {
                                    source,
                                    start,
                                    count,
                                    bounds_check,
                                },
                            ));
                            writebacks.extend(writeback);
                        }
                    }
                }
                let callable = lowerer.lower_callable(call.callee());
                let authorization = lower_call_authorization(call.authorization());
                if has_byte_region {
                    assert!(
                        arguments.len() < foreign_arguments.len(),
                        "a region-bearing call has a dedicated logical operand",
                    );
                    assert!(
                        !matches!(callable, GenericLIRCallableReference::Function(_)),
                        "checked byte regions are direct foreign-call operands",
                    );
                    LoweredExpression::Continues(self.emit_foreign_call_and_writeback(
                        callable,
                        foreign_arguments,
                        authorization,
                        call.checked_type(),
                        call.span(),
                        writebacks,
                        lowerer,
                    ))
                } else if writebacks.is_empty() {
                    LoweredExpression::Continues(self.emit_call(
                        callable,
                        arguments,
                        authorization,
                        call.checked_type(),
                        call.span(),
                        lowerer,
                    ))
                } else {
                    LoweredExpression::Continues(self.emit_inout_call_and_writeback(
                        callable,
                        arguments,
                        authorization,
                        call.checked_type(),
                        call.span(),
                        writebacks,
                        lowerer,
                    ))
                }
            }
            HIRExpression::StructConstruction(construction) => {
                let mut initializers = Vec::with_capacity(construction.initializers().len());
                for initializer in construction.initializers() {
                    let LoweredExpression::Continues(value) =
                        self.lower_expression(initializer.value(), lowerer)
                    else {
                        return LoweredExpression::DoesNotContinue;
                    };
                    initializers.push(GenericLIRStructFieldInitializer {
                        field: lowerer.lower_struct_field(initializer.field()),
                        value,
                    });
                }
                let result_type =
                    lowerer.lower_checked_type(construction.checked_type(), &self.normalization);
                let structure = lowerer.ensure_struct(construction.constructor().owner());
                LoweredExpression::Continues(self.emit_instruction(
                    result_type,
                    Some(construction.span()),
                    GenericLIRInstructionKind::ConstructStruct {
                        structure,
                        initializers,
                    },
                ))
            }
            HIRExpression::EnumCaseConstruction(construction) => {
                let mut initializers = Vec::with_capacity(construction.initializers().len());
                for initializer in construction.initializers() {
                    let LoweredExpression::Continues(value) =
                        self.lower_expression(initializer.value(), lowerer)
                    else {
                        return LoweredExpression::DoesNotContinue;
                    };
                    initializers.push(GenericLIREnumPayloadInitializer {
                        slot: lowerer.lower_enum_payload_slot(initializer.slot()),
                        value,
                    });
                }
                let result_type =
                    lowerer.lower_checked_type(construction.checked_type(), &self.normalization);
                let case = lowerer.lower_enum_case(construction.case());
                LoweredExpression::Continues(self.emit_instruction(
                    result_type,
                    Some(construction.span()),
                    GenericLIRInstructionKind::ConstructEnumCase { case, initializers },
                ))
            }
            HIRExpression::Match(matched) => self.lower_match_expression(matched, lowerer),
            HIRExpression::StoredFieldProjection(projection) => {
                let LoweredExpression::Continues(base) =
                    self.lower_expression(projection.base(), lowerer)
                else {
                    return LoweredExpression::DoesNotContinue;
                };
                LoweredExpression::Continues(self.emit_stored_field_projection(
                    base,
                    projection.field(),
                    projection.checked_type(),
                    projection.span(),
                    lowerer,
                ))
            }
            HIRExpression::TupleElementProjection(projection) => {
                self.lower_tuple_element_projection(projection, lowerer)
            }
            HIRExpression::Tuple(tuple) => self.lower_tuple(tuple, lowerer),
            HIRExpression::Array(array) => self.lower_array(array, lowerer),
            HIRExpression::RepeatedArray(array) => self.lower_repeated_array(array, lowerer),
            HIRExpression::ArrayCount(count) => self.lower_array_count(count, lowerer),
            HIRExpression::ArrayIndex(index) => self.lower_array_index(index, lowerer),
        };

        let semantic_flow = lowerer.program.expression_control_flow_summary(expression);
        match (lowered, semantic_flow.has_normal_continuation()) {
            (LoweredExpression::Continues(value), true) => LoweredExpression::Continues(value),
            (LoweredExpression::Continues(source), false) => {
                let terminator = if expression_is_authenticated_trap(expression, lowerer) {
                    GenericLIRTerminatorKind::Trap
                } else {
                    GenericLIRTerminatorKind::Unreachable { source }
                };
                self.terminate_active(Some(expression.span()), terminator);
                LoweredExpression::DoesNotContinue
            }
            (LoweredExpression::DoesNotContinue, false) => LoweredExpression::DoesNotContinue,
            (LoweredExpression::DoesNotContinue, true) => {
                panic!("generic expression lowering preserves checked normal continuation")
            }
        }
    }

    /// Lowers every tuple element before publishing the complete product.
    ///
    /// HIR stores elements in source evaluation order. Collecting their SSA
    /// values before appending construction makes that order visible in the
    /// instruction stream and ensures no completed tuple precedes a later
    /// operand.
    fn lower_tuple(
        &mut self,
        tuple: &HIRTupleExpression,
        lowerer: &mut Lowerer<'_>,
    ) -> LoweredExpression {
        let mut elements = Vec::with_capacity(tuple.elements().len());
        for element in tuple.elements() {
            let LoweredExpression::Continues(element) = self.lower_expression(element, lowerer)
            else {
                return LoweredExpression::DoesNotContinue;
            };
            elements.push(element);
        }
        let result_type = lowerer.lower_checked_type(tuple.checked_type(), &self.normalization);
        LoweredExpression::Continues(self.emit_instruction(
            result_type,
            Some(tuple.span()),
            GenericLIRInstructionKind::ConstructTuple { elements },
        ))
    }

    /// Lowers every Array initializer before publishing its compact value.
    ///
    /// This is intentionally parallel to tuple construction only at the value
    /// level. The result type remains `(N, T)` structure and is never rewritten
    /// as an N-element type or field list.
    fn lower_array(
        &mut self,
        array: &HIRArrayExpression,
        lowerer: &mut Lowerer<'_>,
    ) -> LoweredExpression {
        let mut elements = Vec::with_capacity(array.elements().len());
        for element in array.elements() {
            let LoweredExpression::Continues(element) = self.lower_expression(element, lowerer)
            else {
                return LoweredExpression::DoesNotContinue;
            };
            elements.push(element);
        }
        let result_type = lowerer.lower_checked_type(array.checked_type(), &self.normalization);
        LoweredExpression::Continues(self.emit_instruction(
            result_type,
            Some(array.span()),
            GenericLIRInstructionKind::ConstructArray { elements },
        ))
    }

    /// Lowers one element before retaining a compact compile-time repeat.
    fn lower_repeated_array(
        &mut self,
        array: &HIRRepeatedArrayExpression,
        lowerer: &mut Lowerer<'_>,
    ) -> LoweredExpression {
        let LoweredExpression::Continues(element) = self.lower_expression(array.element(), lowerer)
        else {
            return LoweredExpression::DoesNotContinue;
        };
        let count_type =
            lowerer.lower_checked_type(lowerer.program.types().int(), &self.normalization);
        let count = lowerer.lower_normal(array.count(), count_type, &self.normalization);
        let result_type = lowerer.lower_checked_type(array.checked_type(), &self.normalization);
        LoweredExpression::Continues(self.emit_instruction(
            result_type,
            Some(array.span()),
            GenericLIRInstructionKind::RepeatArray { element, count },
        ))
    }

    /// Preserves value-base evaluation and prepares place-base designations.
    ///
    /// A place base contributes no Array payload value, but nested Array edges
    /// still own observable index evaluation and bounds checks. Preparing and
    /// then discarding the designation preserves those effects without loading
    /// or copying the terminal Array merely to obtain its static cardinality.
    fn lower_array_count(
        &mut self,
        count: &HIRArrayCountExpression,
        lowerer: &mut Lowerer<'_>,
    ) -> LoweredExpression {
        let evaluated_base = match count.base() {
            HIRArrayCountBase::Value(base) => {
                let LoweredExpression::Continues(base) = self.lower_expression(base, lowerer)
                else {
                    return LoweredExpression::DoesNotContinue;
                };
                Some(base)
            }
            HIRArrayCountBase::Place(place) => {
                if self.prepare_place(place, lowerer).is_none() {
                    return LoweredExpression::DoesNotContinue;
                }
                None
            }
        };
        let array_type =
            lowerer.lower_checked_type(count.base().checked_type(), &self.normalization);
        let result_type = lowerer.lower_checked_type(count.checked_type(), &self.normalization);
        LoweredExpression::Continues(self.emit_instruction(
            result_type,
            Some(count.span()),
            GenericLIRInstructionKind::ArrayCount {
                array_type,
                evaluated_base,
            },
        ))
    }

    /// Evaluates a value base then checks and selects its index exactly once.
    fn lower_array_index(
        &mut self,
        indexed: &HIRArrayIndexExpression,
        lowerer: &mut Lowerer<'_>,
    ) -> LoweredExpression {
        let LoweredExpression::Continues(base) = self.lower_expression(indexed.base(), lowerer)
        else {
            return LoweredExpression::DoesNotContinue;
        };
        let LoweredExpression::Continues(index) = self.lower_expression(indexed.index(), lowerer)
        else {
            return LoweredExpression::DoesNotContinue;
        };
        let checked_index = self.emit_array_index_check(indexed.selection(), index, lowerer);
        let array_type =
            lowerer.lower_checked_type(indexed.selection().array_type(), &self.normalization);
        let result_type = lowerer.lower_checked_type(indexed.checked_type(), &self.normalization);
        LoweredExpression::Continues(self.emit_instruction(
            result_type,
            Some(indexed.span()),
            GenericLIRInstructionKind::SelectArrayElement {
                base,
                checked_index,
                array_type,
            },
        ))
    }

    /// Emits the sole bounds obligation for one evaluated Array index.
    fn emit_array_index_check(
        &mut self,
        selection: &HIRArrayElementSelection,
        index: GenericLIRValueID,
        lowerer: &mut Lowerer<'_>,
    ) -> GenericLIRValueID {
        let array_type = lowerer.lower_checked_type(selection.array_type(), &self.normalization);
        let index_type =
            lowerer.lower_checked_type(selection.index().checked_type(), &self.normalization);
        let normalized_index = selection
            .normalized_known_index()
            .map(|normal| lowerer.lower_normal(normal, index_type, &self.normalization));
        let bounds_evidence = match selection.bounds_evidence() {
            HIRArrayBoundsEvidence::KnownInBounds => GenericLIRArrayBoundsEvidence::KnownInBounds,
            HIRArrayBoundsEvidence::RuntimeGuardRequired => {
                GenericLIRArrayBoundsEvidence::RuntimeGuardRequired
            }
            HIRArrayBoundsEvidence::DeferredToSpecialization => {
                GenericLIRArrayBoundsEvidence::DeferredToSpecialization
            }
        };
        self.emit_instruction(
            index_type,
            Some(selection.index().span()),
            GenericLIRInstructionKind::CheckArrayIndex {
                index,
                index_span: selection.index().span(),
                array_type,
                normalized_index,
                bounds_evidence,
            },
        )
    }

    /// Lowers an already-selected ordinal after evaluating its tuple base once.
    fn lower_tuple_element_projection(
        &mut self,
        projection: &HIRTupleElementProjectionExpression,
        lowerer: &mut Lowerer<'_>,
    ) -> LoweredExpression {
        let LoweredExpression::Continues(base) = self.lower_expression(projection.base(), lowerer)
        else {
            return LoweredExpression::DoesNotContinue;
        };
        LoweredExpression::Continues(self.emit_tuple_element_projection(
            base,
            projection.ordinal(),
            projection.checked_type(),
            projection.span(),
            lowerer,
        ))
    }

    /// Emits one pure ordinal read from an already-lowered tuple value.
    fn emit_tuple_element_projection(
        &mut self,
        base: GenericLIRValueID,
        ordinal: usize,
        checked_type: CheckedTypeTerm,
        span: Span,
        lowerer: &mut Lowerer<'_>,
    ) -> GenericLIRValueID {
        let result_type = lowerer.lower_checked_type(checked_type, &self.normalization);
        self.emit_instruction(
            result_type,
            Some(span),
            GenericLIRInstructionKind::ProjectTupleElement { base, ordinal },
        )
    }

    /// Reads the current root SSA value and projects every retained aggregate edge.
    fn lower_place_read(
        &mut self,
        read: &HIRPlaceReadExpression,
        lowerer: &mut Lowerer<'_>,
    ) -> LoweredExpression {
        assert!(
            read.place().capabilities().is_readable(),
            "a checked place-read expression denotes readable storage"
        );
        assert_eq!(
            read.checked_type(),
            read.place().stored_type(),
            "a checked place read has its place's exact stored type"
        );

        let Some(prepared) = self.prepare_place(read.place(), lowerer) else {
            return LoweredExpression::DoesNotContinue;
        };
        LoweredExpression::Continues(self.read_prepared_place(&prepared, lowerer))
    }

    /// Proves that one checked root belongs to this lowering activation.
    ///
    /// Local identity carries its owner directly. Incoming-place identity is an
    /// exact parameter declaration and must occur in the ordered root inventory
    /// seeded when the function signature was lowered.
    ///
    fn assert_root_belongs_to_function(&self, root: HIRPlaceRootIdentity) {
        match root {
            HIRPlaceRootIdentity::Local(binding) => assert_eq!(
                binding.owner(),
                self.semantic_function,
                "a checked local place belongs to the function body that contains it"
            ),
            HIRPlaceRootIdentity::InoutParameter(_) => assert!(
                self.inout_parameter_roots.contains(&root),
                "a checked inout place denotes one parameter of the lowered function"
            ),
        }
    }

    /// Emits one exact value projection through a prepared aggregate edge.
    fn emit_prepared_projection(
        &mut self,
        base: GenericLIRValueID,
        projection: &PreparedPlaceProjection<'_>,
        lowerer: &mut Lowerer<'_>,
    ) -> GenericLIRValueID {
        match projection {
            PreparedPlaceProjection::StoredField(projection) => self.emit_stored_field_projection(
                base,
                projection.field(),
                projection.stored_type(),
                projection.span(),
                lowerer,
            ),
            PreparedPlaceProjection::TupleElement(projection) => {
                let result_type =
                    lowerer.lower_checked_type(projection.stored_type(), &self.normalization);
                self.emit_instruction(
                    result_type,
                    Some(projection.span()),
                    GenericLIRInstructionKind::ProjectTupleElement {
                        base,
                        ordinal: projection.ordinal(),
                    },
                )
            }
            PreparedPlaceProjection::ArrayElement {
                selection,
                checked_index,
            } => {
                let array_type =
                    lowerer.lower_checked_type(selection.array_type(), &self.normalization);
                let result_type =
                    lowerer.lower_checked_type(selection.element_type(), &self.normalization);
                self.emit_instruction(
                    result_type,
                    Some(selection.span()),
                    GenericLIRInstructionKind::SelectArrayElement {
                        base,
                        checked_index: *checked_index,
                        array_type,
                    },
                )
            }
        }
    }

    /// Emits one exact owner-qualified field read from an aggregate SSA value.
    fn emit_stored_field_projection(
        &mut self,
        base: GenericLIRValueID,
        field: lace_sema::FieldID,
        checked_type: CheckedTypeTerm,
        span: Span,
        lowerer: &mut Lowerer<'_>,
    ) -> GenericLIRValueID {
        let field = lowerer.lower_struct_field(field);
        let result_type = lowerer.lower_checked_type(checked_type, &self.normalization);
        self.emit_instruction(
            result_type,
            Some(span),
            GenericLIRInstructionKind::ProjectField { base, field },
        )
    }

    /// Emits one pure nominal aggregate result with an exact field replaced.
    fn emit_stored_field_update(
        &mut self,
        base: GenericLIRValueID,
        field: lace_sema::FieldID,
        value: GenericLIRValueID,
        checked_type: CheckedTypeTerm,
        span: Span,
        lowerer: &mut Lowerer<'_>,
    ) -> GenericLIRValueID {
        let field = lowerer.lower_struct_field(field);
        let result_type = lowerer.lower_checked_type(checked_type, &self.normalization);
        self.emit_instruction(
            result_type,
            Some(span),
            GenericLIRInstructionKind::UpdateField { base, field, value },
        )
    }

    /// Emits one pure aggregate result with one prepared component replaced.
    fn emit_prepared_update(
        &mut self,
        base: GenericLIRValueID,
        projection: &PreparedPlaceProjection<'_>,
        value: GenericLIRValueID,
        lowerer: &mut Lowerer<'_>,
    ) -> GenericLIRValueID {
        match projection {
            PreparedPlaceProjection::StoredField(projection) => self.emit_stored_field_update(
                base,
                projection.field(),
                value,
                projection.base_type(),
                projection.span(),
                lowerer,
            ),
            PreparedPlaceProjection::TupleElement(projection) => {
                let result_type =
                    lowerer.lower_checked_type(projection.base_type(), &self.normalization);
                self.emit_instruction(
                    result_type,
                    Some(projection.span()),
                    GenericLIRInstructionKind::UpdateTupleElement {
                        base,
                        ordinal: projection.ordinal(),
                        value,
                    },
                )
            }
            PreparedPlaceProjection::ArrayElement {
                selection,
                checked_index,
            } => self.emit_array_elements_update(
                base,
                selection,
                vec![GenericLIRArrayElementUpdate::new(*checked_index, value)],
                lowerer,
            ),
        }
    }

    /// Emits one functional Array update under already checked indices.
    fn emit_array_elements_update(
        &mut self,
        base: GenericLIRValueID,
        selection: &HIRArrayElementSelection,
        updates: Vec<GenericLIRArrayElementUpdate>,
        lowerer: &mut Lowerer<'_>,
    ) -> GenericLIRValueID {
        assert!(
            !updates.is_empty(),
            "one Array update replaces at least one logical element",
        );
        let array_type = lowerer.lower_checked_type(selection.array_type(), &self.normalization);
        self.emit_instruction(
            array_type,
            Some(selection.span()),
            GenericLIRInstructionKind::UpdateArrayElements {
                array_type,
                base,
                updates,
            },
        )
    }

    /// Emits Lace's singleton Unit as one ordinary typed SSA definition.
    fn lower_unit(
        &mut self,
        unit: &HIRUnitExpression,
        lowerer: &mut Lowerer<'_>,
    ) -> GenericLIRValueID {
        let result_type = lowerer.lower_checked_type(unit.checked_type(), &self.normalization);
        self.emit_instruction(
            result_type,
            Some(unit.span()),
            GenericLIRInstructionKind::UnitConstant,
        )
    }

    /// Emits one canonical Bool value fixed by semantic checking.
    fn lower_boolean(
        &mut self,
        literal: &HIRBooleanLiteralExpression,
        lowerer: &mut Lowerer<'_>,
    ) -> GenericLIRValueID {
        let result_type = lowerer.lower_checked_type(literal.checked_type(), &self.normalization);
        self.emit_instruction(
            result_type,
            Some(literal.span()),
            GenericLIRInstructionKind::BooleanConstant(literal.value()),
        )
    }

    /// Emits one checked integer literal using its decoded HIR value.
    ///
    /// Semantic checking retains source spelling only for presentation. It has
    /// established the language-level bound for `Int32`, the selected Lace
    /// data-layout range for `Int`, or the selected ABI carrier's exact range
    /// for a target integer. Lowering therefore performs no source parsing or
    /// second representability check; it preserves the checked value together
    /// with its exact logical result type.
    ///
    fn lower_integer(
        &mut self,
        literal: &HIRIntegerLiteralExpression,
        lowerer: &mut Lowerer<'_>,
    ) -> GenericLIRValueID {
        let result_type = lowerer.lower_checked_type(literal.checked_type(), &self.normalization);
        self.emit_instruction(
            result_type,
            Some(literal.span()),
            GenericLIRInstructionKind::IntegerConstant(literal.value()),
        )
    }

    /// Copies one authenticated decoded literal into LIR-owned static data.
    fn lower_string_literal(
        &mut self,
        literal: &HIRStringLiteralExpression,
        lowerer: &mut Lowerer<'_>,
    ) -> GenericLIRValueID {
        let result_type = lowerer.lower_checked_type(literal.checked_type(), &self.normalization);
        self.emit_instruction(
            result_type,
            Some(literal.span()),
            GenericLIRInstructionKind::StringLiteral(LIRStaticUTF8Value::new(
                literal.utf8_code_units().into(),
                literal.utf8_code_unit_count(),
            )),
        )
    }

    /// Preserves operand evaluation before observing its explicit String count.
    fn lower_string_code_unit_count(
        &mut self,
        count: &HIRStringCodeUnitCountExpression,
        lowerer: &mut Lowerer<'_>,
    ) -> LoweredExpression {
        let LoweredExpression::Continues(operand) = self.lower_expression(count.operand(), lowerer)
        else {
            return LoweredExpression::DoesNotContinue;
        };
        let result_type = lowerer.lower_checked_type(count.checked_type(), &self.normalization);
        LoweredExpression::Continues(self.emit_instruction(
            result_type,
            Some(count.span()),
            GenericLIRInstructionKind::StringCodeUnitCount { operand },
        ))
    }

    /// Preserves left-to-right operand/index evaluation and the checked guard.
    fn lower_string_code_unit(
        &mut self,
        code_unit: &HIRStringCodeUnitExpression,
        lowerer: &mut Lowerer<'_>,
    ) -> LoweredExpression {
        let LoweredExpression::Continues(operand) =
            self.lower_expression(code_unit.operand(), lowerer)
        else {
            return LoweredExpression::DoesNotContinue;
        };
        let LoweredExpression::Continues(index) = self.lower_expression(code_unit.index(), lowerer)
        else {
            return LoweredExpression::DoesNotContinue;
        };
        let bounds_evidence = match code_unit.bounds_evidence() {
            HIRStringBoundsEvidence::KnownInBounds => LIRStringBoundsEvidence::KnownInBounds {
                index: known_string_index(code_unit.index()),
            },
            HIRStringBoundsEvidence::RuntimeGuardRequired => {
                LIRStringBoundsEvidence::RuntimeGuardRequired
            }
        };
        let result_type = lowerer.lower_checked_type(code_unit.checked_type(), &self.normalization);
        LoweredExpression::Continues(self.emit_instruction(
            result_type,
            Some(code_unit.span()),
            GenericLIRInstructionKind::StringCodeUnit {
                operand,
                index,
                bounds_evidence,
            },
        ))
    }

    /// Lowers a runtime parameter use or materializes a rigid compile-time one.
    ///
    /// Runtime parameters already have function-owned SSA values allocated from
    /// the signature and are reused directly. A remaining reference must denote
    /// a generic compile-time parameter: the semantic normalizer resolves it in
    /// the function environment, the parent lowerer rehomes that normal form,
    /// and one explicit materialization instruction crosses into runtime data.
    fn lower_parameter(
        &mut self,
        reference: &HIRParameterReferenceExpression,
        lowerer: &mut Lowerer<'_>,
    ) -> GenericLIRValueID {
        if let Some(value) = self.parameter_values.get(&reference.declaration()).copied() {
            return value;
        }
        assert!(
            matches!(
                lowerer.content(reference.declaration().content()).kind(),
                DeclContentKind::GenericParameter(_)
            ),
            "checked parameter reference denotes a runtime or compile-time parameter"
        );
        let normal = lowerer
            .program
            .compile_time_normalizer()
            .normalize(
                lace_sema::CompileTimeTerm::RigidParameter(reference.declaration()),
                &self.normalization,
            )
            .expect("checked generic parameter reference normalizes");
        let result_type = lowerer.lower_checked_type(reference.checked_type(), &self.normalization);
        let term = lowerer.lower_normal(&normal, result_type, &self.normalization);
        self.emit_instruction(
            result_type,
            Some(reference.span()),
            GenericLIRInstructionKind::MaterializeCompileTimeTerm { term },
        )
    }

    /// Preserves the exact convertibility witness selected by semantic checking.
    ///
    /// Identity and true-subtype witnesses change no runtime representation, so
    /// their operands lower directly. User-defined evidence names one checked
    /// requirement implementation and therefore becomes an ordinary call to
    /// that exact implementation; lowering performs no new conversion search.
    fn lower_coercion(
        &mut self,
        coercion: &HIRCoercionExpression,
        lowerer: &mut Lowerer<'_>,
    ) -> LoweredExpression {
        match coercion.witness() {
            TypeConvertibilityWitness::Identity(_) | TypeConvertibilityWitness::TrueSubtype(_) => {
                self.lower_expression(coercion.operand(), lowerer)
            }
            TypeConvertibilityWitness::UserDefined(witness) => {
                let LoweredExpression::Continues(operand) =
                    self.lower_expression(coercion.operand(), lowerer)
                else {
                    return LoweredExpression::DoesNotContinue;
                };
                LoweredExpression::Continues(self.emit_call(
                    lowerer.lower_callable(witness.requirement_implementation().implementation()),
                    vec![operand],
                    LIRCallAuthorization::Unmarked,
                    witness.destination_type(),
                    coercion.span(),
                    lowerer,
                ))
            }
        }
    }

    /// Invokes one state-threaded function and republishes every caller place.
    ///
    /// The physical call returns a tuple whose zeroth element is the logical
    /// result and whose remaining elements correspond one-for-one with
    /// `writebacks`. All call operands were prepared before this operation;
    /// all roots are replaced only after normal return. A trapping or
    /// nonreturning call therefore cannot expose a partial writeback.
    ///
    #[allow(
        clippy::too_many_arguments,
        reason = "the helper states the complete checked call and writeback contract explicitly"
    )]
    fn emit_inout_call_and_writeback(
        &mut self,
        callable: GenericLIRCallableReference,
        arguments: Vec<GenericLIRValueID>,
        authorization: LIRCallAuthorization,
        logical_result_type: CheckedTypeTerm,
        span: Span,
        writebacks: Vec<PreparedInoutWriteback<'_>>,
        lowerer: &mut Lowerer<'_>,
    ) -> GenericLIRValueID {
        assert!(
            matches!(callable, GenericLIRCallableReference::Function(_)),
            "checked direct inout calls target ordinary Lace functions"
        );
        let mut outcome_elements = Vec::with_capacity(writebacks.len() + 1);
        outcome_elements.push(lowerer.lower_checked_type(logical_result_type, &self.normalization));
        outcome_elements.extend(writebacks.iter().map(|writeback| {
            lowerer.lower_checked_type(
                writeback.prepared_place.place.stored_type(),
                &self.normalization,
            )
        }));
        let outcome_type = lowerer.intern_structural_tuple_type(outcome_elements);
        let outcome = self.emit_instruction(
            outcome_type,
            Some(span),
            GenericLIRInstructionKind::Call {
                callable,
                arguments,
                authorization,
            },
        );
        self.complete_call_writebacks(outcome, logical_result_type, span, writebacks, lowerer)
    }

    /// Emits the atomic spill/call/reload operation for foreign byte regions.
    ///
    /// A mutable region contributes one hidden Array result in logical operand
    /// order. The `ForeignCall` instruction owns contiguous spilling, the
    /// stable call-duration address, the C invocation, and reload on normal
    /// return. Publishing caller places remains a separate functional rebuild
    /// after that instruction, so a trap or nonreturning callee exposes no
    /// partial mutation to Lace.
    #[allow(
        clippy::too_many_arguments,
        reason = "the helper states the complete foreign-call boundary contract"
    )]
    fn emit_foreign_call_and_writeback(
        &mut self,
        callable: GenericLIRCallableReference,
        arguments: Vec<GenericLIRForeignCallArgument>,
        authorization: LIRCallAuthorization,
        logical_result_type: CheckedTypeTerm,
        span: Span,
        writebacks: Vec<PreparedInoutWriteback<'_>>,
        lowerer: &mut Lowerer<'_>,
    ) -> GenericLIRValueID {
        assert!(
            matches!(callable, GenericLIRCallableReference::ForeignFunction(_)),
            "a region-bearing call targets one exact foreign declaration",
        );
        let region_count = arguments
            .iter()
            .filter(|argument| matches!(argument, GenericLIRForeignCallArgument::ByteRegion(_)))
            .count();
        assert!(
            region_count != 0,
            "dedicated foreign call retains one region"
        );
        let mutable_count = arguments
            .iter()
            .filter(|argument| {
                matches!(
                    argument,
                    GenericLIRForeignCallArgument::ByteRegion(region)
                        if region.kind().is_mutable()
                )
            })
            .count();
        assert_eq!(
            mutable_count,
            writebacks.len(),
            "each mutable region produces one normal-return Array writeback",
        );

        let mut outcome_elements = Vec::with_capacity(writebacks.len() + 1);
        outcome_elements.push(lowerer.lower_checked_type(logical_result_type, &self.normalization));
        outcome_elements.extend(writebacks.iter().map(|writeback| {
            lowerer.lower_checked_type(
                writeback.prepared_place.place.stored_type(),
                &self.normalization,
            )
        }));
        let outcome_type = lowerer.intern_structural_tuple_type(outcome_elements);
        let outcome = self.emit_instruction(
            outcome_type,
            Some(span),
            GenericLIRInstructionKind::ForeignCall {
                callable,
                arguments,
                authorization,
            },
        );
        self.complete_call_writebacks(outcome, logical_result_type, span, writebacks, lowerer)
    }

    /// Projects one call outcome and republishes all mutable caller places.
    fn complete_call_writebacks(
        &mut self,
        outcome: GenericLIRValueID,
        logical_result_type: CheckedTypeTerm,
        span: Span,
        writebacks: Vec<PreparedInoutWriteback<'_>>,
        lowerer: &mut Lowerer<'_>,
    ) -> GenericLIRValueID {
        let logical_result =
            self.emit_tuple_element_projection(outcome, 0, logical_result_type, span, lowerer);
        let mut returned = Vec::with_capacity(writebacks.len());
        for (ordinal, writeback) in writebacks.into_iter().enumerate() {
            let place = writeback.prepared_place.place;
            let final_value = self.emit_tuple_element_projection(
                outcome,
                ordinal + 1,
                place.stored_type(),
                place.span(),
                lowerer,
            );
            returned.push(ReturnedInoutWriteback {
                prepared_place: writeback.prepared_place,
                value: final_value,
            });
        }

        // Preserve first-argument root order while publishing every root once.
        // Semantic disjointness allows several arguments below one Array root;
        // rebuilding them independently from captured aggregates would let the
        // last update erase its siblings.
        while !returned.is_empty() {
            let root = returned[0].prepared_place.place.root_identity();
            let mut root_writebacks = Vec::new();
            let mut remaining = Vec::new();
            for writeback in returned {
                if writeback.prepared_place.place.root_identity() == root {
                    root_writebacks.push(writeback);
                } else {
                    remaining.push(writeback);
                }
            }
            returned = remaining;
            let base = self
                .place_values
                .get(root)
                .expect("prepared call writeback retains its caller root")
                .value;
            let root_views = root_writebacks.iter().collect::<Vec<_>>();
            let replacement = self.rebuild_grouped_writebacks(base, &root_views, 0, lowerer);
            self.publish_root_replacement(root_writebacks[0].prepared_place.place, replacement);
        }
        logical_result
    }

    /// Rebuilds one node shared by a nonempty set of disjoint call writebacks.
    ///
    /// Equal field, tuple, and Array-element edges are folded once. When paths
    /// diverge at one Array, replacements are grouped by logical index and
    /// emitted as one functional batch. Recursing inside an equal index also
    /// supports paths such as `outer[1].inner[0]` and
    /// `outer[1].inner[1]` without duplicating either aggregate rebuild.
    fn rebuild_grouped_writebacks(
        &mut self,
        base: GenericLIRValueID,
        writebacks: &[&ReturnedInoutWriteback<'_>],
        projection_ordinal: usize,
        lowerer: &mut Lowerer<'_>,
    ) -> GenericLIRValueID {
        assert!(
            !writebacks.is_empty(),
            "one grouped rebuild has at least one replacement",
        );
        let first_projections = &writebacks[0].prepared_place.projections;
        let Some(first_projection) = first_projections.get(projection_ordinal) else {
            assert_eq!(
                writebacks.len(),
                1,
                "two disjoint places cannot both terminate at one logical location",
            );
            return writebacks[0].value;
        };

        match first_projection {
            PreparedPlaceProjection::StoredField(first) => {
                assert!(writebacks.iter().all(|writeback| {
                    matches!(
                        writeback
                            .prepared_place
                            .projections
                            .get(projection_ordinal),
                        Some(PreparedPlaceProjection::StoredField(current))
                            if current.field() == first.field()
                    )
                }));
                let nested = if first_projections.len() == projection_ordinal + 1 {
                    assert_eq!(
                        writebacks.len(),
                        1,
                        "equal terminal fields cannot be simultaneous mutable arguments",
                    );
                    writebacks[0].value
                } else {
                    let nested_base =
                        self.emit_prepared_projection(base, first_projection, lowerer);
                    self.rebuild_grouped_writebacks(
                        nested_base,
                        writebacks,
                        projection_ordinal + 1,
                        lowerer,
                    )
                };
                self.emit_prepared_update(base, first_projection, nested, lowerer)
            }
            PreparedPlaceProjection::TupleElement(first) => {
                assert!(writebacks.iter().all(|writeback| {
                    matches!(
                        writeback
                            .prepared_place
                            .projections
                            .get(projection_ordinal),
                        Some(PreparedPlaceProjection::TupleElement(current))
                            if current.ordinal() == first.ordinal()
                    )
                }));
                let nested = if first_projections.len() == projection_ordinal + 1 {
                    assert_eq!(
                        writebacks.len(),
                        1,
                        "equal terminal tuple elements cannot be simultaneous mutable arguments",
                    );
                    writebacks[0].value
                } else {
                    let nested_base =
                        self.emit_prepared_projection(base, first_projection, lowerer);
                    self.rebuild_grouped_writebacks(
                        nested_base,
                        writebacks,
                        projection_ordinal + 1,
                        lowerer,
                    )
                };
                self.emit_prepared_update(base, first_projection, nested, lowerer)
            }
            PreparedPlaceProjection::ArrayElement {
                selection: first_selection,
                ..
            } => {
                let mut index_groups: Vec<Vec<&ReturnedInoutWriteback<'_>>> = Vec::new();
                for writeback in writebacks {
                    let Some(PreparedPlaceProjection::ArrayElement { selection, .. }) =
                        writeback.prepared_place.projections.get(projection_ordinal)
                    else {
                        panic!("same-root disjoint paths diverge only at Array indices");
                    };
                    assert_eq!(
                        selection.array_type(),
                        first_selection.array_type(),
                        "one grouped Array node has one exact structural type",
                    );
                    let existing = index_groups.iter_mut().find(|group| {
                        let PreparedPlaceProjection::ArrayElement {
                            selection: grouped, ..
                        } = &group[0].prepared_place.projections[projection_ordinal]
                        else {
                            unreachable!("an Array group starts with an Array edge");
                        };
                        grouped.normalized_known_index() == selection.normalized_known_index()
                    });
                    match existing {
                        Some(group) => group.push(*writeback),
                        None => index_groups.push(vec![*writeback]),
                    }
                }

                let mut updates = Vec::with_capacity(index_groups.len());
                for group in index_groups {
                    let projection = &group[0].prepared_place.projections[projection_ordinal];
                    let PreparedPlaceProjection::ArrayElement { checked_index, .. } = projection
                    else {
                        unreachable!("an Array group starts with an Array edge");
                    };
                    let replacement = if group[0].prepared_place.projections.len()
                        == projection_ordinal + 1
                    {
                        assert_eq!(
                            group.len(),
                            1,
                            "equal Array-element places cannot be simultaneous mutable arguments",
                        );
                        group[0].value
                    } else {
                        let nested_base = self.emit_prepared_projection(base, projection, lowerer);
                        self.rebuild_grouped_writebacks(
                            nested_base,
                            &group,
                            projection_ordinal + 1,
                            lowerer,
                        )
                    };
                    updates.push(GenericLIRArrayElementUpdate::new(
                        *checked_index,
                        replacement,
                    ));
                }
                self.emit_array_elements_update(base, first_selection, updates, lowerer)
            }
        }
    }

    /// Emits a call after the parent lowerer has rehomed its checked target.
    ///
    /// The caller supplies arguments already evaluated in source order and a
    /// callable reference retaining the selected substitution/evidence frame.
    /// This helper translates only the checked result type in the function's
    /// normalization environment and publishes the call at the active block.
    fn emit_call(
        &mut self,
        callable: GenericLIRCallableReference,
        arguments: Vec<GenericLIRValueID>,
        authorization: LIRCallAuthorization,
        checked_type: CheckedTypeTerm,
        span: Span,
        lowerer: &mut Lowerer<'_>,
    ) -> GenericLIRValueID {
        let result_type = lowerer.lower_checked_type(checked_type, &self.normalization);
        self.emit_instruction(
            result_type,
            Some(span),
            GenericLIRInstructionKind::Call {
                callable,
                arguments,
                authorization,
            },
        )
    }

    /// Appends one instruction to the exact currently open block.
    fn emit_instruction(
        &mut self,
        result_type: GenericLIRType,
        source_span: Option<Span>,
        kind: GenericLIRInstructionKind,
    ) -> GenericLIRValueID {
        let active_block = self.active_block();
        self.function_builder
            .append_instruction(active_block, result_type, source_span, kind)
            .expect("checked HIR emits instructions only into its open generic-LIR block")
    }

    /// Returns the sole block currently accepting instructions or a terminator.
    fn active_block(&self) -> GenericLIRBlockID {
        self.active_block
            .expect("the current checked path retains an open generic-LIR block")
    }

    /// Selects a successor only after the previous insertion point was consumed.
    fn activate_block(&mut self, block: GenericLIRBlockID) {
        assert!(
            self.active_block.replace(block).is_none(),
            "CFG lowering cannot abandon an unterminated generic-LIR block"
        );
    }

    /// Withholds the current block's terminator while join arguments are found.
    ///
    /// The block remains an unpublished builder draft. A later join-completion
    /// step must install its sole terminator before function sealing.
    fn suspend_active_block(&mut self) -> GenericLIRBlockID {
        self.active_block
            .take()
            .expect("a continuing checked path owns one open generic-LIR block")
    }

    /// Installs one terminator and consumes its block as an insertion point.
    fn terminate_active(&mut self, source_span: Option<Span>, kind: GenericLIRTerminatorKind) {
        let block = self
            .active_block
            .take()
            .expect("a checked control transfer terminates one open generic-LIR block");
        self.function_builder
            .terminate_block(block, source_span, kind)
            .expect("the Option insertion state permits exactly one terminator per block");
    }

    /// Seals a function after checked completion consumed its final open path.
    fn seal_function(self) -> GenericLIRFunction {
        match self.function_builder.seal_function() {
            Ok(function) => function,
            Err(GenericLIRCFGConstructionError::UnterminatedBlock(block)) => {
                panic!("checked function completion must terminate generic LIR block {block:?}")
            }
            Err(error) => {
                panic!("checked function must produce a complete generic LIR CFG: {error:?}")
            }
        }
    }
}

/// Confirms that one noncontinuing HIR expression is the exact kernel trap.
///
/// Checked HIR already owns the semantic flow fact. This second identity check
/// chooses its LIR evidence shape: an empty-enum result retains an uninhabited
/// source value, while the Unit-typed trap retains a dedicated terminator. A
/// same-spelled user declaration cannot enter this branch because its content
/// kind is an ordinary function.
fn expression_is_authenticated_trap(expression: &HIRExpression, lowerer: &Lowerer<'_>) -> bool {
    let HIRExpression::Call(call) = expression else {
        return false;
    };
    matches!(
        lowerer.content(call.callee().content()).kind(),
        DeclContentKind::KernelIntrinsic(intrinsic)
            if intrinsic.intrinsic() == KernelIntrinsic::Trap
    )
}

/// Recovers the exact constant authenticated by known String bounds evidence.
fn known_string_index(expression: &HIRExpression) -> usize {
    match expression {
        HIRExpression::IntegerLiteral(literal) => usize::try_from(literal.value())
            .expect("known in-bounds String indices are nonnegative and fit usize"),
        HIRExpression::Coercion(coercion) => known_string_index(coercion.operand()),
        _ => panic!("known String bounds evidence retains one constant integer expression"),
    }
}

/// Rehomes exact source authorization without retaining HIR ownership.
fn lower_call_authorization(authorization: HIRCallAuthorization) -> LIRCallAuthorization {
    match authorization {
        HIRCallAuthorization::Unmarked => LIRCallAuthorization::Unmarked,
        HIRCallAuthorization::ExplicitUnsafe { marker_span } => {
            LIRCallAuthorization::ExplicitUnsafe { marker_span }
        }
    }
}

/// Creates one argument-free edge to a block with no merged local parameters.
fn empty_destination(target: GenericLIRBlockID) -> GenericLIRBranchDestination {
    GenericLIRBranchDestination::new(target, Vec::new())
}
