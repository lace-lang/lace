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
//! A conditional first allocates its complete outer skeleton in deterministic
//! source-role order: the first arm body, each later condition and arm body, an
//! optional else body, and finally a join only when checked HIR says a normal
//! continuation exists. The leading condition remains in the incoming block.
//! Preallocation gives every forward edge a stable target before nested arm CFGs
//! allocate their own blocks. Every arm starts from the same cloned local-value
//! environment; after it is lowered, that environment is restored. Thus
//! pre-branch SSA versions survive because their definitions dominate the join,
//! while branch-local versions escape to neither siblings nor the continuation.
//! Straight-line assignment replaces one entry only after its right-hand side
//! has read the old environment. Until conditional joins acquire value
//! parameters, semantic checking rejects writes to enclosing locals from an
//! arm, and lowering asserts that every continuing arm preserved those outer
//! versions before restoring the environment.
//!
//! # Expression translation
//!
//! This module translates expressions only because it owns the exact block in
//! which their runtime instructions belong. Checked HIR has already selected
//! declarations, types, conversions, callable targets, substitution frames,
//! and evidence; expression lowering preserves those decisions in source
//! evaluation order and never repeats lookup, inference, or conformance search.
//! The parent [`Lowerer`] remains responsible for converting semantic identities
//! and normalized terms into program-owned generic-LIR identities. Keeping that
//! boundary explicit lets CFG construction decide *where* work executes without
//! acquiring a second, competing account of *what* the checked work means.

use std::collections::{HashMap, HashSet};

use lace_sema::{
    CheckedTypeTerm, DeclContentKind, DeclRef, HIRAssignmentStatement, HIRBindingPattern,
    HIRBindingStatement, HIRBlock, HIRBooleanLiteralExpression, HIRCoercionExpression,
    HIRConditionalStatement, HIRControlTransferTargetID, HIRExpression, HIRFunctionCompletion,
    HIRIntegerLiteralExpression, HIRLocalBinding, HIRParameterReferenceExpression, HIRPlace,
    HIRPlaceReadExpression, HIRStatement, HIRUnitExpression, LocalBindingID,
    NormalizationEnvironment, TypeConvertibilityWitness,
};
use lace_source::Span;

use crate::generic_cfg_builder::{GenericLIRCFGConstructionError, GenericLIRFunctionBuilder};
use crate::{
    GenericLIRBlockID, GenericLIRBranchDestination, GenericLIRCallableReference,
    GenericLIRFunction, GenericLIRFunctionID, GenericLIRInstructionKind, GenericLIRTerminatorKind,
    GenericLIRType, GenericLIRValueID,
};

use super::Lowerer;

/// One local's current function-local SSA realization.
///
/// Checked HIR preserves a local as a place, while generic lowering represents
/// its currently visible contents directly as an SSA value. A `var`
/// introduction begins with its initializer value just like `let`; later
/// assignment replaces this map entry with a new version rather than forcing
/// every mutable binding into stack storage. The canonical stored type remains
/// beside the value so every read validates the checked place contract.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct LoweredLocalValue {
    value: GenericLIRValueID,
    stored_type: CheckedTypeTerm,
}

/// Stable blocks allocated for one source conditional before its bodies lower.
///
/// The incoming active block is `condition_blocks[0]`; later entries are the
/// false-path blocks for source `else if` conditions. Arm and condition vectors
/// therefore have equal length and matching source indices.
struct ConditionalSkeleton {
    condition_blocks: Vec<GenericLIRBlockID>,
    arm_blocks: Vec<GenericLIRBlockID>,
    else_block: Option<GenericLIRBlockID>,
    join_block: Option<GenericLIRBlockID>,
}

/// Lowers one checked function body into an explicit generic-LIR CFG.
///
/// Runtime parameters and local places reuse exact SSA values by stable
/// semantic identity. The visible `local_values` map is forked across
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
    local_values: HashMap<LocalBindingID, LoweredLocalValue>,
    published_local_ids: HashSet<LocalBindingID>,
    next_conditional_ordinal: usize,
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
    ) -> Self {
        Self {
            function,
            function_builder,
            active_block: Some(entry_block),
            semantic_function,
            semantic_exit_target,
            normalization,
            parameter_values,
            local_values: HashMap::new(),
            published_local_ids: HashSet::new(),
            next_conditional_ordinal: 0,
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
    /// destinations. Body summaries decide only whether to add an empty branch
    /// to the already-allocated join; lowering never recalculates reachability.
    fn lower_conditional(
        &mut self,
        conditional: &HIRConditionalStatement,
        lowerer: &mut Lowerer<'_>,
    ) {
        let outer_local_values = self.local_values.clone();
        let skeleton = self.allocate_conditional_skeleton(conditional);

        for (arm_index, arm) in conditional.arms().iter().enumerate() {
            if arm_index > 0 {
                self.activate_block(skeleton.condition_blocks[arm_index]);
            }
            self.local_values.clone_from(&outer_local_values);
            let condition = self.lower_expression(arm.condition(), lowerer);
            let false_target = skeleton
                .condition_blocks
                .get(arm_index + 1)
                .copied()
                .or(skeleton.else_block)
                .or(skeleton.join_block)
                .expect("a final conditional false path reaches an else body or join");
            let true_target = skeleton.arm_blocks[arm_index];
            assert_ne!(
                true_target, false_target,
                "a source conditional has distinct true and false destinations"
            );
            self.terminate_active(
                Some(arm.condition().span()),
                GenericLIRTerminatorKind::ConditionalBranch {
                    condition,
                    true_destination: empty_destination(true_target),
                    false_destination: empty_destination(false_target),
                },
            );

            self.activate_block(true_target);
            self.local_values.clone_from(&outer_local_values);
            self.lower_block(arm.body(), lowerer);
            if arm.body().control_flow_summary().has_normal_continuation() {
                self.assert_outer_local_versions_unchanged(&outer_local_values);
                let join = skeleton
                    .join_block
                    .expect("a continuing conditional arm requires a checked join");
                self.terminate_active(
                    Some(arm.body().span()),
                    GenericLIRTerminatorKind::Branch(empty_destination(join)),
                );
            }
            assert!(
                self.active_block.is_none(),
                "an arm either terminates itself or branches to the conditional join"
            );
        }

        if let (Some(else_body), Some(else_block)) = (conditional.else_block(), skeleton.else_block)
        {
            self.activate_block(else_block);
            self.local_values.clone_from(&outer_local_values);
            self.lower_block(else_body, lowerer);
            if else_body.control_flow_summary().has_normal_continuation() {
                self.assert_outer_local_versions_unchanged(&outer_local_values);
                let join = skeleton
                    .join_block
                    .expect("a continuing final else requires a checked join");
                self.terminate_active(
                    Some(else_body.span()),
                    GenericLIRTerminatorKind::Branch(empty_destination(join)),
                );
            }
            assert!(
                self.active_block.is_none(),
                "a final else either terminates itself or branches to the join"
            );
        }

        self.local_values = outer_local_values;
        if let Some(join) = skeleton.join_block {
            self.activate_block(join);
        }
    }

    /// Proves that a continuing arm has not created an unmerged outer version.
    ///
    /// Branch-local entries may have been introduced and are intentionally
    /// ignored. Every identity visible before the conditional must still map
    /// to the same value and type. Semantic checking enforces this temporary
    /// restriction for source HIR; the assertion catches malformed HIR or a
    /// future checker regression before restoring the outer environment could
    /// silently discard a write.
    fn assert_outer_local_versions_unchanged(
        &self,
        outer_local_values: &HashMap<LocalBindingID, LoweredLocalValue>,
    ) {
        for (binding, expected) in outer_local_values {
            assert_eq!(
                self.local_values.get(binding),
                Some(expected),
                "a continuing conditional arm cannot change an enclosing local before SSA joins are implemented"
            );
        }
    }

    /// Allocates one conditional's outer blocks before lowering nested bodies.
    fn allocate_conditional_skeleton(
        &mut self,
        conditional: &HIRConditionalStatement,
    ) -> ConditionalSkeleton {
        assert!(
            !conditional.arms().is_empty(),
            "checked conditional HIR retains its leading condition-bearing arm"
        );
        let ordinal = self.next_conditional_ordinal;
        self.next_conditional_ordinal += 1;
        let mut condition_blocks = vec![self.active_block()];
        let mut arm_blocks = Vec::with_capacity(conditional.arms().len());

        arm_blocks.push(self.function_builder.create_block(
            Some(format!("conditional.{ordinal}.arm.0")),
            Some(conditional.arms()[0].body().span()),
        ));
        for arm_index in 1..conditional.arms().len() {
            let arm = &conditional.arms()[arm_index];
            condition_blocks.push(self.function_builder.create_block(
                Some(format!("conditional.{ordinal}.condition.{arm_index}")),
                Some(arm.condition().span()),
            ));
            arm_blocks.push(self.function_builder.create_block(
                Some(format!("conditional.{ordinal}.arm.{arm_index}")),
                Some(arm.body().span()),
            ));
        }
        let else_block = conditional.else_block().map(|body| {
            self.function_builder.create_block(
                Some(format!("conditional.{ordinal}.else")),
                Some(body.span()),
            )
        });
        let join_block = conditional
            .control_flow_summary()
            .has_normal_continuation()
            .then(|| {
                self.function_builder.create_block(
                    Some(format!("conditional.{ordinal}.join")),
                    Some(conditional.span()),
                )
            });
        assert!(
            else_block.is_some() || join_block.is_some(),
            "a checked final false path has an else body or normal continuation"
        );

        ConditionalSkeleton {
            condition_blocks,
            arm_blocks,
            else_block,
            join_block,
        }
    }

    /// Evaluates one initializer and publishes its named first SSA version, if any.
    ///
    /// Wildcards stop after evaluation: they consume no local identity and
    /// leave no entry that a later place read could select.
    fn lower_binding(&mut self, statement: &HIRBindingStatement, lowerer: &mut Lowerer<'_>) {
        let initializer = statement.initializer();
        let value = self.lower_expression(initializer, lowerer);
        match statement.pattern() {
            HIRBindingPattern::Named(binding) => {
                self.publish_local_value(binding, initializer, value)
            }
            HIRBindingPattern::Wildcard { .. } => {}
        }
    }

    /// Evaluates a replacement against the old local map and then publishes it.
    ///
    /// This ordering is the observable meaning of `current = next(current)`:
    /// every local read in the right-hand side resolves before the destination
    /// entry changes. Checked HIR guarantees that the destination is a writable
    /// local and that the converted value has its exact stored type; lowering
    /// restates the cross-phase invariants at the representation boundary.
    fn lower_assignment(&mut self, statement: &HIRAssignmentStatement, lowerer: &mut Lowerer<'_>) {
        let HIRPlace::Local(destination) = statement.destination();
        assert_eq!(
            destination.binding().owner(),
            self.semantic_function,
            "a checked assignment destination belongs to its enclosing function"
        );
        assert!(
            destination.capabilities().is_writable(),
            "generic lowering accepts only checked writable assignment places"
        );
        assert_eq!(
            statement.value().checked_type(),
            destination.stored_type(),
            "a checked assignment value has its destination's stored type"
        );
        let previous = *self
            .local_values
            .get(&destination.binding())
            .expect("a checked assignment follows its local introduction on this CFG path");
        assert_eq!(
            previous.stored_type,
            destination.stored_type(),
            "an assignment destination preserves its introduced storage type"
        );

        let value = self.lower_expression(statement.value(), lowerer);
        assert!(
            self.active_block.is_some(),
            "a value-producing assignment right-hand side retains a continuation"
        );
        assert_eq!(
            value.function(),
            self.function,
            "an assignment replacement is owned by its lowered function"
        );
        let replaced = self.local_values.insert(
            destination.binding(),
            LoweredLocalValue {
                value,
                stored_type: destination.stored_type(),
            },
        );
        assert_eq!(
            replaced,
            Some(previous),
            "assignment replaces exactly the previously validated local version"
        );
    }

    /// Publishes an initializer as a local's first SSA version.
    fn publish_local_value(
        &mut self,
        binding: &HIRLocalBinding,
        initializer: &HIRExpression,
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
            initializer.checked_type(),
            "a checked binding stores its initializer's canonical type"
        );
        assert!(
            self.published_local_ids.insert(binding.id()),
            "one semantic local identity is published once across the complete function CFG"
        );

        let previous = self.local_values.insert(
            binding.id(),
            LoweredLocalValue {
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
        let value = self.lower_expression(expression, lowerer);
        self.terminate_active(Some(span), GenericLIRTerminatorKind::Return(value));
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
    ) -> GenericLIRValueID {
        match expression {
            HIRExpression::Error(_) => panic!("error HIR cannot enter generic LIR"),
            HIRExpression::Unit(unit) => self.lower_unit(unit, lowerer),
            HIRExpression::BooleanLiteral(literal) => self.lower_boolean(literal, lowerer),
            HIRExpression::IntegerLiteral(literal) => self.lower_integer(literal, lowerer),
            HIRExpression::PlaceRead(read) => self.lower_place_read(read),
            HIRExpression::ParameterReference(reference) => {
                self.lower_parameter(reference, lowerer)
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
                let arguments = call
                    .arguments()
                    .iter()
                    .map(|argument| self.lower_expression(argument, lowerer))
                    .collect();
                self.emit_call(
                    lowerer.lower_callable(call.callee()),
                    arguments,
                    call.checked_type(),
                    call.span(),
                    lowerer,
                )
            }
        }
    }

    /// Reuses the SSA value previously published for one readable local place.
    fn lower_place_read(&self, read: &HIRPlaceReadExpression) -> GenericLIRValueID {
        assert!(
            read.place().capabilities().is_readable(),
            "a checked place-read expression denotes readable storage"
        );
        assert_eq!(
            read.checked_type(),
            read.place().stored_type(),
            "a checked place read has its place's exact stored type"
        );

        let HIRPlace::Local(place) = read.place();
        assert_eq!(
            place.binding().owner(),
            self.semantic_function,
            "a checked local read belongs to the function body that contains it"
        );
        let lowered = self
            .local_values
            .get(&place.binding())
            .expect("a checked local read follows its binding on the same lexical CFG path");
        assert_eq!(
            lowered.stored_type,
            place.stored_type(),
            "a checked local use preserves its binding's canonical stored type"
        );
        assert_eq!(
            lowered.value.function(),
            self.function,
            "a local read reuses a value owned by its lowered function"
        );
        lowered.value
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
    /// established the language-level bound for `Int32`, or the prototype
    /// `i128` carrier bound for the currently unsealed `Int`. Lowering therefore
    /// performs no source parsing or representability check.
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
        let term = lowerer.lower_normal(&normal, result_type);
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
    ) -> GenericLIRValueID {
        match coercion.witness() {
            TypeConvertibilityWitness::Identity(_) | TypeConvertibilityWitness::TrueSubtype(_) => {
                self.lower_expression(coercion.operand(), lowerer)
            }
            TypeConvertibilityWitness::UserDefined(witness) => {
                let operand = self.lower_expression(coercion.operand(), lowerer);
                self.emit_call(
                    lowerer.lower_callable(witness.requirement_implementation().implementation()),
                    vec![operand],
                    witness.destination_type(),
                    coercion.span(),
                    lowerer,
                )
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

/// Creates one edge while continuing branches preserve every outer version.
///
/// Semantic checking currently prevents an arm from changing an enclosing
/// local, so a conditional join needs no local-version arguments yet.
/// Branch-local map entries do not escape their arm and likewise contribute no
/// edge traffic.
fn empty_destination(target: GenericLIRBlockID) -> GenericLIRBranchDestination {
    GenericLIRBranchDestination::new(target, Vec::new())
}
