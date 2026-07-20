//! Backend-facing validation for sealed monomorphic control-flow graphs.
//!
//! Type specialization is a private construction phase, not evidence a backend
//! can trust. Sealing therefore repeats every runtime structural proof over the
//! records it actually publishes: exact ownership, unique definitions, entry
//! and edge resolution, reachability, edge typing, dominance, and operation
//! contracts. Block presentation never participates in those proofs.
//!
//! Validation proceeds in dependency order. It inventories blocks and values
//! before resolving any relationship, builds the predecessor graph before
//! checking entry facts, proves typed edges and reachability before calculating
//! dominance, and only then checks SSA uses. This ordering makes malformed
//! identity inventories fail before they can overwrite evidence used by a later
//! graph phase.

use std::collections::{HashMap, HashSet};

use crate::cfg_validation::Dominance;

use super::{
    MonomorphicLIRBlock, MonomorphicLIRBlockID, MonomorphicLIRBranchDestination,
    MonomorphicLIRCallable, MonomorphicLIRFunction, MonomorphicLIRFunctionID,
    MonomorphicLIRInstruction, MonomorphicLIRInstructionKind, MonomorphicLIRProgram,
    MonomorphicLIRTerminatorKind, MonomorphicLIRType, MonomorphicLIRValueID,
};

impl MonomorphicLIRProgram {
    /// Proves every invariant promised to native backend clients.
    pub(super) fn assert_structural_invariants(&self) {
        for (index, function) in self.functions.iter().enumerate() {
            assert_eq!(
                function.id,
                MonomorphicLIRFunctionID::new(self.id, index),
                "a sealed function occupies its program-owned arena position"
            );
            FunctionValidator::new(self, function).validate();
        }

        for root in &self.roots {
            self.function(*root)
                .expect("a monomorphic root belongs to its sealed program");
        }
    }
}

/// Accumulates the graph and definition facts for one sealed function.
///
/// Fields become authoritative only after their corresponding validation
/// phase. Later phases consume these inventories rather than rediscovering
/// control flow from presentation order.
struct FunctionValidator<'program> {
    program: &'program MonomorphicLIRProgram,
    function: &'program MonomorphicLIRFunction,
    blocks: HashMap<MonomorphicLIRBlockID, &'program MonomorphicLIRBlock>,
    definitions: HashMap<MonomorphicLIRValueID, ValueDefinition>,
    predecessors: HashMap<MonomorphicLIRBlockID, Vec<MonomorphicLIRBlockID>>,
    dominance: Option<Dominance<MonomorphicLIRBlockID>>,
}

impl<'program> FunctionValidator<'program> {
    fn new(
        program: &'program MonomorphicLIRProgram,
        function: &'program MonomorphicLIRFunction,
    ) -> Self {
        Self {
            program,
            function,
            blocks: HashMap::new(),
            definitions: HashMap::new(),
            predecessors: HashMap::new(),
            dominance: None,
        }
    }

    fn validate(mut self) {
        self.validate_evidence_targets();
        self.inventory_blocks_and_definitions();
        self.resolve_control_flow();
        self.validate_entry_and_conditional_destinations();
        self.validate_edge_types_and_conditions();
        self.validate_reachability();
        self.calculate_dominance();
        self.validate_operations_and_uses();
    }

    /// Resolves descriptive dispatch targets before executable body proof.
    fn validate_evidence_targets(&self) {
        for evidence in &self.function.evidence {
            for target in &evidence.requirement_targets {
                if let MonomorphicLIRCallable::Function(target) = target {
                    self.program
                        .function(*target)
                        .expect("monomorphic evidence targets its sealed program");
                }
            }
        }
    }

    /// Inventories every identity and type before graph relationships use them.
    fn inventory_blocks_and_definitions(&mut self) {
        for parameter in &self.function.parameters {
            self.record_definition(
                parameter.value,
                parameter.type_,
                ValueDefinitionLocation::FunctionParameter,
            );
        }

        for block in &self.function.blocks {
            assert_eq!(
                block.id.function(),
                self.function.id,
                "a sealed block belongs to its enclosing function"
            );
            assert!(
                self.blocks.insert(block.id, block).is_none(),
                "a sealed function presents each block exactly once"
            );
            assert!(
                self.predecessors.insert(block.id, Vec::new()).is_none(),
                "a sealed block receives one predecessor ledger"
            );

            for parameter in &block.parameters {
                self.record_definition(
                    parameter.value,
                    parameter.type_,
                    ValueDefinitionLocation::BlockParameter(block.id),
                );
            }
            for (ordinal, instruction) in block.instructions.iter().enumerate() {
                self.record_definition(
                    instruction.result,
                    instruction.result_type,
                    ValueDefinitionLocation::Instruction {
                        block: block.id,
                        ordinal,
                    },
                );
            }
        }
    }

    /// Resolves entry and destination identities and records all predecessors.
    fn resolve_control_flow(&mut self) {
        let entry = self.function.entry_block_id;
        assert_eq!(
            entry.function(),
            self.function.id,
            "a sealed entry block belongs to its enclosing function"
        );
        assert!(
            self.blocks.contains_key(&entry),
            "a sealed entry block resolves in its enclosing function"
        );

        for block in &self.function.blocks {
            for destination in branch_destinations(&block.terminator.kind) {
                let target = destination.target;
                assert_eq!(
                    target.function(),
                    self.function.id,
                    "a sealed branch target belongs to its enclosing function"
                );
                self.predecessors
                    .get_mut(&target)
                    .expect("a sealed branch target resolves in its enclosing function")
                    .push(block.id);
            }
        }
    }

    /// Checks entry-only facts and the initial unambiguous conditional subset.
    fn validate_entry_and_conditional_destinations(&self) {
        let entry = self
            .blocks
            .get(&self.function.entry_block_id)
            .expect("the resolved entry remains in the block inventory");
        assert!(
            entry.parameters.is_empty(),
            "a sealed entry block has no block parameters"
        );
        assert!(
            self.predecessors
                .get(&entry.id)
                .expect("the entry block has a predecessor ledger")
                .is_empty(),
            "a sealed entry block has no predecessors"
        );

        for block in &self.function.blocks {
            if let MonomorphicLIRTerminatorKind::ConditionalBranch {
                true_destination,
                false_destination,
                ..
            } = &block.terminator.kind
            {
                assert_ne!(
                    true_destination.target, false_destination.target,
                    "a sealed conditional branch has distinct true and false destinations"
                );
            }
        }
    }

    /// Checks every edge's typed interface and each conditional's Bool input.
    fn validate_edge_types_and_conditions(&self) {
        for block in &self.function.blocks {
            match &block.terminator.kind {
                MonomorphicLIRTerminatorKind::Return(_) => {}
                MonomorphicLIRTerminatorKind::Branch(destination) => {
                    self.validate_branch_destination(destination)
                }
                MonomorphicLIRTerminatorKind::ConditionalBranch {
                    condition,
                    true_destination,
                    false_destination,
                } => {
                    assert_eq!(
                        self.get_definition(*condition).type_,
                        MonomorphicLIRType::Bool,
                        "a sealed conditional branch condition has the Bool type"
                    );
                    self.validate_branch_destination(true_destination);
                    self.validate_branch_destination(false_destination);
                }
            }
        }
    }

    fn validate_branch_destination(&self, destination: &MonomorphicLIRBranchDestination) {
        let target = self
            .blocks
            .get(&destination.target)
            .expect("resolved branch destinations remain in the block inventory");
        assert_eq!(
            destination.arguments.len(),
            target.parameters.len(),
            "a sealed branch supplies exactly one argument per target parameter"
        );
        for (argument, parameter) in destination.arguments.iter().zip(&target.parameters) {
            assert_eq!(
                self.get_definition(*argument).type_,
                parameter.type_,
                "a sealed branch argument has its target parameter's type"
            );
        }
    }

    /// Proves every presented block participates in executable control flow.
    fn validate_reachability(&self) {
        let mut reachable = HashSet::new();
        let mut pending = vec![self.function.entry_block_id];
        while let Some(block_id) = pending.pop() {
            if !reachable.insert(block_id) {
                continue;
            }
            let block = self
                .blocks
                .get(&block_id)
                .expect("reachable block IDs were resolved before traversal");
            pending.extend(
                branch_destinations(&block.terminator.kind)
                    .map(MonomorphicLIRBranchDestination::target),
            );
        }
        assert_eq!(
            reachable.len(),
            self.blocks.len(),
            "every sealed block is reachable from the function entry"
        );
    }

    fn calculate_dominance(&mut self) {
        self.dominance = Some(Dominance::calculate(
            self.function.entry_block_id,
            self.blocks.keys().copied(),
            &self.predecessors,
            MonomorphicLIRBlockID::index,
        ));
    }

    /// Validates executable operations and proves availability at every use.
    fn validate_operations_and_uses(&self) {
        for block in &self.function.blocks {
            for (ordinal, instruction) in block.instructions.iter().enumerate() {
                self.validate_instruction(
                    instruction,
                    ValueUseLocation::Instruction {
                        block: block.id,
                        ordinal,
                    },
                );
            }
            self.validate_terminator(block);
        }
    }

    fn validate_instruction(
        &self,
        instruction: &MonomorphicLIRInstruction,
        use_location: ValueUseLocation,
    ) {
        match &instruction.kind {
            MonomorphicLIRInstructionKind::UnitConstant => assert_eq!(
                instruction.result_type,
                MonomorphicLIRType::Unit,
                "a sealed Unit constant has the Unit result type"
            ),
            MonomorphicLIRInstructionKind::BooleanConstant(_) => assert_eq!(
                instruction.result_type,
                MonomorphicLIRType::Bool,
                "a sealed Boolean constant has the Bool result type"
            ),
            MonomorphicLIRInstructionKind::IntegerConstant(_) => assert_eq!(
                instruction.result_type,
                MonomorphicLIRType::Int32,
                "a sealed integer constant has the Int32 result type"
            ),
            MonomorphicLIRInstructionKind::Call {
                callable: MonomorphicLIRCallable::Function(target),
                arguments,
            } => {
                let target = self
                    .program
                    .function(*target)
                    .expect("a monomorphic call targets its sealed program");
                assert_eq!(
                    arguments.len(),
                    target.parameters.len(),
                    "a sealed direct call supplies exactly one operand per target parameter"
                );
                for (argument, parameter) in arguments.iter().zip(&target.parameters) {
                    assert_eq!(
                        self.require_available_value(*argument, use_location),
                        parameter.type_,
                        "a sealed direct-call operand has its target parameter's type"
                    );
                }
                assert_eq!(
                    instruction.result_type, target.return_type,
                    "a sealed direct-call result has its target function's result type"
                );
            }
            MonomorphicLIRInstructionKind::Call {
                callable: MonomorphicLIRCallable::KernelIntrinsic(intrinsic),
                arguments,
            } => {
                let contract = intrinsic.call_contract();
                assert_eq!(
                    intrinsic.runtime_readiness(),
                    crate::LIRKernelRuntimeReadiness::Executable,
                    "a sealed kernel call has an executable native-runtime contract"
                );
                assert_eq!(
                    arguments.len(),
                    contract.parameter_types().len(),
                    "a sealed kernel call supplies exactly one operand per intrinsic parameter"
                );
                for (argument, parameter_type) in arguments.iter().zip(contract.parameter_types()) {
                    assert_eq!(
                        self.require_available_value(*argument, use_location),
                        parameter_type
                            .monomorphic_lir_type()
                            .expect("runtime readiness admits every kernel parameter type"),
                        "a sealed kernel-call operand has its intrinsic parameter type"
                    );
                }
                assert_eq!(
                    instruction.result_type,
                    contract
                        .result_type()
                        .monomorphic_lir_type()
                        .expect("runtime readiness admits the kernel result type"),
                    "a sealed kernel-call result has its intrinsic result type"
                );
            }
        }
    }

    fn validate_terminator(&self, block: &MonomorphicLIRBlock) {
        let use_location = ValueUseLocation::Terminator(block.id);
        match &block.terminator.kind {
            MonomorphicLIRTerminatorKind::Return(value) => assert_eq!(
                self.require_available_value(*value, use_location),
                self.function.return_type,
                "a sealed return operand has its function's declared result type"
            ),
            MonomorphicLIRTerminatorKind::Branch(destination) => {
                self.validate_branch_argument_uses(destination, use_location)
            }
            MonomorphicLIRTerminatorKind::ConditionalBranch {
                condition,
                true_destination,
                false_destination,
            } => {
                self.require_available_value(*condition, use_location);
                self.validate_branch_argument_uses(true_destination, use_location);
                self.validate_branch_argument_uses(false_destination, use_location);
            }
        }
    }

    fn validate_branch_argument_uses(
        &self,
        destination: &MonomorphicLIRBranchDestination,
        use_location: ValueUseLocation,
    ) {
        for argument in &destination.arguments {
            self.require_available_value(*argument, use_location);
        }
    }

    fn record_definition(
        &mut self,
        value: MonomorphicLIRValueID,
        type_: MonomorphicLIRType,
        location: ValueDefinitionLocation,
    ) {
        assert_eq!(
            value.function(),
            self.function.id,
            "a sealed SSA definition belongs to its containing function"
        );
        assert!(
            self.definitions
                .insert(value, ValueDefinition { type_, location })
                .is_none(),
            "a sealed function defines each SSA value exactly once"
        );
    }

    fn get_definition(&self, value: MonomorphicLIRValueID) -> ValueDefinition {
        assert_eq!(
            value.function(),
            self.function.id,
            "a sealed SSA operand belongs to its containing function"
        );
        *self
            .definitions
            .get(&value)
            .expect("every sealed SSA operand resolves to one exact definition")
    }

    fn require_available_value(
        &self,
        value: MonomorphicLIRValueID,
        use_location: ValueUseLocation,
    ) -> MonomorphicLIRType {
        let definition = self.get_definition(value);
        let use_block = use_location.block();
        match definition.location {
            ValueDefinitionLocation::FunctionParameter => {}
            ValueDefinitionLocation::BlockParameter(definition_block) => assert!(
                self.block_dominates(definition_block, use_block),
                "a sealed block parameter is used only where its block dominates"
            ),
            ValueDefinitionLocation::Instruction {
                block: definition_block,
                ordinal: definition_ordinal,
            } if definition_block == use_block => assert!(
                definition_ordinal < use_location.instruction_ordinal(),
                "a sealed instruction result precedes every use in its block"
            ),
            ValueDefinitionLocation::Instruction {
                block: definition_block,
                ..
            } => assert!(
                self.block_dominates(definition_block, use_block),
                "a sealed cross-block value is defined in a block that dominates its use"
            ),
        }
        definition.type_
    }

    fn block_dominates(
        &self,
        definition_block: MonomorphicLIRBlockID,
        use_block: MonomorphicLIRBlockID,
    ) -> bool {
        self.dominance
            .as_ref()
            .expect("dominance is available before validating uses")
            .block_dominates(definition_block, use_block)
    }
}

/// The type and program point at which one SSA identity becomes available.
#[derive(Clone, Copy)]
struct ValueDefinition {
    type_: MonomorphicLIRType,
    location: ValueDefinitionLocation,
}

#[derive(Clone, Copy)]
enum ValueDefinitionLocation {
    FunctionParameter,
    BlockParameter(MonomorphicLIRBlockID),
    Instruction {
        block: MonomorphicLIRBlockID,
        ordinal: usize,
    },
}

/// The program point at which one operand is consumed.
#[derive(Clone, Copy)]
enum ValueUseLocation {
    Instruction {
        block: MonomorphicLIRBlockID,
        ordinal: usize,
    },
    Terminator(MonomorphicLIRBlockID),
}

impl ValueUseLocation {
    fn block(self) -> MonomorphicLIRBlockID {
        match self {
            Self::Instruction { block, .. } | Self::Terminator(block) => block,
        }
    }

    fn instruction_ordinal(self) -> usize {
        match self {
            Self::Instruction { ordinal, .. } => ordinal,
            Self::Terminator(_) => usize::MAX,
        }
    }
}

/// Iterates over outgoing edges without allocating a temporary vector.
fn branch_destinations(
    terminator: &MonomorphicLIRTerminatorKind,
) -> impl Iterator<Item = &MonomorphicLIRBranchDestination> {
    let destinations = match terminator {
        MonomorphicLIRTerminatorKind::Return(_) => [None, None],
        MonomorphicLIRTerminatorKind::Branch(destination) => [Some(destination), None],
        MonomorphicLIRTerminatorKind::ConditionalBranch {
            true_destination,
            false_destination,
            ..
        } => [Some(true_destination), Some(false_destination)],
    };
    destinations.into_iter().flatten()
}

#[cfg(test)]
mod cfg_contract;
