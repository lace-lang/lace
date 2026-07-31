//! Nominal-definition and typed-CFG validation at generic-LIR publication.
//!
//! Generic lowering constructs arena records incrementally, but every client of
//! [`GenericLIRProgram`] receives a sealed graph. Two independent proof families
//! meet at that boundary. Nominal validation checks complete enum payloads,
//! direct-enum possible-case subsets, conservative generic-enum template
//! inventories, struct templates, exact declarations and owner-local member
//! identities, parametric logical type structure, and direct non-generic
//! struct containment. Function validation instantiates generic enum payload
//! equations at exact SSA applications and proves their logical finite-value
//! availability. Physical runtime readiness and finite instantiated
//! enum/struct layout containment remain specialization-planning
//! responsibilities. Function validation also checks every typed SSA CFG,
//! including exact enum payload construction and aggregate operations
//! instantiated against their exact applied type. A violation in either family
//! is a compiler bug in lowering, never a source diagnostic.
//!
//! CFG proof proceeds in dependency order. It first inventories every block and
//! value definition so duplicates cannot make later ledgers ambiguous, then
//! resolves identities and edge contracts, proves reachability, computes
//! dominators, and validates operations and uses. Nominal proof is decomposed in
//! its dedicated submodule because presentation ownership and logical layout do
//! not depend on CFG facts.
//!

use std::collections::{HashMap, HashSet};

use crate::cfg_validation::Dominance;
use crate::{
    GenericLIRArrayBoundsEvidence, GenericLIRArrayElementUpdate, GenericLIRBinderID,
    GenericLIRBlock, GenericLIRBlockID, GenericLIRBranchDestination, GenericLIRBuiltinType,
    GenericLIRCallableReference, GenericLIRCompileTimeIntrinsic, GenericLIRCompileTimeTermID,
    GenericLIRCompileTimeTermKind, GenericLIRCompileTimeTermType, GenericLIRConcreteValue,
    GenericLIRDeclarationID, GenericLIRDeclarationKind, GenericLIREnumID, GenericLIRFunction,
    GenericLIRFunctionReference, GenericLIRGenericID, GenericLIRIncomingOperand,
    GenericLIRInstruction, GenericLIRInstructionKind, GenericLIRKernelIntrinsic, GenericLIRProgram,
    GenericLIRStructFieldInitializer, GenericLIRStructID, GenericLIRSubstitutionEnvironmentID,
    GenericLIRSubstitutionEnvironmentKind, GenericLIRTerminatorKind, GenericLIRType,
    GenericLIRValueID, LIRCallAuthorization, LIRCallableEffects, LIRKernelCallContract,
    LIRParameterPassingMode,
};

mod enum_definitions;
mod struct_definitions;

pub(crate) use enum_definitions::assert_enum_definitions_are_well_formed;
pub(crate) use struct_definitions::assert_struct_definitions_are_well_formed;

/// Proves that one function can be published as well-formed generic LIR.
///
/// Arena-wide validation has already established canonical terms and
/// well-formed substitution frames. This validator consumes those facts to
/// check the runtime CFG. Its inventories record identities and types without
/// assuming order; later phases add reachability and dominance evidence.
pub(crate) fn assert_function_is_well_formed(
    program: &GenericLIRProgram,
    function: &GenericLIRFunction,
) {
    FunctionValidator::new(program, function).validate();
}

/// Accumulates the graph facts needed to validate one generic function.
///
/// Each map appears only after the phase that makes its contents unambiguous;
/// later phases consume those maps instead of repeating graph discovery.
struct FunctionValidator<'program> {
    program: &'program GenericLIRProgram,
    function: &'program GenericLIRFunction,
    blocks: HashMap<GenericLIRBlockID, &'program GenericLIRBlock>,
    definitions: HashMap<GenericLIRValueID, ValueDefinition>,
    predecessors: HashMap<GenericLIRBlockID, Vec<GenericLIRBlockID>>,
    dominance: Option<Dominance<GenericLIRBlockID>>,
}

impl<'program> FunctionValidator<'program> {
    fn new(program: &'program GenericLIRProgram, function: &'program GenericLIRFunction) -> Self {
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
        self.validate_declaration();
        self.inventory_blocks_and_definitions();
        self.resolve_control_flow();
        self.validate_entry_and_conditional_destinations();
        self.validate_edge_types_and_conditions();
        self.validate_reachability();
        self.calculate_dominators();
        self.validate_operations_and_uses();
        self.validate_foreign_byte_region_evidence_consumption();
        self.validate_outcome_contract();
    }

    fn validate_declaration(&self) {
        let declaration = self
            .program
            .declaration(self.function.declaration())
            .expect("function declarations belong to their generic LIR program");
        assert_eq!(
            declaration.kind(),
            GenericLIRDeclarationKind::Function(self.function.id()),
            "function declaration content resolves back to its function"
        );
        self.type_shape(self.function.logical_result_type());
        self.type_shape(self.function.return_type());
    }

    /// Checks the hidden state-threading shape after ordinary body contracts.
    ///
    /// Body validation comes first so a malformed return or instruction still
    /// reports its immediate broken contract even when a mutation-oriented
    /// validator test has also changed the function's stored result type.
    fn validate_outcome_contract(&self) {
        let logical_result = self.type_shape(self.function.logical_result_type()).0;
        let outcome = self.type_shape(self.function.return_type()).0;
        let threaded_parameters = self
            .function
            .parameters()
            .iter()
            .filter(|parameter| parameter.passing_mode() == LIRParameterPassingMode::Inout)
            .map(|parameter| self.type_shape(parameter.type_()).0)
            .collect::<Vec<_>>();

        if threaded_parameters.is_empty() {
            assert_eq!(
                outcome, logical_result,
                "a value-only function's internal outcome is its logical result"
            );
        } else {
            let mut expected_elements = Vec::with_capacity(threaded_parameters.len() + 1);
            expected_elements.push(logical_result);
            expected_elements.extend(threaded_parameters);
            assert_eq!(
                outcome,
                TermShape::TupleType {
                    elements: expected_elements
                },
                "an inout function returns its logical result followed by final inout values"
            );
        }
    }

    /// Inventories identities and types before any graph relationship uses them.
    ///
    /// Detecting duplicates here is essential: allowing a later edge or
    /// dominator phase to observe an overwritten map entry would make the proof
    /// depend on presentation order and could validate the wrong definition.
    fn inventory_blocks_and_definitions(&mut self) {
        for (ordinal, parameter) in self.function.parameters().iter().enumerate() {
            let declaration = self
                .program
                .declaration(parameter.declaration())
                .expect("function parameter declarations belong to their generic LIR program");
            let GenericLIRDeclarationKind::FunctionParameter {
                function,
                ordinal: declared_ordinal,
                ..
            } = declaration.kind()
            else {
                panic!("function parameter entries name parameter declaration content")
            };
            assert_eq!(
                (function, declared_ordinal),
                (self.function.declaration(), ordinal),
                "function parameters preserve owner and declaration order"
            );
            self.type_shape(parameter.type_());
            self.record_definition(
                parameter.value(),
                parameter.type_(),
                ValueDefinitionLocation::FunctionParameter,
            );
        }

        for block in self.function.blocks() {
            assert_eq!(
                block.id().function(),
                self.function.id(),
                "a generic LIR block belongs to its enclosing function"
            );
            assert!(
                self.blocks.insert(block.id(), block).is_none(),
                "a function presents each generic LIR block exactly once"
            );
            self.predecessors.insert(block.id(), Vec::new());

            for parameter in block.parameters() {
                self.type_shape(parameter.type_());
                self.record_definition(
                    parameter.value(),
                    parameter.type_(),
                    ValueDefinitionLocation::BlockParameter(block.id()),
                );
            }
            for (instruction_ordinal, instruction) in block.instructions().iter().enumerate() {
                self.type_shape(instruction.result_type());
                self.record_definition(
                    instruction.result(),
                    instruction.result_type(),
                    ValueDefinitionLocation::Instruction {
                        block: block.id(),
                        ordinal: instruction_ordinal,
                    },
                );
            }
        }
    }

    /// Resolves entry and edge identities without yet depending on value types.
    fn resolve_control_flow(&mut self) {
        let entry = self.function.entry_block_id();
        assert_eq!(
            entry.function(),
            self.function.id(),
            "a generic LIR entry block belongs to its enclosing function"
        );
        assert!(
            self.blocks.contains_key(&entry),
            "a generic LIR entry block resolves in its enclosing function"
        );

        for block in self.function.blocks() {
            visit_branch_destinations(block.terminator().kind(), |destination| {
                let target = destination.target();
                assert_eq!(
                    target.function(),
                    self.function.id(),
                    "a generic LIR branch target belongs to its enclosing function"
                );
                let predecessors = self
                    .predecessors
                    .get_mut(&target)
                    .expect("a generic LIR branch target resolves in its enclosing function");
                if !predecessors.contains(&block.id()) {
                    predecessors.push(block.id());
                }
            });
        }
    }

    /// Establishes entry and conditional-edge contracts before data-flow proof.
    fn validate_entry_and_conditional_destinations(&self) {
        let entry = self
            .blocks
            .get(&self.function.entry_block_id())
            .expect("the resolved entry block remains in the block inventory");
        assert!(
            entry.parameters().is_empty(),
            "a generic LIR entry block has no block parameters"
        );
        assert!(
            self.predecessors
                .get(&entry.id())
                .expect("the entry block has a predecessor ledger")
                .is_empty(),
            "a generic LIR entry block has no predecessors"
        );

        for block in self.function.blocks() {
            if let GenericLIRTerminatorKind::ConditionalBranch {
                true_destination,
                false_destination,
                ..
            } = block.terminator().kind()
            {
                assert_ne!(
                    true_destination.target(),
                    false_destination.target(),
                    "a conditional branch has distinct true and false destinations"
                );
            }
            if let GenericLIRTerminatorKind::SwitchEnum { case_groups, .. } =
                block.terminator().kind()
            {
                assert!(
                    !case_groups.is_empty(),
                    "a logical enum switch contains at least one case group"
                );
            }
        }
    }

    /// Checks the typed interface at every edge and the canonical Bool condition.
    fn validate_edge_types_and_conditions(&self) {
        for block in self.function.blocks() {
            match block.terminator().kind() {
                GenericLIRTerminatorKind::Return(_) => {}
                GenericLIRTerminatorKind::Branch(destination) => {
                    self.validate_branch_destination(destination)
                }
                GenericLIRTerminatorKind::ConditionalBranch {
                    condition,
                    true_destination,
                    false_destination,
                } => {
                    let condition_type = self.get_definition(*condition).type_;
                    assert_eq!(
                        self.type_shape(condition_type),
                        RuntimeType::builtin(GenericLIRBuiltinType::Bool),
                        "a conditional branch condition has the canonical Bool type"
                    );
                    self.validate_branch_destination(true_destination);
                    self.validate_branch_destination(false_destination);
                }
                GenericLIRTerminatorKind::SwitchEnum {
                    scrutinee,
                    case_groups,
                } => {
                    let scrutinee_type = self.get_definition(*scrutinee).type_;
                    let enumeration = self.enum_for_runtime_type(scrutinee_type);
                    let runtime_possible_cases = self.runtime_possible_enum_cases(scrutinee_type);
                    let mut seen_cases = HashSet::new();
                    let mut seen_targets = HashSet::new();
                    let mut previous_group_ordinal = None;
                    for group in case_groups {
                        assert!(
                            !group.cases().is_empty(),
                            "an enum switch case group is nonempty"
                        );
                        let first_ordinal = group.cases()[0].ordinal();
                        assert!(
                            previous_group_ordinal.is_none_or(|ordinal| ordinal < first_ordinal),
                            "enum switch groups retain canonical first-case order"
                        );
                        previous_group_ordinal = Some(first_ordinal);
                        assert!(
                            seen_targets.insert(group.destination().target()),
                            "each enum switch group selects a distinct CFG edge"
                        );
                        let mut previous_ordinal = None;
                        for case in group.cases() {
                            assert_eq!(
                                case.enumeration(),
                                enumeration,
                                "every switch case belongs to the scrutinee's exact enum"
                            );
                            self.program
                                .enum_case(*case)
                                .expect("every switch case resolves in its enum definition");
                            assert!(
                                runtime_possible_cases.contains(case),
                                "every enum switch case is possible for the exact scrutinee application",
                            );
                            assert!(
                                previous_ordinal.is_none_or(|ordinal| ordinal < case.ordinal()),
                                "cases inside one switch group retain canonical ordinal order"
                            );
                            assert!(
                                seen_cases.insert(*case),
                                "enum switch case groups are pairwise disjoint"
                            );
                            previous_ordinal = Some(case.ordinal());
                        }
                        self.validate_enum_switch_destination(group, scrutinee_type);
                    }
                    assert_eq!(
                        seen_cases.len(),
                        runtime_possible_cases.len(),
                        "an enum switch covers every case possible for the exact scrutinee application exactly once"
                    );
                    for case in &runtime_possible_cases {
                        assert!(
                            seen_cases.contains(case),
                            "an enum switch exhausts the exact application's possible case inventory"
                        );
                    }
                }
                GenericLIRTerminatorKind::Unreachable { source } => {
                    let source_type = self.get_definition(*source).type_;
                    self.enum_for_runtime_type(source_type);
                    assert!(
                        self.runtime_possible_enum_cases(source_type).is_empty(),
                        "an unreachable terminator consumes a statically uninhabited exact enum application"
                    );
                }
                GenericLIRTerminatorKind::Trap => {
                    self.validate_trap_terminator(block);
                }
            }
        }
    }

    /// Authenticates the instruction that gives a `Trap` terminator meaning.
    ///
    /// The terminator intentionally carries no value: Unit is inhabited. Its
    /// proof is instead the immediately preceding exact kernel call, whose
    /// ordinary call-contract validation independently checks result and
    /// argument types.
    fn validate_trap_terminator(&self, block: &GenericLIRBlock) {
        let instruction = block
            .instructions()
            .last()
            .expect("a trap terminator follows its authenticated call instruction");
        assert!(
            matches!(
                instruction.kind(),
                GenericLIRInstructionKind::Call {
                    callable: GenericLIRCallableReference::KernelIntrinsic(
                        GenericLIRKernelIntrinsic::Trap
                    ),
                    arguments,
                    ..
                } if arguments.is_empty()
            ),
            "a trap terminator immediately follows the exact argument-free kernel trap call"
        );
    }

    /// Checks an ordinary edge whose operands all precede the transfer.
    fn validate_branch_destination(&self, destination: &GenericLIRBranchDestination) {
        let target = self
            .blocks
            .get(&destination.target())
            .expect("resolved branch destinations remain in the block inventory");
        assert_eq!(
            destination.incoming().len(),
            target.parameters().len(),
            "a generic LIR branch supplies exactly one operand per target parameter"
        );
        for (incoming, parameter) in destination.incoming().iter().zip(target.parameters()) {
            let GenericLIRIncomingOperand::Value(argument) = incoming else {
                panic!("an ordinary generic LIR edge carries only existing SSA values")
            };
            let argument_type = self.get_definition(*argument).type_;
            assert_eq!(
                self.type_shape(argument_type),
                self.type_shape(parameter.type_()),
                "a generic LIR branch argument has its target parameter's type"
            );
        }
    }

    /// Checks an enum-switch edge whose exact selection may produce payload values.
    fn validate_enum_switch_destination(
        &self,
        group: &crate::GenericLIREnumSwitchCaseGroup,
        scrutinee_type: GenericLIRType,
    ) {
        let destination = group.destination();
        let target = self
            .blocks
            .get(&destination.target())
            .expect("resolved enum-switch destinations remain in the block inventory");
        assert_eq!(
            destination.incoming().len(),
            target.parameters().len(),
            "an enum-switch edge supplies exactly one operand per target parameter",
        );

        let exact_case = (group.cases().len() == 1).then(|| group.cases()[0]);
        let definition = self
            .program
            .enum_definition(
                group
                    .cases()
                    .first()
                    .expect("an enum-switch group is nonempty")
                    .enumeration(),
            )
            .expect("an enum-switch group belongs to one local enum");
        let substitutions = self.enum_application_substitutions(definition, scrutinee_type);
        let mut previous_payload_ordinal = None;
        for (incoming, parameter) in destination.incoming().iter().zip(target.parameters()) {
            let incoming_shape = match incoming {
                GenericLIRIncomingOperand::Value(value) => {
                    self.type_shape(self.get_definition(*value).type_)
                }
                GenericLIRIncomingOperand::Payload(slot_id) => {
                    let case = exact_case.expect(
                        "only a singleton exact-case enum-switch edge may produce payload values",
                    );
                    assert_eq!(
                        slot_id.case(),
                        case,
                        "an enum-switch payload operand belongs to its selected exact case",
                    );
                    assert!(
                        previous_payload_ordinal.is_none_or(|ordinal| ordinal < slot_id.ordinal()),
                        "enum-switch payload operands retain declaration-slot order",
                    );
                    previous_payload_ordinal = Some(slot_id.ordinal());
                    let declared_type = self
                        .program
                        .enum_payload_slot(*slot_id)
                        .expect("an enum-switch payload operand names one exact local slot")
                        .declared_type();
                    self.type_shape_under(declared_type, &substitutions)
                }
            };
            assert_eq!(
                incoming_shape,
                self.type_shape(parameter.type_()),
                "an enum-switch incoming operand has its target parameter's exact type",
            );
        }
    }

    /// Proves that every presented block participates in executable control flow.
    fn validate_reachability(&self) {
        let mut reachable = HashSet::new();
        let mut pending = vec![self.function.entry_block_id()];
        while let Some(block_id) = pending.pop() {
            if !reachable.insert(block_id) {
                continue;
            }
            let block = self
                .blocks
                .get(&block_id)
                .expect("reachable block IDs were resolved before traversal");
            visit_branch_destinations(block.terminator().kind(), |destination| {
                pending.push(destination.target())
            });
        }
        assert_eq!(
            reachable.len(),
            self.blocks.len(),
            "every generic LIR block is reachable from the function entry"
        );
    }

    /// Computes dominance from resolved predecessors and stable block identity.
    fn calculate_dominators(&mut self) {
        self.dominance = Some(Dominance::calculate(
            self.function.entry_block_id(),
            self.blocks.keys().copied(),
            &self.predecessors,
            GenericLIRBlockID::index,
        ));
    }

    /// Validates operations and proves every operand available at its use site.
    fn validate_operations_and_uses(&self) {
        for block in self.function.blocks() {
            for (ordinal, instruction) in block.instructions().iter().enumerate() {
                self.validate_instruction(
                    instruction,
                    ValueUseLocation::Instruction {
                        block: block.id(),
                        ordinal,
                    },
                );
            }
            self.validate_terminator(block);
        }
    }

    fn validate_instruction(
        &self,
        instruction: &GenericLIRInstruction,
        use_location: ValueUseLocation,
    ) {
        let result_type = self.type_shape(instruction.result_type());

        match instruction.kind() {
            GenericLIRInstructionKind::UnitConstant => assert_eq!(
                result_type,
                RuntimeType::builtin(GenericLIRBuiltinType::Unit),
                "a Unit constant has the canonical Unit type"
            ),
            GenericLIRInstructionKind::BooleanConstant(_) => assert_eq!(
                result_type,
                RuntimeType::builtin(GenericLIRBuiltinType::Bool),
                "a Boolean constant has the canonical Bool type"
            ),
            GenericLIRInstructionKind::IntegerConstant(_) => assert!(
                result_type.is_integer_carrier(),
                "an integer constant has a language or target integer-carrier type"
            ),
            GenericLIRInstructionKind::StringLiteral(value) => {
                assert_eq!(
                    result_type,
                    RuntimeType::core_string(),
                    "a String literal has the authenticated Core.String type",
                );
                assert_eq!(
                    value.utf8_code_units().len(),
                    value.utf8_code_unit_count(),
                    "a String literal retains an exact explicit byte count",
                );
            }
            GenericLIRInstructionKind::StringCodeUnitCount { operand } => {
                assert_eq!(
                    self.type_shape(self.require_available_value(*operand, use_location)),
                    RuntimeType::core_string(),
                    "a String count observes one Core.String value",
                );
                assert_eq!(
                    result_type,
                    RuntimeType::builtin(GenericLIRBuiltinType::Int),
                    "a String code-unit count produces Lace Int",
                );
            }
            GenericLIRInstructionKind::StringCodeUnit {
                operand,
                index,
                bounds_evidence,
            } => {
                assert_eq!(
                    self.type_shape(self.require_available_value(*operand, use_location)),
                    RuntimeType::core_string(),
                    "a String code-unit observation consumes Core.String",
                );
                assert_eq!(
                    self.type_shape(self.require_available_value(*index, use_location)),
                    RuntimeType::builtin(GenericLIRBuiltinType::Int),
                    "a String code-unit index is Lace Int",
                );
                assert_eq!(
                    result_type,
                    RuntimeType::core_byte(),
                    "a String code-unit observation produces Core.Byte",
                );
                if let crate::LIRStringBoundsEvidence::KnownInBounds { index: known_index } =
                    bounds_evidence
                {
                    let Some(GenericLIRInstructionKind::StringLiteral(value)) = self
                        .defining_instruction(*operand)
                        .map(GenericLIRInstruction::kind)
                    else {
                        panic!("known String bounds require a direct static String operand")
                    };
                    let Some(GenericLIRInstructionKind::IntegerConstant(value_index)) = self
                        .defining_instruction(*index)
                        .map(GenericLIRInstruction::kind)
                    else {
                        panic!("known String bounds require a direct integer-constant index")
                    };
                    assert_eq!(
                        usize::try_from(*value_index).ok(),
                        Some(*known_index),
                        "known String evidence matches the evaluated index constant",
                    );
                    assert!(
                        *known_index < value.utf8_code_unit_count(),
                        "known String evidence proves the exact index is in range",
                    );
                }
            }
            GenericLIRInstructionKind::ConstructTuple { elements } => {
                self.validate_tuple_construction(instruction.result_type(), elements, use_location)
            }
            GenericLIRInstructionKind::ConstructArray { elements } => {
                self.validate_array_construction(instruction.result_type(), elements, use_location)
            }
            GenericLIRInstructionKind::RepeatArray { element, count } => self
                .validate_repeated_array_construction(
                    instruction.result_type(),
                    *element,
                    *count,
                    use_location,
                ),
            GenericLIRInstructionKind::ArrayCount {
                array_type,
                evaluated_base,
            } => self.validate_array_count(
                instruction.result_type(),
                *array_type,
                *evaluated_base,
                use_location,
            ),
            GenericLIRInstructionKind::CheckArrayIndex {
                index,
                index_span,
                array_type,
                normalized_index,
                bounds_evidence,
            } => self.validate_array_index_check(
                instruction.source_span(),
                instruction.result_type(),
                *index,
                *index_span,
                *array_type,
                *normalized_index,
                *bounds_evidence,
                use_location,
            ),
            GenericLIRInstructionKind::CheckForeignByteRegionBounds { .. } => {
                self.validate_foreign_byte_region_check(instruction, use_location)
            }
            GenericLIRInstructionKind::SelectArrayElement {
                base,
                checked_index,
                array_type,
            } => self.validate_array_element_selection(
                instruction.result_type(),
                *base,
                *checked_index,
                *array_type,
                use_location,
            ),
            GenericLIRInstructionKind::UpdateArrayElements {
                array_type,
                base,
                updates,
            } => self.validate_array_element_updates(
                instruction.result_type(),
                *array_type,
                *base,
                updates,
                use_location,
            ),
            GenericLIRInstructionKind::ProjectTupleElement { base, ordinal } => self
                .validate_tuple_element_projection(
                    instruction.result_type(),
                    *base,
                    *ordinal,
                    use_location,
                ),
            GenericLIRInstructionKind::UpdateTupleElement {
                base,
                ordinal,
                value,
            } => self.validate_tuple_element_update(
                instruction.result_type(),
                *base,
                *ordinal,
                *value,
                use_location,
            ),
            GenericLIRInstructionKind::ConstructStruct {
                structure,
                initializers,
            } => self.validate_struct_construction(
                instruction.result_type(),
                *structure,
                initializers,
                use_location,
            ),
            GenericLIRInstructionKind::ConstructEnumCase { case, initializers } => self
                .validate_enum_case_construction(
                    instruction.result_type(),
                    *case,
                    initializers,
                    use_location,
                ),
            GenericLIRInstructionKind::ProjectField { base, field } => self
                .validate_field_projection(instruction.result_type(), *base, *field, use_location),
            GenericLIRInstructionKind::UpdateField { base, field, value } => self
                .validate_field_update(
                    instruction.result_type(),
                    *base,
                    *field,
                    *value,
                    use_location,
                ),
            GenericLIRInstructionKind::MaterializeCompileTimeTerm { term } => {
                let materialized_type = self.materialized_term_runtime_type(*term);
                self.assert_same_type(
                    instruction.result_type(),
                    materialized_type,
                    "a materialization result has the compile-time term's runtime type",
                );
            }
            GenericLIRInstructionKind::Call {
                callable,
                arguments,
                authorization,
            } => self.validate_call(
                instruction.result_type(),
                *callable,
                arguments,
                *authorization,
                use_location,
            ),
            GenericLIRInstructionKind::ForeignCall {
                callable,
                arguments,
                authorization,
            } => self.validate_foreign_call(
                instruction.result_type(),
                *callable,
                arguments,
                *authorization,
                use_location,
            ),
        }
    }

    /// Proves complete ordered initialization against one structural tuple type.
    ///
    /// The result type is the sole shape authority: each operand corresponds to
    /// the child at the same ordinal. Availability checks simultaneously prove
    /// that lowering evaluated every child before publishing construction.
    fn validate_tuple_construction(
        &self,
        result_type: GenericLIRType,
        elements: &[GenericLIRValueID],
        use_location: ValueUseLocation,
    ) {
        let RuntimeType(TermShape::TupleType {
            elements: element_types,
        }) = self.type_shape(result_type)
        else {
            panic!("a tuple construction result has a structural tuple type")
        };
        assert_eq!(
            elements.len(),
            element_types.len(),
            "a tuple construction supplies one value per structural element type",
        );
        for (element, expected_type) in elements.iter().zip(element_types) {
            let actual_type = self.require_available_value(*element, use_location);
            assert_eq!(
                self.type_shape(actual_type).0,
                expected_type,
                "a tuple construction element has its ordinal's exact structural type",
            );
        }
    }

    /// Proves exact cardinality and homogeneous element initialization.
    fn validate_array_construction(
        &self,
        result_type: GenericLIRType,
        elements: &[GenericLIRValueID],
        use_location: ValueUseLocation,
    ) {
        let RuntimeType(TermShape::ArrayType {
            count,
            element: element_type,
        }) = self.type_shape(result_type)
        else {
            panic!("an Array construction result has a structural Array type")
        };
        let TermShape::Concrete(ConcreteShape::SignedInteger { value: count, .. }) = *count else {
            panic!("a source Array construction has one concrete cardinality")
        };
        assert_eq!(
            usize::try_from(count).ok(),
            Some(elements.len()),
            "an Array construction supplies exactly its structural count",
        );
        for element in elements {
            let actual_type = self.require_available_value(*element, use_location);
            assert_eq!(
                self.type_shape(actual_type).0,
                *element_type,
                "every Array construction element has the exact structural element type",
            );
        }
    }

    /// Proves one evaluated element and an exact retained structural count.
    fn validate_repeated_array_construction(
        &self,
        result_type: GenericLIRType,
        element: GenericLIRValueID,
        count: GenericLIRCompileTimeTermID,
        use_location: ValueUseLocation,
    ) {
        let result = self
            .program
            .term(result_type.term())
            .expect("a repeated Array result type belongs to its program");
        let GenericLIRCompileTimeTermKind::ArrayType {
            count: result_count,
            element: result_element,
            ..
        } = result.kind()
        else {
            panic!("a repeated Array construction result has a structural Array type")
        };
        assert_eq!(
            *result_count, count,
            "a repeated Array operation retains its structural count term",
        );
        assert_eq!(
            self.type_shape(self.compile_time_term_type(
                count,
                "a repeated count belongs to its program",
                "a repeated count has an ordinary classifier",
            )),
            RuntimeType::builtin(GenericLIRBuiltinType::Int),
            "a repeated Array count has canonical Lace Int type",
        );
        self.assert_same_type(
            self.require_available_value(element, use_location),
            *result_element,
            "a repeated Array operand has its structural element type",
        );
    }

    /// Proves type-derived count and optional value-base provenance.
    fn validate_array_count(
        &self,
        result_type: GenericLIRType,
        array_type: GenericLIRType,
        evaluated_base: Option<GenericLIRValueID>,
        use_location: ValueUseLocation,
    ) {
        assert_eq!(
            self.type_shape(result_type),
            RuntimeType::builtin(GenericLIRBuiltinType::Int),
            "an Array count has the canonical Lace Int result type",
        );
        assert!(
            matches!(self.type_shape(array_type).0, TermShape::ArrayType { .. }),
            "an Array count retains one structural Array type",
        );
        if let Some(base) = evaluated_base {
            let base_type = self.require_available_value(base, use_location);
            self.assert_same_type(
                base_type,
                array_type,
                "an evaluated Array count base has its retained structural type",
            );
        }
    }

    /// Proves one Array index guard and its retained bounds evidence.
    ///
    /// The exact Array descriptor is authoritative for the count. The optional
    /// normalized index remains a compile-time fact, so it is validated
    /// independently rather than reconstructed from runtime SSA. Evidence
    /// coherence then prevents later phases from dropping a required guard.
    ///
    #[allow(clippy::too_many_arguments)]
    fn validate_array_index_check(
        &self,
        check_span: Option<lace_source::Span>,
        result_type: GenericLIRType,
        index: GenericLIRValueID,
        index_span: lace_source::Span,
        array_type: GenericLIRType,
        normalized_index: Option<GenericLIRCompileTimeTermID>,
        bounds_evidence: GenericLIRArrayBoundsEvidence,
        use_location: ValueUseLocation,
    ) {
        assert_eq!(
            check_span,
            Some(index_span),
            "an Array index check retains its exact index source range",
        );

        let RuntimeType(TermShape::ArrayType { count, .. }) = self.type_shape(array_type) else {
            panic!("an Array index check retains one structural Array type")
        };

        let index_type = self.require_available_value(index, use_location);
        assert_eq!(
            self.type_shape(index_type),
            RuntimeType::builtin(GenericLIRBuiltinType::Int),
            "an Array index check operand has canonical Lace Int type",
        );
        assert_eq!(
            self.type_shape(result_type),
            RuntimeType::builtin(GenericLIRBuiltinType::Int),
            "an Array index check result has canonical Lace Int type",
        );

        let normalized_index = normalized_index.map(|normalized_index| {
            let normalized_type = self.compile_time_term_type(
                normalized_index,
                "a normalized Array index belongs to its generic LIR program",
                "a normalized Array index has an ordinary classifier",
            );
            assert_eq!(
                self.type_shape(normalized_type),
                RuntimeType::builtin(GenericLIRBuiltinType::Int),
                "a normalized Array index has canonical Lace Int type",
            );
            TermInstantiator::new(self.program, &SubstitutionMap::default())
                .instantiate(normalized_index)
        });
        let concrete_count = signed_integer_term_value(&count);
        let concrete_index = normalized_index
            .as_ref()
            .and_then(signed_integer_term_value);

        match bounds_evidence {
            GenericLIRArrayBoundsEvidence::KnownInBounds => {
                let count =
                    concrete_count.expect("known Array bounds retain one concrete cardinality");
                let index = concrete_index
                    .expect("known Array bounds retain one concrete normalized index");
                assert!(
                    0 <= index && index < count,
                    "known Array bounds prove the normalized index is in range",
                );
            }
            GenericLIRArrayBoundsEvidence::RuntimeGuardRequired => {
                assert!(
                    concrete_count.is_some_and(|count| count > 0),
                    "a runtime Array guard retains one positive concrete cardinality",
                );
                assert!(
                    normalized_index.is_none(),
                    "a runtime Array guard has no normalized source index",
                );
            }
            GenericLIRArrayBoundsEvidence::DeferredToSpecialization => {
                let count_is_rigid = concrete_count.is_none();
                let index_is_rigid = normalized_index
                    .as_ref()
                    .is_some_and(|index| signed_integer_term_value(index).is_none());
                assert!(
                    count_is_rigid || index_is_rigid,
                    "deferred Array bounds retain a rigid count or normalized index",
                );
            }
        }
    }

    /// Proves one source-ordered complete byte-region bounds obligation.
    fn validate_foreign_byte_region_check(
        &self,
        instruction: &GenericLIRInstruction,
        use_location: ValueUseLocation,
    ) {
        let GenericLIRInstructionKind::CheckForeignByteRegionBounds {
            source,
            start,
            count,
            bounds_evidence,
        } = instruction.kind()
        else {
            unreachable!("the byte-region validator receives its dedicated instruction")
        };
        self.assert_same_type(
            self.require_available_value(source.value(), use_location),
            source.source_type(),
            "a foreign byte-region check consumes its exact source value",
        );
        let (available, can_defer_to_specialization) = match *source {
            crate::GenericLIRForeignByteRegionSource::ReadOnlyArray { array_type, .. }
            | crate::GenericLIRForeignByteRegionSource::MutableArray { array_type, .. } => {
                let RuntimeType(TermShape::ArrayType {
                    count: array_count,
                    element,
                }) = self.type_shape(array_type)
                else {
                    panic!("an Array region source retains one structural Array")
                };
                assert_eq!(
                    *element,
                    TermShape::Concrete(ConcreteShape::CoreScalarType(
                        crate::GenericLIRCoreScalar::Byte,
                    )),
                    "a foreign Array region selects Core.Byte elements",
                );
                (signed_integer_term_value(&array_count), true)
            }
            crate::GenericLIRForeignByteRegionSource::ReadOnlyString { string_type, value } => {
                assert_eq!(
                    self.type_shape(string_type),
                    RuntimeType::core_string(),
                    "a String region source retains authenticated Core.String",
                );
                let literal_count = self.defining_instruction(value).and_then(|instruction| {
                    match instruction.kind() {
                        GenericLIRInstructionKind::StringLiteral(value) => {
                            i128::try_from(value.utf8_code_unit_count()).ok()
                        }
                        _ => None,
                    }
                });
                (literal_count, false)
            }
        };
        for operand in [start, count] {
            assert_eq!(
                self.type_shape(self.require_available_value(*operand, use_location)),
                RuntimeType::builtin(GenericLIRBuiltinType::Int),
                "foreign byte-region bounds use canonical Lace Int",
            );
        }
        assert_eq!(
            self.type_shape(instruction.result_type()),
            RuntimeType::builtin(GenericLIRBuiltinType::Unit),
            "a region bounds check produces only opaque Unit evidence",
        );
        let literal_value = |operand| {
            self.defining_instruction(operand)
                .and_then(|instruction| match instruction.kind() {
                    GenericLIRInstructionKind::IntegerConstant(value) => Some(*value),
                    _ => None,
                })
        };
        let literal_start = literal_value(*start);
        let literal_count = literal_value(*count);
        match bounds_evidence {
            crate::GenericLIRForeignByteRegionBoundsEvidence::KnownInBounds { start, count } => {
                let available =
                    available.expect("known region bounds retain a concrete source count");
                assert_eq!(
                    (Some(*start), Some(*count)),
                    (literal_start, literal_count),
                    "known region evidence matches its literal operands",
                );
                assert!(
                    *start >= 0
                        && *count >= 0
                        && *start <= available
                        && *count <= available - *start,
                    "known region bounds are within the complete source",
                );
            }
            crate::GenericLIRForeignByteRegionBoundsEvidence::RuntimeGuardRequired => {
                assert!(
                    literal_start.is_none_or(|start| start >= 0),
                    "a runtime-guarded literal region start is nonnegative",
                );
                assert!(
                    literal_count.is_none_or(|count| count >= 0),
                    "a runtime-guarded literal region count is nonnegative",
                );
                if let Some(available) = available {
                    assert!(
                        literal_start.is_none() || literal_count.is_none(),
                        "two literal region bounds under a concrete source count have a static judgment",
                    );
                    assert!(
                        literal_start.is_none_or(|start| start <= available),
                        "a literal region start is independently within the concrete source",
                    );
                    assert!(
                        literal_count.is_none_or(|count| count <= available),
                        "a literal region count is independently within the concrete source",
                    );
                }
            }
            crate::GenericLIRForeignByteRegionBoundsEvidence::DeferredToSpecialization {
                start,
                count,
            } => {
                assert!(
                    available.is_none() && can_defer_to_specialization,
                    "deferred region bounds retain a rigid Array count",
                );
                assert_eq!(
                    (*start, *count),
                    (literal_start, literal_count),
                    "deferred region evidence exactly retains each literal operand",
                );
                assert!(
                    start.is_none_or(|value| value >= 0) && count.is_none_or(|value| value >= 0),
                    "deferred region evidence retains only nonnegative literal bounds",
                );
            }
        }
    }

    /// Validates the dedicated non-first-class region-bearing call form.
    fn validate_foreign_call(
        &self,
        result_type: GenericLIRType,
        callable: GenericLIRCallableReference,
        arguments: &[crate::GenericLIRForeignCallArgument],
        authorization: crate::LIRCallAuthorization,
        use_location: ValueUseLocation,
    ) {
        let GenericLIRCallableReference::ForeignFunction(foreign) = callable else {
            panic!("ForeignCall targets one exact foreign declaration")
        };
        let declaration = self
            .program
            .foreign_function_declaration(foreign)
            .expect("ForeignCall target belongs to its generic LIR program");
        assert!(
            arguments.iter().any(|argument| {
                matches!(
                    argument,
                    crate::GenericLIRForeignCallArgument::ByteRegion(_)
                )
            }),
            "the dedicated ForeignCall form contains at least one byte region",
        );
        assert_eq!(arguments.len(), declaration.signature().parameters().len());
        assert_eq!(
            authorization.is_explicit(),
            declaration
                .signature()
                .effects()
                .requires_unsafe_authorization(),
        );
        let mut mutable_arrays = Vec::new();
        for (argument, parameter) in arguments.iter().zip(declaration.signature().parameters()) {
            match (argument, parameter.type_()) {
                (
                    crate::GenericLIRForeignCallArgument::Value(value),
                    crate::GenericLIRForeignParameterType::Value(expected),
                ) => self.assert_same_type(
                    self.require_available_value(*value, use_location),
                    expected,
                    "a foreign value operand matches its logical parameter",
                ),
                (
                    crate::GenericLIRForeignCallArgument::ByteRegion(region),
                    crate::GenericLIRForeignParameterType::ByteRegion(kind),
                ) => {
                    assert_eq!(region.kind(), kind);
                    self.assert_same_type(
                        self.require_available_value(region.source().value(), use_location),
                        region.source().source_type(),
                        "a region source has its retained ordinary type",
                    );
                    for bound in [region.start(), region.count()] {
                        assert_eq!(
                            self.type_shape(self.require_available_value(bound, use_location)),
                            RuntimeType::builtin(GenericLIRBuiltinType::Int),
                        );
                    }
                    assert_eq!(
                        self.type_shape(
                            self.require_available_value(region.bounds_check(), use_location)
                        ),
                        RuntimeType::builtin(GenericLIRBuiltinType::Unit),
                    );
                    let check = self
                        .defining_instruction(region.bounds_check())
                        .expect("a region operand retains one defining bounds check");
                    let GenericLIRInstructionKind::CheckForeignByteRegionBounds {
                        source,
                        start,
                        count,
                        ..
                    } = check.kind()
                    else {
                        panic!("a region evidence value is defined by its bounds check")
                    };
                    assert_eq!(
                        (*source, *start, *count),
                        (region.source(), region.start(), region.count(),),
                        "a region operand consumes its exact dominating bounds proof",
                    );
                    if kind.is_mutable() {
                        mutable_arrays.push(
                            region
                                .source()
                                .array_type()
                                .expect("only a mutable Array can back a mutable region"),
                        );
                    }
                }
                _ => panic!("foreign region/value operands match declaration categories"),
            }
        }
        let RuntimeType(TermShape::TupleType { elements }) = self.type_shape(result_type) else {
            panic!("a region-bearing call returns its hidden outcome tuple")
        };
        assert_eq!(elements.len(), mutable_arrays.len() + 1);
        assert_eq!(
            elements[0],
            self.type_shape(declaration.signature().result_type()).0,
            "a ForeignCall outcome starts with the logical result",
        );
        for (element, array) in elements.iter().skip(1).zip(mutable_arrays) {
            assert_eq!(
                element,
                &self.type_shape(array).0,
                "each mutable region contributes one normal-return Array reload",
            );
        }
    }

    /// Proves every region check is consumed once by the dedicated call form.
    ///
    /// The evidence result is not a general Unit value. It exists only as a
    /// direct identity edge from one check to one same-source region operand;
    /// duplication would let one runtime guard authorize multiple native
    /// accesses, while omission would leave dead capability machinery that
    /// later rewrites could accidentally revive.
    fn validate_foreign_byte_region_evidence_consumption(&self) {
        let checks = self
            .function
            .blocks()
            .iter()
            .flat_map(GenericLIRBlock::instructions)
            .filter_map(|instruction| {
                matches!(
                    instruction.kind(),
                    GenericLIRInstructionKind::CheckForeignByteRegionBounds { .. }
                )
                .then_some(instruction.result())
            })
            .collect::<Vec<_>>();
        let consumers = self
            .function
            .blocks()
            .iter()
            .flat_map(GenericLIRBlock::instructions)
            .flat_map(|instruction| match instruction.kind() {
                GenericLIRInstructionKind::ForeignCall { arguments, .. } => arguments
                    .iter()
                    .filter_map(|argument| match argument {
                        crate::GenericLIRForeignCallArgument::Value(_) => None,
                        crate::GenericLIRForeignCallArgument::ByteRegion(region) => {
                            Some(region.bounds_check())
                        }
                    })
                    .collect::<Vec<_>>(),
                _ => Vec::new(),
            })
            .collect::<Vec<_>>();
        for check in &checks {
            assert_eq!(
                consumers
                    .iter()
                    .filter(|consumer| *consumer == check)
                    .count(),
                1,
                "one region bounds check authorizes exactly one direct region operand",
            );
        }
        assert_eq!(
            checks.len(),
            consumers.len(),
            "every direct region operand consumes one unique bounds check",
        );
    }

    /// Proves one pure selection through a same-Array checked index.
    fn validate_array_element_selection(
        &self,
        result_type: GenericLIRType,
        base: GenericLIRValueID,
        checked_index: GenericLIRValueID,
        array_type: GenericLIRType,
        use_location: ValueUseLocation,
    ) {
        let RuntimeType(TermShape::ArrayType { element, .. }) = self.type_shape(array_type) else {
            panic!("an Array element selection retains one structural Array type")
        };
        let base_type = self.require_available_value(base, use_location);
        self.assert_same_type(
            base_type,
            array_type,
            "an Array element selection base has its retained structural type",
        );
        self.require_same_array_checked_index(checked_index, array_type, use_location);
        assert_eq!(
            self.type_shape(result_type).0,
            *element,
            "an Array element selection result has the structural element type",
        );
    }

    /// Proves a functional Array reconstruction and every typed replacement.
    ///
    /// A batch represents simultaneous writeback to one root. One dynamic
    /// checked index is sufficient for ordinary assignment. Multiple updates
    /// need concrete, pairwise-distinct indices so their element places are
    /// proven disjoint before any backend sees the operation.
    fn validate_array_element_updates(
        &self,
        result_type: GenericLIRType,
        array_type: GenericLIRType,
        base: GenericLIRValueID,
        updates: &[GenericLIRArrayElementUpdate],
        use_location: ValueUseLocation,
    ) {
        let RuntimeType(TermShape::ArrayType { element, .. }) = self.type_shape(array_type) else {
            panic!("an Array element update retains one structural Array type")
        };
        assert!(
            !updates.is_empty(),
            "an Array element update contains at least one replacement",
        );
        let base_type = self.require_available_value(base, use_location);
        self.assert_same_type(
            base_type,
            array_type,
            "an Array element update base has its retained structural type",
        );
        self.assert_same_type(
            result_type,
            array_type,
            "an Array element update result preserves its base's structural type",
        );

        let mut known_indices = HashSet::new();
        for update in updates {
            let index = self.require_same_array_checked_index(
                update.checked_index(),
                array_type,
                use_location,
            );
            let value_type = self.require_available_value(update.value(), use_location);
            assert_eq!(
                self.type_shape(value_type).0,
                *element,
                "an Array element update replacement has the structural element type",
            );
            if updates.len() > 1 {
                let index = index
                    .expect("a batched Array element update uses only compile-time-known indices");
                assert!(
                    known_indices.insert(index),
                    "a batched Array element update contains pairwise-distinct indices",
                );
            }
        }
    }

    /// Resolves one checked-index SSA definition and proves same-Array provenance.
    fn require_same_array_checked_index(
        &self,
        checked_index: GenericLIRValueID,
        array_type: GenericLIRType,
        use_location: ValueUseLocation,
    ) -> Option<i128> {
        assert_eq!(
            self.type_shape(self.require_available_value(checked_index, use_location)),
            RuntimeType::builtin(GenericLIRBuiltinType::Int),
            "a checked Array index has canonical Lace Int type",
        );
        let instruction = self
            .defining_instruction(checked_index)
            .expect("an Array element operation index is produced by an instruction");
        let GenericLIRInstructionKind::CheckArrayIndex {
            array_type: checked_array_type,
            normalized_index,
            ..
        } = instruction.kind()
        else {
            panic!("an Array element operation index is produced by CheckArrayIndex")
        };
        self.assert_same_type(
            *checked_array_type,
            array_type,
            "an Array element operation uses a same-Array checked index",
        );
        normalized_index.and_then(|index| {
            let shape =
                TermInstantiator::new(self.program, &SubstitutionMap::default()).instantiate(index);
            signed_integer_term_value(&shape)
        })
    }

    /// Proves an in-range ordinal and its exact structural result type.
    fn validate_tuple_element_projection(
        &self,
        result_type: GenericLIRType,
        base: GenericLIRValueID,
        ordinal: usize,
        use_location: ValueUseLocation,
    ) {
        let base_type = self.require_available_value(base, use_location);
        let RuntimeType(TermShape::TupleType { elements }) = self.type_shape(base_type) else {
            panic!("a tuple-element projection base has a structural tuple type")
        };
        let expected_type = elements
            .get(ordinal)
            .expect("a tuple-element projection ordinal is in range");
        assert_eq!(
            &self.type_shape(result_type).0,
            expected_type,
            "a tuple-element projection result has its selected element type",
        );
    }

    /// Proves one functional replacement against a structural tuple element.
    fn validate_tuple_element_update(
        &self,
        result_type: GenericLIRType,
        base: GenericLIRValueID,
        ordinal: usize,
        value: GenericLIRValueID,
        use_location: ValueUseLocation,
    ) {
        let base_type = self.require_available_value(base, use_location);
        let RuntimeType(TermShape::TupleType { elements }) = self.type_shape(base_type) else {
            panic!("a tuple-element update base has a structural tuple type")
        };
        let expected_type = elements
            .get(ordinal)
            .expect("a tuple-element update ordinal is in range");
        let replacement_type = self.require_available_value(value, use_location);
        assert_eq!(
            &self.type_shape(replacement_type).0,
            expected_type,
            "a tuple-element update replacement has its selected element type",
        );
        self.assert_same_type(
            result_type,
            base_type,
            "a tuple-element update result preserves its base's structural type",
        );
    }

    /// Proves complete, ordered, and well-typed nominal initialization.
    ///
    /// The operation redundantly carries its nominal identity, initializer
    /// field identities, and result type. Joining all three facts against the
    /// published definition detects omissions, reordering, and same-shaped
    /// foreign fields rather than trusting vector position or structural type
    /// equality alone. Operand validation also proves source-order definitions
    /// are available before the aggregate value comes into existence.
    ///
    fn validate_struct_construction(
        &self,
        result_type: GenericLIRType,
        structure: GenericLIRStructID,
        initializers: &[GenericLIRStructFieldInitializer],
        use_location: ValueUseLocation,
    ) {
        let definition = self
            .program
            .struct_definition(structure)
            .expect("a constructed struct belongs to its generic LIR program");
        let substitutions = self.struct_application_substitutions(definition, result_type);
        assert_eq!(
            self.type_shape(result_type),
            self.type_shape_under(definition.type_(), &substitutions),
            "a struct construction result instantiates its exact nominal template",
        );
        assert_eq!(
            initializers.len(),
            definition.fields().len(),
            "a struct construction initializes every stored field exactly once",
        );
        for (initializer, field) in initializers.iter().zip(definition.fields()) {
            assert_eq!(
                initializer.field(),
                field.id(),
                "a struct construction preserves exact field identity and declaration order",
            );
            let value_type = self.require_available_value(initializer.value(), use_location);
            assert_eq!(
                self.type_shape(value_type),
                self.type_shape_under(field.declared_type(), &substitutions),
                "a struct initializer value has its instantiated stored-field type",
            );
        }
    }

    /// Proves one available case and its complete ordered payload construction.
    ///
    /// Case identity, payload-slot identities, vector order, result type, and
    /// operand types are independently retained facts. Joining them against the
    /// published definition prevents an unavailable case or an equal-shaped
    /// foreign payload from crossing the generic-LIR publication seal.
    fn validate_enum_case_construction(
        &self,
        result_type: GenericLIRType,
        case: crate::GenericLIREnumCaseID,
        initializers: &[crate::GenericLIREnumPayloadInitializer],
        use_location: ValueUseLocation,
    ) {
        let definition = self
            .program
            .enum_definition(case.enumeration())
            .expect("a constructed enum belongs to its generic LIR program");
        let stored_case = definition
            .case(case)
            .expect("an enum construction retains exact owner-qualified case identity");
        let substitutions = self.enum_application_substitutions(definition, result_type);
        assert!(
            self.enum_case_may_be_inhabited(result_type, case),
            "an enum construction selects a case possible for its exact application",
        );
        assert_eq!(
            self.type_shape(result_type),
            self.type_shape_under(definition.type_(), &substitutions),
            "an enum construction result instantiates its case owner's exact nominal template",
        );
        assert_eq!(
            initializers.len(),
            stored_case.payload().len(),
            "an enum construction initializes every payload slot exactly once",
        );
        for (initializer, slot) in initializers.iter().zip(stored_case.payload()) {
            assert_eq!(
                initializer.slot(),
                slot.id(),
                "an enum construction preserves exact slot identity and declaration order",
            );
            let value_type = self.require_available_value(initializer.value(), use_location);
            assert_eq!(
                self.type_shape(value_type),
                self.type_shape_under(slot.declared_type(), &substitutions),
                "an enum payload initializer has its instantiated slot type",
            );
        }
    }

    /// Proves nominal ownership, exact field identity, and operand availability.
    ///
    /// A field identity already carries its nominal owner, so the operation has
    /// no redundant structure operand. Publication instead joins that owner to
    /// the base value's exact nominal type and the selected field's declared
    /// result type. Equal-shaped foreign structs therefore remain unrelated.
    fn validate_field_projection(
        &self,
        result_type: GenericLIRType,
        base: GenericLIRValueID,
        field: crate::GenericLIRFieldID,
        use_location: ValueUseLocation,
    ) {
        let definition = self
            .program
            .struct_definition(field.structure())
            .expect("a projected field's nominal owner belongs to its generic LIR program");
        let stored = definition
            .field(field)
            .expect("a projection retains exact field identity and a valid owner-local ordinal");
        let base_type = self.require_available_value(base, use_location);
        let substitutions = self.struct_application_substitutions(definition, base_type);
        assert_eq!(
            self.type_shape(base_type),
            self.type_shape_under(definition.type_(), &substitutions),
            "a field projection base instantiates its field owner's nominal template",
        );
        assert_eq!(
            self.type_shape(result_type),
            self.type_shape_under(stored.declared_type(), &substitutions),
            "a field projection result has its instantiated stored-field type",
        );
    }

    /// Proves one functional aggregate replacement against its nominal field.
    ///
    /// Generic LIR does not encode a path-level write or mutate its base. Each
    /// update instead produces one complete aggregate value, so nested source
    /// assignment becomes a chain whose inner result is the replacement value
    /// of the next outer update. Exact result and operand types make every link
    /// in that bottom-up chain independently checkable.
    fn validate_field_update(
        &self,
        result_type: GenericLIRType,
        base: GenericLIRValueID,
        field: crate::GenericLIRFieldID,
        value: GenericLIRValueID,
        use_location: ValueUseLocation,
    ) {
        let definition = self
            .program
            .struct_definition(field.structure())
            .expect("an updated field's nominal owner belongs to its generic LIR program");
        let stored = definition
            .field(field)
            .expect("an update retains exact field identity and a valid owner-local ordinal");
        assert!(
            stored.mutability().permits_replacement(),
            "a field update replaces only a field declared with `var`"
        );

        let base_type = self.require_available_value(base, use_location);
        let substitutions = self.struct_application_substitutions(definition, base_type);
        assert_eq!(
            self.type_shape(base_type),
            self.type_shape_under(definition.type_(), &substitutions),
            "a field update base instantiates its field owner's nominal template",
        );
        let replacement_type = self.require_available_value(value, use_location);
        assert_eq!(
            self.type_shape(replacement_type),
            self.type_shape_under(stored.declared_type(), &substitutions),
            "a field update replacement has the instantiated stored-field type",
        );
        assert_eq!(
            self.type_shape(result_type),
            self.type_shape_under(definition.type_(), &substitutions),
            "a field update result preserves the exact applied nominal type",
        );
    }

    /// Reconstructs one template's binder map from an exact applied nominal type.
    ///
    /// Aggregate instructions retain source-owned struct and field identities,
    /// but their SSA types name a particular nominal application. A direct
    /// definition needs no substitutions. A generic definition instead applies
    /// its enclosing Generic layer to one argument per binder; those arguments
    /// may themselves retain binders from an enclosing function. Expanding only
    /// the struct telescope therefore yields the parametric operation contract
    /// without requiring a closed monomorphic context.
    fn struct_application_substitutions(
        &self,
        definition: &crate::GenericLIRStructDefinition,
        applied_type: GenericLIRType,
    ) -> SubstitutionMap {
        let declaration = self
            .program
            .declaration(definition.declaration())
            .expect("an aggregate definition's declaration belongs to its program");
        let Some(outer_id) = declaration.outer_content() else {
            return SubstitutionMap::default();
        };
        let outer = self
            .program
            .declaration(outer_id)
            .expect("a generic aggregate's enclosing declaration belongs to its program");
        let GenericLIRDeclarationKind::Generic(generic_id) = outer.kind() else {
            panic!("a generic aggregate definition is enclosed by a Generic layer")
        };
        let generic = self
            .program
            .generic(generic_id)
            .expect("a generic aggregate's telescope belongs to its program");
        assert_eq!(
            generic.inner_declaration(),
            definition.declaration(),
            "a generic aggregate telescope wraps its exact Struct layer",
        );

        let term = self
            .program
            .term(applied_type.term())
            .expect("an aggregate operation's applied type belongs to its program");
        let GenericLIRCompileTimeTermKind::Specialization {
            declaration,
            arguments,
        } = term.kind()
        else {
            panic!("a generic aggregate operation retains an applied nominal type")
        };
        assert_eq!(
            declaration.declaration(),
            outer.id(),
            "a generic aggregate operation applies its source template",
        );
        assert_eq!(
            arguments.len(),
            generic.binders().len(),
            "a generic aggregate application supplies every template binder",
        );

        let mut substitutions =
            SubstitutionMap::from_environment(self.program, declaration.environment());
        substitutions.frame_generics.push(generic.id());
        for (binder, argument) in generic.binders().iter().zip(arguments) {
            assert!(
                substitutions.arguments.insert(*binder, *argument).is_none(),
                "a generic aggregate application binds each template parameter once",
            );
        }
        substitutions
    }

    /// Reconstructs one enum template's binder map from an exact applied type.
    ///
    /// Cases and payload slots keep their source-template identities in every
    /// application. The SSA type is therefore the authority that turns a rigid
    /// slot type into the concrete or still-parametric type required at one
    /// construction or switch occurrence. Direct enums contribute an empty
    /// map; generic enums must apply their exact one enclosing telescope.
    fn enum_application_substitutions(
        &self,
        definition: &crate::GenericLIREnumDefinition,
        applied_type: GenericLIRType,
    ) -> SubstitutionMap {
        let declaration = self
            .program
            .declaration(definition.declaration())
            .expect("an enum definition's declaration belongs to its program");
        let Some(outer_id) = declaration.outer_content() else {
            assert_eq!(
                self.type_shape(applied_type),
                RuntimeType(TermShape::Concrete(ConcreteShape::NominalEnumType(
                    definition.id(),
                ))),
                "a direct enum occurrence retains its exact nominal type",
            );
            return SubstitutionMap::default();
        };

        struct_definitions::assert_applied_nominal_type(
            self.program,
            applied_type,
            struct_definitions::NominalTemplateSource::Enum(definition.id()),
        );
        let outer = self
            .program
            .declaration(outer_id)
            .expect("a generic enum's enclosing declaration belongs to its program");
        let GenericLIRDeclarationKind::Generic(generic_id) = outer.kind() else {
            panic!("a generic enum definition is enclosed by a Generic layer")
        };
        let generic = self
            .program
            .generic(generic_id)
            .expect("a generic enum's telescope belongs to its program");
        assert_eq!(
            generic.inner_declaration(),
            definition.declaration(),
            "a generic enum telescope wraps its exact Enum layer",
        );

        let term = self
            .program
            .term(applied_type.term())
            .expect("an enum occurrence's applied type belongs to its program");
        let GenericLIRCompileTimeTermKind::Specialization {
            declaration,
            arguments,
        } = term.kind()
        else {
            panic!("a generic enum occurrence retains an applied nominal type")
        };
        assert_eq!(
            declaration.declaration(),
            outer.id(),
            "a generic enum occurrence applies its source template",
        );
        assert_eq!(
            arguments.len(),
            generic.binders().len(),
            "a generic enum application supplies every template binder",
        );

        let mut substitutions =
            SubstitutionMap::from_environment(self.program, declaration.environment());
        substitutions.frame_generics.push(generic.id());
        for (binder, argument) in generic.binders().iter().zip(arguments) {
            assert!(
                substitutions.arguments.insert(*binder, *argument).is_none(),
                "a generic enum application binds each template parameter once",
            );
        }
        substitutions
    }

    /// Reports whether one source case can occur in one exact enum application.
    ///
    /// The source template's runtime inventory is only an upper bound for a
    /// generic enum. Recomputing the finite-value equation from the exact SSA
    /// type prevents construction and control flow from silently treating that
    /// upper bound as application-final.
    fn enum_case_may_be_inhabited(
        &self,
        applied_type: GenericLIRType,
        case: crate::GenericLIREnumCaseID,
    ) -> bool {
        let shape = self.type_shape(applied_type).0;
        GenericLIRInhabitationAnalysis::new(self.program).enum_case_may_be_inhabited(&shape, case)
    }

    /// Returns possible cases for one exact enum application in source order.
    fn runtime_possible_enum_cases(
        &self,
        applied_type: GenericLIRType,
    ) -> Vec<crate::GenericLIREnumCaseID> {
        let shape = self.type_shape(applied_type).0;
        let analysis = GenericLIRInhabitationAnalysis::new(self.program);
        let definition = analysis
            .enum_definition_for_shape(&shape)
            .expect("a logical enum control-flow operand has a nominal enum type");
        definition
            .cases()
            .iter()
            .filter(|case| analysis.enum_case_may_be_inhabited(&shape, case.id()))
            .map(crate::GenericLIREnumCase::id)
            .collect()
    }

    fn validate_call(
        &self,
        result_type: GenericLIRType,
        callable: GenericLIRCallableReference,
        arguments: &[GenericLIRValueID],
        authorization: LIRCallAuthorization,
        use_location: ValueUseLocation,
    ) {
        match callable {
            GenericLIRCallableReference::Function(reference) => self.validate_function_call(
                result_type,
                reference,
                arguments,
                authorization,
                use_location,
            ),
            GenericLIRCallableReference::KernelIntrinsic(intrinsic) => {
                assert_eq!(
                    authorization,
                    LIRCallAuthorization::Unmarked,
                    "a safe generic LIR kernel call has no redundant unsafe authorization"
                );
                self.validate_kernel_call(
                    result_type,
                    intrinsic.call_contract(),
                    arguments,
                    use_location,
                )
            }
            GenericLIRCallableReference::ForeignFunction(foreign) => {
                let declaration = self
                    .program
                    .foreign_function_declaration(foreign)
                    .expect("called foreign functions belong to their generic LIR program");
                let signature = declaration.signature();
                self.validate_phase_owned_call(
                    result_type,
                    PhaseOwnedCallableContract {
                        parameter_types: signature
                            .parameters()
                            .iter()
                            .map(|parameter| {
                                parameter.type_().value_type().expect(
                                    "ordinary Call cannot target a region-bearing foreign function",
                                )
                            })
                            .collect(),
                        effects: signature.effects(),
                        result_type: signature.result_type(),
                        kind: "foreign-function",
                    },
                    arguments,
                    authorization,
                    use_location,
                );
            }
            GenericLIRCallableReference::CompilerOperation(operation) => {
                let declaration = self
                    .program
                    .compiler_operation_declaration(operation)
                    .expect("called compiler operations belong to their generic LIR program");
                self.validate_phase_owned_call(
                    result_type,
                    PhaseOwnedCallableContract {
                        parameter_types: declaration
                            .parameters()
                            .iter()
                            .map(|parameter| parameter.type_())
                            .collect(),
                        effects: declaration.effects(),
                        result_type: declaration.result_type(),
                        kind: "compiler-operation",
                    },
                    arguments,
                    authorization,
                    use_location,
                );
            }
        }
    }

    /// Validates a call whose complete logical contract is already phase-owned.
    ///
    /// Foreign functions and authenticated compiler operations are bodyless, but
    /// that does not make their calls less strongly typed. Their program-owned
    /// declaration records retain the logical signature before ABI lowering;
    /// notably, a `Unit` parameter still consumes one SSA operand here even if
    /// native lowering will erase its physical argument slot.
    fn validate_phase_owned_call(
        &self,
        result_type: GenericLIRType,
        contract: PhaseOwnedCallableContract,
        arguments: &[GenericLIRValueID],
        authorization: LIRCallAuthorization,
        use_location: ValueUseLocation,
    ) {
        let callable_kind = contract.kind;
        assert_eq!(
            authorization.is_explicit(),
            contract.effects.requires_unsafe_authorization(),
            "a generic LIR {callable_kind} call authorization matches its selected callable effects"
        );
        assert_eq!(
            arguments.len(),
            contract.parameter_types.len(),
            "a generic LIR {callable_kind} call supplies exactly one operand per logical parameter"
        );

        for (argument, expected_type) in arguments.iter().zip(contract.parameter_types) {
            let actual_type = self.require_available_value(*argument, use_location);
            self.assert_same_type(
                actual_type,
                expected_type,
                &format!(
                    "a generic LIR {callable_kind} call operand has its logical parameter type"
                ),
            );
        }
        self.assert_same_type(
            result_type,
            contract.result_type,
            &format!(
                "a generic LIR {callable_kind} call result has its logical callable result type"
            ),
        );
    }

    /// Validates a call after instantiating its exact function occurrence.
    fn validate_function_call(
        &self,
        result_type: GenericLIRType,
        reference: GenericLIRFunctionReference,
        arguments: &[GenericLIRValueID],
        authorization: LIRCallAuthorization,
        use_location: ValueUseLocation,
    ) {
        let signature = self.function_signature(reference);
        assert_eq!(
            authorization.is_explicit(),
            signature.effects.requires_unsafe_authorization(),
            "a generic LIR call authorization matches its selected callable effects"
        );
        assert_eq!(
            arguments.len(),
            signature.parameter_types.len(),
            "a generic LIR call supplies exactly one operand per callable parameter"
        );

        for (argument, expected_type) in arguments.iter().zip(&signature.parameter_types) {
            let actual_type = self.require_available_value(*argument, use_location);
            assert_eq!(
                self.type_shape(actual_type),
                *expected_type,
                "a generic LIR call operand has its instantiated parameter type"
            );
        }
        assert_eq!(
            self.type_shape(result_type),
            signature.result_type,
            "a generic LIR call result has its instantiated callable result type"
        );
    }

    /// Validates a kernel call directly against its identity-owned contract.
    fn validate_kernel_call(
        &self,
        result_type: GenericLIRType,
        contract: LIRKernelCallContract,
        arguments: &[GenericLIRValueID],
        use_location: ValueUseLocation,
    ) {
        assert_eq!(
            arguments.len(),
            contract.parameter_types().len(),
            "a generic LIR kernel call supplies exactly one operand per intrinsic parameter"
        );

        for (argument, expected_type) in arguments.iter().zip(contract.parameter_types()) {
            let actual_type = self.require_available_value(*argument, use_location);
            assert_eq!(
                self.type_shape(actual_type),
                RuntimeType::builtin(expected_type.generic_lir_builtin_type()),
                "a generic LIR kernel-call operand has its intrinsic parameter type"
            );
        }
        assert_eq!(
            self.type_shape(result_type),
            RuntimeType::builtin(contract.result_type().generic_lir_builtin_type()),
            "a generic LIR kernel-call result has its intrinsic result type"
        );
    }

    fn function_signature(&self, reference: GenericLIRFunctionReference) -> CallableSignature {
        let function = self
            .program
            .function(reference.template())
            .expect("called function templates belong to their generic LIR program");
        let substitutions =
            SubstitutionMap::from_environment(self.program, reference.environment());
        let target_telescope = self.enclosing_generic_telescope(function);
        // Frames that interpret the call's arguments may precede the target's
        // own frames. The terminal telescope must nevertheless be the exact
        // generic wrapper chain around the selected function template.
        let environment_has_target_telescope = if target_telescope.is_empty() {
            substitutions.frame_generics.is_empty()
        } else {
            substitutions.frame_generics.ends_with(&target_telescope)
        };
        assert!(
            environment_has_target_telescope,
            "a function-call environment applies exactly the target template's generic telescope"
        );
        let parameter_types = function
            .parameters()
            .iter()
            .map(|parameter| self.type_shape_under(parameter.type_(), &substitutions))
            .collect();
        let result_type = self.type_shape_under(function.return_type(), &substitutions);
        CallableSignature {
            parameter_types,
            result_type,
            effects: function.effects(),
        }
    }

    fn enclosing_generic_telescope(
        &self,
        function: &GenericLIRFunction,
    ) -> Vec<GenericLIRGenericID> {
        let mut inner_to_outer = Vec::new();
        let mut cursor = function.declaration();
        loop {
            let declaration = self
                .program
                .declaration(cursor)
                .expect("a callable template's declaration chain belongs to its program");
            let Some(outer) = declaration.outer_content() else {
                break;
            };
            let outer_declaration = self
                .program
                .declaration(outer)
                .expect("a callable template's outer content belongs to its program");
            if let GenericLIRDeclarationKind::Generic(generic) = outer_declaration.kind() {
                inner_to_outer.push(generic);
            }
            cursor = outer;
        }
        inner_to_outer.reverse();
        inner_to_outer
    }

    /// Classifies the runtime value obtained by crossing the phase boundary.
    ///
    /// A materialized term's compile-time classifier is its runtime SSA type.
    /// Universe successors classify universes and are not ordinary runtime
    /// types, so lowering must never publish them as materializations.
    fn materialized_term_runtime_type(&self, term: GenericLIRCompileTimeTermID) -> GenericLIRType {
        self.compile_time_term_type(
            term,
            "materialized compile-time terms belong to their generic LIR program",
            "a materialized compile-time term has an ordinary runtime classifier",
        )
    }

    /// Resolves one ordinary compile-time term's exact program-owned type.
    ///
    fn compile_time_term_type(
        &self,
        term: GenericLIRCompileTimeTermID,
        ownership_message: &str,
        ordinary_classifier_message: &str,
    ) -> GenericLIRType {
        let term = self.program.term(term).expect(ownership_message);
        let GenericLIRCompileTimeTermType::Known(type_) = term.type_descriptor() else {
            panic!("{ordinary_classifier_message}")
        };
        type_
    }

    fn validate_terminator(&self, block: &GenericLIRBlock) {
        let use_location = ValueUseLocation::Terminator(block.id());
        match block.terminator().kind() {
            GenericLIRTerminatorKind::Return(value) => {
                let actual_type = self.require_available_value(*value, use_location);
                self.assert_same_type(
                    actual_type,
                    self.function.return_type(),
                    "a returned value has its enclosing function's result type",
                );
            }
            GenericLIRTerminatorKind::Branch(destination) => {
                self.validate_branch_incoming_uses(destination, use_location)
            }
            GenericLIRTerminatorKind::ConditionalBranch {
                condition,
                true_destination,
                false_destination,
            } => {
                self.require_available_value(*condition, use_location);
                self.validate_branch_incoming_uses(true_destination, use_location);
                self.validate_branch_incoming_uses(false_destination, use_location);
            }
            GenericLIRTerminatorKind::SwitchEnum {
                scrutinee,
                case_groups,
            } => {
                self.require_available_value(*scrutinee, use_location);
                for group in case_groups {
                    self.validate_enum_switch_incoming_uses(group, use_location);
                }
            }
            GenericLIRTerminatorKind::Unreachable { source } => {
                self.require_available_value(*source, use_location);
            }
            GenericLIRTerminatorKind::Trap => {}
        }
    }

    fn validate_branch_incoming_uses(
        &self,
        destination: &GenericLIRBranchDestination,
        use_location: ValueUseLocation,
    ) {
        for incoming in destination.incoming() {
            let GenericLIRIncomingOperand::Value(value) = incoming else {
                panic!("an ordinary generic LIR edge carries only existing SSA values")
            };
            self.require_available_value(*value, use_location);
        }
    }

    /// Checks dominance only for values that exist before one switch edge.
    ///
    /// A payload operand is defined by traversing the edge, so it deliberately
    /// has no predecessor-side SSA use to prove.
    fn validate_enum_switch_incoming_uses(
        &self,
        group: &crate::GenericLIREnumSwitchCaseGroup,
        use_location: ValueUseLocation,
    ) {
        for incoming in group.destination().incoming() {
            match incoming {
                GenericLIRIncomingOperand::Value(value) => {
                    self.require_available_value(*value, use_location);
                }
                GenericLIRIncomingOperand::Payload(_) => assert_eq!(
                    group.cases().len(),
                    1,
                    "only a singleton exact-case enum-switch edge may produce payload values",
                ),
            }
        }
    }

    fn record_definition(
        &mut self,
        value: GenericLIRValueID,
        type_: GenericLIRType,
        location: ValueDefinitionLocation,
    ) {
        assert_eq!(
            value.function(),
            self.function.id(),
            "a function's runtime values belong to that function"
        );
        assert!(
            self.definitions
                .insert(value, ValueDefinition { type_, location })
                .is_none(),
            "a function defines each runtime value exactly once"
        );
    }

    fn get_definition(&self, value: GenericLIRValueID) -> ValueDefinition {
        assert_eq!(
            value.function(),
            self.function.id(),
            "a runtime operand belongs to its enclosing function"
        );
        *self
            .definitions
            .get(&value)
            .expect("every generic LIR runtime operand resolves to one exact definition")
    }

    /// Returns the instruction that defines an SSA value, when it has one.
    fn defining_instruction(&self, value: GenericLIRValueID) -> Option<&GenericLIRInstruction> {
        let definition = self.get_definition(value);
        let ValueDefinitionLocation::Instruction { block, ordinal } = definition.location else {
            return None;
        };
        Some(
            self.blocks
                .get(&block)
                .expect("an instruction definition names a resolved block")
                .instructions()
                .get(ordinal)
                .expect("an instruction definition names its exact block ordinal"),
        )
    }

    fn require_available_value(
        &self,
        value: GenericLIRValueID,
        use_location: ValueUseLocation,
    ) -> GenericLIRType {
        let definition = self.get_definition(value);
        let use_block = use_location.block();
        match definition.location {
            ValueDefinitionLocation::FunctionParameter => {}
            ValueDefinitionLocation::BlockParameter(definition_block) => assert!(
                self.block_dominates(definition_block, use_block),
                "a block parameter is used only where its block dominates"
            ),
            ValueDefinitionLocation::Instruction {
                block: definition_block,
                ordinal: definition_ordinal,
            } if definition_block == use_block => assert!(
                definition_ordinal < use_location.instruction_ordinal(),
                "an instruction result precedes every use in its block"
            ),
            ValueDefinitionLocation::Instruction {
                block: definition_block,
                ..
            } => assert!(
                self.block_dominates(definition_block, use_block),
                "a cross-block runtime value is defined in a block that dominates its use"
            ),
        }
        definition.type_
    }

    fn block_dominates(
        &self,
        definition_block: GenericLIRBlockID,
        use_block: GenericLIRBlockID,
    ) -> bool {
        self.dominance
            .as_ref()
            .expect("dominance is available before validating uses")
            .block_dominates(definition_block, use_block)
    }

    fn assert_same_type(&self, actual: GenericLIRType, expected: GenericLIRType, message: &str) {
        assert_eq!(
            self.type_shape(actual),
            self.type_shape(expected),
            "{message}"
        );
    }

    fn type_shape(&self, type_: GenericLIRType) -> RuntimeType {
        self.type_shape_under(type_, &SubstitutionMap::default())
    }

    /// Resolves the exact nominal enum denoted by one instantiated runtime type.
    fn enum_for_runtime_type(&self, type_: GenericLIRType) -> GenericLIREnumID {
        let shape = self.type_shape(type_).0;
        let analysis = GenericLIRInhabitationAnalysis::new(self.program);
        let definition = analysis
            .enum_definition_for_shape(&shape)
            .expect("a logical enum control-flow operand has a nominal enum type");
        self.enum_application_substitutions(definition, type_);
        definition.id()
    }

    fn type_shape_under(
        &self,
        type_: GenericLIRType,
        substitutions: &SubstitutionMap,
    ) -> RuntimeType {
        RuntimeType(TermInstantiator::new(self.program, substitutions).instantiate(type_.term()))
    }
}

/// Records the type and exact point at which one SSA value becomes available.
#[derive(Clone, Copy)]
struct ValueDefinition {
    type_: GenericLIRType,
    location: ValueDefinitionLocation,
}

#[derive(Clone, Copy)]
enum ValueDefinitionLocation {
    /// A function parameter dominates every reachable block.
    FunctionParameter,
    /// A block parameter becomes available at the owning block's entry.
    BlockParameter(GenericLIRBlockID),
    /// An instruction result becomes available immediately after that instruction.
    Instruction {
        block: GenericLIRBlockID,
        ordinal: usize,
    },
}

/// Identifies the program point at which an operand is consumed.
#[derive(Clone, Copy)]
enum ValueUseLocation {
    Instruction {
        block: GenericLIRBlockID,
        ordinal: usize,
    },
    Terminator(GenericLIRBlockID),
}

impl ValueUseLocation {
    fn block(self) -> GenericLIRBlockID {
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

/// Iterates over every outgoing edge without allocating a temporary vector.
fn visit_branch_destinations(
    terminator: &GenericLIRTerminatorKind,
    mut visit: impl FnMut(&GenericLIRBranchDestination),
) {
    match terminator {
        GenericLIRTerminatorKind::Return(_)
        | GenericLIRTerminatorKind::Unreachable { .. }
        | GenericLIRTerminatorKind::Trap => {}
        GenericLIRTerminatorKind::Branch(destination) => visit(destination),
        GenericLIRTerminatorKind::ConditionalBranch {
            true_destination,
            false_destination,
            ..
        } => {
            visit(true_destination);
            visit(false_destination);
        }
        GenericLIRTerminatorKind::SwitchEnum { case_groups, .. } => {
            for group in case_groups {
                visit(group.destination());
            }
        }
    }
}

/// The complete runtime signature of one already-selected callable occurrence.
struct CallableSignature {
    parameter_types: Vec<RuntimeType>,
    result_type: RuntimeType,
    effects: LIRCallableEffects,
}

/// Complete logical contract copied into a bodyless callable inventory.
///
/// These types already belong to the generic-LIR program, so validation needs
/// no substitution environment. Keeping the callable category beside the
/// contract also gives invariant failures an exact provider-specific subject.
struct PhaseOwnedCallableContract {
    parameter_types: Vec<GenericLIRType>,
    effects: LIRCallableEffects,
    result_type: GenericLIRType,
    kind: &'static str,
}

/// A structural runtime type after applying an exact substitution environment.
///
/// Canonical term IDs are an interning optimization, not the definition of
/// type equality at a call occurrence. Structural shapes make `identity<Unit>`
/// compare as `Unit -> Unit` while a generic template still stores `T -> T`.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct RuntimeType(TermShape);

impl RuntimeType {
    fn builtin(type_: GenericLIRBuiltinType) -> Self {
        Self(TermShape::Concrete(ConcreteShape::BuiltinType(type_)))
    }

    fn core_byte() -> Self {
        Self(TermShape::Concrete(ConcreteShape::CoreScalarType(
            crate::GenericLIRCoreScalar::Byte,
        )))
    }

    fn core_string() -> Self {
        Self(TermShape::Concrete(ConcreteShape::CoreStringType))
    }

    /// Reports whether this logical type admits a checked integer constant.
    fn is_integer_carrier(&self) -> bool {
        matches!(
            self,
            Self(TermShape::Concrete(ConcreteShape::BuiltinType(
                GenericLIRBuiltinType::Int | GenericLIRBuiltinType::Int32
            ))) | Self(TermShape::Concrete(ConcreteShape::CoreScalarType(
                crate::GenericLIRCoreScalar::Byte
            ))) | Self(TermShape::Concrete(ConcreteShape::TargetCarrierType(
                crate::GenericLIRTargetCarrier::CInt
                    | crate::GenericLIRTargetCarrier::CSize
                    | crate::GenericLIRTargetCarrier::POSIXSSize
            )))
        )
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum TermShape {
    Concrete(ConcreteShape),
    Binder(GenericLIRBinderID),
    TupleType {
        elements: Vec<TermShape>,
    },
    ArrayType {
        count: Box<TermShape>,
        element: Box<TermShape>,
    },
    TargetPointerType {
        constructor: crate::GenericLIRTargetPointerConstructorDeclarationID,
        pointee: Box<TermShape>,
    },
    IntrinsicApplication {
        intrinsic: GenericLIRCompileTimeIntrinsic,
        arguments: Vec<TermShape>,
    },
    FunctionType {
        parameters: Vec<FunctionTypeParameterShape>,
        effects: LIRCallableEffects,
        result_type: Box<TermShape>,
    },
    Specialization {
        declaration: GenericLIRDeclarationID,
        environment: EnvironmentShape,
        arguments: Vec<TermShape>,
    },
}

/// Returns the mathematical value represented by one concrete integer term.
///
fn signed_integer_term_value(term: &TermShape) -> Option<i128> {
    match term {
        TermShape::Concrete(ConcreteShape::SignedInteger { value, .. }) => Some(*value),
        _ => None,
    }
}

/// Identity-bearing structure of one instantiated function-type parameter.
///
/// Keeping the optional label beside the recursively instantiated type ensures
/// call validation never equates labeled and unlabeled function types merely
/// because their component types happen to match.
///
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct FunctionTypeParameterShape {
    external_label: Option<String>,
    passing_mode: LIRParameterPassingMode,
    type_: TermShape,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct EnvironmentShape(Vec<EnvironmentFrameShape>);

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct EnvironmentFrameShape {
    generic: GenericLIRGenericID,
    arguments: Vec<TermShape>,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum ConcreteShape {
    SignedInteger {
        type_: Box<TermShape>,
        bit_width: u16,
        value: i128,
    },
    BuiltinType(GenericLIRBuiltinType),
    CoreScalarType(crate::GenericLIRCoreScalar),
    CoreStringType,
    TargetCarrierType(crate::GenericLIRTargetCarrier),
    NominalEnumType(crate::GenericLIREnumID),
    NominalStructType(crate::GenericLIRStructID),
    Universe(u32),
    ProtocolConstructor(crate::GenericLIRProtocolConstructorID),
    ProtocolProposition(crate::GenericLIRProtocolPropositionID),
    ConformanceWitness(crate::GenericLIRConformanceWitnessID),
}

/// Static finite-value analysis over exact Generic-LIR type shapes.
///
/// Generic enum templates preserve rigid payload equations rather than one
/// physical layout. At an SSA occurrence those equations become concrete
/// enough to prune cases, but recursive sums still require a least fixed point:
/// a recursive case alone is not a finite construction, while one finite base
/// case makes the surrounding enum inhabited. Same-source recursion that
/// changes the enum application is cut off conservatively because otherwise it
/// can generate an unbounded family of structural shapes. Unknown carriers,
/// unresolved binders, and those changing recurrence branches remain
/// conservatively possible.
struct GenericLIRInhabitationAnalysis<'program> {
    program: &'program GenericLIRProgram,
}

impl<'program> GenericLIRInhabitationAnalysis<'program> {
    fn new(program: &'program GenericLIRProgram) -> Self {
        Self { program }
    }

    fn enum_definition_for_shape(
        &self,
        shape: &TermShape,
    ) -> Option<&'program crate::GenericLIREnumDefinition> {
        let enumeration = self.enum_application(shape)?.0;
        self.program.enum_definition(enumeration)
    }

    fn enum_case_may_be_inhabited(
        &self,
        enumeration_shape: &TermShape,
        case: crate::GenericLIREnumCaseID,
    ) -> bool {
        let Some((enumeration, substitutions)) = self.enum_application(enumeration_shape) else {
            return true;
        };
        if enumeration != case.enumeration() {
            return true;
        }
        let Some(definition) = self.program.enum_definition(enumeration) else {
            return true;
        };
        let Some(stored_case) = definition.case(case) else {
            return true;
        };
        stored_case.payload().iter().all(|slot| {
            let rigid_shape = self.shape_for_type(slot.declared_type());
            let applied_shape = substitute_term_shape(&rigid_shape, &substitutions);
            self.type_may_be_inhabited(applied_shape)
        })
    }

    /// Computes a least fixed point for every bounded type reachable from one root.
    ///
    /// An exact recursive application reuses its already-inventoried shape and
    /// therefore forms an ordinary finite equation cycle. A changing
    /// recurrence such as `Expand<T> -> Expand<(T, Unit)>` can instead generate
    /// infinitely many distinct shapes. A dependency path that reaches the
    /// same nominal enum through a different application detects the boundary;
    /// the repeated equation node is then published as a conservative leaf
    /// rather than expanded again. Because rules are shared by shape, another
    /// occurrence of that same node shares the conservative result. Distinct
    /// sibling equations remain exact, so one growing recurrence does not mask
    /// an independently impossible payload.
    fn type_may_be_inhabited(&self, root: TermShape) -> bool {
        let mut rules = HashMap::new();
        self.collect_reachable_rules(root.clone(), &mut rules);
        let mut potentially_inhabited = HashSet::new();

        loop {
            let newly_possible = rules
                .iter()
                .filter(|(shape, rule)| {
                    !potentially_inhabited.contains(*shape)
                        && rule.may_have_construction(&potentially_inhabited)
                })
                .map(|(shape, _)| shape.clone())
                .collect::<Vec<_>>();
            if newly_possible.is_empty() {
                break;
            }
            potentially_inhabited.extend(newly_possible);
        }

        potentially_inhabited.contains(&root)
    }

    fn collect_reachable_rules(
        &self,
        root: TermShape,
        rules: &mut HashMap<TermShape, GenericLIRInhabitationRule>,
    ) {
        let mut pending = vec![(root, Vec::new())];
        while let Some((shape, mut enum_expansion_path)) = pending.pop() {
            if rules.contains_key(&shape) {
                continue;
            }
            if let Some((enumeration, _)) = self.enum_application(&shape) {
                let changes_a_repeated_application =
                    enum_expansion_path
                        .iter()
                        .any(|(ancestor_enum, ancestor_shape)| {
                            *ancestor_enum == enumeration && ancestor_shape != &shape
                        });
                if changes_a_repeated_application {
                    rules.insert(shape, GenericLIRInhabitationRule::ConservativePossibility);
                    continue;
                }
                enum_expansion_path.push((enumeration, shape.clone()));
            }

            let rule = self.rule_for_shape(&shape);
            pending.extend(
                rule.dependencies()
                    .cloned()
                    .map(|dependency| (dependency, enum_expansion_path.clone())),
            );
            rules.insert(shape, rule);
        }
    }

    fn rule_for_shape(&self, shape: &TermShape) -> GenericLIRInhabitationRule {
        match shape {
            TermShape::TupleType { elements } => {
                GenericLIRInhabitationRule::Product(elements.clone())
            }
            TermShape::ArrayType { count, element } => match count.as_ref() {
                TermShape::Concrete(ConcreteShape::SignedInteger { value: 0, .. }) => {
                    GenericLIRInhabitationRule::Product(Vec::new())
                }
                TermShape::Concrete(ConcreteShape::SignedInteger { .. }) => {
                    GenericLIRInhabitationRule::Product(vec![element.as_ref().clone()])
                }
                _ => GenericLIRInhabitationRule::ConservativePossibility,
            },
            TermShape::Concrete(ConcreteShape::NominalStructType(structure)) => {
                let Some(definition) = self.program.struct_definition(*structure) else {
                    return GenericLIRInhabitationRule::ConservativePossibility;
                };
                GenericLIRInhabitationRule::Product(
                    definition
                        .fields()
                        .iter()
                        .map(|field| self.shape_for_type(field.declared_type()))
                        .collect(),
                )
            }
            TermShape::Concrete(ConcreteShape::NominalEnumType(_))
            | TermShape::Specialization { .. } => {
                let Some((enumeration, substitutions)) = self.enum_application(shape) else {
                    return GenericLIRInhabitationRule::ConservativePossibility;
                };
                let Some(definition) = self.program.enum_definition(enumeration) else {
                    return GenericLIRInhabitationRule::ConservativePossibility;
                };
                let cases = definition
                    .cases()
                    .iter()
                    .map(|case| {
                        case.payload()
                            .iter()
                            .map(|slot| {
                                let rigid_shape = self.shape_for_type(slot.declared_type());
                                substitute_term_shape(&rigid_shape, &substitutions)
                            })
                            .collect()
                    })
                    .collect();
                GenericLIRInhabitationRule::Sum(cases)
            }
            // Generic structs do not yet publish application-indexed field
            // equations. All other healthy runtime forms have potential values
            // or intentionally remain conservative at this boundary.
            //
            TermShape::Binder(_)
            | TermShape::Concrete(_)
            | TermShape::TargetPointerType { .. }
            | TermShape::IntrinsicApplication { .. }
            | TermShape::FunctionType { .. } => GenericLIRInhabitationRule::ConservativePossibility,
        }
    }

    fn shape_for_type(&self, type_: GenericLIRType) -> TermShape {
        TermInstantiator::new(self.program, &SubstitutionMap::default()).instantiate(type_.term())
    }

    /// Resolves one direct or applied enum and its shape-level substitutions.
    fn enum_application(
        &self,
        shape: &TermShape,
    ) -> Option<(
        crate::GenericLIREnumID,
        HashMap<GenericLIRBinderID, TermShape>,
    )> {
        match shape {
            TermShape::Concrete(ConcreteShape::NominalEnumType(enumeration)) => {
                Some((*enumeration, HashMap::new()))
            }
            TermShape::Specialization {
                declaration,
                environment,
                arguments,
            } => {
                let declaration = self.program.declaration(*declaration)?;
                let GenericLIRDeclarationKind::Generic(generic_id) = declaration.kind() else {
                    return None;
                };
                let generic = self.program.generic(generic_id)?;
                let inner = self.program.declaration(generic.inner_declaration())?;
                let GenericLIRDeclarationKind::Enum(enumeration) = inner.kind() else {
                    return None;
                };
                if arguments.len() != generic.binders().len() {
                    return None;
                }

                let mut substitutions = HashMap::new();
                for frame in &environment.0 {
                    let frame_generic = self.program.generic(frame.generic)?;
                    if frame.arguments.len() != frame_generic.binders().len() {
                        return None;
                    }
                    for (binder, argument) in frame_generic.binders().iter().zip(&frame.arguments) {
                        substitutions.insert(*binder, argument.clone());
                    }
                }
                for (binder, argument) in generic.binders().iter().zip(arguments) {
                    substitutions.insert(*binder, argument.clone());
                }
                Some((enumeration, substitutions))
            }
            _ => None,
        }
    }
}

/// One monotone finite-construction equation.
enum GenericLIRInhabitationRule {
    ConservativePossibility,
    Product(Vec<TermShape>),
    Sum(Vec<Vec<TermShape>>),
}

impl GenericLIRInhabitationRule {
    fn dependencies(&self) -> impl Iterator<Item = &TermShape> {
        let mut dependencies = Vec::new();
        match self {
            Self::ConservativePossibility => {}
            Self::Product(elements) => dependencies.extend(elements),
            Self::Sum(cases) => {
                for case in cases {
                    dependencies.extend(case);
                }
            }
        }
        dependencies.into_iter()
    }

    fn may_have_construction(&self, inhabited: &HashSet<TermShape>) -> bool {
        match self {
            Self::ConservativePossibility => true,
            Self::Product(elements) => elements.iter().all(|element| inhabited.contains(element)),
            Self::Sum(cases) => cases
                .iter()
                .any(|case| case.iter().all(|element| inhabited.contains(element))),
        }
    }
}

/// Applies an enum application's rigid arguments to one retained type shape.
fn substitute_term_shape(
    shape: &TermShape,
    substitutions: &HashMap<GenericLIRBinderID, TermShape>,
) -> TermShape {
    fn substitute(
        shape: &TermShape,
        substitutions: &HashMap<GenericLIRBinderID, TermShape>,
        resolving: &mut HashSet<GenericLIRBinderID>,
    ) -> TermShape {
        match shape {
            TermShape::Binder(binder) => {
                let Some(argument) = substitutions.get(binder) else {
                    return shape.clone();
                };
                if !resolving.insert(*binder) {
                    return shape.clone();
                }
                let result = substitute(argument, substitutions, resolving);
                resolving.remove(binder);
                result
            }
            TermShape::Concrete(ConcreteShape::SignedInteger {
                type_,
                bit_width,
                value,
            }) => TermShape::Concrete(ConcreteShape::SignedInteger {
                type_: Box::new(substitute(type_, substitutions, resolving)),
                bit_width: *bit_width,
                value: *value,
            }),
            TermShape::Concrete(_) => shape.clone(),
            TermShape::TupleType { elements } => TermShape::TupleType {
                elements: elements
                    .iter()
                    .map(|element| substitute(element, substitutions, resolving))
                    .collect(),
            },
            TermShape::ArrayType { count, element } => TermShape::ArrayType {
                count: Box::new(substitute(count, substitutions, resolving)),
                element: Box::new(substitute(element, substitutions, resolving)),
            },
            TermShape::TargetPointerType {
                constructor,
                pointee,
            } => TermShape::TargetPointerType {
                constructor: *constructor,
                pointee: Box::new(substitute(pointee, substitutions, resolving)),
            },
            TermShape::IntrinsicApplication {
                intrinsic,
                arguments,
            } => TermShape::IntrinsicApplication {
                intrinsic: *intrinsic,
                arguments: arguments
                    .iter()
                    .map(|argument| substitute(argument, substitutions, resolving))
                    .collect(),
            },
            TermShape::FunctionType {
                parameters,
                effects,
                result_type,
            } => TermShape::FunctionType {
                parameters: parameters
                    .iter()
                    .map(|parameter| FunctionTypeParameterShape {
                        external_label: parameter.external_label.clone(),
                        passing_mode: parameter.passing_mode,
                        type_: substitute(&parameter.type_, substitutions, resolving),
                    })
                    .collect(),
                effects: *effects,
                result_type: Box::new(substitute(result_type, substitutions, resolving)),
            },
            TermShape::Specialization {
                declaration,
                environment,
                arguments,
            } => TermShape::Specialization {
                declaration: *declaration,
                environment: EnvironmentShape(
                    environment
                        .0
                        .iter()
                        .map(|frame| EnvironmentFrameShape {
                            generic: frame.generic,
                            arguments: frame
                                .arguments
                                .iter()
                                .map(|argument| substitute(argument, substitutions, resolving))
                                .collect(),
                        })
                        .collect(),
                ),
                arguments: arguments
                    .iter()
                    .map(|argument| substitute(argument, substitutions, resolving))
                    .collect(),
            },
        }
    }

    substitute(shape, substitutions, &mut HashSet::new())
}

/// Binder arguments visible at one callable occurrence.
#[derive(Default)]
struct SubstitutionMap {
    arguments: HashMap<GenericLIRBinderID, GenericLIRCompileTimeTermID>,
    frame_generics: Vec<GenericLIRGenericID>,
}

impl SubstitutionMap {
    fn from_environment(
        program: &GenericLIRProgram,
        environment: GenericLIRSubstitutionEnvironmentID,
    ) -> Self {
        let mut frames = Vec::new();
        let mut cursor = environment;
        loop {
            let environment = program
                .environment(cursor)
                .expect("called function environments belong to their generic LIR program");
            match environment.kind() {
                GenericLIRSubstitutionEnvironmentKind::Empty => break,
                GenericLIRSubstitutionEnvironmentKind::Frame { parent, .. } => {
                    frames.push(cursor);
                    cursor = *parent;
                }
            }
        }

        let mut substitutions = Self::default();
        for frame in frames.into_iter().rev() {
            let environment = program
                .environment(frame)
                .expect("collected substitution frames belong to their generic LIR program");
            let GenericLIRSubstitutionEnvironmentKind::Frame {
                generic, arguments, ..
            } = environment.kind()
            else {
                unreachable!("collected substitution environments are frames")
            };
            let generic = program
                .generic(generic.generic())
                .expect("substitution frames name program-owned generics");
            substitutions.frame_generics.push(generic.id());
            for (binder, argument) in generic.binders().iter().zip(arguments) {
                substitutions.arguments.insert(*binder, *argument);
            }
        }
        substitutions
    }
}

/// Expands only binder substitutions while preserving every other term form.
struct TermInstantiator<'program, 'substitutions> {
    program: &'program GenericLIRProgram,
    substitutions: &'substitutions SubstitutionMap,
    resolving_binders: HashSet<GenericLIRBinderID>,
}

impl<'program, 'substitutions> TermInstantiator<'program, 'substitutions> {
    fn new(
        program: &'program GenericLIRProgram,
        substitutions: &'substitutions SubstitutionMap,
    ) -> Self {
        Self {
            program,
            substitutions,
            resolving_binders: HashSet::new(),
        }
    }

    fn instantiate(&mut self, id: GenericLIRCompileTimeTermID) -> TermShape {
        let term = self
            .program
            .term(id)
            .expect("runtime types belong to their generic LIR program");
        match term.kind() {
            GenericLIRCompileTimeTermKind::Concrete(value) => {
                TermShape::Concrete(self.instantiate_concrete(value))
            }
            GenericLIRCompileTimeTermKind::Binder(reference) => {
                let binder = reference.binder();
                let Some(argument) = self.substitutions.arguments.get(&binder).copied() else {
                    return TermShape::Binder(binder);
                };
                // A generic template's rigid environment can map `T` to the
                // rigid term `T`. Treat that fixed point as the symbolic leaf;
                // every nontrivial substitution continues structurally.
                if !self.resolving_binders.insert(binder) {
                    return TermShape::Binder(binder);
                }
                let result = self.instantiate(argument);
                self.resolving_binders.remove(&binder);
                result
            }
            GenericLIRCompileTimeTermKind::TupleType { elements } => TermShape::TupleType {
                elements: elements
                    .iter()
                    .map(|element| self.instantiate(element.term()))
                    .collect(),
            },
            GenericLIRCompileTimeTermKind::ArrayType { count, element } => TermShape::ArrayType {
                count: Box::new(self.instantiate(*count)),
                element: Box::new(self.instantiate(element.term())),
            },
            GenericLIRCompileTimeTermKind::TargetPointerType {
                constructor,
                pointee,
            } => TermShape::TargetPointerType {
                constructor: *constructor,
                pointee: Box::new(self.instantiate(pointee.term())),
            },
            GenericLIRCompileTimeTermKind::IntrinsicApplication {
                intrinsic,
                arguments,
            } => TermShape::IntrinsicApplication {
                intrinsic: *intrinsic,
                arguments: arguments
                    .iter()
                    .map(|argument| self.instantiate(*argument))
                    .collect(),
            },
            GenericLIRCompileTimeTermKind::FunctionType {
                parameters,
                effects,
                result_type,
            } => TermShape::FunctionType {
                parameters: parameters
                    .iter()
                    .map(|parameter| FunctionTypeParameterShape {
                        external_label: parameter.external_label().map(str::to_owned),
                        passing_mode: parameter.passing_mode(),
                        type_: self.instantiate(parameter.type_().term()),
                    })
                    .collect(),
                effects: *effects,
                result_type: Box::new(self.instantiate(result_type.term())),
            },
            GenericLIRCompileTimeTermKind::Specialization {
                declaration,
                arguments,
            } => TermShape::Specialization {
                declaration: declaration.declaration(),
                environment: self.instantiate_environment(declaration.environment()),
                arguments: arguments
                    .iter()
                    .map(|argument| self.instantiate(*argument))
                    .collect(),
            },
        }
    }

    /// Rebuilds a declaration occurrence structurally under the same binder map.
    ///
    /// Keeping a raw environment ID here would make two otherwise equal
    /// instantiated types compare unequal merely because their source terms
    /// reached the declaration through different generic frames.
    fn instantiate_environment(
        &mut self,
        environment: GenericLIRSubstitutionEnvironmentID,
    ) -> EnvironmentShape {
        let mut frames = Vec::new();
        let mut cursor = environment;
        loop {
            let environment = self
                .program
                .environment(cursor)
                .expect("specialized type environments belong to their generic LIR program");
            match environment.kind() {
                GenericLIRSubstitutionEnvironmentKind::Empty => break,
                GenericLIRSubstitutionEnvironmentKind::Frame {
                    parent,
                    generic,
                    arguments,
                    ..
                } => {
                    frames.push((generic.generic(), arguments.as_slice()));
                    cursor = *parent;
                }
            }
        }
        frames.reverse();
        EnvironmentShape(
            frames
                .into_iter()
                .map(|(generic, arguments)| EnvironmentFrameShape {
                    generic,
                    arguments: arguments
                        .iter()
                        .map(|argument| self.instantiate(*argument))
                        .collect(),
                })
                .collect(),
        )
    }

    fn instantiate_concrete(&mut self, value: &GenericLIRConcreteValue) -> ConcreteShape {
        match value {
            GenericLIRConcreteValue::SignedInteger {
                type_,
                bit_width,
                value,
            } => ConcreteShape::SignedInteger {
                type_: Box::new(self.instantiate(type_.term())),
                bit_width: *bit_width,
                value: *value,
            },
            GenericLIRConcreteValue::BuiltinType(type_) => ConcreteShape::BuiltinType(*type_),
            GenericLIRConcreteValue::CoreScalarType(scalar) => {
                ConcreteShape::CoreScalarType(*scalar)
            }
            GenericLIRConcreteValue::CoreStringType => ConcreteShape::CoreStringType,
            GenericLIRConcreteValue::TargetCarrierType(carrier) => {
                ConcreteShape::TargetCarrierType(*carrier)
            }
            GenericLIRConcreteValue::NominalStructType(structure) => {
                ConcreteShape::NominalStructType(*structure)
            }
            GenericLIRConcreteValue::NominalEnumType(enumeration) => {
                ConcreteShape::NominalEnumType(*enumeration)
            }
            GenericLIRConcreteValue::Universe(level) => ConcreteShape::Universe(*level),
            GenericLIRConcreteValue::ProtocolConstructor(constructor) => {
                ConcreteShape::ProtocolConstructor(*constructor)
            }
            GenericLIRConcreteValue::ProtocolProposition(proposition) => {
                ConcreteShape::ProtocolProposition(*proposition)
            }
            GenericLIRConcreteValue::ConformanceWitness(witness) => {
                ConcreteShape::ConformanceWitness(*witness)
            }
        }
    }
}

#[cfg(test)]
mod cfg_contract;
#[cfg(test)]
mod enum_switch_contract;

#[cfg(test)]
mod external_call_contract;

#[cfg(test)]
mod external_witness_contract;

#[cfg(test)]
mod foreign_byte_region_contract;
#[cfg(test)]
mod string_contract;
#[cfg(test)]
mod trap_contract;

#[cfg(test)]
mod tests {
    use std::any::Any;
    use std::panic::{catch_unwind, AssertUnwindSafe};

    use super::*;
    use crate::generic_cfg_test_support::executable_binary_int32_kernel_program;
    use crate::GenericLIRKernelIntrinsic;

    // The source-facing result and the internal value-result outcome are
    // deliberately distinct contracts. These mutations preserve otherwise
    // well-typed bodies so the publication boundary itself must reject a
    // drifted logical result or reordered `inout` writeback.

    #[test]
    #[should_panic(expected = "a value-only function's internal outcome is its logical result")]
    fn value_only_functions_reject_a_distinct_logical_result_type() {
        let mut program = lower(
            "func value() -> Int32 { return 0 }\n\
             func unit() -> Unit {}\n",
        );
        let unit = function_named(&program, "unit").logical_result_type();
        let mut value = function_named(&program, "value").clone();
        value.logical_result_type = unit;

        program.replace_test_function(value);
    }

    #[test]
    #[should_panic(
        expected = "an inout function returns its logical result followed by final inout values"
    )]
    fn inout_functions_reject_reordered_hidden_writebacks() {
        let mut program = lower(
            "func forward(first: inout Int32, second: inout Bool) -> Unit {}\n\
             func reverse(first: inout Bool, second: inout Int32) -> Unit {}\n",
        );
        let reversed_outcome = function_named(&program, "reverse").return_type();
        let mut forward = function_named(&program, "forward").clone();
        let outcome = forward
            .blocks
            .iter_mut()
            .flat_map(|block| &mut block.instructions)
            .find(|instruction| {
                matches!(
                    instruction.kind,
                    GenericLIRInstructionKind::ConstructTuple { .. }
                )
            })
            .expect("an inout function should construct its hidden outcome");
        let GenericLIRInstructionKind::ConstructTuple { elements } = &mut outcome.kind else {
            unreachable!("the search selected a tuple construction")
        };
        elements.swap(1, 2);
        outcome.result_type = reversed_outcome;
        forward.return_type = reversed_outcome;

        program.replace_test_function(forward);
    }

    #[test]
    #[should_panic(
        expected = "a generic LIR call authorization matches its selected callable effects"
    )]
    fn unsafe_function_calls_require_retained_authorization() {
        let mut program = lower(
            "unsafe func inspect(value: Int32) -> Int32 { return value }\n\
             func caller(value: Int32) -> Int32 { return unsafe inspect(value) }\n",
        );
        let mut caller = function_named(&program, "caller").clone();
        let GenericLIRInstructionKind::Call { authorization, .. } =
            &mut caller.blocks[0].instructions[0].kind
        else {
            panic!("the fixture should retain one direct call")
        };
        *authorization = LIRCallAuthorization::Unmarked;

        program.replace_test_function(caller);
    }

    #[test]
    #[should_panic(
        expected = "a generic LIR call authorization matches its selected callable effects"
    )]
    fn safe_function_calls_reject_redundant_authorization() {
        let mut program = lower(
            "func inspect(value: Int32) -> Int32 { return value }\n\
             func caller(value: Int32) -> Int32 { return inspect(value) }\n",
        );
        let mut caller = function_named(&program, "caller").clone();
        let marker_span = caller.blocks[0].instructions[0]
            .source_span
            .expect("the source call should retain a span");
        let GenericLIRInstructionKind::Call { authorization, .. } =
            &mut caller.blocks[0].instructions[0].kind
        else {
            panic!("the fixture should retain one direct call")
        };
        *authorization = LIRCallAuthorization::ExplicitUnsafe { marker_span };

        program.replace_test_function(caller);
    }

    #[test]
    #[should_panic(expected = "a Unit constant has the canonical Unit type")]
    fn unit_constant_rejects_a_non_unit_result_type() {
        let program =
            lower("func unit() -> Unit { return () }\nfunc integer() -> Int32 { return 0 }\n");
        let mut unit = function_named(&program, "unit").clone();
        unit.blocks[0].instructions[0].result_type =
            function_named(&program, "integer").return_type();

        assert_function_is_well_formed(&program, &unit);
    }

    #[test]
    #[should_panic(expected = "a Boolean constant has the canonical Bool type")]
    fn boolean_constant_rejects_a_non_bool_result_type() {
        let program =
            lower("func truth() -> Bool { return true }\nfunc integer() -> Int32 { return 0 }\n");
        let mut truth = function_named(&program, "truth").clone();
        truth.blocks[0].instructions[0].result_type =
            function_named(&program, "integer").return_type();

        assert_function_is_well_formed(&program, &truth);
    }

    #[test]
    #[should_panic(expected = "an Array construction result has a structural Array type")]
    fn array_construction_rejects_a_non_array_result_type() {
        let program = lower_with_core(array_validation_fixture());
        let mut make = function_named(&program, "make").clone();
        array_instruction_mut(&mut make, ArrayCase::Construct).result_type =
            function_named(&program, "count").return_type();

        assert_function_is_well_formed(&program, &make);
    }

    #[test]
    #[should_panic(expected = "an Array construction supplies exactly its structural count")]
    fn array_construction_rejects_the_wrong_arity() {
        let program = lower_with_core(array_validation_fixture());
        let mut make = function_named(&program, "make").clone();
        let GenericLIRInstructionKind::ConstructArray { elements } =
            &mut array_instruction_mut(&mut make, ArrayCase::Construct).kind
        else {
            unreachable!("the helper selected an Array construction")
        };
        elements.pop();

        assert_function_is_well_formed(&program, &make);
    }

    #[test]
    #[should_panic(
        expected = "every Array construction element has the exact structural element type"
    )]
    fn array_construction_rejects_a_wrong_typed_element() {
        let program = lower_with_core(array_validation_fixture());
        let mut make = function_named(&program, "make").clone();
        let marker = make.parameters[2].value;
        let GenericLIRInstructionKind::ConstructArray { elements } =
            &mut array_instruction_mut(&mut make, ArrayCase::Construct).kind
        else {
            unreachable!("the helper selected an Array construction")
        };
        elements[0] = marker;

        assert_function_is_well_formed(&program, &make);
    }

    #[test]
    #[should_panic(expected = "an Array count has the canonical Lace Int result type")]
    fn array_count_rejects_a_non_int_result_type() {
        let program = lower_with_core(array_validation_fixture());
        let mut count = function_named(&program, "count").clone();
        array_instruction_mut(&mut count, ArrayCase::Count).result_type =
            function_named(&program, "make").parameters[0].type_;

        assert_function_is_well_formed(&program, &count);
    }

    #[test]
    #[should_panic(expected = "an Array count retains one structural Array type")]
    fn array_count_rejects_a_non_array_descriptor() {
        let program = lower_with_core(array_validation_fixture());
        let mut count = function_named(&program, "count").clone();
        let scalar_type = count.parameters[0].type_;
        let GenericLIRInstructionKind::ArrayCount { array_type, .. } =
            &mut array_instruction_mut(&mut count, ArrayCase::Count).kind
        else {
            unreachable!("the helper selected an Array count")
        };
        *array_type = scalar_type;

        assert_function_is_well_formed(&program, &count);
    }

    #[test]
    #[should_panic(expected = "an evaluated Array count base has its retained structural type")]
    fn array_count_rejects_a_wrong_typed_evaluated_base() {
        let program = lower_with_core(array_validation_fixture());
        let mut count = function_named(&program, "count").clone();
        let scalar = count.parameters[0].value;
        let GenericLIRInstructionKind::ArrayCount { evaluated_base, .. } =
            &mut array_instruction_mut(&mut count, ArrayCase::Count).kind
        else {
            unreachable!("the helper selected an Array count")
        };
        *evaluated_base = Some(scalar);

        assert_function_is_well_formed(&program, &count);
    }

    #[test]
    #[should_panic(expected = "an Array element selection retains one structural Array type")]
    fn array_selection_rejects_a_non_array_descriptor() {
        let program = lower_with_core(array_validation_fixture());
        let mut select = function_named(&program, "select").clone();
        let scalar_type = select.parameters[2].type_;
        let GenericLIRInstructionKind::SelectArrayElement { array_type, .. } =
            &mut array_instruction_mut(&mut select, ArrayCase::Select).kind
        else {
            unreachable!("the helper selected an Array element selection")
        };
        *array_type = scalar_type;

        assert_function_is_well_formed(&program, &select);
    }

    #[test]
    #[should_panic(expected = "an Array index check retains its exact index source range")]
    fn array_index_check_requires_its_exact_source_range() {
        let program = lower_with_core(array_validation_fixture());
        let mut select = function_named(&program, "select").clone();
        array_instruction_mut(&mut select, ArrayCase::Check).source_span = None;

        assert_function_is_well_formed(&program, &select);
    }

    #[test]
    #[should_panic(expected = "an Array element selection base has its retained structural type")]
    fn array_selection_rejects_a_wrong_typed_base() {
        let program = lower_with_core(array_validation_fixture());
        let mut select = function_named(&program, "select").clone();
        let scalar = select.parameters[2].value;
        let GenericLIRInstructionKind::SelectArrayElement { base, .. } =
            &mut array_instruction_mut(&mut select, ArrayCase::Select).kind
        else {
            unreachable!("the helper selected an Array element selection")
        };
        *base = scalar;

        assert_function_is_well_formed(&program, &select);
    }

    #[test]
    #[should_panic(expected = "an Array index check operand has canonical Lace Int type")]
    fn array_index_check_rejects_a_wrong_typed_index() {
        let program = lower_with_core(array_validation_fixture());
        let mut select = function_named(&program, "select").clone();
        let scalar = select.parameters[2].value;
        let GenericLIRInstructionKind::CheckArrayIndex { index, .. } =
            &mut array_instruction_mut(&mut select, ArrayCase::Check).kind
        else {
            unreachable!("the helper selected an Array index check")
        };
        *index = scalar;

        assert_function_is_well_formed(&program, &select);
    }

    #[test]
    #[should_panic(expected = "an Array element selection result has the structural element type")]
    fn array_selection_rejects_a_wrong_result_type() {
        let program = lower_with_core(array_validation_fixture());
        let mut select = function_named(&program, "select").clone();
        array_instruction_mut(&mut select, ArrayCase::Select).result_type =
            function_named(&program, "count").return_type();

        assert_function_is_well_formed(&program, &select);
    }

    #[test]
    #[should_panic(expected = "a normalized Array index has canonical Lace Int type")]
    fn array_index_check_rejects_a_wrong_typed_normalized_index() {
        let program = lower_with_core(array_validation_fixture());
        let mut known = function_named(&program, "known").clone();
        let GenericLIRInstructionKind::CheckArrayIndex {
            array_type,
            normalized_index,
            ..
        } = &mut array_instruction_mut(&mut known, ArrayCase::Check).kind
        else {
            unreachable!("the helper selected an Array index check")
        };
        *normalized_index = Some(array_type.term());

        assert_function_is_well_formed(&program, &known);
    }

    #[test]
    #[should_panic(expected = "known Array bounds retain one concrete normalized index")]
    fn array_known_bounds_require_a_normalized_index() {
        let program = lower_with_core(array_validation_fixture());
        let mut known = function_named(&program, "known").clone();
        let GenericLIRInstructionKind::CheckArrayIndex {
            normalized_index, ..
        } = &mut array_instruction_mut(&mut known, ArrayCase::Check).kind
        else {
            unreachable!("the helper selected an Array index check")
        };
        *normalized_index = None;

        assert_function_is_well_formed(&program, &known);
    }

    #[test]
    #[should_panic(expected = "a runtime Array guard has no normalized source index")]
    fn array_runtime_bounds_reject_a_normalized_index() {
        let program = lower_with_core(array_validation_fixture());
        let known_normal = {
            let known = function_named(&program, "known");
            let GenericLIRInstructionKind::CheckArrayIndex {
                normalized_index, ..
            } = array_instruction(known, ArrayCase::Check).kind()
            else {
                unreachable!("the helper selected an Array index check")
            };
            normalized_index.expect("the known selection retains its normalized index")
        };
        let mut select = function_named(&program, "select").clone();
        let GenericLIRInstructionKind::CheckArrayIndex {
            normalized_index, ..
        } = &mut array_instruction_mut(&mut select, ArrayCase::Check).kind
        else {
            unreachable!("the helper selected an Array index check")
        };
        *normalized_index = Some(known_normal);

        assert_function_is_well_formed(&program, &select);
    }

    #[test]
    #[should_panic(expected = "deferred Array bounds retain a rigid count or normalized index")]
    fn array_deferred_bounds_require_a_rigid_term() {
        let program = lower_with_core(array_validation_fixture());
        let mut select = function_named(&program, "select").clone();
        let GenericLIRInstructionKind::CheckArrayIndex {
            bounds_evidence, ..
        } = &mut array_instruction_mut(&mut select, ArrayCase::Check).kind
        else {
            unreachable!("the helper selected an Array index check")
        };
        *bounds_evidence = GenericLIRArrayBoundsEvidence::DeferredToSpecialization;

        assert_function_is_well_formed(&program, &select);
    }

    #[test]
    #[should_panic(expected = "a tuple construction result has a structural tuple type")]
    fn tuple_construction_rejects_a_non_tuple_result_type() {
        let program = lower(tuple_validation_fixture());
        let mut make = function_named(&program, "make").clone();
        make.blocks[0].instructions[0].result_type =
            function_named(&program, "integer").return_type();

        assert_function_is_well_formed(&program, &make);
    }

    #[test]
    #[should_panic(
        expected = "a tuple construction supplies one value per structural element type"
    )]
    fn tuple_construction_rejects_the_wrong_arity() {
        let program = lower(tuple_validation_fixture());
        let mut make = function_named(&program, "make").clone();
        tuple_elements_mut(&mut make).pop();

        assert_function_is_well_formed(&program, &make);
    }

    #[test]
    #[should_panic(
        expected = "a tuple construction element has its ordinal's exact structural type"
    )]
    fn tuple_construction_rejects_an_operand_with_the_wrong_ordinal_type() {
        let program = lower(tuple_validation_fixture());
        let mut make = function_named(&program, "make").clone();
        tuple_elements_mut(&mut make).swap(0, 1);

        assert_function_is_well_formed(&program, &make);
    }

    #[test]
    #[should_panic(expected = "a runtime operand belongs to its enclosing function")]
    fn tuple_construction_rejects_a_foreign_function_operand() {
        let program = lower(tuple_validation_fixture());
        let foreign_value = function_named(&program, "read").parameters[1].value;
        let mut make = function_named(&program, "make").clone();
        tuple_elements_mut(&mut make)[0] = foreign_value;

        assert_function_is_well_formed(&program, &make);
    }

    #[test]
    #[should_panic(expected = "an instruction result precedes every use in its block")]
    fn tuple_construction_rejects_its_own_unavailable_result() {
        let program = lower(tuple_validation_fixture());
        let mut make = function_named(&program, "make").clone();
        let construction = make.blocks[0].instructions[0].result;
        tuple_elements_mut(&mut make)[0] = construction;

        assert_function_is_well_formed(&program, &make);
    }

    #[test]
    #[should_panic(expected = "a tuple-element projection base has a structural tuple type")]
    fn tuple_projection_rejects_a_non_tuple_base() {
        let program = lower(tuple_validation_fixture());
        let mut read = function_named(&program, "read").clone();
        let non_tuple = read.parameters[1].value;
        *tuple_projection_mut(&mut read).0 = non_tuple;

        assert_function_is_well_formed(&program, &read);
    }

    #[test]
    #[should_panic(expected = "a tuple-element projection ordinal is in range")]
    fn tuple_projection_rejects_an_out_of_range_ordinal() {
        let program = lower(tuple_validation_fixture());
        let mut read = function_named(&program, "read").clone();
        *tuple_projection_mut(&mut read).1 = 2;

        assert_function_is_well_formed(&program, &read);
    }

    #[test]
    #[should_panic(expected = "a tuple-element projection result has its selected element type")]
    fn tuple_projection_rejects_the_wrong_result_type() {
        let program = lower(tuple_validation_fixture());
        let mut read = function_named(&program, "read").clone();
        read.blocks[0].instructions[0].result_type = function_named(&program, "unit").return_type();

        assert_function_is_well_formed(&program, &read);
    }

    #[test]
    #[should_panic(expected = "an instruction result precedes every use in its block")]
    fn tuple_projection_rejects_its_own_unavailable_result() {
        let program = lower(tuple_validation_fixture());
        let mut read = function_named(&program, "read").clone();
        let projection = read.blocks[0].instructions[0].result;
        *tuple_projection_mut(&mut read).0 = projection;

        assert_function_is_well_formed(&program, &read);
    }

    #[test]
    #[should_panic(expected = "a tuple-element update base has a structural tuple type")]
    fn tuple_update_rejects_a_non_tuple_base() {
        let program = lower(tuple_validation_fixture());
        let mut replace = function_named(&program, "replace").clone();
        let non_tuple = replace.parameters[1].value;
        *tuple_update_mut(&mut replace).0 = non_tuple;

        assert_function_is_well_formed(&program, &replace);
    }

    #[test]
    #[should_panic(expected = "a tuple-element update ordinal is in range")]
    fn tuple_update_rejects_an_out_of_range_ordinal() {
        let program = lower(tuple_validation_fixture());
        let mut replace = function_named(&program, "replace").clone();
        *tuple_update_mut(&mut replace).1 = 2;

        assert_function_is_well_formed(&program, &replace);
    }

    #[test]
    #[should_panic(expected = "a tuple-element update replacement has its selected element type")]
    fn tuple_update_rejects_a_wrong_typed_replacement() {
        let program = lower(tuple_validation_fixture());
        let mut replace = function_named(&program, "replace").clone();
        let tuple = replace.parameters[0].value;
        *tuple_update_mut(&mut replace).2 = tuple;

        assert_function_is_well_formed(&program, &replace);
    }

    #[test]
    #[should_panic(expected = "a tuple-element update result preserves its base's structural type")]
    fn tuple_update_rejects_the_wrong_result_type() {
        let program = lower(tuple_validation_fixture());
        let mut replace = function_named(&program, "replace").clone();
        replace.blocks[0].instructions[0].result_type =
            function_named(&program, "unit").return_type();

        assert_function_is_well_formed(&program, &replace);
    }

    #[test]
    #[should_panic(expected = "every generic LIR runtime operand resolves to one exact definition")]
    fn return_rejects_a_value_before_its_definition() {
        let program = lower("func identity(value: Int32) -> Int32 { return value }\n");
        let mut identity = function_named(&program, "identity").clone();
        identity.blocks[0].terminator.kind = GenericLIRTerminatorKind::Return(
            GenericLIRValueID::new(identity.id(), identity.parameters.len()),
        );

        assert_function_is_well_formed(&program, &identity);
    }

    #[test]
    #[should_panic(
        expected = "a generic LIR call supplies exactly one operand per callable parameter"
    )]
    fn call_rejects_the_wrong_arity() {
        let program = lower(
            "func keep(value: Int32) -> Int32 { return value }\n\
             func caller(value: Int32) -> Int32 { return keep(value) }\n",
        );
        let mut caller = function_named(&program, "caller").clone();
        let GenericLIRInstructionKind::Call { arguments, .. } =
            &mut caller.blocks[0].instructions[0].kind
        else {
            panic!("caller should retain its direct call")
        };
        arguments.clear();

        assert_function_is_well_formed(&program, &caller);
    }

    #[test]
    #[should_panic(expected = "a generic LIR call operand has its instantiated parameter type")]
    fn call_rejects_an_operand_with_the_wrong_type() {
        let program = lower(
            "func keep(value: Int32) -> Int32 { return value }\n\
             func caller(value: Int32) -> Int32 { return keep(value) }\n\
             func unit(value: Unit) -> Unit { return value }\n",
        );
        let mut caller = function_named(&program, "caller").clone();
        caller.parameters[0].type_ = function_named(&program, "unit").return_type();

        assert_function_is_well_formed(&program, &caller);
    }

    #[test]
    #[should_panic(
        expected = "a generic LIR call result has its instantiated callable result type"
    )]
    fn call_rejects_a_result_with_the_wrong_type() {
        let program = lower(
            "func keep(value: Int32) -> Int32 { return value }\n\
             func caller(value: Int32) -> Int32 { return keep(value) }\n\
             func unit(value: Unit) -> Unit { return value }\n",
        );
        let mut caller = function_named(&program, "caller").clone();
        caller.blocks[0].instructions[0].result_type =
            function_named(&program, "unit").return_type();

        assert_function_is_well_formed(&program, &caller);
    }

    #[test]
    #[should_panic(expected = "a struct construction initializes every stored field exactly once")]
    fn struct_construction_rejects_a_missing_initializer() {
        let program = lower(struct_construction_fixture());
        let mut make = function_named(&program, "make").clone();
        construction_initializers_mut(&mut make).pop();

        assert_function_is_well_formed(&program, &make);
    }

    #[test]
    #[should_panic(expected = "a constructed struct belongs to its generic LIR program")]
    fn struct_construction_rejects_a_foreign_nominal_identity() {
        let program = lower(struct_construction_fixture());
        let foreign = lower(struct_construction_fixture());
        let foreign_structure = struct_named(&foreign, "Pair").id();
        let mut make = function_named(&program, "make").clone();
        let GenericLIRInstructionKind::ConstructStruct { structure, .. } =
            &mut make.blocks[0].instructions[0].kind
        else {
            panic!("the construction fixture should contain one aggregate instruction")
        };
        *structure = foreign_structure;

        assert_function_is_well_formed(&program, &make);
    }

    #[test]
    #[should_panic(
        expected = "a struct construction preserves exact field identity and declaration order"
    )]
    fn struct_construction_rejects_an_equal_shaped_foreign_field() {
        let program = lower(struct_construction_fixture());
        let foreign_field = struct_named(&program, "Other").fields()[0].id();
        let mut make = function_named(&program, "make").clone();
        construction_initializers_mut(&mut make)[0].field = foreign_field;

        assert_function_is_well_formed(&program, &make);
    }

    #[test]
    #[should_panic(
        expected = "a struct construction preserves exact field identity and declaration order"
    )]
    fn struct_construction_rejects_reordered_fields() {
        let program = lower(struct_construction_fixture());
        let mut make = function_named(&program, "make").clone();
        construction_initializers_mut(&mut make).swap(0, 1);

        assert_function_is_well_formed(&program, &make);
    }

    #[test]
    #[should_panic(expected = "a struct initializer value has its instantiated stored-field type")]
    fn struct_construction_rejects_an_operand_with_the_wrong_type() {
        let program = lower(struct_construction_fixture());
        let mut make = function_named(&program, "make").clone();
        construction_initializers_mut(&mut make)[0].value = make.parameters[1].value;

        assert_function_is_well_formed(&program, &make);
    }

    #[test]
    #[should_panic(
        expected = "a struct construction result instantiates its exact nominal template"
    )]
    fn struct_construction_rejects_the_wrong_nominal_result_type() {
        let program = lower(struct_construction_fixture());
        let foreign_type = struct_named(&program, "Other").type_();
        let mut make = function_named(&program, "make").clone();
        make.blocks[0].instructions[0].result_type = foreign_type;

        assert_function_is_well_formed(&program, &make);
    }

    #[test]
    #[should_panic(expected = "an instruction result precedes every use in its block")]
    fn struct_construction_rejects_its_own_not_yet_available_result() {
        let program = lower(struct_construction_fixture());
        let mut make = function_named(&program, "make").clone();
        let construction_result = make.blocks[0].instructions[0].result;
        construction_initializers_mut(&mut make)[0].value = construction_result;

        assert_function_is_well_formed(&program, &make);
    }

    #[test]
    #[should_panic(expected = "a direct enum occurrence retains its exact nominal type")]
    fn enum_construction_rejects_an_equal_spelled_case_from_another_enum() {
        let program = lower(enum_construction_fixture());
        let foreign_case = enum_named(&program, "Other").cases()[0].id();
        let mut make = function_named(&program, "make").clone();
        let GenericLIRInstructionKind::ConstructEnumCase { case, .. } =
            &mut make.blocks[0].instructions[0].kind
        else {
            panic!("the enum construction fixture should contain one enum instruction")
        };
        *case = foreign_case;

        assert_function_is_well_formed(&program, &make);
    }

    #[test]
    #[should_panic(expected = "an enum construction retains exact owner-qualified case identity")]
    fn enum_construction_rejects_an_unknown_case_ordinal() {
        let program = lower(enum_construction_fixture());
        let owner = enum_named(&program, "Choice").id();
        let mut make = function_named(&program, "make").clone();
        let GenericLIRInstructionKind::ConstructEnumCase { case, .. } =
            &mut make.blocks[0].instructions[0].kind
        else {
            panic!("the enum construction fixture should contain one enum instruction")
        };
        *case = crate::GenericLIREnumCaseID::new(owner, 99);

        assert_function_is_well_formed(&program, &make);
    }

    #[test]
    #[should_panic(expected = "a direct enum occurrence retains its exact nominal type")]
    fn enum_construction_rejects_the_wrong_nominal_result_type() {
        let program = lower(enum_construction_fixture());
        let foreign_type = enum_named(&program, "Other").type_();
        let mut make = function_named(&program, "make").clone();
        make.blocks[0].instructions[0].result_type = foreign_type;

        assert_function_is_well_formed(&program, &make);
    }

    #[test]
    #[should_panic(expected = "an enum construction initializes every payload slot exactly once")]
    fn enum_construction_rejects_a_missing_payload_initializer() {
        let program = lower(payload_enum_construction_fixture());
        let mut make = function_named(&program, "make").clone();
        enum_payload_initializers_mut(&mut make).pop();

        assert_function_is_well_formed(&program, &make);
    }

    #[test]
    #[should_panic(
        expected = "an enum construction preserves exact slot identity and declaration order"
    )]
    fn enum_construction_rejects_reordered_payload_slots() {
        let program = lower(payload_enum_construction_fixture());
        let mut make = function_named(&program, "make").clone();
        enum_payload_initializers_mut(&mut make).swap(0, 1);

        assert_function_is_well_formed(&program, &make);
    }

    #[test]
    #[should_panic(expected = "an enum payload initializer has its instantiated slot type")]
    fn enum_construction_rejects_a_wrong_typed_payload_operand() {
        let program = lower(payload_enum_construction_fixture());
        let mut make = function_named(&program, "make").clone();
        enum_payload_initializers_mut(&mut make)[0].value = make.parameters[1].value;

        assert_function_is_well_formed(&program, &make);
    }

    #[test]
    #[should_panic(
        expected = "a projected field's nominal owner belongs to its generic LIR program"
    )]
    fn field_projection_rejects_a_foreign_field_identity() {
        let program = lower(field_projection_fixture());
        let foreign = lower(field_projection_fixture());
        let foreign_field = struct_named(&foreign, "Pair").fields()[0].id();
        let mut read = function_named(&program, "read").clone();
        *projection_kind_mut(&mut read).1 = foreign_field;

        assert_function_is_well_formed(&program, &read);
    }

    #[test]
    #[should_panic(
        expected = "a projection retains exact field identity and a valid owner-local ordinal"
    )]
    fn field_projection_rejects_an_out_of_range_field_ordinal() {
        let program = lower(field_projection_fixture());
        let pair = struct_named(&program, "Pair");
        let mut read = function_named(&program, "read").clone();
        *projection_kind_mut(&mut read).1 =
            crate::GenericLIRFieldID::new(pair.id(), pair.fields().len());

        assert_function_is_well_formed(&program, &read);
    }

    #[test]
    #[should_panic(
        expected = "a field projection base instantiates its field owner's nominal template"
    )]
    fn field_projection_rejects_an_equal_shaped_foreign_owner() {
        let program = lower(field_projection_fixture());
        let other_field = struct_named(&program, "Other").fields()[0].id();
        let mut read = function_named(&program, "read").clone();
        *projection_kind_mut(&mut read).1 = other_field;

        assert_function_is_well_formed(&program, &read);
    }

    #[test]
    #[should_panic(
        expected = "a field projection base instantiates its field owner's nominal template"
    )]
    fn field_projection_rejects_a_non_struct_base_operand() {
        let program = lower(field_projection_fixture());
        let mut read = function_named(&program, "read").clone();
        let marker = read.parameters[1].value;
        *projection_kind_mut(&mut read).0 = marker;

        assert_function_is_well_formed(&program, &read);
    }

    #[test]
    #[should_panic(expected = "a field projection result has its instantiated stored-field type")]
    fn field_projection_rejects_the_wrong_result_type() {
        let program = lower(field_projection_fixture());
        let wrong_type = struct_named(&program, "Other").type_();
        let mut read = function_named(&program, "read").clone();
        read.blocks[0].instructions[0].result_type = wrong_type;

        assert_function_is_well_formed(&program, &read);
    }

    #[test]
    #[should_panic(expected = "an instruction result precedes every use in its block")]
    fn field_projection_rejects_its_own_not_yet_available_result() {
        let program = lower(field_projection_fixture());
        let mut read = function_named(&program, "read").clone();
        let result = read.blocks[0].instructions[0].result;
        *projection_kind_mut(&mut read).0 = result;

        assert_function_is_well_formed(&program, &read);
    }

    #[test]
    #[should_panic(
        expected = "an updated field's nominal owner belongs to its generic LIR program"
    )]
    fn field_update_rejects_a_foreign_field_identity() {
        let program = lower(field_update_fixture());
        let foreign = lower(field_update_fixture());
        let foreign_field = struct_named(&foreign, "Pair").fields()[0].id();
        let mut replace = function_named(&program, "replace").clone();
        *update_kind_mut(&mut replace).1 = foreign_field;

        assert_function_is_well_formed(&program, &replace);
    }

    #[test]
    #[should_panic(
        expected = "an update retains exact field identity and a valid owner-local ordinal"
    )]
    fn field_update_rejects_an_out_of_range_field_ordinal() {
        let program = lower(field_update_fixture());
        let pair = struct_named(&program, "Pair");
        let mut replace = function_named(&program, "replace").clone();
        *update_kind_mut(&mut replace).1 =
            crate::GenericLIRFieldID::new(pair.id(), pair.fields().len());

        assert_function_is_well_formed(&program, &replace);
    }

    #[test]
    #[should_panic(expected = "a field update replaces only a field declared with `var`")]
    fn field_update_rejects_an_immutable_field() {
        let program = lower(field_update_fixture());
        let immutable = struct_named(&program, "Pair").fields()[1].id();
        let mut replace = function_named(&program, "replace").clone();
        *update_kind_mut(&mut replace).1 = immutable;

        assert_function_is_well_formed(&program, &replace);
    }

    #[test]
    #[should_panic(
        expected = "a field update base instantiates its field owner's nominal template"
    )]
    fn field_update_rejects_an_equal_shaped_foreign_owner() {
        let program = lower(field_update_fixture());
        let other_field = struct_named(&program, "Other").fields()[0].id();
        let mut replace = function_named(&program, "replace").clone();
        *update_kind_mut(&mut replace).1 = other_field;

        assert_function_is_well_formed(&program, &replace);
    }

    #[test]
    #[should_panic(
        expected = "a field update base instantiates its field owner's nominal template"
    )]
    fn field_update_rejects_a_non_struct_base_operand() {
        let program = lower(field_update_fixture());
        let mut replace = function_named(&program, "replace").clone();
        let replacement = replace.parameters[1].value;
        *update_kind_mut(&mut replace).0 = replacement;

        assert_function_is_well_formed(&program, &replace);
    }

    #[test]
    #[should_panic(expected = "a field update replacement has the instantiated stored-field type")]
    fn field_update_rejects_a_replacement_with_the_wrong_type() {
        let program = lower(field_update_fixture());
        let mut replace = function_named(&program, "replace").clone();
        let aggregate = replace.parameters[0].value;
        *update_kind_mut(&mut replace).2 = aggregate;

        assert_function_is_well_formed(&program, &replace);
    }

    #[test]
    #[should_panic(expected = "a field update result preserves the exact applied nominal type")]
    fn field_update_rejects_the_wrong_nominal_result_type() {
        let program = lower(field_update_fixture());
        let wrong_type = struct_named(&program, "Other").type_();
        let mut replace = function_named(&program, "replace").clone();
        replace.blocks[0].instructions[0].result_type = wrong_type;

        assert_function_is_well_formed(&program, &replace);
    }

    #[test]
    #[should_panic(expected = "an instruction result precedes every use in its block")]
    fn field_update_rejects_its_own_not_yet_available_result_as_base() {
        let program = lower(field_update_fixture());
        let mut replace = function_named(&program, "replace").clone();
        let result = replace.blocks[0].instructions[0].result;
        *update_kind_mut(&mut replace).0 = result;

        assert_function_is_well_formed(&program, &replace);
    }

    #[test]
    #[should_panic(expected = "an instruction result precedes every use in its block")]
    fn field_update_rejects_its_own_not_yet_available_result_as_replacement() {
        let program = lower(field_update_fixture());
        let mut replace = function_named(&program, "replace").clone();
        let result = replace.blocks[0].instructions[0].result;
        *update_kind_mut(&mut replace).2 = result;

        assert_function_is_well_formed(&program, &replace);
    }

    #[test]
    fn kernel_call_contract_accepts_the_exact_widening_signature_at_publication() {
        let mut program = lower(kernel_call_fixture());
        let mut caller = function_named(&program, "caller").clone();
        replace_result_with_widening_call(&mut caller);

        program.replace_test_function(caller);
    }

    #[test]
    #[should_panic(
        expected = "a generic LIR kernel call supplies exactly one operand per intrinsic parameter"
    )]
    fn kernel_call_publication_rejects_the_wrong_arity() {
        let mut program = lower(kernel_call_fixture());
        let mut caller = function_named(&program, "caller").clone();
        replace_result_with_widening_call(&mut caller);
        let GenericLIRInstructionKind::Call { arguments, .. } =
            &mut caller.blocks[0].instructions[0].kind
        else {
            unreachable!("the helper installs a kernel call")
        };
        arguments.clear();

        program.replace_test_function(caller);
    }

    #[test]
    #[should_panic(expected = "a generic LIR kernel-call operand has its intrinsic parameter type")]
    fn kernel_call_publication_rejects_the_wrong_operand_type() {
        let mut program = lower(kernel_call_fixture());
        let unit_type = function_named(&program, "unit").return_type();
        let mut caller = function_named(&program, "caller").clone();
        replace_result_with_widening_call(&mut caller);
        caller.parameters[0].type_ = unit_type;

        program.replace_test_function(caller);
    }

    #[test]
    #[should_panic(expected = "a generic LIR kernel-call result has its intrinsic result type")]
    fn kernel_call_publication_rejects_the_wrong_result_type() {
        let mut program = lower(kernel_call_fixture());
        let unit_type = function_named(&program, "unit").return_type();
        let mut caller = function_named(&program, "caller").clone();
        replace_result_with_widening_call(&mut caller);
        caller.blocks[0].instructions[0].result_type = unit_type;

        program.replace_test_function(caller);
    }

    #[test]
    fn every_executable_binary_int32_identity_accepts_its_exact_generic_contract() {
        for intrinsic in executable_binary_int32_intrinsics() {
            let program = executable_binary_int32_kernel_program(intrinsic);
            let function = function_named(&program, "kernel_binary");
            let GenericLIRInstructionKind::Call {
                callable,
                arguments,
                ..
            } = &function.blocks[0].instructions[0].kind
            else {
                panic!("the fixture should contain an executable binary kernel call")
            };
            assert_eq!(
                *callable,
                GenericLIRCallableReference::KernelIntrinsic(intrinsic)
            );
            assert_eq!(
                arguments,
                &[function.parameters[0].value, function.parameters[1].value]
            );
            let dump = crate::dump_lir_program(&program);
            assert!(
                dump.contains(intrinsic.stable_code()),
                "the generic LIR dump should retain `{}`:\n{dump}",
                intrinsic.stable_code()
            );
        }
    }

    #[test]
    fn every_executable_binary_int32_identity_rejects_wrong_generic_arity() {
        assert_each_executable_binary_int32_mutation_fails(
            |function| {
                binary_kernel_arguments_mut(function).pop();
            },
            "a generic LIR kernel call supplies exactly one operand per intrinsic parameter",
        );
    }

    #[test]
    fn every_executable_binary_int32_identity_rejects_wrong_generic_left_operand() {
        assert_each_executable_binary_int32_mutation_fails(
            |function| {
                let wrong = function.parameters[2].value;
                binary_kernel_arguments_mut(function)[0] = wrong;
            },
            "a generic LIR kernel-call operand has its intrinsic parameter type",
        );
    }

    #[test]
    fn every_executable_binary_int32_identity_rejects_wrong_generic_right_operand() {
        assert_each_executable_binary_int32_mutation_fails(
            |function| {
                let wrong = function.parameters[2].value;
                binary_kernel_arguments_mut(function)[1] = wrong;
            },
            "a generic LIR kernel-call operand has its intrinsic parameter type",
        );
    }

    #[test]
    fn every_executable_binary_int32_identity_rejects_wrong_generic_result() {
        assert_each_executable_binary_int32_mutation_fails(
            |function| {
                let wrong = function.parameters[2].type_;
                function.blocks[0].instructions[0].result_type = wrong;
                // Keep the outgoing edge well typed so validation reaches the
                // kernel result contract before reporting an unrelated CFG fact.
                function.blocks[1].parameters[0].type_ = wrong;
            },
            "a generic LIR kernel-call result has its intrinsic result type",
        );
    }

    #[test]
    #[should_panic(expected = "a returned value has its enclosing function's result type")]
    fn return_rejects_a_value_with_the_wrong_type() {
        let program = lower(
            "func integer() -> Int32 { return 0 }\n\
             func unit(value: Unit) -> Unit { return value }\n",
        );
        let mut integer = function_named(&program, "integer").clone();
        integer.return_type = function_named(&program, "unit").return_type();

        assert_function_is_well_formed(&program, &integer);
    }

    #[test]
    fn generic_identity_unit_uses_its_instantiated_signature() {
        let program = lower(
            "func identity<T>(value: T) -> T { return value }\n\
             func apply(value: Unit) -> Unit { return identity<Unit>(value) }\n",
        );

        assert_function_is_well_formed(&program, function_named(&program, "apply"));
    }

    #[test]
    fn generic_forwarding_accepts_caller_context_before_the_target_telescope() {
        let mut program = lower(
            "func identity<T>(value: T) -> T { return value }\n\
             func relay<U>(value: U) -> U { return identity<U>(value) }\n",
        );
        let identity_generic = enclosing_generic_named(&program, "identity");
        let relay_generic = enclosing_generic_named(&program, "relay");
        let relay = function_named(&program, "relay");
        let relay_argument = relay.parameters()[0].type_().term();
        let original_call = &relay.blocks()[0].instructions()[0];
        let GenericLIRInstructionKind::Call {
            callable: GenericLIRCallableReference::Function(original_reference),
            ..
        } = original_call.kind()
        else {
            panic!("relay should retain its generic call")
        };
        let template = original_reference.template();
        let empty = program.empty_environment();

        let caller_context =
            program.append_test_environment(GenericLIRSubstitutionEnvironmentKind::Frame {
                parent: empty,
                generic: crate::GenericLIRGenericReference::new(relay_generic, empty),
                arguments: vec![relay_argument],
                evidence: Vec::new(),
            });
        let target_context =
            program.append_test_environment(GenericLIRSubstitutionEnvironmentKind::Frame {
                parent: caller_context,
                generic: crate::GenericLIRGenericReference::new(identity_generic, caller_context),
                arguments: vec![relay_argument],
                evidence: Vec::new(),
            });
        let mut relay = function_named(&program, "relay").clone();
        let GenericLIRInstructionKind::Call { callable, .. } =
            &mut relay.blocks[0].instructions[0].kind
        else {
            panic!("relay should retain its generic call")
        };
        *callable = GenericLIRCallableReference::Function(GenericLIRFunctionReference::new(
            template,
            target_context,
        ));

        assert_function_is_well_formed(&program, &relay);
    }

    #[test]
    #[should_panic(
        expected = "a function-call environment applies exactly the target template's generic telescope"
    )]
    fn generic_call_rejects_an_environment_for_the_wrong_occurrence() {
        let program = lower(
            "func identity<T>(value: T) -> T { return value }\n\
             func alternate<U>(value: U) -> U { return value }\n\
             func apply(value: Unit) -> Unit { return identity<Unit>(value) }\n\
             func apply_alternate(value: Unit) -> Unit { return alternate<Unit>(value) }\n",
        );
        let alternate_call = &function_named(&program, "apply_alternate").blocks[0].instructions[0];
        let GenericLIRInstructionKind::Call {
            callable: GenericLIRCallableReference::Function(alternate_reference),
            ..
        } = alternate_call.kind()
        else {
            panic!("apply_alternate should retain its generic call")
        };
        let mut apply = function_named(&program, "apply").clone();
        let GenericLIRInstructionKind::Call { callable, .. } =
            &mut apply.blocks[0].instructions[0].kind
        else {
            panic!("apply should retain its generic call")
        };
        let GenericLIRCallableReference::Function(reference) = *callable else {
            panic!("apply should call the identity function template")
        };
        *callable = GenericLIRCallableReference::Function(GenericLIRFunctionReference::new(
            reference.template(),
            alternate_reference.environment(),
        ));

        assert_function_is_well_formed(&program, &apply);
    }

    fn function_named<'program>(
        program: &'program GenericLIRProgram,
        name: &str,
    ) -> &'program GenericLIRFunction {
        program
            .functions()
            .iter()
            .find(|function| {
                program
                    .declaration(function.declaration())
                    .and_then(|declaration| program.binding(declaration.binding()))
                    .and_then(|binding| binding.name().text())
                    == Some(name)
            })
            .unwrap_or_else(|| panic!("{name} should lower to a function"))
    }

    fn struct_named<'program>(
        program: &'program GenericLIRProgram,
        name: &str,
    ) -> &'program crate::GenericLIRStructDefinition {
        program
            .struct_definitions()
            .iter()
            .find(|definition| {
                program
                    .declaration(definition.declaration())
                    .and_then(|declaration| program.binding(declaration.binding()))
                    .and_then(|binding| binding.name().text())
                    == Some(name)
            })
            .unwrap_or_else(|| panic!("{name} should lower to a struct definition"))
    }

    fn enum_named<'program>(
        program: &'program GenericLIRProgram,
        name: &str,
    ) -> &'program crate::GenericLIREnumDefinition {
        program
            .enum_definitions()
            .iter()
            .find(|definition| {
                program
                    .declaration(definition.declaration())
                    .and_then(|declaration| program.binding(declaration.binding()))
                    .and_then(|binding| binding.name().text())
                    == Some(name)
            })
            .unwrap_or_else(|| panic!("{name} should lower to an enum definition"))
    }

    fn construction_initializers_mut(
        function: &mut GenericLIRFunction,
    ) -> &mut Vec<GenericLIRStructFieldInitializer> {
        let GenericLIRInstructionKind::ConstructStruct { initializers, .. } =
            &mut function.blocks[0].instructions[0].kind
        else {
            panic!("the construction fixture should contain one aggregate instruction")
        };
        initializers
    }

    fn enum_payload_initializers_mut(
        function: &mut GenericLIRFunction,
    ) -> &mut Vec<crate::GenericLIREnumPayloadInitializer> {
        function
            .blocks
            .iter_mut()
            .flat_map(|block| &mut block.instructions)
            .find_map(|instruction| match &mut instruction.kind {
                GenericLIRInstructionKind::ConstructEnumCase { initializers, .. } => {
                    Some(initializers)
                }
                _ => None,
            })
            .expect("the payload fixture should contain one enum construction")
    }

    fn tuple_elements_mut(function: &mut GenericLIRFunction) -> &mut Vec<GenericLIRValueID> {
        let GenericLIRInstructionKind::ConstructTuple { elements } =
            &mut function.blocks[0].instructions[0].kind
        else {
            panic!("the tuple fixture should contain one tuple construction")
        };
        elements
    }

    fn tuple_projection_mut(
        function: &mut GenericLIRFunction,
    ) -> (&mut GenericLIRValueID, &mut usize) {
        let GenericLIRInstructionKind::ProjectTupleElement { base, ordinal } =
            &mut function.blocks[0].instructions[0].kind
        else {
            panic!("the tuple fixture should contain one tuple projection")
        };
        (base, ordinal)
    }

    fn tuple_update_mut(
        function: &mut GenericLIRFunction,
    ) -> (&mut GenericLIRValueID, &mut usize, &mut GenericLIRValueID) {
        let GenericLIRInstructionKind::UpdateTupleElement {
            base,
            ordinal,
            value,
        } = &mut function.blocks[0].instructions[0].kind
        else {
            panic!("the tuple fixture should contain one tuple update")
        };
        (base, ordinal, value)
    }

    fn projection_kind_mut(
        function: &mut GenericLIRFunction,
    ) -> (&mut GenericLIRValueID, &mut crate::GenericLIRFieldID) {
        let GenericLIRInstructionKind::ProjectField { base, field } =
            &mut function.blocks[0].instructions[0].kind
        else {
            panic!("the projection fixture should contain one field-read instruction")
        };
        (base, field)
    }

    fn update_kind_mut(
        function: &mut GenericLIRFunction,
    ) -> (
        &mut GenericLIRValueID,
        &mut crate::GenericLIRFieldID,
        &mut GenericLIRValueID,
    ) {
        let GenericLIRInstructionKind::UpdateField { base, field, value } =
            &mut function.blocks[0].instructions[0].kind
        else {
            panic!("the update fixture should contain one field-rebuilding instruction")
        };
        (base, field, value)
    }

    fn struct_construction_fixture() -> &'static str {
        "struct Pair { let value: Int32\n let marker: Unit }\n\
         struct Other { let value: Int32\n let marker: Unit }\n\
         func make(value: Int32, marker: Unit) -> Pair {\n\
             return Pair(value: value, marker: marker)\n\
         }\n"
    }

    fn enum_construction_fixture() -> &'static str {
        "enum Choice { case Same }\n\
         enum Other { case Same }\n\
         func make() -> Choice { return Choice.Same() }\n"
    }

    fn payload_enum_construction_fixture() -> &'static str {
        "enum Choice { case Pair(Int32, Bool) }\n\
         func make(value: Int32, marker: Bool) -> Choice {\n\
             return Choice.Pair(value, marker)\n\
         }\n"
    }

    fn tuple_validation_fixture() -> &'static str {
        "func make(value: Int32, marker: Unit) -> Tuple<Int32, Unit> {\n\
             return (value, marker)\n\
         }\n\
         func read(pair: Tuple<Int32, Unit>, non_tuple: Int32) -> Int32 {\n\
             return pair.0\n\
         }\n\
         func replace(pair: Tuple<Int32, Unit>, replacement: Int32) \
             -> Tuple<Int32, Unit> {\n\
             var result = pair\n\
             result.0 = replacement\n\
             return result\n\
         }\n\
         func unit() -> Unit { return () }\n\
         func integer() -> Int32 { return 0 }\n"
    }

    fn field_projection_fixture() -> &'static str {
        "struct Pair { let value: Int32\n let marker: Unit }\n\
         struct Other { let value: Int32\n let marker: Unit }\n\
         func read(pair: Pair, marker: Unit) -> Int32 {\n\
             return pair.value\n\
         }\n"
    }

    fn field_update_fixture() -> &'static str {
        "struct Pair { var value: Int32\n let fixed: Int32 }\n\
         struct Other { var value: Int32\n let fixed: Int32 }\n\
         func replace(pair: Pair, replacement: Int32) -> Pair {\n\
             var result = pair\n\
             result.value = replacement\n\
             return result\n\
         }\n"
    }

    fn executable_binary_int32_intrinsics() -> [GenericLIRKernelIntrinsic; 6] {
        [
            GenericLIRKernelIntrinsic::CheckedAddInt32,
            GenericLIRKernelIntrinsic::CheckedSubtractInt32,
            GenericLIRKernelIntrinsic::CheckedMultiplyInt32,
            GenericLIRKernelIntrinsic::CheckedDivideInt32,
            GenericLIRKernelIntrinsic::CheckedRemainderInt32,
            GenericLIRKernelIntrinsic::SignedLessThanInt32,
        ]
    }

    fn assert_each_executable_binary_int32_mutation_fails(
        mutate: impl Fn(&mut GenericLIRFunction),
        expected: &str,
    ) {
        for intrinsic in executable_binary_int32_intrinsics() {
            let mut program = executable_binary_int32_kernel_program(intrinsic);
            let mut function = function_named(&program, "kernel_binary").clone();
            mutate(&mut function);
            let panic = catch_unwind(AssertUnwindSafe(|| {
                program.replace_test_function(function);
            }))
            .unwrap_err();
            let message = panic_message(panic);
            assert!(
                message.contains(expected),
                "{intrinsic:?} should fail with `{expected}`, got `{message}`"
            );
        }
    }

    fn binary_kernel_arguments_mut(
        function: &mut GenericLIRFunction,
    ) -> &mut Vec<GenericLIRValueID> {
        let GenericLIRInstructionKind::Call {
            callable: GenericLIRCallableReference::KernelIntrinsic(_),
            arguments,
            ..
        } = &mut function.blocks[0].instructions[0].kind
        else {
            panic!("the binary Int32 fixture should contain one kernel call")
        };
        arguments
    }

    fn panic_message(payload: Box<dyn Any + Send>) -> String {
        match payload.downcast::<String>() {
            Ok(message) => *message,
            Err(payload) => payload
                .downcast::<&'static str>()
                .map(|message| (*message).to_owned())
                .unwrap_or_else(|_| "non-string panic payload".to_owned()),
        }
    }

    fn enclosing_generic_named(program: &GenericLIRProgram, name: &str) -> GenericLIRGenericID {
        let function = function_named(program, name);
        let declaration = program
            .declaration(function.declaration())
            .expect("the function declaration should resolve");
        let outer = declaration
            .outer_content()
            .and_then(|outer| program.declaration(outer))
            .expect("the named fixture should retain its generic wrapper");
        let GenericLIRDeclarationKind::Generic(generic) = outer.kind() else {
            panic!("the named fixture should be immediately enclosed by a generic wrapper")
        };
        generic
    }

    /// Replaces the fixture's integer constant with the exact widening kernel call.
    fn replace_result_with_widening_call(function: &mut GenericLIRFunction) {
        let argument = function.parameters[0].value;
        function.blocks[0].instructions[0].kind = GenericLIRInstructionKind::Call {
            callable: GenericLIRCallableReference::KernelIntrinsic(
                crate::GenericLIRKernelIntrinsic::WidenInt32ToInt,
            ),
            arguments: vec![argument],
            authorization: LIRCallAuthorization::Unmarked,
        };
    }

    /// Returns source whose types let white-box tests construct a valid kernel call.
    fn kernel_call_fixture() -> &'static str {
        "func caller(value: Int32) -> Int { return 0 }\n\
         func unit(value: Unit) -> Unit { return value }\n"
    }

    fn array_validation_fixture() -> &'static str {
        "func make(first: Int32, second: Int32, marker: Unit) -> Array<2, Int32> {\n\
             return [first, second]\n\
         }\n\
         func count(first: Int32, second: Int32) -> Int {\n\
             return make(first, second, ()).count\n\
         }\n\
         func select(values: Array<2, Int32>, index: Int, scalar: Int32) -> Int32 {\n\
             return values[index]\n\
         }\n\
         func known(values: Array<2, Int32>) -> Int32 {\n\
             return values[1]\n\
         }\n"
    }

    #[derive(Clone, Copy)]
    enum ArrayCase {
        Construct,
        Count,
        Check,
        Select,
    }

    fn array_instruction(
        function: &GenericLIRFunction,
        expected: ArrayCase,
    ) -> &GenericLIRInstruction {
        function
            .blocks
            .iter()
            .flat_map(|block| &block.instructions)
            .find(|instruction| array_instruction_matches(instruction, expected))
            .expect("the fixture should contain the requested Array operation")
    }

    fn array_instruction_mut(
        function: &mut GenericLIRFunction,
        expected: ArrayCase,
    ) -> &mut GenericLIRInstruction {
        function
            .blocks
            .iter_mut()
            .flat_map(|block| &mut block.instructions)
            .find(|instruction| array_instruction_matches(instruction, expected))
            .expect("the fixture should contain the requested Array operation")
    }

    fn array_instruction_matches(instruction: &GenericLIRInstruction, expected: ArrayCase) -> bool {
        matches!(
            (&instruction.kind, expected),
            (
                GenericLIRInstructionKind::ConstructArray { .. },
                ArrayCase::Construct
            ) | (
                GenericLIRInstructionKind::ArrayCount { .. },
                ArrayCase::Count
            ) | (
                GenericLIRInstructionKind::CheckArrayIndex { .. },
                ArrayCase::Check
            ) | (
                GenericLIRInstructionKind::SelectArrayElement { .. },
                ArrayCase::Select
            )
        )
    }

    fn lower(text: &str) -> GenericLIRProgram {
        let fixture = crate::semantic_test_support::StandardKernelModule::parse(
            "generic-validation-unit.lace",
            text,
        );
        let checked = lace_sema::check_module(fixture.kernel_input(), fixture.module())
            .expect("the generic validation fixture should pass semantic checking");
        crate::lower_checked_program(&checked)
            .expect("the struct-free validation fixture should lower to generic LIR")
    }

    fn lower_with_core(text: &str) -> GenericLIRProgram {
        let fixture = crate::semantic_test_support::StandardCoreModule::parse(
            "generic-array-validation-unit.lace",
            text,
        );
        let checked = fixture
            .check()
            .expect("the generic Array validation fixture should pass semantic checking");
        crate::lower_checked_program(&checked)
            .expect("the generic Array validation fixture should lower to generic LIR")
    }
}
