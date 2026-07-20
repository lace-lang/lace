//! Structural validation for sealed monomorphic LIR.
//!
//! Sealing is the publication boundary between compiler-owned specialization
//! state and backend-facing runtime code. Backends must be able to trust more
//! than owner-qualified handles: every operand must denote an earlier SSA
//! definition of the expected type, every direct call must agree with its exact
//! target signature, and every returned value must agree with its function.
//!
//! A per-function **value-type ledger** establishes those facts while walking
//! instructions in presentation order. That ordering is the intentional
//! pre-CFG dominance contract: once the IR gains arbitrary control flow, the
//! ledger must be driven by the explicit CFG and dominance relation instead.

use std::collections::HashMap;

use super::{
    MonomorphicLIRCallable, MonomorphicLIRFunction, MonomorphicLIRFunctionID,
    MonomorphicLIRInstruction, MonomorphicLIRInstructionKind, MonomorphicLIRKernelIntrinsic,
    MonomorphicLIRProgram, MonomorphicLIRTerminatorKind, MonomorphicLIRType, MonomorphicLIRValueID,
};

impl MonomorphicLIRProgram {
    /// Proves the backend-facing ownership, SSA, type, and call contracts.
    pub(super) fn assert_structural_invariants(&self) {
        for (index, function) in self.functions.iter().enumerate() {
            assert_eq!(
                function.id,
                MonomorphicLIRFunctionID::new(self.id, index),
                "a sealed function occupies its program-owned arena position"
            );
            self.assert_function_invariants(function);
        }

        for root in &self.roots {
            self.function(*root)
                .expect("a monomorphic root belongs to its sealed program");
        }
    }

    /// Validates one function under its own SSA identity and type namespace.
    fn assert_function_invariants(&self, function: &MonomorphicLIRFunction) {
        let mut values = ValueTypeLedger::new(function.id);
        for parameter in &function.parameters {
            values.define(parameter.value, parameter.type_);
        }

        // Evidence is retained as metadata rather than executable code. Its
        // function targets must resolve now, while a kernel target may remain
        // descriptive until static requirement calls consume the table.
        for evidence in &function.evidence {
            for target in &evidence.requirement_targets {
                if let MonomorphicLIRCallable::Function(target) = target {
                    self.function(*target)
                        .expect("monomorphic evidence targets its sealed program");
                }
            }
        }

        for block in &function.blocks {
            for instruction in &block.instructions {
                self.assert_instruction_invariants(function, &values, instruction);
                values.define(instruction.result, instruction.result_type);
            }

            let MonomorphicLIRTerminatorKind::Return(returned) = block.terminator.kind;
            let returned_type = values.type_of(returned);
            assert_eq!(
                returned_type, function.return_type,
                "a sealed return operand has its function's declared result type"
            );
        }
    }

    /// Checks an operation before its result enters the value-type ledger.
    fn assert_instruction_invariants(
        &self,
        function: &MonomorphicLIRFunction,
        values: &ValueTypeLedger,
        instruction: &MonomorphicLIRInstruction,
    ) {
        assert_eq!(
            instruction.result.function, function.id,
            "a sealed instruction defines a value owned by its function"
        );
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
                    .function(*target)
                    .expect("a monomorphic call targets its sealed program");
                assert_eq!(
                    arguments.len(),
                    target.parameters.len(),
                    "a sealed direct call supplies exactly one operand per target parameter"
                );
                for (argument, parameter) in arguments.iter().zip(&target.parameters) {
                    assert_eq!(
                        values.type_of(*argument),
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
                callable:
                    MonomorphicLIRCallable::KernelIntrinsic(
                        MonomorphicLIRKernelIntrinsic::WidenInt32ToInt,
                    ),
                ..
            } => panic!("sealed runtime calls exclude WidenInt32ToInt until Int is representable"),
        }
    }
}

/// The types of SSA values already defined in one exact function.
struct ValueTypeLedger {
    function: MonomorphicLIRFunctionID,
    types: HashMap<MonomorphicLIRValueID, MonomorphicLIRType>,
}

impl ValueTypeLedger {
    /// Starts an empty ledger for one function-owned SSA namespace.
    fn new(function: MonomorphicLIRFunctionID) -> Self {
        Self {
            function,
            types: HashMap::new(),
        }
    }

    /// Records one fresh value definition of its exact runtime type.
    fn define(&mut self, value: MonomorphicLIRValueID, type_: MonomorphicLIRType) {
        assert_eq!(
            value.function, self.function,
            "a sealed SSA definition belongs to its containing function"
        );
        assert!(
            self.types.insert(value, type_).is_none(),
            "a sealed SSA value is defined exactly once"
        );
    }

    /// Returns the type of an earlier definition owned by this function.
    fn type_of(&self, value: MonomorphicLIRValueID) -> MonomorphicLIRType {
        assert_eq!(
            value.function, self.function,
            "a sealed SSA operand belongs to its containing function"
        );
        *self
            .types
            .get(&value)
            .expect("a sealed SSA operand is defined before its presentation-order use")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::monomorphic::MonomorphicLIRProgramID;
    use crate::{
        MonomorphicLIRBlock, MonomorphicLIRFunctionOrigin, MonomorphicLIRInstruction,
        MonomorphicLIRParameter, MonomorphicLIRTerminator,
    };

    #[test]
    fn a_well_typed_unit_call_satisfies_every_sealed_invariant() {
        valid_unit_call_program().assert_structural_invariants();
    }

    #[test]
    #[should_panic(
        expected = "a sealed direct call supplies exactly one operand per target parameter"
    )]
    fn direct_calls_require_exact_arity() {
        let mut program = valid_unit_call_program();
        call_arguments_mut(&mut program).clear();
        program.assert_structural_invariants();
    }

    #[test]
    #[should_panic(expected = "a sealed direct-call operand has its target parameter's type")]
    fn direct_call_operands_must_match_parameter_types() {
        let mut program = valid_unit_call_program();
        caller_mut(&mut program).parameters[0].type_ = MonomorphicLIRType::Int32;
        program.assert_structural_invariants();
    }

    #[test]
    #[should_panic(expected = "a sealed direct-call result has its target function's result type")]
    fn direct_call_results_must_match_target_results() {
        let mut program = valid_unit_call_program();
        call_mut(&mut program).result_type = MonomorphicLIRType::Int32;
        program.assert_structural_invariants();
    }

    #[test]
    #[should_panic(expected = "a sealed return operand has its function's declared result type")]
    fn returns_must_match_function_results() {
        let mut program = valid_unit_call_program();
        caller_mut(&mut program).return_type = MonomorphicLIRType::Int32;
        program.assert_structural_invariants();
    }

    #[test]
    #[should_panic(expected = "a sealed SSA operand is defined before its presentation-order use")]
    fn operands_must_have_an_earlier_definition() {
        let mut program = valid_unit_call_program();
        let caller = caller_mut(&mut program);
        let undefined = MonomorphicLIRValueID::new(caller.id, 2);
        let MonomorphicLIRInstructionKind::Call { arguments, .. } =
            &mut caller.blocks[0].instructions[0].kind
        else {
            panic!("the fixture should contain a direct call")
        };
        arguments[0] = undefined;
        program.assert_structural_invariants();
    }

    #[test]
    #[should_panic(expected = "a sealed SSA operand belongs to its containing function")]
    fn operands_cannot_cross_function_owners() {
        let mut program = valid_unit_call_program();
        let foreign_value = program.functions[0].parameters[0].value;
        call_arguments_mut(&mut program)[0] = foreign_value;
        program.assert_structural_invariants();
    }

    #[test]
    #[should_panic(expected = "a sealed SSA value is defined exactly once")]
    fn definitions_must_have_distinct_ssa_identities() {
        let mut program = valid_unit_call_program();
        let caller = caller_mut(&mut program);
        caller.blocks[0].instructions[0].result = caller.parameters[0].value;
        program.assert_structural_invariants();
    }

    #[test]
    #[should_panic(expected = "a sealed Unit constant has the Unit result type")]
    fn unit_constants_require_the_unit_type() {
        let mut program = valid_unit_call_program();
        let instruction = call_mut(&mut program);
        instruction.kind = MonomorphicLIRInstructionKind::UnitConstant;
        instruction.result_type = MonomorphicLIRType::Int32;
        program.assert_structural_invariants();
    }

    #[test]
    #[should_panic(expected = "a sealed Boolean constant has the Bool result type")]
    fn boolean_constants_require_the_bool_type() {
        let mut program = valid_boolean_program();
        let instruction = &mut program.functions[0].blocks[0].instructions[0];
        instruction.result_type = MonomorphicLIRType::Int32;
        program.assert_structural_invariants();
    }

    #[test]
    #[should_panic(expected = "a sealed integer constant has the Int32 result type")]
    fn integer_constants_require_the_int32_type() {
        let mut program = valid_unit_call_program();
        call_mut(&mut program).kind = MonomorphicLIRInstructionKind::IntegerConstant(0);
        program.assert_structural_invariants();
    }

    #[test]
    #[should_panic(expected = "sealed runtime calls exclude WidenInt32ToInt")]
    fn unrepresentable_kernel_calls_cannot_enter_sealed_runtime_code() {
        let mut program = valid_unit_call_program();
        let argument = caller_parameter(&program);
        let instruction = call_mut(&mut program);
        instruction.kind = MonomorphicLIRInstructionKind::Call {
            callable: MonomorphicLIRCallable::KernelIntrinsic(
                MonomorphicLIRKernelIntrinsic::WidenInt32ToInt,
            ),
            arguments: vec![argument],
        };
        program.assert_structural_invariants();
    }

    fn valid_unit_call_program() -> MonomorphicLIRProgram {
        let id = MonomorphicLIRProgramID(u64::MAX);
        let callee_id = MonomorphicLIRFunctionID::new(id, 0);
        let caller_id = MonomorphicLIRFunctionID::new(id, 1);
        let callee_parameter = MonomorphicLIRValueID::new(callee_id, 0);
        let caller_parameter = MonomorphicLIRValueID::new(caller_id, 0);
        let call_result = MonomorphicLIRValueID::new(caller_id, 1);
        let callee = MonomorphicLIRFunction {
            id: callee_id,
            display_name: "keep".to_owned(),
            linkage_name: "keep".to_owned(),
            origin: MonomorphicLIRFunctionOrigin::Root { source_span: None },
            source_span: None,
            evidence: Vec::new(),
            parameters: vec![unit_parameter("value", callee_parameter)],
            return_type: MonomorphicLIRType::Unit,
            blocks: vec![returning_block(callee_parameter)],
        };
        let caller = MonomorphicLIRFunction {
            id: caller_id,
            display_name: "caller".to_owned(),
            linkage_name: "caller".to_owned(),
            origin: MonomorphicLIRFunctionOrigin::Root { source_span: None },
            source_span: None,
            evidence: Vec::new(),
            parameters: vec![unit_parameter("value", caller_parameter)],
            return_type: MonomorphicLIRType::Unit,
            blocks: vec![MonomorphicLIRBlock {
                name: "entry".to_owned(),
                source_span: None,
                instructions: vec![MonomorphicLIRInstruction {
                    result: call_result,
                    result_type: MonomorphicLIRType::Unit,
                    source_span: None,
                    kind: MonomorphicLIRInstructionKind::Call {
                        callable: MonomorphicLIRCallable::Function(callee_id),
                        arguments: vec![caller_parameter],
                    },
                }],
                terminator: MonomorphicLIRTerminator {
                    source_span: None,
                    kind: MonomorphicLIRTerminatorKind::Return(call_result),
                },
            }],
        };

        MonomorphicLIRProgram {
            id,
            roots: vec![callee_id, caller_id],
            functions: vec![callee, caller],
        }
    }

    fn valid_boolean_program() -> MonomorphicLIRProgram {
        let id = MonomorphicLIRProgramID(u64::MAX);
        let function_id = MonomorphicLIRFunctionID::new(id, 0);
        let result = MonomorphicLIRValueID::new(function_id, 0);
        let function = MonomorphicLIRFunction {
            id: function_id,
            display_name: "truth".to_owned(),
            linkage_name: "truth".to_owned(),
            origin: MonomorphicLIRFunctionOrigin::Root { source_span: None },
            source_span: None,
            evidence: Vec::new(),
            parameters: Vec::new(),
            return_type: MonomorphicLIRType::Bool,
            blocks: vec![MonomorphicLIRBlock {
                name: "entry".to_owned(),
                source_span: None,
                instructions: vec![MonomorphicLIRInstruction {
                    result,
                    result_type: MonomorphicLIRType::Bool,
                    source_span: None,
                    kind: MonomorphicLIRInstructionKind::BooleanConstant(true),
                }],
                terminator: MonomorphicLIRTerminator {
                    source_span: None,
                    kind: MonomorphicLIRTerminatorKind::Return(result),
                },
            }],
        };

        MonomorphicLIRProgram {
            id,
            roots: vec![function_id],
            functions: vec![function],
        }
    }

    fn unit_parameter(name: &str, value: MonomorphicLIRValueID) -> MonomorphicLIRParameter {
        MonomorphicLIRParameter {
            name: name.to_owned(),
            value,
            type_: MonomorphicLIRType::Unit,
        }
    }

    fn returning_block(value: MonomorphicLIRValueID) -> MonomorphicLIRBlock {
        MonomorphicLIRBlock {
            name: "entry".to_owned(),
            source_span: None,
            instructions: Vec::new(),
            terminator: MonomorphicLIRTerminator {
                source_span: None,
                kind: MonomorphicLIRTerminatorKind::Return(value),
            },
        }
    }

    fn caller_mut(program: &mut MonomorphicLIRProgram) -> &mut MonomorphicLIRFunction {
        &mut program.functions[1]
    }

    fn call_mut(program: &mut MonomorphicLIRProgram) -> &mut MonomorphicLIRInstruction {
        &mut caller_mut(program).blocks[0].instructions[0]
    }

    fn call_arguments_mut(program: &mut MonomorphicLIRProgram) -> &mut Vec<MonomorphicLIRValueID> {
        let MonomorphicLIRInstructionKind::Call { arguments, .. } = &mut call_mut(program).kind
        else {
            panic!("the fixture should contain a direct call")
        };
        arguments
    }

    fn caller_parameter(program: &MonomorphicLIRProgram) -> MonomorphicLIRValueID {
        program.functions[1].parameters[0].value
    }
}
