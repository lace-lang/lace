//! Kernel-call proof over the private, closed type-specialization draft.
//!
//! Generic LIR has already proved each call against the same identity-owned
//! contract, but specialization changes every type and value representation.
//! Before that private graph can approach monomorphic publication, this module
//! inventories its closed SSA types and independently proves kernel arity,
//! operand types, and result types. It does not decide native executability;
//! monomorphic sealing separately checks runtime readiness after this proof.
//!

use std::collections::HashMap;

use crate::{
    CanonicalSpecializationTermKind, CanonicalSpecializationValue, GenericLIRBuiltinType,
    LIRKernelValueType,
};

use super::{
    TypeSpecializationDraft, TypeSpecializedCallable, TypeSpecializedInstructionKind,
    TypeSpecializedType, TypeSpecializedValueID,
};

impl TypeSpecializationDraft<'_> {
    /// Proves every closed kernel call against its identity-owned LIR contract.
    ///
    pub(crate) fn assert_kernel_call_contracts(&self) {
        for function in &self.functions {
            let mut value_types = HashMap::new();
            for parameter in &function.parameters {
                record_value_type(&mut value_types, parameter.value, parameter.type_);
            }
            for block in &function.blocks {
                for parameter in &block.parameters {
                    record_value_type(&mut value_types, parameter.value, parameter.type_);
                }
                for instruction in &block.instructions {
                    record_value_type(
                        &mut value_types,
                        instruction.result,
                        instruction.result_type,
                    );
                }
            }

            for block in &function.blocks {
                for instruction in &block.instructions {
                    let TypeSpecializedInstructionKind::Call {
                        callable: TypeSpecializedCallable::KernelIntrinsic(intrinsic),
                        arguments,
                        ..
                    } = &instruction.kind
                    else {
                        continue;
                    };
                    let contract = intrinsic.call_contract();
                    assert_eq!(
                        arguments.len(),
                        contract.parameter_types().len(),
                        "a type-specialized kernel call supplies exactly one operand per intrinsic parameter"
                    );
                    for (argument, expected_type) in
                        arguments.iter().zip(contract.parameter_types())
                    {
                        let actual_type = *value_types.get(argument).expect(
                            "a type-specialized kernel operand names one function-local value",
                        );
                        assert_eq!(
                            self.kernel_value_type(actual_type),
                            Some(*expected_type),
                            "a type-specialized kernel-call operand has its intrinsic parameter type"
                        );
                    }
                    assert_eq!(
                        self.kernel_value_type(instruction.result_type),
                        Some(contract.result_type()),
                        "a type-specialized kernel-call result has its intrinsic result type"
                    );
                }
            }
        }
    }

    /// Recognizes exact closed built-in types admitted by kernel contracts.
    fn kernel_value_type(&self, type_: TypeSpecializedType) -> Option<LIRKernelValueType> {
        let term = self
            .plan
            .term(type_.term())
            .expect("a type-specialized kernel-call type belongs to its plan");
        let CanonicalSpecializationTermKind::Concrete(CanonicalSpecializationValue::BuiltinType(
            type_,
        )) = term.kind()
        else {
            return None;
        };
        match type_ {
            GenericLIRBuiltinType::Unit => Some(LIRKernelValueType::Unit),
            GenericLIRBuiltinType::Bool => Some(LIRKernelValueType::Bool),
            GenericLIRBuiltinType::Int => Some(LIRKernelValueType::Int),
            GenericLIRBuiltinType::Int32 => Some(LIRKernelValueType::Int32),
            GenericLIRBuiltinType::Protocol | GenericLIRBuiltinType::Type => None,
        }
    }
}

/// Adds one SSA definition to the per-function closed-type inventory.
fn record_value_type(
    value_types: &mut HashMap<TypeSpecializedValueID, TypeSpecializedType>,
    value: TypeSpecializedValueID,
    type_: TypeSpecializedType,
) {
    assert!(
        value_types.insert(value, type_).is_none(),
        "a type-specialized value has exactly one closed type"
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel_intrinsic_test_support::{
        first_type_specialized_instruction_mut, type_specialized_function_named,
        type_specialized_function_named_mut, with_test_widening_draft,
    };

    #[test]
    fn closed_kernel_call_accepts_the_exact_widening_contract() {
        with_test_widening_draft(|draft| draft.assert_kernel_call_contracts());
    }

    #[test]
    #[should_panic(
        expected = "a type-specialized kernel call supplies exactly one operand per intrinsic parameter"
    )]
    fn closed_kernel_call_rejects_the_wrong_arity_before_monomorphic_sealing() {
        with_test_widening_draft(|draft| {
            let instruction = first_type_specialized_instruction_mut(
                type_specialized_function_named_mut(draft, "caller"),
            );
            let TypeSpecializedInstructionKind::Call { arguments, .. } = &mut instruction.kind
            else {
                unreachable!("the helper installs a kernel call")
            };
            arguments.clear();
            draft.assert_kernel_call_contracts();
        });
    }

    #[test]
    #[should_panic(
        expected = "a type-specialized kernel-call operand has its intrinsic parameter type"
    )]
    fn closed_kernel_call_rejects_the_wrong_operand_type_before_monomorphic_sealing() {
        with_test_widening_draft(|draft| {
            let unit_type = type_specialized_function_named(draft, "unit").return_type;
            type_specialized_function_named_mut(draft, "caller").parameters[0].type_ = unit_type;
            draft.assert_kernel_call_contracts();
        });
    }

    #[test]
    #[should_panic(
        expected = "a type-specialized kernel-call result has its intrinsic result type"
    )]
    fn closed_kernel_call_rejects_the_wrong_result_type_before_monomorphic_sealing() {
        with_test_widening_draft(|draft| {
            let unit_type = type_specialized_function_named(draft, "unit").return_type;
            first_type_specialized_instruction_mut(type_specialized_function_named_mut(
                draft, "caller",
            ))
            .result_type = unit_type;
            draft.assert_kernel_call_contracts();
        });
    }
}
