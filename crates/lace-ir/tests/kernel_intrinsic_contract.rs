//! Public contracts for compiler-kernel callables across both LIR boundaries.
//!
//! The generic identity owns one backend-independent call contract. Its exact
//! monomorphic counterpart delegates to that authority and separately reports
//! whether every contract type belongs to the currently sealed runtime subset.
//! Contract metadata may therefore name `Int` without making `Int` a legal
//! [`lace_ir::MonomorphicLIRType`].
//!

use lace_ir::{
    GenericLIRKernelIntrinsic, LIRKernelCallContract, LIRKernelRuntimeReadiness,
    LIRKernelValueType, MonomorphicLIRKernelIntrinsic,
};

#[test]
fn widening_has_one_exact_cross_lir_contract_and_stable_identity_map() {
    let generic = GenericLIRKernelIntrinsic::WidenInt32ToInt;
    let expected =
        LIRKernelCallContract::new(&[LIRKernelValueType::Int32], LIRKernelValueType::Int);

    assert_eq!(generic.call_contract(), expected);
    assert_eq!(generic.stable_code(), "widen_int32_to_int");
    assert_eq!(
        generic.runtime_readiness(),
        LIRKernelRuntimeReadiness::UnsupportedResultType {
            type_: LIRKernelValueType::Int,
        }
    );

    let monomorphic = MonomorphicLIRKernelIntrinsic::from_generic_lir(generic);
    assert_eq!(monomorphic.generic_lir_identity(), generic);
    assert_eq!(monomorphic.call_contract(), expected);
    assert_eq!(monomorphic.stable_code(), generic.stable_code());
    assert_eq!(monomorphic.runtime_readiness(), generic.runtime_readiness());
}

#[test]
fn current_runtime_readiness_accepts_exactly_the_sealed_type_closure() {
    const UNIT_PARAMETER: &[LIRKernelValueType] = &[LIRKernelValueType::Unit];
    const BOOL_PARAMETER: &[LIRKernelValueType] = &[LIRKernelValueType::Bool];
    const INT32_PARAMETER: &[LIRKernelValueType] = &[LIRKernelValueType::Int32];

    for (parameter_types, type_) in [
        (UNIT_PARAMETER, LIRKernelValueType::Unit),
        (BOOL_PARAMETER, LIRKernelValueType::Bool),
        (INT32_PARAMETER, LIRKernelValueType::Int32),
    ] {
        let contract = LIRKernelCallContract::new(parameter_types, type_);
        assert_eq!(
            contract.runtime_readiness(),
            LIRKernelRuntimeReadiness::Executable,
            "{type_:?} should have a sealed monomorphic LIR representation",
        );
    }

    let int_parameter =
        LIRKernelCallContract::new(&[LIRKernelValueType::Int], LIRKernelValueType::Unit);
    assert_eq!(
        int_parameter.runtime_readiness(),
        LIRKernelRuntimeReadiness::UnsupportedParameterType {
            parameter_index: 0,
            type_: LIRKernelValueType::Int,
        }
    );
}
