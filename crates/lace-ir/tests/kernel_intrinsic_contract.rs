//! Public contracts for compiler-kernel callables across both LIR boundaries.
//!
//! The generic identity owns one backend-independent call contract. Its exact
//! monomorphic counterpart delegates to that authority and separately reports
//! whether every contract type belongs to the currently sealed runtime subset.
//! The readiness projection remains exhaustive as that runtime subset grows.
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
        LIRKernelRuntimeReadiness::Executable,
    );

    let monomorphic = MonomorphicLIRKernelIntrinsic::from_generic_lir(generic);
    assert_eq!(monomorphic.generic_lir_identity(), generic);
    assert_eq!(monomorphic.call_contract(), expected);
    assert_eq!(monomorphic.stable_code(), generic.stable_code());
    assert_eq!(monomorphic.runtime_readiness(), generic.runtime_readiness());
}

#[test]
fn checked_int32_arithmetic_has_exact_executable_cross_lir_contracts() {
    let expected = LIRKernelCallContract::new(
        &[LIRKernelValueType::Int32, LIRKernelValueType::Int32],
        LIRKernelValueType::Int32,
    );

    for (generic, stable_code) in [
        (
            GenericLIRKernelIntrinsic::CheckedAddInt32,
            "checked_add_int32",
        ),
        (
            GenericLIRKernelIntrinsic::CheckedSubtractInt32,
            "checked_subtract_int32",
        ),
        (
            GenericLIRKernelIntrinsic::CheckedMultiplyInt32,
            "checked_multiply_int32",
        ),
        (
            GenericLIRKernelIntrinsic::CheckedDivideInt32,
            "checked_divide_int32",
        ),
        (
            GenericLIRKernelIntrinsic::CheckedRemainderInt32,
            "checked_remainder_int32",
        ),
    ] {
        assert_eq!(generic.call_contract(), expected);
        assert_eq!(generic.stable_code(), stable_code);
        assert_eq!(
            generic.runtime_readiness(),
            LIRKernelRuntimeReadiness::Executable
        );

        let monomorphic = MonomorphicLIRKernelIntrinsic::from_generic_lir(generic);
        assert_eq!(monomorphic.generic_lir_identity(), generic);
        assert_eq!(monomorphic.call_contract(), expected);
        assert_eq!(monomorphic.stable_code(), stable_code);
        assert_eq!(
            monomorphic.runtime_readiness(),
            LIRKernelRuntimeReadiness::Executable
        );
    }
}

#[test]
fn checked_int_arithmetic_has_exact_executable_cross_lir_contracts() {
    let expected = LIRKernelCallContract::new(
        &[LIRKernelValueType::Int, LIRKernelValueType::Int],
        LIRKernelValueType::Int,
    );

    for (generic, stable_code) in [
        (GenericLIRKernelIntrinsic::CheckedAddInt, "checked_add_int"),
        (
            GenericLIRKernelIntrinsic::CheckedSubtractInt,
            "checked_subtract_int",
        ),
        (
            GenericLIRKernelIntrinsic::CheckedMultiplyInt,
            "checked_multiply_int",
        ),
    ] {
        assert_eq!(generic.call_contract(), expected);
        assert_eq!(generic.stable_code(), stable_code);
        assert_eq!(
            generic.runtime_readiness(),
            LIRKernelRuntimeReadiness::Executable
        );

        let monomorphic = MonomorphicLIRKernelIntrinsic::from_generic_lir(generic);
        assert_eq!(monomorphic.generic_lir_identity(), generic);
        assert_eq!(monomorphic.call_contract(), expected);
        assert_eq!(monomorphic.stable_code(), stable_code);
        assert_eq!(
            monomorphic.runtime_readiness(),
            LIRKernelRuntimeReadiness::Executable
        );
    }
}

#[test]
fn signed_int32_less_than_has_one_exact_executable_cross_lir_contract() {
    let generic = GenericLIRKernelIntrinsic::SignedLessThanInt32;
    let expected = LIRKernelCallContract::new(
        &[LIRKernelValueType::Int32, LIRKernelValueType::Int32],
        LIRKernelValueType::Bool,
    );

    assert_eq!(generic.call_contract(), expected);
    assert_eq!(generic.stable_code(), "signed_less_than_int32");
    assert_eq!(
        generic.runtime_readiness(),
        LIRKernelRuntimeReadiness::Executable
    );

    let monomorphic = MonomorphicLIRKernelIntrinsic::from_generic_lir(generic);
    assert_eq!(monomorphic.generic_lir_identity(), generic);
    assert_eq!(monomorphic.call_contract(), expected);
    assert_eq!(monomorphic.stable_code(), generic.stable_code());
    assert_eq!(
        monomorphic.runtime_readiness(),
        LIRKernelRuntimeReadiness::Executable
    );
}

#[test]
fn signed_int_less_than_has_one_exact_executable_cross_lir_contract() {
    let generic = GenericLIRKernelIntrinsic::SignedLessThanInt;
    let expected = LIRKernelCallContract::new(
        &[LIRKernelValueType::Int, LIRKernelValueType::Int],
        LIRKernelValueType::Bool,
    );

    assert_eq!(generic.call_contract(), expected);
    assert_eq!(generic.stable_code(), "signed_less_than_int");
    assert_eq!(
        generic.runtime_readiness(),
        LIRKernelRuntimeReadiness::Executable
    );

    let monomorphic = MonomorphicLIRKernelIntrinsic::from_generic_lir(generic);
    assert_eq!(monomorphic.generic_lir_identity(), generic);
    assert_eq!(monomorphic.call_contract(), expected);
    assert_eq!(monomorphic.stable_code(), generic.stable_code());
    assert_eq!(
        monomorphic.runtime_readiness(),
        LIRKernelRuntimeReadiness::Executable
    );
}

#[test]
fn current_runtime_readiness_accepts_exactly_the_sealed_type_closure() {
    const UNIT_PARAMETER: &[LIRKernelValueType] = &[LIRKernelValueType::Unit];
    const BOOL_PARAMETER: &[LIRKernelValueType] = &[LIRKernelValueType::Bool];
    const INT_PARAMETER: &[LIRKernelValueType] = &[LIRKernelValueType::Int];
    const INT32_PARAMETER: &[LIRKernelValueType] = &[LIRKernelValueType::Int32];

    for (parameter_types, type_) in [
        (UNIT_PARAMETER, LIRKernelValueType::Unit),
        (BOOL_PARAMETER, LIRKernelValueType::Bool),
        (INT_PARAMETER, LIRKernelValueType::Int),
        (INT32_PARAMETER, LIRKernelValueType::Int32),
    ] {
        let contract = LIRKernelCallContract::new(parameter_types, type_);
        assert_eq!(
            contract.runtime_readiness(),
            LIRKernelRuntimeReadiness::Executable,
            "{type_:?} should have a sealed monomorphic LIR representation",
        );
    }
}
