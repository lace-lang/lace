//! Adversarial contracts for sealed external-callable publication.
//!
//! A monomorphic external declaration has two independent identities: its
//! logical Lace declaration remains distinct, while compatible declarations
//! may refer to one canonical exact-symbol contract.  These tests begin with
//! source-derived programs and disturb exactly one relationship at a time, so
//! the backend-facing validator must prove owner isolation, logical call
//! identity, symbol canonicalization, ABI ordinals, and authenticated compiler
//! operation contracts without trusting the earlier phases.

use super::super::*;
use crate::external_callable_test_support::lower_external_program;
use crate::monomorphize_lir;

const DIRECT_SOURCE: &str = "import C\n\
    foreign(\"C\", symbol: \"shared_symbol\") unsafe func first(in ignored: Unit);\n\
    foreign(\"C\", symbol: \"shared_symbol\") unsafe func second();\n\
    func main() -> Int32 {\n\
        unsafe first(in: ())\n\
        unsafe second()\n\
        let _ = C.equal(left: 0, right: 0)\n\
        return 0\n\
    }\n";

const MIXED_ABI_SOURCE: &str = "import C\n\
    foreign(\"C\", symbol: \"mixed_symbol\") unsafe func mixed(\n\
        before ignored_before: Unit,\n\
        value payload: C.Int,\n\
        after ignored_after: Unit\n\
    );\n\
    func main() -> Int32 {\n\
        unsafe mixed(before: (), value: 0, after: ())\n\
        return 0\n\
    }\n";

const DISTINCT_SYMBOL_SOURCE: &str =
    "foreign(\"C\", symbol: \"first_symbol\") unsafe func first();\n\
    foreign(\"C\", symbol: \"second_symbol\") unsafe func second();\n\
    func main() -> Int32 {\n\
        unsafe first()\n\
        unsafe second()\n\
        return 0\n\
    }\n";

const EVIDENCE_SOURCE: &str = "foreign(\"C\", symbol: \"release_symbol\") unsafe func release();\n\
    interface Releasable { unsafe func release() -> Unit }\n\
    implement Releasable for Int32 {}\n\
    func retain<T: Releasable>(value: T) -> T { return value }\n\
    func main() -> Int32 { return retain(0) }\n";

#[test]
fn sealed_external_ids_resolve_only_in_their_own_program_and_slot() {
    let first = monomorphize(DIRECT_SOURCE);
    let second = monomorphize(DIRECT_SOURCE);
    let foreign = first.foreign_functions()[0].id();
    let operation = first.compiler_operations()[0].id();
    let symbol = first.reachable_foreign_symbol_contracts()[0].id();

    assert!(first.foreign_function(foreign).is_some());
    assert!(first.compiler_operation(operation).is_some());
    assert!(first.foreign_symbol_contract(symbol).is_some());
    assert!(second.foreign_function(foreign).is_none());
    assert!(second.compiler_operation(operation).is_none());
    assert!(second.foreign_symbol_contract(symbol).is_none());
    assert!(first
        .foreign_function(MonomorphicLIRForeignFunctionID::new(first.id, usize::MAX))
        .is_none());
    assert!(first
        .compiler_operation(MonomorphicLIRCompilerOperationID::new(first.id, usize::MAX,))
        .is_none());
    assert!(first
        .foreign_symbol_contract(MonomorphicLIRForeignSymbolContractID::new(
            first.id,
            usize::MAX,
        ))
        .is_none());
}

#[test]
fn compatible_same_symbol_declarations_remain_distinct_but_share_one_contract() {
    let program = monomorphize(DIRECT_SOURCE);
    let [first, second] = program.foreign_functions() else {
        panic!("the fixture should retain two distinct logical declarations")
    };
    let [symbol] = program.reachable_foreign_symbol_contracts() else {
        panic!("compatible exact bytes should produce one canonical contract")
    };

    assert_ne!(first.id(), second.id());
    assert_ne!(first.signature(), second.signature());
    assert_eq!(first.linkage().symbol_contract(), symbol.id());
    assert_eq!(second.linkage().symbol_contract(), symbol.id());
    assert_eq!(symbol.symbol().as_bytes(), b"shared_symbol");
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "reachable foreign symbol contracts have unique exact byte names")]
fn canonical_symbol_inventory_rejects_duplicate_exact_bytes() {
    let mut program = monomorphize(DISTINCT_SYMBOL_SOURCE);
    let first_symbol = program.foreign_symbol_contracts[0].symbol.clone();
    program.foreign_symbol_contracts[1].symbol = first_symbol;

    program.assert_structural_invariants();
}

#[test]
#[should_panic(
    expected = "a foreign linkage names a canonical symbol contract in its sealed program"
)]
fn foreign_linkage_rejects_a_symbol_contract_from_an_independent_program() {
    let mut first = monomorphize(DIRECT_SOURCE);
    let second = monomorphize(DIRECT_SOURCE);
    first.foreign_functions[0].linkage.symbol_contract =
        second.reachable_foreign_symbol_contracts()[0].id();

    first.assert_structural_invariants();
}

#[test]
fn abi_lowering_retains_only_the_materialized_non_unit_ordinal() {
    let program = monomorphize(MIXED_ABI_SOURCE);
    let [foreign] = program.foreign_functions() else {
        panic!("the mixed ABI fixture should retain one foreign declaration")
    };
    let [slot] = foreign.abi_lowering_signature().parameters() else {
        panic!("only C.Int should contribute one direct ABI slot")
    };

    assert_eq!(foreign.signature().parameters().len(), 3);
    assert_eq!(slot.logical_parameter_ordinal(), 1);
    assert_eq!(
        foreign.abi_lowering_signature().result(),
        crate::LIRForeignABIResult::Void,
    );
    program.assert_structural_invariants();
}

#[test]
#[should_panic(
    expected = "a foreign ABI slot maps to the exact materialized logical parameter ordinal"
)]
fn abi_lowering_rejects_a_unit_parameter_ordinal() {
    let mut program = monomorphize(MIXED_ABI_SOURCE);
    program.foreign_functions[0]
        .abi_lowering_signature
        .parameters[0]
        .logical_parameter_ordinal = 0;

    program.assert_structural_invariants();
}

#[test]
#[should_panic(
    expected = "a sealed compiler operation retains its authenticated callable contract"
)]
fn compiler_operations_reject_a_signature_that_disagrees_with_authentication() {
    let mut program = monomorphize(DIRECT_SOURCE);
    program.compiler_operations[0].effects = crate::LIRCallableEffects::UNSAFE;

    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed external call targets its own monomorphic program")]
fn external_calls_reject_a_callable_identity_from_an_independent_program() {
    let mut first = monomorphize(DIRECT_SOURCE);
    let second = monomorphize(DIRECT_SOURCE);
    let foreign = second.foreign_functions()[0].id();
    let call = external_call_mut(&mut first);
    let MonomorphicLIRInstructionKind::Call { callable, .. } = &mut call.kind else {
        panic!("the fixture should retain an external call")
    };
    *callable = MonomorphicLIRCallable::ForeignFunction(foreign);

    first.assert_structural_invariants();
}

#[test]
#[should_panic(
    expected = "a sealed compiler operation retains its authenticated callable contract"
)]
fn scalar_boundaries_reject_equal_width_signed_layout_substitution() {
    let mut program = monomorphize_scalar();
    let ssize = program
        .target_description()
        .posix_abi()
        .expect("the host scalar fixture has POSIX ABI facts")
        .ssize();
    let operation = scalar_operation_mut(
        &mut program,
        MonomorphicLIRScalarBoundaryOperation::CSizeFromLaceInt,
    );
    let range = operation
        .scalar_range
        .as_mut()
        .expect("C.size retains range evidence");
    let MonomorphicLIRScalarIntegerDomain::Target { layout, .. } = &mut range.destination else {
        unreachable!("C.size has a target-owned destination")
    };
    *layout = ssize;

    program.assert_structural_invariants();
}

#[test]
#[should_panic(
    expected = "a sealed compiler operation retains its authenticated callable contract"
)]
fn scalar_boundaries_reject_a_same_width_foreign_endpoint_identity() {
    let mut program = monomorphize_scalar();
    scalar_operation_mut(
        &mut program,
        MonomorphicLIRScalarBoundaryOperation::CLaceIntFromCSize,
    )
    .parameters[0]
        .type_ = MonomorphicLIRType::TargetInteger(MonomorphicLIRTargetIntegerType::POSIXSSize);

    program.assert_structural_invariants();
}

#[test]
#[should_panic(
    expected = "a sealed compiler operation retains its authenticated callable contract"
)]
fn scalar_boundaries_reject_a_success_payload_with_the_wrong_type() {
    let mut program = monomorphize_scalar();
    let evidence = scalar_operation_mut(
        &mut program,
        MonomorphicLIRScalarBoundaryOperation::CSizeFromLaceInt,
    )
    .scalar_outcome
    .expect("C.size retains exact Result constructors");
    program.enum_definitions[evidence.result_enum().index()].cases
        [evidence.success_case().ordinal()]
    .payload[evidence.success_payload().ordinal()]
    .declared_type = MonomorphicLIRType::Int;

    program.assert_structural_invariants();
}

#[test]
#[should_panic(
    expected = "a sealed compiler operation retains its authenticated callable contract"
)]
fn scalar_boundaries_reject_swapped_error_case_meanings() {
    let mut program = monomorphize_scalar();
    let evidence = scalar_operation_mut(
        &mut program,
        MonomorphicLIRScalarBoundaryOperation::CSizeFromLaceInt,
    )
    .scalar_outcome
    .as_mut()
    .expect("C.size retains sealed error-case evidence");
    std::mem::swap(
        &mut evidence.below_minimum_case,
        &mut evidence.above_maximum_case,
    );

    program.assert_structural_invariants();
}

#[test]
#[should_panic(
    expected = "a sealed compiler operation retains its authenticated callable contract"
)]
fn scalar_boundaries_reject_swapped_result_case_meanings() {
    let mut program = monomorphize_scalar();
    let evidence = scalar_operation_mut(
        &mut program,
        MonomorphicLIRScalarBoundaryOperation::CSizeFromLaceInt,
    )
    .scalar_outcome
    .as_mut()
    .expect("C.size retains sealed result-case evidence");
    std::mem::swap(&mut evidence.success_case, &mut evidence.failure_case);

    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "monomorphic evidence targets its sealed external inventory")]
fn external_evidence_rejects_a_callable_identity_from_an_independent_program() {
    let mut first = monomorphize(EVIDENCE_SOURCE);
    let second = monomorphize(EVIDENCE_SOURCE);
    let foreign = second.foreign_functions()[0].id();
    let target = first
        .functions
        .iter_mut()
        .flat_map(|function| &mut function.evidence)
        .flat_map(|evidence| &mut evidence.requirement_targets)
        .find(|target| matches!(target, MonomorphicLIRCallable::ForeignFunction(_)))
        .expect("the fixture should retain its external witness target");
    *target = MonomorphicLIRCallable::ForeignFunction(foreign);

    first.assert_structural_invariants();
}

fn monomorphize(source: &str) -> MonomorphicLIRProgram {
    monomorphize_lir(&lower_external_program(source))
        .expect("the source-derived external-callable fixture should monomorphize")
}

fn monomorphize_scalar() -> MonomorphicLIRProgram {
    monomorphize_lir(
        &crate::external_callable_test_support::lower_scalar_program(
            "import C\n\
         import POSIX\n\
         func to_size(value: Int) -> Core.Result<C.Size, Core.IntegerConversionError> {\n\
             return C.size(value)\n\
         }\n\
         func from_size(value: C.Size) -> Core.Result<Int, Core.IntegerConversionError> {\n\
             return C.lace_int(value)\n\
         }\n\
         func from_ssize(value: POSIX.SSize) -> Core.Result<Int, Core.IntegerConversionError> {\n\
             return POSIX.lace_int(value)\n\
         }\n",
        ),
    )
    .expect("the standard scalar-boundary fixture should monomorphize")
}

fn scalar_operation_mut(
    program: &mut MonomorphicLIRProgram,
    kind: MonomorphicLIRScalarBoundaryOperation,
) -> &mut MonomorphicLIRCompilerOperation {
    program
        .compiler_operations
        .iter_mut()
        .find(|operation| {
            operation.kind == MonomorphicLIRCompilerOperationKind::ScalarBoundary(kind)
        })
        .expect("the source fixture should reach the requested scalar boundary")
}

fn external_call_mut(program: &mut MonomorphicLIRProgram) -> &mut MonomorphicLIRInstruction {
    program
        .functions
        .iter_mut()
        .flat_map(|function| &mut function.blocks)
        .flat_map(|block| &mut block.instructions)
        .find(|instruction| {
            matches!(
                instruction.kind,
                MonomorphicLIRInstructionKind::Call {
                    callable: MonomorphicLIRCallable::ForeignFunction(_),
                    ..
                }
            )
        })
        .expect("the fixture should retain one foreign call")
}
