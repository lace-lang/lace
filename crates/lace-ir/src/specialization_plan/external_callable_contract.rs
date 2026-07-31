//! Adversarial contracts for planned external-callable identities.
//!
//! Planning is the first phase that turns generic-LIR external declaration
//! identities into reachable graph identities.  A valid source-derived plan
//! supplies the canonical signatures and traversal order; each negative test
//! then changes one owner, arena slot, callable kind, or source declaration.
//! The plan seal must reject that malformed relationship before the private
//! type-specialization draft can treat it as authoritative.

use super::*;
use crate::external_callable_test_support::lower_external_program;

const DIRECT_SOURCE: &str = "import C\n\
    foreign(\"C\", symbol: \"first_symbol\") unsafe func first();\n\
    foreign(\"C\", symbol: \"second_symbol\") unsafe func second();\n\
    func main() -> Int32 {\n\
        unsafe first()\n\
        unsafe second()\n\
        let _ = C.equal(left: 0, right: 0)\n\
        return 0\n\
    }\n";

const EVIDENCE_SOURCE: &str = "foreign(\"C\", symbol: \"release_symbol\") unsafe func release();\n\
    interface Releasable { unsafe func release() -> Unit }\n\
    implement Releasable for Int32 {}\n\
    func retain<T: Releasable>(value: T) -> T { return value }\n\
    func main() -> Int32 { return retain(0) }\n";

#[test]
fn planned_external_ids_resolve_only_in_their_own_plan_and_slot() {
    let generic = lower_external_program(DIRECT_SOURCE);
    let first = plan_monomorphic_specializations(&generic)
        .expect("the first external-callable fixture should plan");
    let second = plan_monomorphic_specializations(&generic)
        .expect("the independent external-callable fixture should plan");
    let foreign = first.foreign_functions()[0].id();
    let operation = first.compiler_operations()[0].id();

    assert!(first.foreign_function(foreign).is_some());
    assert!(first.compiler_operation(operation).is_some());
    assert!(second.foreign_function(foreign).is_none());
    assert!(second.compiler_operation(operation).is_none());
    assert!(first
        .foreign_function(PlannedForeignFunctionID::new(first.id, usize::MAX))
        .is_none());
    assert!(first
        .compiler_operation(PlannedCompilerOperationID::new(first.id, usize::MAX))
        .is_none());
}

#[test]
#[should_panic(
    expected = "a planned call retains the external declaration selected in generic LIR"
)]
fn planned_calls_reject_a_different_same_kind_source_declaration() {
    let generic = lower_external_program(DIRECT_SOURCE);
    let mut plan = plan_monomorphic_specializations(&generic)
        .expect("the external-callable fixture should plan before mutation");
    let replacement = plan.foreign_functions()[1].id();
    let call = plan
        .instances
        .iter_mut()
        .flat_map(|instance| &mut instance.calls)
        .find(|call| matches!(call.target, PlannedCallable::ForeignFunction(_)))
        .expect("the fixture should contain a planned foreign call");
    call.target = PlannedCallable::ForeignFunction(replacement);

    plan.assert_structural_invariants(&generic);
}

#[test]
#[should_panic(expected = "a planned call retains the callable kind selected in generic LIR")]
fn planned_calls_reject_an_external_callable_of_the_wrong_kind() {
    let generic = lower_external_program(DIRECT_SOURCE);
    let mut plan = plan_monomorphic_specializations(&generic)
        .expect("the external-callable fixture should plan before mutation");
    let replacement = plan.compiler_operations()[0].id();
    let call = plan
        .instances
        .iter_mut()
        .flat_map(|instance| &mut instance.calls)
        .find(|call| matches!(call.target, PlannedCallable::ForeignFunction(_)))
        .expect("the fixture should contain a planned foreign call");
    call.target = PlannedCallable::CompilerOperation(replacement);

    plan.assert_structural_invariants(&generic);
}

#[test]
#[should_panic(expected = "planned evidence targets belong to the same plan")]
fn planned_evidence_rejects_an_external_identity_from_an_independent_plan() {
    let generic = lower_external_program(EVIDENCE_SOURCE);
    let mut first = plan_monomorphic_specializations(&generic)
        .expect("the first external-witness fixture should plan");
    let second = plan_monomorphic_specializations(&generic)
        .expect("the independent external-witness fixture should plan");
    let foreign = second.foreign_functions()[0].id();
    let target = first
        .instances
        .iter_mut()
        .flat_map(|instance| &mut instance.evidence)
        .flat_map(|evidence| &mut evidence.requirement_targets)
        .find(|target| matches!(target, PlannedCallable::ForeignFunction(_)))
        .expect("the fixture should retain its foreign witness target");
    *target = PlannedCallable::ForeignFunction(foreign);

    first.assert_structural_invariants(&generic);
}
