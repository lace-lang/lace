//! White-box contracts for external calls in the closed specialization draft.
//!
//! Planned callable targets are authoritative only inside their owning plan.
//! Materialization must translate them into fresh draft identities and retain
//! the exact generic-LIR callable kind and declaration selected for each source
//! instruction and evidence position.  These tests mutate that correspondence
//! before monomorphic sealing so a later phase never needs generic LIR to
//! rediscover which external declaration a call meant.

use super::*;
use crate::external_callable_test_support::lower_external_program;
use crate::plan_monomorphic_specializations;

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
fn draft_external_ids_resolve_only_in_their_own_owner_and_slot() {
    with_draft(DIRECT_SOURCE, |first| {
        with_draft(DIRECT_SOURCE, |second| {
            let foreign = first.foreign_functions[0].id;
            let operation = first.compiler_operations[0].id;
            assert!(first.foreign_function(foreign).is_some());
            assert!(first.compiler_operation(operation).is_some());
            assert!(second.foreign_function(foreign).is_none());
            assert!(second.compiler_operation(operation).is_none());
            assert!(first
                .foreign_function(TypeSpecializedForeignFunctionID::new(first.id, usize::MAX,))
                .is_none());
            assert!(first
                .compiler_operation(TypeSpecializedCompilerOperationID::new(
                    first.id,
                    usize::MAX,
                ))
                .is_none());
        });
    });
}

#[test]
#[should_panic(
    expected = "a type-specialized external call retains its planned source declaration"
)]
fn draft_calls_reject_a_different_same_kind_declaration() {
    with_draft(DIRECT_SOURCE, |draft| {
        let replacement = draft.foreign_functions[1].id;
        *first_external_callable_mut(draft) = TypeSpecializedCallable::ForeignFunction(replacement);
        draft.assert_external_call_contracts();
    });
}

#[test]
#[should_panic(expected = "a type-specialized external call retains its generic-LIR callable kind")]
fn draft_calls_reject_an_external_callable_of_the_wrong_kind() {
    with_draft(DIRECT_SOURCE, |draft| {
        let replacement = draft.compiler_operations[0].id;
        *first_external_callable_mut(draft) =
            TypeSpecializedCallable::CompilerOperation(replacement);
        draft.assert_external_call_contracts();
    });
}

#[test]
#[should_panic(expected = "type-specialized evidence targets belong to the same draft")]
fn draft_evidence_rejects_an_external_identity_from_an_independent_draft() {
    with_draft(EVIDENCE_SOURCE, |first| {
        with_draft(EVIDENCE_SOURCE, |second| {
            let foreign = second.foreign_functions[0].id;
            let target = first
                .functions
                .iter_mut()
                .flat_map(|function| &mut function.evidence)
                .flat_map(|evidence| &mut evidence.requirement_targets)
                .find(|target| matches!(target, TypeSpecializedCallable::ForeignFunction(_)))
                .expect("the fixture should retain its external witness target");
            *target = TypeSpecializedCallable::ForeignFunction(foreign);

            first.assert_external_call_contracts();
        });
    });
}

fn with_draft(source: &str, inspect: impl FnOnce(&mut TypeSpecializationDraft<'_>)) {
    let generic = lower_external_program(source);
    let plan = plan_monomorphic_specializations(&generic)
        .expect("the external-callable fixture should plan");
    let mut draft = materialize_type_specializations(&generic, &plan);
    inspect(&mut draft);
}

fn first_external_callable_mut<'draft>(
    draft: &'draft mut TypeSpecializationDraft<'_>,
) -> &'draft mut TypeSpecializedCallable {
    draft
        .functions
        .iter_mut()
        .flat_map(|function| &mut function.blocks)
        .flat_map(|block| &mut block.instructions)
        .find_map(|instruction| {
            let TypeSpecializedInstructionKind::Call { callable, .. } = &mut instruction.kind
            else {
                return None;
            };
            matches!(callable, TypeSpecializedCallable::ForeignFunction(_)).then_some(callable)
        })
        .expect("the fixture should retain one specialized foreign call")
}
