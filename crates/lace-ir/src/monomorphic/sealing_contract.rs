//! Exact identity-preservation contracts for monomorphic sealing.
//!
//! Validation proves that each published representation is internally sound,
//! but sound graphs could still conceal a translation that accidentally
//! reallocates blocks from presentation order. This contract observes the same
//! reversed generic diamond before and after both publication boundaries. It
//! compares identities and edges positionally because the translators promise
//! to preserve presentation, while comparing each stable index to prove that
//! presentation never becomes identity.

use super::*;
use std::any::Any;
use std::panic::{catch_unwind, AssertUnwindSafe};

use crate::generic_cfg_test_support::{function_named, generic_diamond_program, BlockPresentation};
use crate::kernel_intrinsic_test_support::{
    first_type_specialized_instruction_mut, type_specialized_function_named,
    type_specialized_function_named_mut, with_test_executable_binary_int32_draft,
    with_test_widening_draft,
};
use crate::type_specialization::{
    materialize_type_specializations, TypeSpecializedIncomingOperand, TypeSpecializedTerminatorKind,
};
use crate::{
    GenericLIRFunction, GenericLIRIncomingOperand, GenericLIRKernelIntrinsic,
    GenericLIRTerminatorKind,
};

#[test]
fn reversed_generic_diamonds_preserve_exact_identities_edges_types_and_dump_spelling() {
    let generic = generic_diamond_program(BlockPresentation::Reversed);
    let source_function = function_named(&generic, "select");
    let plan = plan_monomorphic_specializations(&generic)
        .expect("the generic diamond should have a finite specialization plan");
    let specialized = materialize_type_specializations(&generic, &plan);
    let monomorphic = seal_monomorphic_lir(&specialized)
        .expect("all three selected diamond types belong to the runtime subset");

    let selected_instances = specialized
        .functions
        .iter()
        .filter(|function| function.template == source_function.id())
        .collect::<Vec<_>>();
    assert_eq!(selected_instances.len(), 3);

    for specialized_function in selected_instances {
        let monomorphic_function =
            &monomorphic.functions[specialized_function.planned_instance.index()];
        assert_function_mapping(source_function, specialized_function, monomorphic_function);
    }

    let dump = crate::dump_monomorphic_lir(&monomorphic);
    for type_name in ["Bool", "Int32", "Unit"] {
        let reversed_body = [
            format!("  block block<3>(%3: {type_name}) [display: join]"),
            "    return %3".to_owned(),
            "  block block<2>() [display: when_false]".to_owned(),
            "    branch block<3>(%2)".to_owned(),
            "  block block<1>() [display: when_true]".to_owned(),
            "    branch block<3>(%1)".to_owned(),
            "  block block<0>() [entry] [display: entry]".to_owned(),
            "    branch_if %0 then block<1>() else block<2>()".to_owned(),
            String::new(),
        ]
        .join("\n");
        assert!(
            dump.contains(&reversed_body),
            "the {type_name} diamond should render stable IDs separately from display names:\n{dump}"
        );
    }
}

#[test]
#[should_panic(
    expected = "a type-specialized kernel call supplies exactly one operand per intrinsic parameter"
)]
fn monomorphic_publication_repeats_closed_kernel_arity_validation() {
    with_test_widening_draft(|draft| {
        let instruction = first_type_specialized_instruction_mut(
            type_specialized_function_named_mut(draft, "caller"),
        );
        let TypeSpecializedInstructionKind::Call { arguments, .. } = &mut instruction.kind else {
            unreachable!("the fixture contains a kernel call")
        };
        arguments.clear();

        let _ = seal_monomorphic_lir(draft);
    });
}

#[test]
#[should_panic(
    expected = "a type-specialized kernel-call operand has its intrinsic parameter type"
)]
fn monomorphic_publication_repeats_closed_kernel_operand_validation() {
    with_test_widening_draft(|draft| {
        let unit_type = type_specialized_function_named(draft, "unit").return_type;
        type_specialized_function_named_mut(draft, "caller").parameters[0].type_ = unit_type;

        let _ = seal_monomorphic_lir(draft);
    });
}

#[test]
#[should_panic(expected = "a type-specialized kernel-call result has its intrinsic result type")]
fn monomorphic_publication_repeats_closed_kernel_result_validation() {
    with_test_widening_draft(|draft| {
        let unit_type = type_specialized_function_named(draft, "unit").return_type;
        first_type_specialized_instruction_mut(type_specialized_function_named_mut(
            draft, "caller",
        ))
        .result_type = unit_type;

        let _ = seal_monomorphic_lir(draft);
    });
}

#[test]
fn every_executable_binary_int32_identity_enters_monomorphic_lir_exactly() {
    for generic in executable_binary_int32_intrinsics() {
        with_test_executable_binary_int32_draft(generic, |draft| {
            let monomorphic = seal_monomorphic_lir(draft).expect(
                "the executable binary Int32 contract belongs to the sealed runtime subset",
            );
            let function = monomorphic
                .functions()
                .iter()
                .find(|function| function.display_name() == "kernel_binary")
                .expect("the binary kernel fixture should publish its function");
            let MonomorphicLIRInstructionKind::Call {
                callable: MonomorphicLIRCallable::KernelIntrinsic(actual),
                ..
            } = function.blocks()[0].instructions()[0].kind()
            else {
                panic!("the fixture should publish one exact monomorphic kernel call")
            };
            assert_eq!(
                *actual,
                MonomorphicLIRKernelIntrinsic::from_generic_lir(generic)
            );
        });
    }
}

#[test]
fn every_executable_binary_int32_identity_rejects_wrong_arity_at_publication() {
    assert_each_executable_binary_int32_publication_failure(
        |draft| {
            binary_kernel_arguments_mut(draft).pop();
        },
        "a type-specialized kernel call supplies exactly one operand per intrinsic parameter",
    );
}

#[test]
fn every_executable_binary_int32_identity_rejects_wrong_left_operand_at_publication() {
    assert_each_executable_binary_int32_publication_failure(
        |draft| {
            let wrong = type_specialized_function_named(draft, "kernel_binary").parameters[2].value;
            binary_kernel_arguments_mut(draft)[0] = wrong;
        },
        "a type-specialized kernel-call operand has its intrinsic parameter type",
    );
}

#[test]
fn every_executable_binary_int32_identity_rejects_wrong_right_operand_at_publication() {
    assert_each_executable_binary_int32_publication_failure(
        |draft| {
            let wrong = type_specialized_function_named(draft, "kernel_binary").parameters[2].value;
            binary_kernel_arguments_mut(draft)[1] = wrong;
        },
        "a type-specialized kernel-call operand has its intrinsic parameter type",
    );
}

#[test]
fn every_executable_binary_int32_identity_rejects_wrong_result_at_publication() {
    assert_each_executable_binary_int32_publication_failure(
        |draft| {
            let wrong = type_specialized_function_named(draft, "kernel_binary").parameters[2].type_;
            let function = type_specialized_function_named_mut(draft, "kernel_binary");
            first_type_specialized_instruction_mut(function).result_type = wrong;
            // Preserve the branch interface so the publication gate observes
            // the intentionally malformed kernel result contract first.
            function.blocks[1].parameters[0].type_ = wrong;
        },
        "a type-specialized kernel-call result has its intrinsic result type",
    );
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

fn assert_each_executable_binary_int32_publication_failure(
    mutate: impl Fn(&mut TypeSpecializationDraft<'_>) + std::panic::RefUnwindSafe,
    expected: &str,
) {
    for intrinsic in executable_binary_int32_intrinsics() {
        let panic = catch_unwind(AssertUnwindSafe(|| {
            with_test_executable_binary_int32_draft(intrinsic, |draft| {
                mutate(draft);
                let _ = seal_monomorphic_lir(draft);
            });
        }))
        .unwrap_err();
        let message = panic_message(panic);
        assert!(
            message.contains(expected),
            "{intrinsic:?} should fail with `{expected}`, got `{message}`"
        );
    }
}

fn binary_kernel_arguments_mut<'draft, 'input>(
    draft: &'draft mut TypeSpecializationDraft<'input>,
) -> &'draft mut Vec<TypeSpecializedValueID> {
    let instruction = first_type_specialized_instruction_mut(type_specialized_function_named_mut(
        draft,
        "kernel_binary",
    ));
    let TypeSpecializedInstructionKind::Call {
        callable: TypeSpecializedCallable::KernelIntrinsic(_),
        arguments,
        ..
    } = &mut instruction.kind
    else {
        panic!("the executable binary fixture should contain one kernel call")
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

/// Compares one specialized instance with its generic template and sealed form.
fn assert_function_mapping(
    generic: &GenericLIRFunction,
    specialized: &TypeSpecializedFunction,
    monomorphic: &MonomorphicLIRFunction,
) {
    assert_eq!(
        generic.entry_block_id().index(),
        specialized.entry_block_id.index()
    );
    assert_eq!(
        specialized.entry_block_id.index(),
        monomorphic.entry_block_id().index()
    );
    assert_eq!(generic.blocks().len(), specialized.blocks.len());
    assert_eq!(specialized.blocks.len(), monomorphic.blocks().len());

    for ((generic_block, specialized_block), monomorphic_block) in generic
        .blocks()
        .iter()
        .zip(&specialized.blocks)
        .zip(monomorphic.blocks())
    {
        assert_eq!(generic_block.id().index(), specialized_block.id.index());
        assert_eq!(specialized_block.id.index(), monomorphic_block.id().index());
        assert_eq!(
            generic_block.display_name(),
            specialized_block.display_name.as_deref()
        );
        assert_eq!(
            specialized_block.display_name.as_deref(),
            monomorphic_block.display_name()
        );

        assert_eq!(
            generic_block.parameters().len(),
            specialized_block.parameters.len()
        );
        assert_eq!(
            specialized_block.parameters.len(),
            monomorphic_block.parameters().len()
        );
        for ((generic_parameter, specialized_parameter), monomorphic_parameter) in generic_block
            .parameters()
            .iter()
            .zip(&specialized_block.parameters)
            .zip(monomorphic_block.parameters())
        {
            assert_eq!(
                generic_parameter.value().index(),
                specialized_parameter.value.index()
            );
            assert_eq!(
                specialized_parameter.value.index(),
                monomorphic_parameter.value().index()
            );
            assert_eq!(monomorphic_parameter.type_(), monomorphic.return_type());
        }

        assert_terminator_mapping(
            generic_block.terminator().kind(),
            &specialized_block.terminator.kind,
            monomorphic_block.terminator().kind(),
        );
    }
}

/// Compares edge and operand identities without depending on their owners.
fn assert_terminator_mapping(
    generic: &GenericLIRTerminatorKind,
    specialized: &TypeSpecializedTerminatorKind,
    monomorphic: &MonomorphicLIRTerminatorKind,
) {
    match (generic, specialized, monomorphic) {
        (
            GenericLIRTerminatorKind::Return(generic_value),
            TypeSpecializedTerminatorKind::Return(specialized_value),
            MonomorphicLIRTerminatorKind::Return(monomorphic_value),
        ) => {
            assert_eq!(generic_value.index(), specialized_value.index());
            assert_eq!(specialized_value.index(), monomorphic_value.index());
        }
        (
            GenericLIRTerminatorKind::Branch(generic_destination),
            TypeSpecializedTerminatorKind::Branch(specialized_destination),
            MonomorphicLIRTerminatorKind::Branch(monomorphic_destination),
        ) => assert_destination_mapping(
            generic_destination.target().index(),
            generic_destination
                .incoming()
                .iter()
                .map(generic_value_index),
            specialized_destination.target.index(),
            specialized_destination
                .incoming
                .iter()
                .map(specialized_value_index),
            monomorphic_destination.target().index(),
            monomorphic_destination
                .incoming()
                .iter()
                .map(monomorphic_value_index),
        ),
        (
            GenericLIRTerminatorKind::ConditionalBranch {
                condition: generic_condition,
                true_destination: generic_true,
                false_destination: generic_false,
            },
            TypeSpecializedTerminatorKind::ConditionalBranch {
                condition: specialized_condition,
                true_destination: specialized_true,
                false_destination: specialized_false,
            },
            MonomorphicLIRTerminatorKind::ConditionalBranch {
                condition: monomorphic_condition,
                true_destination: monomorphic_true,
                false_destination: monomorphic_false,
            },
        ) => {
            assert_eq!(generic_condition.index(), specialized_condition.index());
            assert_eq!(specialized_condition.index(), monomorphic_condition.index());
            assert_destination_mapping(
                generic_true.target().index(),
                generic_true.incoming().iter().map(generic_value_index),
                specialized_true.target.index(),
                specialized_true
                    .incoming
                    .iter()
                    .map(specialized_value_index),
                monomorphic_true.target().index(),
                monomorphic_true
                    .incoming()
                    .iter()
                    .map(monomorphic_value_index),
            );
            assert_destination_mapping(
                generic_false.target().index(),
                generic_false.incoming().iter().map(generic_value_index),
                specialized_false.target.index(),
                specialized_false
                    .incoming
                    .iter()
                    .map(specialized_value_index),
                monomorphic_false.target().index(),
                monomorphic_false
                    .incoming()
                    .iter()
                    .map(monomorphic_value_index),
            );
        }
        _ => panic!("both publication boundaries preserve the terminator case"),
    }
}

fn generic_value_index(incoming: &GenericLIRIncomingOperand) -> usize {
    let GenericLIRIncomingOperand::Value(value) = incoming else {
        panic!("the ordinary diamond carries only predecessor values")
    };
    value.index()
}

fn specialized_value_index(incoming: &TypeSpecializedIncomingOperand) -> usize {
    let TypeSpecializedIncomingOperand::Value(value) = incoming else {
        panic!("the ordinary specialized diamond carries only predecessor values")
    };
    value.index()
}

fn monomorphic_value_index(incoming: &MonomorphicLIRIncomingOperand) -> usize {
    let MonomorphicLIRIncomingOperand::Value(value) = incoming else {
        panic!("the ordinary sealed diamond carries only predecessor values")
    };
    value.index()
}

/// Compares the stable target and ordered value indices for one edge.
fn assert_destination_mapping(
    generic_target: usize,
    generic_arguments: impl Iterator<Item = usize>,
    specialized_target: usize,
    specialized_arguments: impl Iterator<Item = usize>,
    monomorphic_target: usize,
    monomorphic_arguments: impl Iterator<Item = usize>,
) {
    assert_eq!(generic_target, specialized_target);
    assert_eq!(specialized_target, monomorphic_target);
    let generic_arguments = generic_arguments.collect::<Vec<_>>();
    let specialized_arguments = specialized_arguments.collect::<Vec<_>>();
    let monomorphic_arguments = monomorphic_arguments.collect::<Vec<_>>();
    assert_eq!(generic_arguments, specialized_arguments);
    assert_eq!(specialized_arguments, monomorphic_arguments);
}
