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
use crate::generic_cfg_test_support::{function_named, generic_diamond_program, BlockPresentation};
use crate::kernel_intrinsic_test_support::{
    first_type_specialized_instruction_mut, type_specialized_function_named,
    type_specialized_function_named_mut, with_test_widening_draft,
};
use crate::type_specialization::{materialize_type_specializations, TypeSpecializedTerminatorKind};
use crate::{GenericLIRFunction, GenericLIRTerminatorKind};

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
                .arguments()
                .iter()
                .map(|argument| argument.index()),
            specialized_destination.target.index(),
            specialized_destination
                .arguments
                .iter()
                .map(|argument| argument.index()),
            monomorphic_destination.target().index(),
            monomorphic_destination
                .arguments()
                .iter()
                .map(|argument| argument.index()),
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
                generic_true
                    .arguments()
                    .iter()
                    .map(|argument| argument.index()),
                specialized_true.target.index(),
                specialized_true
                    .arguments
                    .iter()
                    .map(|argument| argument.index()),
                monomorphic_true.target().index(),
                monomorphic_true
                    .arguments()
                    .iter()
                    .map(|argument| argument.index()),
            );
            assert_destination_mapping(
                generic_false.target().index(),
                generic_false
                    .arguments()
                    .iter()
                    .map(|argument| argument.index()),
                specialized_false.target.index(),
                specialized_false
                    .arguments
                    .iter()
                    .map(|argument| argument.index()),
                monomorphic_false.target().index(),
                monomorphic_false
                    .arguments()
                    .iter()
                    .map(|argument| argument.index()),
            );
        }
        _ => panic!("both publication boundaries preserve the terminator case"),
    }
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
