//! Runtime lowering contracts for calls selected by external argument labels.
//!
//! External labels participate in source-level callable identity and semantic
//! selection. Once HIR has selected one exact declaration, executable IR owns
//! only that target identity and positional operands in parameter order. This
//! erasure rule applies to runtime function and call records; labels inside a
//! structural function type deliberately remain compile-time type identity.
//!
//! The fixture uses two same-typed operands whose values are distinguishable.
//! Selecting the wrong label-only overload or permuting operands would
//! therefore violate an exact identity or SSA-order assertion below.
//!

use lace_ir::{
    dump_lir_program, dump_monomorphic_lir, lower_checked_program, monomorphize_lir,
    GenericLIRCallableReference, GenericLIRFunction, GenericLIRFunctionReference,
    GenericLIRInstruction, GenericLIRInstructionKind, GenericLIRProgram, GenericLIRValueID,
    MonomorphicLIRCallable, MonomorphicLIRFunction, MonomorphicLIRFunctionID,
    MonomorphicLIRInstruction, MonomorphicLIRInstructionKind, MonomorphicLIRProgram,
    MonomorphicLIRValueID,
};
use lace_sema::{
    check_module, CheckedProgram, HIRCallArgument, HIRCallExpression, HIRDeclaration,
    HIRExpression, HIRFunction, HIRStatement, TypeConvertibilityWitness,
};
use lace_source::Span;

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;

const SOURCE: &str =
    include_str!("../../../tests/fixtures/compiler/executable/label-distinguished-overload.lace");

#[test]
fn label_selected_declaration_and_positional_operands_survive_runtime_lowering() {
    let checked = check(SOURCE);
    let selected_hir = hir_function_with_labels(&checked, "choose", &["right", "then"]);
    let main_hir = hir_function_named(&checked, "main");
    let selected_call = returned_call(main_hir);

    assert_eq!(
        selected_call.callee(),
        selected_hir.declaration(),
        "HIR should retain the exact label-selected declaration"
    );
    let [first_hir_argument, second_hir_argument] = selected_call.arguments() else {
        panic!("the selected HIR call should retain two positional operands");
    };
    assert_integer_literal(value_argument(first_hir_argument), 19);
    let [HIRStatement::Binding(identity_binding), HIRStatement::Return(_)] =
        main_hir.body().statements()
    else {
        panic!("main should bind the identity result before returning the selected call");
    };
    let identity_local = identity_binding
        .pattern()
        .introduced_local()
        .expect("the identity result should have one named local binding");
    let HIRExpression::PlaceRead(second_read) =
        strip_identity_coercions(value_argument(second_hir_argument))
    else {
        panic!("the second HIR operand should read the identity-result local");
    };
    let Some(second_place) = second_read.place().as_local() else {
        panic!("the identity-result local read should not contain a field path");
    };
    assert_eq!(
        second_place.binding(),
        identity_local.id(),
        "the second HIR operand should retain the exact identity-result binding"
    );

    let generic = lower_checked_program(&checked)
        .expect("the struct-free label fixture should lower to generic LIR");
    let selected_generic = generic_function_with_span(&generic, selected_hir.span());
    let generic_identity = generic_function_named(&generic, "identity");
    let generic_main = generic_function_named(&generic, "main");
    let generic_instructions = only_generic_block(generic_main).instructions();
    let generic_identity_call = generic_call_to(generic_instructions, generic_identity.id());
    let generic_nineteen = generic_integer(generic_instructions, 19);
    let generic_choose_call = generic_call_to(generic_instructions, selected_generic.id());
    let (_, generic_choose_arguments) = generic_function_call(generic_choose_call)
        .expect("the selected generic-LIR instruction should be a function call");

    assert_eq!(
        generic_choose_arguments,
        &[generic_nineteen.result(), generic_identity_call.result()],
        "generic LIR should carry only positional SSA operands in parameter order"
    );
    assert_runtime_dump_erases_labels(&dump_lir_program(&generic));

    let monomorphic = monomorphize_lir(&generic)
        .expect("the closed labeled-call fixture should produce executable LIR");
    let selected_monomorphic = monomorphic_function_with_span(&monomorphic, selected_hir.span());
    let monomorphic_main = monomorphic_function_named(&monomorphic, "main");
    let monomorphic_identity = monomorphic_function_named(&monomorphic, "identity");
    let monomorphic_instructions = only_monomorphic_block(monomorphic_main).instructions();
    let monomorphic_identity_call =
        monomorphic_call_to(monomorphic_instructions, monomorphic_identity.id());
    let monomorphic_nineteen = monomorphic_integer(monomorphic_instructions, 19);
    let monomorphic_choose_call =
        monomorphic_call_to(monomorphic_instructions, selected_monomorphic.id());
    let (_, monomorphic_choose_arguments) = monomorphic_function_call(monomorphic_choose_call)
        .expect("the selected monomorphic instruction should be a function call");

    assert_eq!(
        monomorphic_choose_arguments,
        &[
            monomorphic_nineteen.result(),
            monomorphic_identity_call.result(),
        ],
        "monomorphic LIR should preserve the selected call's positional SSA order"
    );
    assert_eq!(
        selected_monomorphic
            .parameters()
            .iter()
            .map(|parameter| parameter.name())
            .collect::<Vec<_>>(),
        ["first", "second"],
        "runtime parameters retain internal bindings, not external labels"
    );
    assert_runtime_dump_erases_labels(&dump_monomorphic_lir(&monomorphic));
}

/// Requires runtime dump text to contain none of the fixture's label syntax.
///
/// Structural function-type terms are the intentional exception to runtime
/// erasure. This fixture contains no function-type value, so any occurrence
/// here would mean a runtime declaration or call leaked source label syntax.
///
fn assert_runtime_dump_erases_labels(dump: &str) {
    for source_form in [
        "true value",
        "left first",
        "right first",
        "then second",
        "true:",
        "right:",
        "then:",
    ] {
        assert!(
            !dump.contains(source_form),
            "runtime LIR should erase external label form `{source_form}`:\n{dump}"
        );
    }
}

/// Finds one checked source function by its exact external-label vector.
///
fn hir_function_with_labels<'program>(
    program: &'program CheckedProgram,
    name: &str,
    labels: &[&str],
) -> &'program HIRFunction {
    program
        .primary_hir_module()
        .declarations()
        .iter()
        .filter_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == name => Some(function),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .find(|function| {
            function
                .parameters()
                .iter()
                .map(|parameter| parameter.external_label().map(|label| label.spelling()))
                .eq(labels.iter().copied().map(Some))
        })
        .unwrap_or_else(|| panic!("expected `{name}` with external labels {labels:?}"))
}

/// Finds one nongeneric checked source function with a unique name.
///
fn hir_function_named<'program>(
    program: &'program CheckedProgram,
    name: &str,
) -> &'program HIRFunction {
    let matching = program
        .primary_hir_module()
        .declarations()
        .iter()
        .filter_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == name => Some(function),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .collect::<Vec<_>>();
    let [function] = matching.as_slice() else {
        panic!("expected one checked function named `{name}`, found {matching:#?}");
    };
    function
}

/// Extracts the direct call returned by one straight-line source function.
///
fn returned_call(function: &HIRFunction) -> &HIRCallExpression {
    let Some(HIRStatement::Return(statement)) = function.body().statements().last() else {
        panic!("the fixture function should end with an explicit return");
    };
    let HIRExpression::Call(call) = strip_identity_coercions(statement.expression()) else {
        panic!("the fixture return should contain a selected direct call");
    };
    call
}

/// Extracts the expression from one checked value-mode call operand.
///
/// This label-erasure fixture deliberately contains no `inout` arguments.
/// Requiring the value case here keeps that premise explicit after HIR begins
/// retaining parameter-passing mode at each call site.
///
fn value_argument(argument: &HIRCallArgument) -> &HIRExpression {
    let HIRCallArgument::Value(expression) = argument else {
        panic!("the label-selected fixture should contain only value arguments")
    };
    expression
}

/// Removes only representation-preserving identity coercions from checked HIR.
///
fn strip_identity_coercions(mut expression: &HIRExpression) -> &HIRExpression {
    while let HIRExpression::Coercion(coercion) = expression {
        assert!(matches!(
            coercion.witness(),
            TypeConvertibilityWitness::Identity(_)
        ));
        expression = coercion.operand();
    }
    expression
}

/// Requires one HIR operand to be the expected integer literal.
///
fn assert_integer_literal(expression: &HIRExpression, expected: i128) {
    let HIRExpression::IntegerLiteral(literal) = strip_identity_coercions(expression) else {
        panic!("expected integer literal `{expected}` in selected HIR operands");
    };
    assert_eq!(literal.text(), expected.to_string());
}

/// Finds one generic-LIR function by source-facing binding name.
///
fn generic_function_named<'program>(
    program: &'program GenericLIRProgram,
    name: &str,
) -> &'program GenericLIRFunction {
    let matching = program
        .functions()
        .iter()
        .filter(|function| generic_function_name(program, function) == name)
        .collect::<Vec<_>>();
    let [function] = matching.as_slice() else {
        panic!("expected one generic-LIR function named `{name}`, found {matching:#?}");
    };
    function
}

/// Finds the exact lowered function corresponding to one HIR declaration span.
///
fn generic_function_with_span(program: &GenericLIRProgram, span: Span) -> &GenericLIRFunction {
    let matching = program
        .functions()
        .iter()
        .filter(|function| function.source_span() == Some(span))
        .collect::<Vec<_>>();
    let [function] = matching.as_slice() else {
        panic!("expected one generic-LIR function at {span:?}, found {matching:#?}");
    };
    function
}

/// Resolves the written binding name associated with a generic-LIR function.
///
fn generic_function_name<'program>(
    program: &'program GenericLIRProgram,
    function: &GenericLIRFunction,
) -> &'program str {
    program
        .declaration(function.declaration())
        .and_then(|declaration| program.binding(declaration.binding()))
        .and_then(|binding| binding.name().text())
        .expect("source functions should retain a written generic-LIR binding name")
}

/// Returns the sole straight-line block from one generic-LIR fixture function.
///
fn only_generic_block(function: &GenericLIRFunction) -> &lace_ir::GenericLIRBlock {
    let [block] = function.blocks() else {
        panic!("`{}` should lower to one block", function.linkage_stem());
    };
    block
}

/// Finds one generic-LIR integer instruction by exact value.
///
fn generic_integer(
    instructions: &[GenericLIRInstruction],
    expected: i128,
) -> &GenericLIRInstruction {
    instructions
        .iter()
        .find(|instruction| {
            matches!(instruction.kind(), GenericLIRInstructionKind::IntegerConstant(value) if *value == expected)
        })
        .unwrap_or_else(|| panic!("expected generic-LIR integer `{expected}`"))
}

/// Finds the unique generic-LIR call to one exact template.
///
fn generic_call_to(
    instructions: &[GenericLIRInstruction],
    target: lace_ir::GenericLIRFunctionID,
) -> &GenericLIRInstruction {
    let matching = instructions
        .iter()
        .filter(|instruction| {
            generic_function_call(instruction)
                .is_some_and(|(reference, _)| reference.template() == target)
        })
        .collect::<Vec<_>>();
    let [instruction] = matching.as_slice() else {
        panic!("expected one generic-LIR call to {target:?}, found {matching:#?}");
    };
    instruction
}

/// Returns the exact function reference and positional operands of one call.
///
fn generic_function_call(
    instruction: &GenericLIRInstruction,
) -> Option<(GenericLIRFunctionReference, &[GenericLIRValueID])> {
    let GenericLIRInstructionKind::Call {
        callable: GenericLIRCallableReference::Function(function),
        arguments,
        ..
    } = instruction.kind()
    else {
        return None;
    };
    Some((*function, arguments))
}

/// Finds one reachable monomorphic function by exact source declaration span.
///
fn monomorphic_function_with_span(
    program: &MonomorphicLIRProgram,
    span: Span,
) -> &MonomorphicLIRFunction {
    let matching = program
        .functions()
        .iter()
        .filter(|function| function.source_span() == Some(span))
        .collect::<Vec<_>>();
    let [function] = matching.as_slice() else {
        panic!("expected one monomorphic function at {span:?}, found {matching:#?}");
    };
    function
}

/// Finds one reachable monomorphic function by its unique display name.
///
fn monomorphic_function_named<'program>(
    program: &'program MonomorphicLIRProgram,
    name: &str,
) -> &'program MonomorphicLIRFunction {
    let matching = program
        .functions()
        .iter()
        .filter(|function| function.display_name() == name)
        .collect::<Vec<_>>();
    let [function] = matching.as_slice() else {
        panic!("expected one monomorphic function named `{name}`, found {matching:#?}");
    };
    function
}

/// Returns the sole straight-line block from one monomorphic fixture function.
///
fn only_monomorphic_block(function: &MonomorphicLIRFunction) -> &lace_ir::MonomorphicLIRBlock {
    let [block] = function.blocks() else {
        panic!("`{}` should seal to one block", function.display_name());
    };
    block
}

/// Finds one monomorphic integer instruction by exact value.
///
fn monomorphic_integer(
    instructions: &[MonomorphicLIRInstruction],
    expected: i32,
) -> &MonomorphicLIRInstruction {
    instructions
        .iter()
        .find(|instruction| {
            matches!(instruction.kind(), MonomorphicLIRInstructionKind::IntegerConstant(value) if *value == i128::from(expected))
        })
        .unwrap_or_else(|| panic!("expected monomorphic integer `{expected}`"))
}

/// Finds the unique monomorphic call to one exact function identity.
///
fn monomorphic_call_to(
    instructions: &[MonomorphicLIRInstruction],
    target: MonomorphicLIRFunctionID,
) -> &MonomorphicLIRInstruction {
    let matching = instructions
        .iter()
        .filter(|instruction| {
            monomorphic_function_call(instruction)
                .is_some_and(|(call_target, _)| call_target == target)
        })
        .collect::<Vec<_>>();
    let [instruction] = matching.as_slice() else {
        panic!("expected one monomorphic call to {target:?}, found {matching:#?}");
    };
    instruction
}

/// Returns the exact monomorphic target and positional operands of one call.
///
fn monomorphic_function_call(
    instruction: &MonomorphicLIRInstruction,
) -> Option<(MonomorphicLIRFunctionID, &[MonomorphicLIRValueID])> {
    let MonomorphicLIRInstructionKind::Call {
        callable: MonomorphicLIRCallable::Function(function),
        arguments,
        ..
    } = instruction.kind()
    else {
        return None;
    };
    Some((*function, arguments))
}

/// Parses and checks one self-contained kernel-only source fixture.
///
fn check(text: &str) -> CheckedProgram {
    let module = StandardKernelModule::parse("external-label-lowering-contract.lace", text);
    check_module(module.kernel_input(), module.module())
        .expect("the label-selected runtime fixture should check")
}
