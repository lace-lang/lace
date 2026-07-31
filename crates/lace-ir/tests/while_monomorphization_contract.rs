//! Cross-phase contracts for specialized loop-carried state.
//!
//! Generic lowering gives a loop header symbolic, typed SSA parameters.
//! Specialization must close those types and protocol requirements without
//! changing parameter order or turning evidence into runtime values, and the
//! monomorphic seal must preserve the same graph. These tests exercise that
//! composition with both material `Int32` and erasable `Unit` values.

use lace_ir::{
    dump_lir_program, dump_monomorphic_lir, dump_type_specialized_lir, lower_checked_program,
    monomorphize_lir, plan_monomorphic_specializations, GenericLIRBlock,
    GenericLIRBranchDestination, GenericLIRCallableReference, GenericLIREvidence,
    GenericLIRFunction, GenericLIRInstructionKind, GenericLIRProgram,
    GenericLIRSubstitutionEnvironmentKind, GenericLIRTerminatorKind, MonomorphicLIRBlock,
    MonomorphicLIRBranchDestination, MonomorphicLIRCallable, MonomorphicLIRFunction,
    MonomorphicLIRInstructionKind, MonomorphicLIRProgram, MonomorphicLIRTerminatorKind,
    MonomorphicLIRType,
};
#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;

const CONSTRAINED_LOOP_SOURCE: &str =
    "interface Marker {}\n\
     implement Marker for Int32 {}\n\
     implement Marker for Unit {}\n\
     func relay<T: Marker>(value: T) -> T { return value }\n\
     func cycle<T: Marker>(condition: Bool, old: T, replacement: T, initial_count: Int32, next_count: Int32) -> T {\n\
         var current = old\n\
         var running = condition\n\
         var count = initial_count\n\
         while running {\n\
             current = relay<T>(replacement)\n\
             running = false\n\
             count = next_count\n\
         }\n\
         return current\n\
     }\n\
     func cycle_i32(condition: Bool, old: Int32, replacement: Int32, initial_count: Int32, next_count: Int32) -> Int32 {\n\
         return cycle<Int32>(condition, old, replacement, initial_count, next_count)\n\
     }\n\
     func cycle_unit(condition: Bool, old: Unit, replacement: Unit, initial_count: Int32, next_count: Int32) -> Unit {\n\
         return cycle<Unit>(condition, old, replacement, initial_count, next_count)\n\
     }\n";

#[test]
fn generic_loop_state_retains_symbolic_types_and_abstract_call_evidence() {
    let first = lower(CONSTRAINED_LOOP_SOURCE);
    let second = lower(CONSTRAINED_LOOP_SOURCE);
    assert_eq!(dump_lir_program(&first), dump_lir_program(&second));

    let cycle_generic = generic_wrapper_named(&first, "cycle");
    let [cycle_requirement] = cycle_generic.requirements() else {
        panic!("cycle<T> should own exactly one Marker requirement")
    };
    let cycle = generic_function_named(&first, "cycle");
    let relay = generic_function_named(&first, "relay");
    let [condition, old, replacement, initial_count, next_count] = cycle.parameters() else {
        panic!("cycle<T> should retain only its five source runtime parameters")
    };
    let entry = cycle
        .find_block(cycle.entry_block_id())
        .expect("cycle<T>'s entry block should resolve by exact identity");
    let header = generic_block_named(cycle, "while.0.header");
    let body = generic_block_named(cycle, "while.0.body");
    let [current, running, count] = header.parameters() else {
        panic!("cycle<T> should carry current, running, and count in source order")
    };

    assert_eq!(current.type_(), old.type_());
    assert_eq!(running.type_(), condition.type_());
    assert_eq!(count.type_(), initial_count.type_());
    assert_generic_destination(
        generic_branch_destination(entry),
        header,
        &[old.value(), condition.value(), initial_count.value()],
    );

    let call = body
        .instructions()
        .iter()
        .find(|instruction| matches!(instruction.kind(), GenericLIRInstructionKind::Call { .. }))
        .expect("the loop body should retain its constrained relay call");
    let GenericLIRInstructionKind::Call {
        callable: GenericLIRCallableReference::Function(target),
        arguments,
        ..
    } = call.kind()
    else {
        panic!("the relay instruction should be a direct generic function call")
    };
    assert_eq!(target.template(), relay.id());
    assert_eq!(arguments, &[replacement.value()]);
    let environment = first
        .environment(target.environment())
        .expect("the relay application environment should belong to its program");
    let GenericLIRSubstitutionEnvironmentKind::Frame { evidence, .. } = environment.kind() else {
        panic!("relay<T> should retain its applied generic frame")
    };
    let [GenericLIREvidence::Abstract(forwarded)] = evidence.as_slice() else {
        panic!("relay<T> should receive cycle<T>'s one abstract Marker requirement")
    };
    assert_eq!(forwarded.requirement(), *cycle_requirement);
    assert_eq!(forwarded.environment(), first.empty_environment());

    let false_value = body
        .instructions()
        .iter()
        .find(|instruction| {
            matches!(
                instruction.kind(),
                GenericLIRInstructionKind::BooleanConstant(false)
            )
        })
        .expect("the loop body should materialize its final running value");
    assert_generic_destination(
        generic_branch_destination(body),
        header,
        &[call.result(), false_value.result(), next_count.value()],
    );
}

#[test]
fn specialization_closes_loop_types_and_evidence_without_changing_the_graph() {
    let first_generic = lower(CONSTRAINED_LOOP_SOURCE);
    let second_generic = lower(CONSTRAINED_LOOP_SOURCE);
    let first_plan = plan_monomorphic_specializations(&first_generic)
        .expect("the constrained loops should have a finite specialization plan");
    let second_plan = plan_monomorphic_specializations(&second_generic)
        .expect("independent constrained loops should have the same finite plan");
    let first_specialized = dump_type_specialized_lir(&first_generic, &first_plan);
    let second_specialized = dump_type_specialized_lir(&second_generic, &second_plan);

    assert_eq!(first_specialized, second_specialized);
    assert!(
        first_specialized.contains("Marker<Int32>"),
        "{first_specialized}"
    );
    assert!(
        first_specialized.contains("Marker<Unit>"),
        "{first_specialized}"
    );

    let first = monomorphize_lir(&first_generic).expect("the constrained loops should seal");
    let second =
        monomorphize_lir(&second_generic).expect("independent constrained loops should also seal");
    assert_eq!(dump_monomorphic_lir(&first), dump_monomorphic_lir(&second));

    assert_monomorphic_cycle(&first, MonomorphicLIRType::Int32);
    assert_monomorphic_cycle(&first, MonomorphicLIRType::Unit);
}

#[test]
fn nested_and_terminating_loop_shapes_survive_the_monomorphic_seal() {
    let program = monomorphize(
        "func nested(outer_condition: Bool, inner_condition: Bool, initial: Int32, replacement: Int32) -> Int32 {\n\
             var current = initial\n\
             var outer_running = outer_condition\n\
             while outer_running {\n\
                 var inner_running = inner_condition\n\
                 while inner_running {\n\
                     current = replacement\n\
                     inner_running = false\n\
                 }\n\
                 outer_running = false\n\
             }\n\
             return current\n\
         }\n\
         func terminating(condition: Bool, value: Int32) -> Int32 {\n\
             while condition { return value }\n\
             return value\n\
         }\n",
    );
    let nested = monomorphic_function_named(&program, "nested");
    assert_eq!(
        monomorphic_block_named(nested, "while.0.header")
            .parameters()
            .len(),
        2
    );
    assert_eq!(
        monomorphic_block_named(nested, "while.1.header")
            .parameters()
            .len(),
        2
    );

    let terminating = monomorphic_function_named(&program, "terminating");
    let body = monomorphic_block_named(terminating, "while.0.body");
    let exit = monomorphic_block_named(terminating, "while.0.exit");
    assert!(matches!(
        body.terminator().kind(),
        MonomorphicLIRTerminatorKind::Return(_)
    ));
    assert!(matches!(
        exit.terminator().kind(),
        MonomorphicLIRTerminatorKind::Return(_)
    ));
}

fn assert_monomorphic_cycle(program: &MonomorphicLIRProgram, value_type: MonomorphicLIRType) {
    let cycle = monomorphic_function_named_with_return_type(program, "cycle", value_type);
    let [condition, old, replacement, initial_count, next_count] = cycle.parameters() else {
        panic!("cycle<{value_type:?}> should retain five typed runtime parameters")
    };
    let [cycle_evidence] = cycle.evidence() else {
        panic!("cycle<{value_type:?}> should retain one closed Marker witness")
    };
    let expected_evidence = match value_type {
        MonomorphicLIRType::Int32 => "Marker<Int32> via <anonymous implementation> {}",
        MonomorphicLIRType::Unit => "Marker<Unit> via <anonymous implementation> {}",
        MonomorphicLIRType::Bool
        | MonomorphicLIRType::Byte
        | MonomorphicLIRType::String
        | MonomorphicLIRType::Int
        | MonomorphicLIRType::TargetInteger(_)
        | MonomorphicLIRType::TargetPointer(_)
        | MonomorphicLIRType::Tuple(_)
        | MonomorphicLIRType::Array(_)
        | MonomorphicLIRType::Enum(_)
        | MonomorphicLIRType::Struct(_) => {
            unreachable!("the contract requests only Int32 and Unit")
        }
    };
    assert_eq!(cycle_evidence.description(), expected_evidence);
    assert_eq!(old.type_(), value_type);
    assert_eq!(replacement.type_(), value_type);
    let entry = cycle
        .find_block(cycle.entry_block_id())
        .expect("the sealed loop entry should resolve");
    let header = monomorphic_block_named(cycle, "while.0.header");
    let body = monomorphic_block_named(cycle, "while.0.body");
    let [current, running, count] = header.parameters() else {
        panic!("cycle<{value_type:?}> should retain three ordered loop carriers")
    };
    assert_eq!(current.type_(), value_type);
    assert_eq!(running.type_(), MonomorphicLIRType::Bool);
    assert_eq!(count.type_(), MonomorphicLIRType::Int32);
    assert_monomorphic_destination(
        monomorphic_branch_destination(entry),
        header,
        &[old.value(), condition.value(), initial_count.value()],
    );

    let call = body
        .instructions()
        .iter()
        .find(|instruction| {
            matches!(
                instruction.kind(),
                MonomorphicLIRInstructionKind::Call { .. }
            )
        })
        .expect("the specialized body should retain its relay call");
    let MonomorphicLIRInstructionKind::Call {
        callable: MonomorphicLIRCallable::Function(target),
        arguments,
        ..
    } = call.kind()
    else {
        panic!("the specialized relay should remain a direct function call")
    };
    let relay = program
        .function(*target)
        .expect("the relay target should belong to its monomorphic program");
    assert_eq!(relay.display_name(), "relay");
    assert_eq!(relay.return_type(), value_type);
    let [relay_evidence] = relay.evidence() else {
        panic!("relay<{value_type:?}> should retain the forwarded Marker witness")
    };
    assert_eq!(relay_evidence.description(), expected_evidence);
    assert_eq!(relay_evidence.description(), cycle_evidence.description());
    assert_eq!(arguments, &[replacement.value()]);
    let false_value = body
        .instructions()
        .iter()
        .find(|instruction| {
            matches!(
                instruction.kind(),
                MonomorphicLIRInstructionKind::BooleanConstant(false)
            )
        })
        .expect("the specialized body should retain its final running value");
    assert_monomorphic_destination(
        monomorphic_branch_destination(body),
        header,
        &[call.result(), false_value.result(), next_count.value()],
    );
}

fn generic_branch_destination(block: &GenericLIRBlock) -> &GenericLIRBranchDestination {
    let GenericLIRTerminatorKind::Branch(destination) = block.terminator().kind() else {
        panic!("the tested generic block should end in an unconditional branch")
    };
    destination
}

fn assert_generic_destination(
    destination: &GenericLIRBranchDestination,
    target: &GenericLIRBlock,
    arguments: &[lace_ir::GenericLIRValueID],
) {
    assert_eq!(destination.target(), target.id());
    let actual = destination
        .incoming()
        .iter()
        .map(|incoming| {
            let lace_ir::GenericLIRIncomingOperand::Value(value) = incoming else {
                panic!("an ordinary loop edge carries only predecessor values")
            };
            *value
        })
        .collect::<Vec<_>>();
    assert_eq!(actual, arguments);
}

fn monomorphic_branch_destination(block: &MonomorphicLIRBlock) -> &MonomorphicLIRBranchDestination {
    let MonomorphicLIRTerminatorKind::Branch(destination) = block.terminator().kind() else {
        panic!("the tested monomorphic block should end in an unconditional branch")
    };
    destination
}

fn assert_monomorphic_destination(
    destination: &MonomorphicLIRBranchDestination,
    target: &MonomorphicLIRBlock,
    arguments: &[lace_ir::MonomorphicLIRValueID],
) {
    assert_eq!(destination.target(), target.id());
    let actual = destination
        .incoming()
        .iter()
        .map(|incoming| {
            let lace_ir::MonomorphicLIRIncomingOperand::Value(value) = incoming else {
                panic!("an ordinary sealed loop edge carries only predecessor values")
            };
            *value
        })
        .collect::<Vec<_>>();
    assert_eq!(actual, arguments);
}

fn generic_block_named<'function>(
    function: &'function GenericLIRFunction,
    name: &str,
) -> &'function GenericLIRBlock {
    function
        .blocks()
        .iter()
        .find(|block| block.display_name() == Some(name))
        .unwrap_or_else(|| panic!("expected a generic block displayed as `{name}`"))
}

fn monomorphic_block_named<'function>(
    function: &'function MonomorphicLIRFunction,
    name: &str,
) -> &'function MonomorphicLIRBlock {
    function
        .blocks()
        .iter()
        .find(|block| block.display_name() == Some(name))
        .unwrap_or_else(|| panic!("expected a monomorphic block displayed as `{name}`"))
}

fn generic_function_named<'program>(
    program: &'program GenericLIRProgram,
    name: &str,
) -> &'program GenericLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| {
            let declaration = program
                .declaration(function.declaration())
                .expect("a function declaration should belong to its generic program");
            program
                .binding(declaration.binding())
                .and_then(|binding| binding.name().text())
                == Some(name)
        })
        .unwrap_or_else(|| panic!("expected one generic function named `{name}`"))
}

fn generic_wrapper_named<'program>(
    program: &'program GenericLIRProgram,
    name: &str,
) -> &'program lace_ir::GenericLIRGeneric {
    let declaration = program
        .bindings()
        .iter()
        .find(|binding| binding.name().text() == Some(name))
        .and_then(|binding| program.declaration(binding.outermost_content()))
        .unwrap_or_else(|| panic!("expected a top-level declaration named `{name}`"));
    let lace_ir::GenericLIRDeclarationKind::Generic(generic) = declaration.kind() else {
        panic!("`{name}` should have an outer generic wrapper")
    };
    program
        .generic(generic)
        .expect("the generic wrapper should belong to its program")
}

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
        panic!("expected one monomorphic `{name}`, found {matching:#?}")
    };
    function
}

fn monomorphic_function_named_with_return_type<'program>(
    program: &'program MonomorphicLIRProgram,
    name: &str,
    return_type: MonomorphicLIRType,
) -> &'program MonomorphicLIRFunction {
    let matching = program
        .functions()
        .iter()
        .filter(|function| function.display_name() == name && function.return_type() == return_type)
        .collect::<Vec<_>>();
    let [function] = matching.as_slice() else {
        panic!("expected one `{name}` returning {return_type:?}, found {matching:#?}")
    };
    function
}

fn monomorphize(source: &str) -> MonomorphicLIRProgram {
    monomorphize_lir(&lower(source)).unwrap_or_else(|error| {
        panic!(
            "the source loops should seal as monomorphic LIR: {:?}",
            error.diagnostics()
        )
    })
}

fn lower(source: &str) -> GenericLIRProgram {
    let module = parse_module(source);
    let checked = lace_sema::check_module(module.kernel_input(), module.module())
        .expect("the while specialization source should pass semantic analysis");
    lower_checked_program(&checked)
        .expect("the struct-free loop fixture should lower to generic LIR")
}

fn parse_module(source: &str) -> StandardKernelModule {
    StandardKernelModule::parse("while-monomorphization-contract.lace", source)
}
