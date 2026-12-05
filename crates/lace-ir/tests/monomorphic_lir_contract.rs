//! Public contracts for the sealed native LIR boundary.
//!
//! These tests consume only `MonomorphicLIRProgram` APIs. Exhaustive matches on
//! its runtime types, instructions, callables, and terminators are compile-time
//! evidence that backend clients have no binder, substitution-frame, abstract-
//! evidence, or compile-time-materialization case to handle.

use lace_ir::{
    dump_monomorphic_lir, monomorphize_lir, GenericLIRProgram, MonomorphicLIRCallable,
    MonomorphicLIRFunction, MonomorphicLIRFunctionOrigin, MonomorphicLIRIncomingOperand,
    MonomorphicLIRInstructionKind, MonomorphicLIRKernelIntrinsic, MonomorphicLIRProgram,
    MonomorphicLIRTerminatorKind, MonomorphicLIRType,
};
use lace_literate::TokenRange;
use lace_sema::{
    check_modules_with_prelude_and_scraps, KernelSyntaxInput, ModuleSyntaxInput,
    PreludeSyntaxInput, EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{BytePosition, SourceID, SourceManager};
use lace_syntax::ModuleSyntax;

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::{parse_standard_kernel, StandardKernelModule};

#[test]
fn sealed_program_exposes_only_runtime_operations_after_type_value_and_evidence_specialization() {
    let program = monomorphize(
        "interface Marker {}\n\
         implement Marker for Int32 {}\n\
         func choose<T: Marker, N: Int32>(value: T) -> Int32 {\n\
             let _ = value\n\
             return N\n\
         }\n\
         func main() -> Int32 { return choose<Int32, 3>(0) }\n",
    );

    for function in program.functions() {
        assert_runtime_type(function.return_type());
        for parameter in function.parameters() {
            assert_runtime_type(parameter.type_());
            assert_eq!(parameter.value().function(), function.id());
        }
        for block in function.blocks() {
            assert_eq!(block.id().function(), function.id());
            assert_eq!(
                function.find_block(block.id()).map(|found| found.id()),
                Some(block.id())
            );
            for parameter in block.parameters() {
                assert_runtime_type(parameter.type_());
                assert_eq!(parameter.value().function(), function.id());
            }
            for instruction in block.instructions() {
                assert_runtime_type(instruction.result_type());
                match instruction.kind() {
                    MonomorphicLIRInstructionKind::BooleanConstant(_) => {}
                    MonomorphicLIRInstructionKind::UnitConstant => {}
                    MonomorphicLIRInstructionKind::IntegerConstant(_) => {}
                    MonomorphicLIRInstructionKind::StringLiteral(_) => {}
                    MonomorphicLIRInstructionKind::StringCodeUnitCount { operand } => {
                        assert_eq!(operand.function(), function.id());
                    }
                    MonomorphicLIRInstructionKind::StringCodeUnit { operand, index, .. } => {
                        assert_eq!(operand.function(), function.id());
                        assert_eq!(index.function(), function.id());
                    }
                    MonomorphicLIRInstructionKind::ConstructTuple { elements } => {
                        assert!(elements
                            .iter()
                            .all(|element| element.function() == function.id()));
                    }
                    MonomorphicLIRInstructionKind::ConstructArray { elements } => {
                        assert!(elements
                            .iter()
                            .all(|element| element.function() == function.id()));
                    }
                    MonomorphicLIRInstructionKind::RepeatArray { element, .. } => {
                        assert_eq!(element.function(), function.id());
                    }
                    MonomorphicLIRInstructionKind::ArrayCount { evaluated_base, .. } => {
                        assert!(evaluated_base.is_none_or(|base| base.function() == function.id()));
                    }
                    MonomorphicLIRInstructionKind::CheckArrayIndex { index, .. } => {
                        assert_eq!(index.function(), function.id());
                    }
                    MonomorphicLIRInstructionKind::CheckForeignByteRegionBounds {
                        source,
                        start,
                        count,
                        ..
                    } => {
                        assert_eq!(source.value().function(), function.id());
                        assert_eq!(start.function(), function.id());
                        assert_eq!(count.function(), function.id());
                    }
                    MonomorphicLIRInstructionKind::SelectArrayElement {
                        base,
                        checked_index,
                        ..
                    } => {
                        assert_eq!(base.function(), function.id());
                        assert_eq!(checked_index.function(), function.id());
                    }
                    MonomorphicLIRInstructionKind::UpdateArrayElements {
                        base, updates, ..
                    } => {
                        assert_eq!(base.function(), function.id());
                        assert!(updates.iter().all(|update| {
                            update.checked_index().function() == function.id()
                                && update.value().function() == function.id()
                        }));
                    }
                    MonomorphicLIRInstructionKind::ProjectTupleElement { base, .. } => {
                        assert_eq!(base.function(), function.id());
                    }
                    MonomorphicLIRInstructionKind::UpdateTupleElement { base, value, .. } => {
                        assert_eq!(base.function(), function.id());
                        assert_eq!(value.function(), function.id());
                    }
                    MonomorphicLIRInstructionKind::ConstructStruct { initializers, .. } => {
                        assert!(initializers
                            .iter()
                            .all(|initializer| initializer.value().function() == function.id()));
                    }
                    MonomorphicLIRInstructionKind::ConstructEnumCase { .. } => {}
                    MonomorphicLIRInstructionKind::ProjectField { base, .. } => {
                        assert_eq!(base.function(), function.id());
                    }
                    MonomorphicLIRInstructionKind::UpdateField { base, value, .. } => {
                        assert_eq!(base.function(), function.id());
                        assert_eq!(value.function(), function.id());
                    }
                    MonomorphicLIRInstructionKind::Call {
                        callable,
                        arguments,
                        ..
                    } => {
                        assert_callable_is_closed(&program, *callable);
                        assert!(arguments
                            .iter()
                            .all(|argument| argument.function() == function.id()));
                    }
                    MonomorphicLIRInstructionKind::ForeignCall {
                        callable,
                        arguments,
                        ..
                    } => {
                        assert_callable_is_closed(&program, *callable);
                        for argument in arguments {
                            match argument {
                                lace_ir::MonomorphicLIRForeignCallArgument::Value(value) => {
                                    assert_eq!(value.function(), function.id());
                                }
                                lace_ir::MonomorphicLIRForeignCallArgument::ByteRegion(region) => {
                                    for value in [
                                        region.source().value(),
                                        region.start(),
                                        region.count(),
                                        region.bounds_check(),
                                    ] {
                                        assert_eq!(value.function(), function.id());
                                    }
                                }
                            }
                        }
                    }
                }
            }
            match block.terminator().kind() {
                MonomorphicLIRTerminatorKind::Return(value) => {
                    assert_eq!(value.function(), function.id());
                }
                MonomorphicLIRTerminatorKind::Branch(destination) => {
                    assert_eq!(destination.target().function(), function.id());
                    assert!(destination
                        .incoming()
                        .iter()
                        .all(|incoming| incoming_belongs_to_edge(&program, function, incoming)));
                }
                MonomorphicLIRTerminatorKind::ConditionalBranch {
                    condition,
                    true_destination,
                    false_destination,
                } => {
                    assert_eq!(condition.function(), function.id());
                    for destination in [true_destination, false_destination] {
                        assert_eq!(destination.target().function(), function.id());
                        assert!(destination.incoming().iter().all(|incoming| {
                            incoming_belongs_to_edge(&program, function, incoming)
                        }));
                    }
                }
                MonomorphicLIRTerminatorKind::SwitchEnum {
                    scrutinee,
                    case_groups,
                } => {
                    assert_eq!(scrutinee.function(), function.id());
                    for group in case_groups {
                        assert!(group
                            .cases()
                            .iter()
                            .all(|case| { program.enum_case(*case).is_some() }));
                        assert_eq!(group.destination().target().function(), function.id());
                        assert!(group.destination().incoming().iter().all(|incoming| {
                            incoming_belongs_to_edge(&program, function, incoming)
                        }));
                    }
                }
                MonomorphicLIRTerminatorKind::Unreachable { source } => {
                    assert_eq!(source.function(), function.id());
                }
                MonomorphicLIRTerminatorKind::Trap => {}
            }
        }
        assert!(function.find_block(function.entry_block_id()).is_some());
    }

    let dump = dump_monomorphic_lir(&program);
    assert!(dump.contains("function choose"));
    assert!(dump.contains("integer 3 : Int32"));
    for forbidden in ["materialize", "binder", "abstract evidence", "frame "] {
        assert!(
            !dump.contains(forbidden),
            "sealed dump must not contain residual `{forbidden}` state:\n{dump}"
        );
    }
}

fn incoming_belongs_to_edge(
    program: &MonomorphicLIRProgram,
    function: &MonomorphicLIRFunction,
    incoming: &MonomorphicLIRIncomingOperand,
) -> bool {
    match incoming {
        MonomorphicLIRIncomingOperand::Value(value) => value.function() == function.id(),
        MonomorphicLIRIncomingOperand::Payload(slot) => program.enum_payload_slot(*slot).is_some(),
    }
}

#[test]
fn witness_requirements_target_reachable_monomorphic_functions_by_position() {
    let program = monomorphize(
        "interface Unary { func apply(value: This) -> This }\n\
         implement Unary for Int32 {\n\
             func apply(value: Int32) -> Int32 { return value }\n\
         }\n\
         func inner<T: Unary>(value: T) -> T { return value }\n\
         func caller(value: Int32) -> Int32 { return inner(value) }\n",
    );
    let inner = function_named(&program, "inner");
    let [evidence] = inner.evidence() else {
        panic!("inner<Int32> should retain its selected Unary witness")
    };
    let [requirement_target] = evidence.requirement_targets() else {
        panic!("Unary's one requirement should target a monomorphic function")
    };
    assert_callable_is_closed(&program, *requirement_target);
    let MonomorphicLIRCallable::Function(requirement_target) = requirement_target else {
        panic!("Unary's source requirement should map to a function")
    };
    let apply = program
        .function(*requirement_target)
        .expect("the requirement target should resolve in the sealed program");

    assert_eq!(apply.display_name(), "apply");
    assert!(matches!(
        apply.origin(),
        MonomorphicLIRFunctionOrigin::Evidence { consumer, .. } if consumer == inner.id()
    ));
    assert!(evidence.description().contains("Unary<Int32>"));
    assert!(evidence.description().contains("apply"));
}

#[test]
fn direct_calls_and_specialization_origins_use_only_monomorphic_function_ids() {
    let program = monomorphize(
        "func identity<T>(value: T) -> T { return value }\n\
         func main() -> Int32 { return identity<Int32>(7) }\n",
    );
    let main = function_named(&program, "main");
    let identity = function_named(&program, "identity");
    let [block] = main.blocks() else {
        panic!("main should have one block")
    };
    let [constant, call] = block.instructions() else {
        panic!("main should materialize its literal and call identity")
    };

    assert!(matches!(
        constant.kind(),
        MonomorphicLIRInstructionKind::IntegerConstant(7)
    ));
    let MonomorphicLIRInstructionKind::Call {
        callable: MonomorphicLIRCallable::Function(target),
        arguments,
        ..
    } = call.kind()
    else {
        panic!("the sealed call should name a monomorphic function")
    };
    assert_eq!(*target, identity.id());
    assert_eq!(arguments, &[constant.result()]);
    assert!(matches!(
        identity.origin(),
        MonomorphicLIRFunctionOrigin::Call { caller, .. } if caller == main.id()
    ));
}

#[test]
fn a_generic_immutable_local_seals_as_the_parameter_value_it_aliases() {
    let program = monomorphize(
        "func identity<T>(value: T) -> T {\n\
             let local = value\n\
             return local\n\
         }\n\
         func main() -> Int32 { return identity<Int32>(17) }\n",
    );
    let identity = function_named(&program, "identity");
    let [parameter] = identity.parameters() else {
        panic!("identity<Int32> should retain its monomorphic parameter")
    };
    let block = only_block(identity);

    assert!(
        block.instructions().is_empty(),
        "sealing an immutable alias must not invent storage or a copy instruction"
    );
    assert_eq!(parameter.type_(), MonomorphicLIRType::Int32);
    assert_eq!(identity.return_type(), MonomorphicLIRType::Int32);
    assert_return(block, parameter.value());
}

#[test]
fn unit_values_survive_sealing_as_ordinary_typed_ssa_values() {
    const SOURCE: &str = "alias Done = Unit\n\
         func identity<T>(value: T) -> T { return value }\n\
         func explicit() -> Done { return () }\n\
         func bare() -> Unit { return }\n\
         func implicit() -> Done {}\n\
         func keep(value: Done) -> Unit { return value }\n\
         func calls(value: Unit) -> Unit {\n\
             explicit()\n\
             bare()\n\
             implicit()\n\
             keep(value)\n\
             return identity<Unit>(value)\n\
         }\n";
    let first = monomorphize(SOURCE);
    let second = monomorphize(SOURCE);
    let explicit = function_named(&first, "explicit");
    let bare = function_named(&first, "bare");
    let implicit = function_named(&first, "implicit");
    let keep = function_named(&first, "keep");
    let identity = function_named(&first, "identity");
    let calls = function_named(&first, "calls");

    for completion in [explicit, bare, implicit] {
        let block = only_block(completion);
        let [instruction] = block.instructions() else {
            panic!("a Unit completion should define exactly one singleton value")
        };

        assert!(matches!(
            instruction.kind(),
            MonomorphicLIRInstructionKind::UnitConstant
        ));
        assert_eq!(instruction.result_type(), completion.return_type());
        assert_return(block, instruction.result());
    }
    assert_eq!(explicit.return_type(), bare.return_type());
    assert_eq!(explicit.return_type(), implicit.return_type());

    let [parameter] = keep.parameters() else {
        panic!("keep should retain its Unit parameter")
    };
    let block = only_block(keep);
    assert_eq!(parameter.type_(), keep.return_type());
    assert_eq!(keep.return_type(), explicit.return_type());
    assert!(block.instructions().is_empty());
    assert_return(block, parameter.value());

    let [identity_parameter] = identity.parameters() else {
        panic!("identity<Unit> should retain its specialized Unit parameter")
    };
    assert_eq!(identity_parameter.type_(), identity.return_type());
    assert_eq!(identity.return_type(), keep.return_type());
    assert_return(only_block(identity), identity_parameter.value());

    let [calls_parameter] = calls.parameters() else {
        panic!("calls should retain its Unit parameter")
    };
    let block = only_block(calls);
    let [explicit_call, bare_call, implicit_call, keep_call, identity_call] = block.instructions()
    else {
        panic!("every Unit-returning call should define an ordinary SSA value")
    };
    assert_direct_call(explicit_call.kind(), explicit, &[]);
    assert_direct_call(bare_call.kind(), bare, &[]);
    assert_direct_call(implicit_call.kind(), implicit, &[]);
    assert_direct_call(keep_call.kind(), keep, &[calls_parameter.value()]);
    assert_direct_call(identity_call.kind(), identity, &[calls_parameter.value()]);
    for call in [
        explicit_call,
        bare_call,
        implicit_call,
        keep_call,
        identity_call,
    ] {
        assert_eq!(call.result_type(), calls.return_type());
    }
    let distinct_results = block
        .instructions()
        .iter()
        .map(|instruction| instruction.result())
        .collect::<std::collections::HashSet<_>>();
    assert_eq!(distinct_results.len(), block.instructions().len());
    assert_return(block, identity_call.result());
    assert!(matches!(
        identity.origin(),
        MonomorphicLIRFunctionOrigin::Call { caller, .. } if caller == calls.id()
    ));

    let dump = dump_monomorphic_lir(&first);
    assert_eq!(dump, dump_monomorphic_lir(&second));
    assert_eq!(
        dump.matches(" = unit : Unit").count(),
        3,
        "all three Unit completion forms must remain visible in the runtime dump:\n{dump}"
    );
    assert!(dump.contains(&format!(
        "function keep [linkage: {}](%0 value: Unit) -> Unit",
        keep.linkage_name()
    )));
}

#[test]
fn ordinary_int_parameters_and_results_cross_monomorphic_publication() {
    const SOURCE: &str = "func keep(value: Int) -> Int { return value }\n";
    let program = monomorphize(SOURCE);
    let keep = function_named(&program, "keep");
    let [value] = keep.parameters() else {
        panic!("keep should retain its one ordinary Int parameter")
    };
    assert_eq!(value.type_(), MonomorphicLIRType::Int);
    assert_eq!(keep.return_type(), MonomorphicLIRType::Int);
    assert!(dump_monomorphic_lir(&program).contains("value: Int) -> Int"));
}

#[test]
fn widening_seals_as_an_exact_int32_to_int_kernel_call() {
    const SOURCE: &str = "func widen(value: Int32) -> Int { return value }\n";
    let (generic, _) = lower_with_prelude(SOURCE);
    let program = monomorphize_lir(&generic)
        .expect("the selected widening conversion should seal as monomorphic LIR");
    let conversion = function_named(&program, "convert_implicitly");
    let [source] = conversion.parameters() else {
        panic!("the selected conversion should retain its Int32 receiver")
    };
    assert_eq!(source.type_(), MonomorphicLIRType::Int32);
    assert_eq!(conversion.return_type(), MonomorphicLIRType::Int);
    let widening = conversion
        .blocks()
        .iter()
        .flat_map(|block| block.instructions())
        .find(|instruction| {
            matches!(
                instruction.kind(),
                MonomorphicLIRInstructionKind::Call {
                    callable: MonomorphicLIRCallable::KernelIntrinsic(
                        MonomorphicLIRKernelIntrinsic::WidenInt32ToInt
                    ),
                    ..
                }
            )
        })
        .expect("the conversion should retain its exact widening identity");
    assert_eq!(widening.result_type(), MonomorphicLIRType::Int);
}

#[test]
fn generic_requirement_implementations_report_their_call_site_specialization_boundary() {
    const SOURCE: &str = "interface Projector {\n\
             func project<N: This>(this) -> This\n\
         }\n\
         implement<T: Type> Projector for T {\n\
             func project<N: T>(this) -> T { return this }\n\
         }\n\
         func retain<T: Projector>(value: T) -> T { return value }\n\
         func main() -> Int32 { return retain<Int32>(0) }\n";
    let generic = lower(SOURCE);
    let error = monomorphize_lir(&generic)
        .expect_err("generic requirement dispatch needs call-site generic arguments");
    let [diagnostic] = error.diagnostics() else {
        panic!("the generic requirement boundary should produce one focused diagnostic")
    };

    assert_eq!(
        diagnostic.message(),
        "native specialization cannot seal a generic protocol requirement implementation"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this selected implementation still requires call-site generic arguments"
    );
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        SOURCE
            .rfind("func project<N: T>")
            .expect("the implementation method occurs in the fixture")
            + "func ".len()
    );
}

#[test]
fn dumps_are_deterministic_across_independent_program_owners() {
    const SOURCE: &str = "interface Unary { func apply(value: This) -> This }\n\
         implement Unary for Int32 {\n\
             func apply(value: Int32) -> Int32 { return value }\n\
         }\n\
         func inner<T: Unary>(value: T) -> T { return value }\n\
         func identity<T>(value: T) -> T { return value }\n\
         func call_inner(value: Int32) -> Int32 { return inner<Int32>(value) }\n\
         func call_identity(value: Int32) -> Int32 { return identity<Int32>(value) }\n";

    let first = monomorphize(SOURCE);
    let second = monomorphize(SOURCE);

    assert_eq!(dump_monomorphic_lir(&first), dump_monomorphic_lir(&second));
}

#[test]
fn function_ids_from_independent_monomorphic_programs_never_alias() {
    let first = monomorphize("func main() -> Int32 { return 0 }\n");
    let second = monomorphize("func main() -> Int32 { return 0 }\n");
    let first_id = first.functions()[0].id();
    let second_id = second.functions()[0].id();

    assert!(first.function(second_id).is_none());
    assert!(second.function(first_id).is_none());
}

fn function_named<'program>(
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

fn only_block(function: &MonomorphicLIRFunction) -> &lace_ir::MonomorphicLIRBlock {
    let [block] = function.blocks() else {
        panic!("the source function should seal with one entry block")
    };
    assert_eq!(function.entry_block_id(), block.id());
    block
}

fn assert_direct_call(
    kind: &MonomorphicLIRInstructionKind,
    expected_target: &MonomorphicLIRFunction,
    expected_arguments: &[lace_ir::MonomorphicLIRValueID],
) {
    let MonomorphicLIRInstructionKind::Call {
        callable: MonomorphicLIRCallable::Function(target),
        arguments,
        ..
    } = kind
    else {
        panic!("the source call should name an exact monomorphic function")
    };

    assert_eq!(*target, expected_target.id());
    assert_eq!(arguments, expected_arguments);
}

fn assert_return(block: &lace_ir::MonomorphicLIRBlock, expected: lace_ir::MonomorphicLIRValueID) {
    let MonomorphicLIRTerminatorKind::Return(actual) = block.terminator().kind() else {
        panic!("the straight-line source function should end with return")
    };
    assert_eq!(*actual, expected);
}

fn assert_runtime_type(type_: MonomorphicLIRType) {
    match type_ {
        MonomorphicLIRType::Bool => {}
        MonomorphicLIRType::Byte => {}
        MonomorphicLIRType::String => {}
        MonomorphicLIRType::Unit => {}
        MonomorphicLIRType::Int => {}
        MonomorphicLIRType::Int32 => {}
        MonomorphicLIRType::TargetInteger(_) => {}
        MonomorphicLIRType::TargetPointer(_) => {}
        MonomorphicLIRType::Tuple(_) => {}
        MonomorphicLIRType::Array(_) => {}
        MonomorphicLIRType::Enum(_) => {}
        MonomorphicLIRType::Struct(_) => {}
    }
}

fn assert_callable_is_closed(program: &MonomorphicLIRProgram, callable: MonomorphicLIRCallable) {
    match callable {
        MonomorphicLIRCallable::Function(target) => {
            program
                .function(target)
                .expect("sealed calls use program-owned function identities");
        }
        MonomorphicLIRCallable::ForeignFunction(target) => {
            program
                .foreign_function(target)
                .expect("sealed calls use program-owned foreign identities");
        }
        MonomorphicLIRCallable::CompilerOperation(target) => {
            program
                .compiler_operation(target)
                .expect("sealed calls use program-owned target-operation identities");
        }
        MonomorphicLIRCallable::KernelIntrinsic(intrinsic) => match intrinsic {
            MonomorphicLIRKernelIntrinsic::WidenInt32ToInt
            | MonomorphicLIRKernelIntrinsic::CheckedAddInt32
            | MonomorphicLIRKernelIntrinsic::CheckedSubtractInt32
            | MonomorphicLIRKernelIntrinsic::CheckedMultiplyInt32
            | MonomorphicLIRKernelIntrinsic::CheckedDivideInt32
            | MonomorphicLIRKernelIntrinsic::CheckedRemainderInt32
            | MonomorphicLIRKernelIntrinsic::SignedLessThanInt32
            | MonomorphicLIRKernelIntrinsic::CheckedAddInt
            | MonomorphicLIRKernelIntrinsic::CheckedSubtractInt
            | MonomorphicLIRKernelIntrinsic::SignedLessThanInt
            | MonomorphicLIRKernelIntrinsic::Trap
            | MonomorphicLIRKernelIntrinsic::CheckedMultiplyInt => {}
        },
    }
}

fn monomorphize(text: &str) -> MonomorphicLIRProgram {
    let generic = lower(text);
    monomorphize_lir(&generic).unwrap_or_else(|error| {
        panic!(
            "the contract source should seal as monomorphic LIR: {:?}",
            error.diagnostics()
        )
    })
}

fn lower(text: &str) -> GenericLIRProgram {
    let module = parse_module(text);
    let checked = lace_sema::check_module(module.kernel_input(), module.module())
        .expect("the monomorphic-LIR contract source should pass semantic analysis");
    lace_ir::lower_checked_program(&checked)
        .expect("the struct-free monomorphization fixture should lower to generic LIR")
}

fn lower_with_prelude(text: &str) -> (GenericLIRProgram, SourceID) {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude_id = sources.add_source(EMBEDDED_PRELUDE_SOURCE_NAME, EMBEDDED_PRELUDE_SOURCE);
    let user_id = sources.add_source("monomorphic-lir-conversion.lace", text);
    let prelude = parse_source(&sources, prelude_id);
    let user = parse_source(&sources, user_id);
    let checked = check_modules_with_prelude_and_scraps(
        KernelSyntaxInput::new(kernel.module()),
        PreludeSyntaxInput::new(&prelude),
        &[ModuleSyntaxInput::new(0, &user)],
        &[],
        &[],
    )
    .expect("the embedded prelude and conversion fixture should pass semantic analysis");
    (
        lace_ir::lower_checked_program(&checked)
            .expect("the struct-free conversion fixture should lower to generic LIR"),
        user_id,
    )
}

fn parse_module(text: &str) -> StandardKernelModule {
    StandardKernelModule::parse("monomorphic-lir-contract.lace", text)
}

fn parse_source(sources: &SourceManager, source_id: SourceID) -> ModuleSyntax {
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("test source should parse")
}
