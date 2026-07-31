//! Generic-LIR staging contracts for checked foreign calls.
//!
//! Every admitted foreign declaration crosses into generic LIR as inert
//! metadata, regardless of reachability. Dormant declarations may therefore
//! change generic presentation, bindings, and declaration arenas, but must not
//! change executable reachability, specialization, monomorphic output, LLVM,
//! or native dependencies. A reachable call names that phase-owned metadata
//! through a dedicated callable identity while retaining the complete logical
//! call: Unit values, source evaluation order, effects, and authorization all
//! remain visible. Specialization now publishes reachable foreign callables as
//! bodyless, program-owned inventory entries and rewrites calls to those exact
//! identities. Dormant metadata must remain inert, while every reachable call
//! keeps its logical operands and its own checked authorization evidence.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_ir::{
    dump_lir_program, dump_monomorphic_lir, dump_monomorphization_plan, dump_type_specialized_lir,
    lower_checked_program, monomorphize_lir, plan_monomorphic_specializations,
    GenericLIRBuiltinType, GenericLIRCallableReference, GenericLIRCompileTimeTermKind,
    GenericLIRConcreteValue, GenericLIRFunction, GenericLIRInstruction, GenericLIRInstructionKind,
    GenericLIRProgram, GenericLIRType, LIRCallAuthorization, LIRCallableEffects,
    MonomorphicLIRCallable, MonomorphicLIRFunction, MonomorphicLIRInstruction,
    MonomorphicLIRInstructionKind, MonomorphicLIRProgram, MonomorphicLIRType, MonomorphizationPlan,
    PlannedCallable, PlannedFunctionInstance,
};
use lace_sema::{
    check_semantic_program, CheckedProgram, EnvironmentModuleRole, EnvironmentModuleSyntaxInput,
    KernelSyntaxInput, KnownEnvironmentModule, LogicalModuleSyntaxInput, ModuleSyntaxInput,
    ParsedScrapSyntaxInput, SemanticProgramInput,
};
use lace_source::SourceManager;
use lace_target::{resolve_target, ForeignCallingConvention, Target};

const C_SOURCE: &str = "target(c_int) type Int;\n\
                        target(c_size) type Size;\n\
                        target(c_raw_pointer) type RawPtr;\n\
                        target(c_pointer) type Ptr<T>;\n\
                        target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Bool;\n";

#[test]
fn unused_foreign_metadata_does_not_change_executable_reachability() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let ordinary = check("import C\nfunc main() -> Int32 { return 0 }\n", true);
    let with_foreign = check(
        "import C\n\
         foreign(\"C\", symbol: \"lace_unused_pointer\") unsafe func unused_pointer(\
             value: C.Ptr<C.Int>\
         ) -> C.RawPtr;\n\
         func main() -> Int32 { return 0 }\n",
        true,
    );

    let ordinary_lir =
        lower_checked_program(&ordinary).expect("ordinary main should lower to generic LIR");
    let foreign_lir = lower_checked_program(&with_foreign)
        .expect("an unused foreign declaration is not executable code");

    assert_eq!(
        ordinary_lir.functions().len(),
        foreign_lir.functions().len()
    );
    let ordinary_plan = plan_monomorphic_specializations(&ordinary_lir)
        .expect("ordinary main should have a finite specialization plan");
    let foreign_plan = plan_monomorphic_specializations(&foreign_lir)
        .expect("unused foreign metadata must not enter specialization planning");
    assert!(foreign_plan.foreign_functions().is_empty());
    assert!(foreign_plan.compiler_operations().is_empty());
    assert_eq!(
        dump_monomorphization_plan(&ordinary_lir, &ordinary_plan),
        dump_monomorphization_plan(&foreign_lir, &foreign_plan),
        "unused foreign metadata must not change planned reachability or instances",
    );

    let ordinary_monomorphic =
        monomorphize_lir(&ordinary_lir).expect("ordinary main should monomorphize");
    let foreign_monomorphic = monomorphize_lir(&foreign_lir)
        .expect("unused foreign metadata needs no monomorphic representation");
    assert!(foreign_monomorphic.foreign_functions().is_empty());
    assert!(foreign_monomorphic.compiler_operations().is_empty());
    assert_eq!(
        dump_monomorphic_lir(&ordinary_monomorphic),
        dump_monomorphic_lir(&foreign_monomorphic),
        "unused foreign metadata must not change sealed runtime code",
    );
}

#[test]
fn a_unit_foreign_call_seals_its_logical_shape_and_phase_owned_identity() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let source = "foreign(\"C\", symbol: \"lace_tick\") unsafe func tick(value: Unit);\n\
         func main() -> Int32 {\n\
             unsafe tick(())\n\
             return 0\n\
         }\n";
    let lowered = lower_checked_program(&check(source, false))
        .expect("generic LIR should retain a complete logical foreign call");
    let [foreign] = lowered.foreign_function_declarations() else {
        panic!("the program should retain exactly one foreign declaration");
    };
    let main = function_named(&lowered, "main");
    let [unit, call, _zero] = only_block(main).instructions() else {
        panic!("main should define the Unit operand, call, and return literal in order");
    };
    let GenericLIRInstructionKind::Call {
        callable: GenericLIRCallableReference::ForeignFunction(callable),
        arguments,
        authorization,
    } = call.kind()
    else {
        panic!("tick should lower through the distinct foreign callable identity");
    };

    assert_eq!(*callable, foreign.id());
    assert_eq!(
        lowered
            .foreign_function_declaration(*callable)
            .expect("the call identity should resolve in its owning program"),
        foreign,
    );
    let [logical_parameter] = foreign.signature().parameters() else {
        panic!("tick should retain its one logical Unit parameter");
    };
    assert_unit_type(
        &lowered,
        logical_parameter
            .type_()
            .value_type()
            .expect("the fixture has an ordinary Unit parameter"),
    );
    assert_unit_type(&lowered, foreign.signature().result_type());
    assert_eq!(foreign.signature().effects(), LIRCallableEffects::UNSAFE);
    assert!(matches!(
        unit.kind(),
        GenericLIRInstructionKind::UnitConstant
    ));
    assert_eq!(arguments, &[unit.result()]);
    assert_unit_type(&lowered, unit.result_type());
    assert_unit_type(&lowered, call.result_type());
    let LIRCallAuthorization::ExplicitUnsafe { marker_span } = authorization else {
        panic!("the checked unsafe marker should survive as call metadata");
    };
    assert_eq!(
        marker_span.start().offset(),
        source
            .find("unsafe tick(())")
            .expect("the fixture should contain its unsafe call"),
    );
    assert_eq!(marker_span.len(), "unsafe".len());
    assert_eq!(
        arguments.len(),
        1,
        "unsafe authorization must not become an executable operand",
    );
    assert!(dump_lir_program(&lowered).contains("unsafe call foreign tick(%0) : Unit"));

    let plan = plan_monomorphic_specializations(&lowered)
        .expect("a scalar-free foreign call should form a complete specialization plan");
    let [planned_foreign] = plan.foreign_functions() else {
        panic!("the reachable call should publish exactly one planned foreign function")
    };
    assert!(plan.compiler_operations().is_empty());
    let planned_main = planned_function_named(&lowered, &plan, "main");
    let [planned_call] = planned_main.calls() else {
        panic!("main should retain its one foreign call edge")
    };
    assert!(matches!(
        planned_call.target(),
        PlannedCallable::ForeignFunction(target) if target == planned_foreign.id()
    ));
    assert_eq!(plan.instances().len(), 1, "tick must not acquire a body");

    let specialized = dump_type_specialized_lir(&lowered, &plan);
    assert!(specialized.contains("foreign tick"));
    assert!(specialized.contains("unsafe call foreign"));
    assert!(!specialized.contains("function tick"));

    let sealed = monomorphize_lir(&lowered)
        .expect("the bodyless foreign call should cross monomorphic publication");
    let [sealed_foreign] = sealed.foreign_functions() else {
        panic!("the sealed program should publish exactly one foreign function")
    };
    assert_eq!(sealed_foreign.display_name(), "tick");
    let sealed_main = monomorphic_function_named(&sealed, "main");
    let [_unit, call, _zero] = only_monomorphic_block(sealed_main).instructions() else {
        panic!("sealed main should retain the Unit operand, call, and return literal")
    };
    let MonomorphicLIRInstructionKind::Call {
        callable: MonomorphicLIRCallable::ForeignFunction(target),
        arguments,
        authorization,
    } = call.kind()
    else {
        panic!("the sealed call should name a program-owned foreign identity")
    };
    assert_eq!(*target, sealed_foreign.id());
    assert_eq!(arguments.len(), 1, "logical Unit remains an SSA operand");
    assert_eq!(call.result_type(), MonomorphicLIRType::Unit);
    let LIRCallAuthorization::ExplicitUnsafe { marker_span } = authorization else {
        panic!("the sealed call should retain its own checked unsafe marker")
    };
    assert_eq!(
        marker_span.start().offset(),
        source
            .find("unsafe tick(())")
            .expect("the fixture contains its unsafe call"),
    );
}

#[test]
fn sealed_foreign_metadata_escapes_symbol_controls_without_losing_unicode() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let lowered = lower_checked_program(&check(
        r#"foreign("C", symbol: "line\nquote\"backtick`separator\u{2028}paragraph\u{2029}slash\\é") unsafe func invoke();
func main() -> Int32 {
    unsafe invoke()
    return 0
}
"#,
        false,
    ))
    .expect("generic LIR should preserve calls whose external symbols need escaping");
    let sealed = monomorphize_lir(&lowered)
        .expect("reader-sensitive symbol bytes should not block monomorphic publication");
    let [foreign] = sealed.foreign_functions() else {
        panic!("invoke should publish one sealed foreign declaration")
    };
    let symbol = sealed
        .foreign_symbol_contract(foreign.linkage().symbol_contract())
        .expect("the foreign linkage should resolve its canonical symbol contract");
    assert_eq!(
        symbol.symbol().as_bytes(),
        "line\nquote\"backtick`separator\u{2028}paragraph\u{2029}slash\\é".as_bytes(),
    );
    let dump = dump_monomorphic_lir(&sealed);
    assert!(
        dump.contains(r#"line\nquote\"backtick\u{60}separator\u{2028}paragraph\u{2029}slash\\é"#,)
    );
    assert!(
        !dump.contains("line\nquote"),
        "the decoded line feed must not split the inventory record"
    );
    assert!(!dump.contains('\u{2028}'));
    assert!(!dump.contains('\u{2029}'));
}

#[test]
fn foreign_argument_calls_preserve_source_evaluation_order_and_logical_unit_values() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let source =
        "foreign(\"C\", symbol: \"outer_symbol\") unsafe func outer(first lhs: Unit, second rhs: Unit);\n\
         foreign(\"C\", symbol: \"second_symbol\") unsafe func second();\n\
         foreign(\"C\", symbol: \"first_symbol\") unsafe func first();\n\
         func main() -> Int32 {\n\
             unsafe outer(first: unsafe first(), second: unsafe second())\n\
             return 0\n\
         }\n";
    let lowered = lower_checked_program(&check(source, false))
        .expect("nested foreign calls should lower into executable generic LIR");
    let [outer, second, first] = lowered.foreign_function_declarations() else {
        panic!("the foreign inventory should retain declaration order");
    };
    let main = function_named(&lowered, "main");
    let [first_call, second_call, outer_call, _zero] = only_block(main).instructions() else {
        panic!("argument calls should lower before their enclosing call");
    };

    let (first_identity, first_arguments, first_authorization) = foreign_call(first_call);
    let (second_identity, second_arguments, second_authorization) = foreign_call(second_call);
    let (outer_identity, outer_arguments, outer_authorization) = foreign_call(outer_call);
    assert_eq!(first_identity, first.id());
    assert_eq!(second_identity, second.id());
    assert_eq!(outer_identity, outer.id());
    assert!(first_arguments.is_empty());
    assert!(second_arguments.is_empty());
    assert_eq!(
        outer_arguments,
        &[first_call.result(), second_call.result()],
        "logical operands retain source argument order",
    );
    for (call, authorization) in [
        (first_call, first_authorization),
        (second_call, second_authorization),
        (outer_call, outer_authorization),
    ] {
        assert_unit_type(&lowered, call.result_type());
        assert!(matches!(
            authorization,
            LIRCallAuthorization::ExplicitUnsafe { .. }
        ));
    }
    assert!(
        first_call.source_span().unwrap().start().offset()
            < second_call.source_span().unwrap().start().offset(),
        "sibling arguments should retain their written left-to-right order",
    );

    let plan = plan_monomorphic_specializations(&lowered)
        .expect("all three bodyless calls should form a complete plan");
    assert_eq!(
        plan.foreign_functions()
            .iter()
            .map(|foreign| foreign.display_name())
            .collect::<Vec<_>>(),
        ["first", "second", "outer"],
        "external inventory follows first reachability, not declaration order",
    );
    assert_eq!(plan.instances().len(), 1);

    let first_dump = dump_type_specialized_lir(&lowered, &plan);
    let independently_lowered =
        lower_checked_program(&check(source, false)).expect("the independent fixture should lower");
    let independent_plan = plan_monomorphic_specializations(&independently_lowered)
        .expect("the independent fixture should plan");
    assert_eq!(
        first_dump,
        dump_type_specialized_lir(&independently_lowered, &independent_plan),
    );

    let sealed = monomorphize_lir(&lowered).expect("all nested foreign calls should seal");
    assert_eq!(
        sealed
            .foreign_functions()
            .iter()
            .map(|foreign| foreign.display_name())
            .collect::<Vec<_>>(),
        ["first", "second", "outer"],
    );
    let sealed_main = monomorphic_function_named(&sealed, "main");
    let [first_call, second_call, outer_call, _zero] =
        only_monomorphic_block(sealed_main).instructions()
    else {
        panic!("sealed main should preserve all nested calls in evaluation order")
    };
    let sealed_targets = [first_call, second_call, outer_call].map(monomorphic_foreign_call_target);
    assert_eq!(
        sealed_targets,
        [
            sealed.foreign_functions()[0].id(),
            sealed.foreign_functions()[1].id(),
            sealed.foreign_functions()[2].id(),
        ],
    );
}

fn foreign_call(
    instruction: &GenericLIRInstruction,
) -> (
    lace_ir::GenericLIRForeignFunctionDeclarationID,
    &[lace_ir::GenericLIRValueID],
    LIRCallAuthorization,
) {
    let GenericLIRInstructionKind::Call {
        callable: GenericLIRCallableReference::ForeignFunction(callable),
        arguments,
        authorization,
    } = instruction.kind()
    else {
        panic!("expected a foreign generic-LIR call");
    };
    (*callable, arguments, *authorization)
}

fn planned_function_named<'plan>(
    program: &GenericLIRProgram,
    plan: &'plan MonomorphizationPlan,
    expected_name: &str,
) -> &'plan PlannedFunctionInstance {
    plan.instances()
        .iter()
        .find(|instance| {
            let function = program
                .function(instance.key().template())
                .expect("a planned template belongs to generic LIR");
            program
                .declaration(function.declaration())
                .and_then(|declaration| program.binding(declaration.binding()))
                .and_then(|binding| binding.name().text())
                == Some(expected_name)
        })
        .unwrap_or_else(|| panic!("expected planned function `{expected_name}`"))
}

fn monomorphic_function_named<'program>(
    program: &'program MonomorphicLIRProgram,
    expected_name: &str,
) -> &'program MonomorphicLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| function.display_name() == expected_name)
        .unwrap_or_else(|| panic!("expected monomorphic function `{expected_name}`"))
}

fn only_monomorphic_block(function: &MonomorphicLIRFunction) -> &lace_ir::MonomorphicLIRBlock {
    let [block] = function.blocks() else {
        panic!("the fixture function should seal with one block")
    };
    block
}

fn monomorphic_foreign_call_target(
    instruction: &MonomorphicLIRInstruction,
) -> lace_ir::MonomorphicLIRForeignFunctionID {
    let MonomorphicLIRInstructionKind::Call {
        callable: MonomorphicLIRCallable::ForeignFunction(target),
        ..
    } = instruction.kind()
    else {
        panic!("expected a monomorphic foreign call")
    };
    *target
}

fn function_named<'program>(
    program: &'program GenericLIRProgram,
    expected_name: &str,
) -> &'program GenericLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| {
            program
                .declaration(function.declaration())
                .and_then(|declaration| program.binding(declaration.binding()))
                .and_then(|binding| binding.name().text())
                == Some(expected_name)
        })
        .unwrap_or_else(|| panic!("expected a generic-LIR function named `{expected_name}`"))
}

fn only_block(function: &GenericLIRFunction) -> &lace_ir::GenericLIRBlock {
    let [block] = function.blocks() else {
        panic!("the source function should lower to one entry block");
    };
    block
}

fn assert_unit_type(program: &GenericLIRProgram, type_: GenericLIRType) {
    let term = program
        .term(type_.term())
        .expect("canonical Unit terms belong to their generic-LIR program");
    assert!(matches!(
        term.kind(),
        GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(
            GenericLIRBuiltinType::Unit
        ))
    ));
}

fn host_supports_c_foreign_calls() -> bool {
    let target = resolve_target(Target::Host);
    target.c_abi().is_some()
        && target
            .supported_foreign_calling_conventions()
            .contains(&ForeignCallingConvention::C)
}

fn check(source: &str, activate_c: bool) -> CheckedProgram {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let c = activate_c.then(|| {
        parse_plain_module(&mut sources, "foreign-lowering-c.lace", C_SOURCE)
            .expect("the complete C target component should parse")
    });
    let primary = parse_plain_module(&mut sources, "foreign-lowering-primary.lace", source)
        .expect("the foreign lowering fixture should parse");
    let c_chunks = c
        .as_ref()
        .map(|module| [ModuleSyntaxInput::new(0, module.module())]);
    let primary_chunks = [ModuleSyntaxInput::new(1, primary.module())];
    let environment_modules = c_chunks
        .as_ref()
        .map(|chunks| {
            vec![EnvironmentModuleSyntaxInput::new(
                EnvironmentModuleRole::C,
                LogicalModuleSyntaxInput::new("C", chunks),
            )]
        })
        .unwrap_or_default();
    let known_modules = [KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C")];
    let available_modules = activate_c
        .then_some(EnvironmentModuleRole::C)
        .into_iter()
        .collect::<Vec<_>>();

    check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            None,
            &environment_modules,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&known_modules)
        .with_available_environment_modules(&available_modules),
    )
    .expect("the foreign lowering fixture should pass semantic checking")
}
