//! Generic-LIR contracts for exact callable identities stored in witnesses.
//!
//! Semantic checking selects every protocol requirement implementation before
//! lowering. Generic LIR must copy that positional evidence without reopening
//! lookup or collapsing distinct provider kinds. In particular, a bodyless
//! foreign declaration remains joined to its linkage inventory, an
//! authenticated target operation remains target metadata, and an ordinary
//! lexical fallback remains a function even though none is a direct member of
//! the conformance implementation body.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_ir::{
    dump_lir_program, lower_checked_program, GenericLIRBuiltinType, GenericLIRCallableReference,
    GenericLIRCompileTimeTermKind, GenericLIRCompilerOperationKind, GenericLIRConcreteValue,
    GenericLIRConformanceWitness, GenericLIREvidence, GenericLIRFunction,
    GenericLIRInstructionKind, GenericLIRProgram, GenericLIRRequirementImplementationReference,
    GenericLIRSubstitutionEnvironmentKind, GenericLIRTargetCarrier, GenericLIRType,
    LIRCallableEffects,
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
fn a_foreign_requirement_target_resolves_its_exact_logical_and_linkage_inventory() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let source = "foreign(\"C\", symbol: \"release_symbol\") unsafe func release(value: Unit);\n\
                  interface Resource { unsafe func release(value: Unit) -> Unit }\n\
                  implement Resource for Int32 {}\n\
                  func retain<T: Resource>(value: T) -> T { return value }\n\
                  func invoke(value: Int32) -> Int32 { return retain(value) }\n";
    let lowered = lower(source, None);
    let [foreign] = lowered.foreign_function_declarations() else {
        panic!("the fixture should retain one foreign declaration inventory entry");
    };
    let witness = witness_carried_by_call(&lowered, "invoke");
    let [mapping] = witness.requirements() else {
        panic!("Resource evidence should retain its sole requirement mapping");
    };
    let GenericLIRRequirementImplementationReference::ForeignFunction(selected) =
        mapping.implementation()
    else {
        panic!("the witness target must remain a distinct foreign callable identity");
    };

    assert_eq!(selected, foreign.id());
    assert_eq!(
        lowered
            .foreign_function_declaration(selected)
            .expect("the selected witness target should resolve in its owning inventory"),
        foreign,
    );
    let [logical_parameter] = foreign.signature().parameters() else {
        panic!("the foreign logical signature should retain its Unit parameter");
    };
    assert_builtin_type(
        &lowered,
        logical_parameter
            .type_()
            .value_type()
            .expect("the witness fixture has an ordinary Unit parameter"),
        GenericLIRBuiltinType::Unit,
    );
    assert_builtin_type(
        &lowered,
        foreign.signature().result_type(),
        GenericLIRBuiltinType::Unit,
    );
    assert_eq!(foreign.signature().effects(), LIRCallableEffects::UNSAFE);
    assert_eq!(
        foreign.linkage().calling_convention(),
        ForeignCallingConvention::C
    );
    assert_eq!(foreign.linkage().symbol().as_bytes(), b"release_symbol");
    assert!(
        dump_lir_program(&lowered).contains("-> foreign release"),
        "the witness dump should expose provider kind without replacing identity with a symbol",
    );

    let independently_lowered = lower(source, None);
    assert!(
        independently_lowered
            .foreign_function_declaration(selected)
            .is_none(),
        "a witness target ID must not resolve across generic-LIR program owners",
    );
}

#[test]
fn a_compiler_operation_requirement_target_resolves_authenticated_signature_metadata() {
    let c_source = format!(
        "{C_SOURCE}\
         interface TargetEquality {{\n\
             func equal(left lhs: Int, right rhs: Int) -> Bool\n\
         }}\n\
         implement TargetEquality for Unit {{}}\n\
         func retain<T: TargetEquality>(value: T) -> T {{ return value }}\n"
    );
    let lowered = lower(
        "import C\n\
         func invoke(value: Unit) -> Unit { return C.retain(value) }\n",
        Some(&c_source),
    );
    let operation = lowered
        .compiler_operation_declarations()
        .iter()
        .find(|operation| {
            operation.kind()
                == GenericLIRCompilerOperationKind::Target(
                    lace_ir::GenericLIRTargetOperationKind::CEqual,
                )
        })
        .expect("the authenticated C component should retain C.equal");
    let witness = witness_carried_by_call(&lowered, "invoke");
    let [mapping] = witness.requirements() else {
        panic!("TargetEquality evidence should retain its sole requirement mapping");
    };
    let GenericLIRRequirementImplementationReference::CompilerOperation(selected) =
        mapping.implementation()
    else {
        panic!("the witness target must remain a distinct target-operation identity");
    };

    assert_eq!(selected, operation.id());
    assert_eq!(
        lowered
            .compiler_operation_declaration(selected)
            .expect("the selected witness target should resolve in its owning inventory"),
        operation,
    );
    assert_eq!(
        operation.kind(),
        GenericLIRCompilerOperationKind::Target(lace_ir::GenericLIRTargetOperationKind::CEqual),
    );
    let [left, right] = operation.parameters() else {
        panic!("the authenticated C.equal contract should retain two parameters");
    };
    assert_eq!(left.external_label(), Some("left"));
    assert_eq!(right.external_label(), Some("right"));
    assert_target_carrier_type(&lowered, left.type_(), GenericLIRTargetCarrier::CInt);
    assert_target_carrier_type(&lowered, right.type_(), GenericLIRTargetCarrier::CInt);
    assert_builtin_type(
        &lowered,
        operation.result_type(),
        GenericLIRBuiltinType::Bool,
    );
    assert_eq!(operation.effects(), LIRCallableEffects::SAFE);
    assert!(
        dump_lir_program(&lowered).contains("-> compiler operation C.equal"),
        "the witness dump should expose target identity without inventing foreign linkage",
    );
}

#[test]
fn an_ordinary_lexical_fallback_remains_a_valid_function_witness_target() {
    let lowered = lower(
        "func project(value: Int32) -> Int32 { return value }\n\
         interface Projector { func project(value: Int32) -> Int32 }\n\
         implement Projector for Int32 {}\n\
         func retain<T: Projector>(value: T) -> T { return value }\n\
         func invoke(value: Int32) -> Int32 { return retain(value) }\n",
        None,
    );
    let witness = witness_carried_by_call(&lowered, "invoke");
    let implementation = lowered
        .implementation(witness.implementation().implementation())
        .expect("the selected conformance implementation should resolve");
    assert!(
        implementation.direct_members().is_empty(),
        "the fixture deliberately selects its provider from lexical fallback",
    );
    let [mapping] = witness.requirements() else {
        panic!("Projector evidence should retain its sole requirement mapping");
    };
    let GenericLIRRequirementImplementationReference::Function(selected) = mapping.implementation()
    else {
        panic!("the ordinary fallback should remain a function reference");
    };
    let selected = lowered
        .function(selected.template())
        .expect("the selected fallback function should resolve");

    assert_eq!(function_name(&lowered, selected), "project");
    assert!(dump_lir_program(&lowered).contains("-> project"));
}

fn witness_carried_by_call<'program>(
    program: &'program GenericLIRProgram,
    caller_name: &str,
) -> &'program GenericLIRConformanceWitness {
    let caller = function_named(program, caller_name);
    let [instruction] = caller.blocks()[0].instructions() else {
        panic!("`{caller_name}` should retain exactly one generic call instruction");
    };
    let GenericLIRInstructionKind::Call {
        callable: GenericLIRCallableReference::Function(callee),
        ..
    } = instruction.kind()
    else {
        panic!("`{caller_name}` should call one ordinary generic function template");
    };
    let environment = program
        .environment(callee.environment())
        .expect("the selected call environment should belong to the LIR program");
    let GenericLIRSubstitutionEnvironmentKind::Frame { evidence, .. } = environment.kind() else {
        panic!("the generic call should retain one applied substitution frame");
    };
    let [GenericLIREvidence::Concrete(witness)] = evidence.as_slice() else {
        panic!("the concrete generic call should retain exactly one witness");
    };
    program
        .conformance_witness(*witness)
        .expect("the call's concrete witness should resolve in its owning program")
}

fn function_named<'program>(
    program: &'program GenericLIRProgram,
    expected_name: &str,
) -> &'program GenericLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| function_name(program, function) == expected_name)
        .unwrap_or_else(|| panic!("expected a generic-LIR function named `{expected_name}`"))
}

fn function_name<'program>(
    program: &'program GenericLIRProgram,
    function: &GenericLIRFunction,
) -> &'program str {
    program
        .declaration(function.declaration())
        .and_then(|declaration| program.binding(declaration.binding()))
        .and_then(|binding| binding.name().text())
        .expect("the fixture function should retain a named binding")
}

fn assert_builtin_type(
    program: &GenericLIRProgram,
    type_: GenericLIRType,
    expected: GenericLIRBuiltinType,
) {
    let term = program
        .term(type_.term())
        .expect("a built-in type should belong to the generic-LIR program");
    assert!(matches!(
        term.kind(),
        GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(actual))
            if *actual == expected
    ));
}

fn assert_target_carrier_type(
    program: &GenericLIRProgram,
    type_: GenericLIRType,
    expected: GenericLIRTargetCarrier,
) {
    let term = program
        .term(type_.term())
        .expect("a target carrier type should belong to the generic-LIR program");
    assert!(matches!(
        term.kind(),
        GenericLIRCompileTimeTermKind::Concrete(
            GenericLIRConcreteValue::TargetCarrierType(actual)
        ) if *actual == expected
    ));
}

fn host_supports_c_foreign_calls() -> bool {
    let target = resolve_target(Target::Host);
    target.c_abi().is_some()
        && target
            .supported_foreign_calling_conventions()
            .contains(&ForeignCallingConvention::C)
}

fn lower(source: &str, c_source: Option<&str>) -> GenericLIRProgram {
    lower_checked_program(&check(source, c_source))
        .expect("the selected witness graph should lower into generic LIR")
}

fn check(source: &str, c_source: Option<&str>) -> CheckedProgram {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let c = c_source.map(|source| {
        parse_plain_module(&mut sources, "protocol-external-c.lace", source)
            .expect("the C target component should parse")
    });
    let primary = parse_plain_module(&mut sources, "protocol-external-primary.lace", source)
        .expect("the primary protocol-witness fixture should parse");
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
    let available_modules = c_source
        .is_some()
        .then_some(EnvironmentModuleRole::C)
        .into_iter()
        .collect::<Vec<_>>();

    check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new_for_target(
            resolve_target(Target::Host),
            None,
            &environment_modules,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&known_modules)
        .with_available_environment_modules(&available_modules),
    )
    .expect("the protocol external-callable fixture should pass semantic checking")
}
