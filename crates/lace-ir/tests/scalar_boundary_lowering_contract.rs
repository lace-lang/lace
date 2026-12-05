//! Generic-LIR contracts for independently activated compiler-operation families.
//!
//! Core, C, and POSIX scalar boundaries share one phase-owned callable
//! representation without collapsing their component ownership. Core remains
//! independently activatable; C builds on Core; the complete production POSIX
//! component imports C for its descriptor-bearing public wrappers and composes
//! a private implementation part. These fixtures preserve that dependency
//! graph while ensuring representation-wide checks do not manufacture an
//! unrelated activation edge. The Core narrowing contract also checks that
//! the reachable operation carries the selected Lace `Int` layout and the
//! exact types for successful and failed conversions.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use lace_frontend_test_support::parse_plain_module;
use lace_ir::{
    dump_lir_program, dump_monomorphic_lir, dump_monomorphization_plan, dump_type_specialized_lir,
    lower_checked_program, monomorphize_lir, plan_monomorphic_specializations,
    GenericLIRCompilerOperationKind, GenericLIRProgram, GenericLIRScalarBoundaryOperation,
    GenericLIRScalarIntegerDomain, GenericLIRTargetOperationKind,
    MonomorphicLIRCompilerOperationKind, MonomorphicLIRScalarBoundaryOperation,
    MonomorphicLIRScalarIntegerDomain, MonomorphicLIRType,
};
use lace_sema::{
    check_semantic_program, EnvironmentModuleRole, EnvironmentModuleSyntaxInput,
    KnownEnvironmentModule, LogicalModuleSyntaxInput, ModuleSyntaxInput, ParsedScrapSyntaxInput,
    PreludeSyntaxInput, SemanticProgramInput, EMBEDDED_PRELUDE_SOURCE,
    EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::SourceManager;
use lace_target::{resolve_target, Target};

const CORE_SOURCE: &str = include_str!("../../../stdlib/core.lace");
const C_SOURCE: &str = include_str!("../../../stdlib/c.lace");
const POSIX_SOURCE: &str = include_str!("../../../stdlib/posix.lace");
const POSIX_IMPLEMENTATION_SOURCE: &str = include_str!("../../../stdlib/posix-implementation.lace");

// This Core supplies the authenticated vocabulary with no ordinary bodies
// that would need a target layout to elaborate an Int literal.
const CORE_BOUNDARY_DECLARATIONS: &str = "
core(array_type) type Array<N: Int, T>;
core(byte_type) type Byte;
core(string_type) type String;
core(utf8_code_unit_count) func utf8_code_unit_count(of text: String) -> Int;
core(utf8_code_unit) func utf8_code_unit(of text: String, at index: Int) -> Byte;

enum IntegerConversionError {
    case BelowMinimum
    case AboveMaximum
}
enum Result<Value, Error> {
    case Success(Value)
    case Failure(Error)
}
core(int32_from_byte) func int32(byte: Byte) -> Int32;
core(byte_from_int32) func byte(value: Int32) -> Result<Byte, IntegerConversionError>;
core(int32_from_lace_int) func checked_int32(value: Int) -> Result<Int32, IntegerConversionError>;
";

#[test]
fn core_scalar_family_does_not_activate_c_target_metadata() {
    let program = lower(CORE_SOURCE, None, None, "");

    assert_scalar_inventory(
        &program,
        &[
            GenericLIRScalarBoundaryOperation::CoreInt32FromByte,
            GenericLIRScalarBoundaryOperation::CoreByteFromInt32,
            GenericLIRScalarBoundaryOperation::CoreInt32FromLaceInt,
        ],
        false,
    );
    assert!(program.target_carrier_declarations().is_empty());
    assert!(program.target_pointer_constructor_declarations().is_empty());
}

#[test]
fn core_checked_int32_seals_its_exact_result_when_the_input_layout_is_available() {
    let generic = lower(
        CORE_BOUNDARY_DECLARATIONS,
        None,
        None,
        "func narrow(value: Int) -> Core.Result<Int32, Core.IntegerConversionError> {
             return Core.checked_int32(value)
         }",
    );
    let source = generic
        .compiler_operation_declarations()
        .iter()
        .find(|operation| {
            operation.kind()
                == GenericLIRCompilerOperationKind::ScalarBoundary(
                    GenericLIRScalarBoundaryOperation::CoreInt32FromLaceInt,
                )
        })
        .expect("generic LIR should retain authenticated narrowing metadata");
    let range = source
        .scalar_range()
        .expect("narrowing retains both domains");
    let int_layout = generic
        .target_description()
        .lace_data_layout()
        .map(|layout| layout.int());
    assert_eq!(
        range.source(),
        GenericLIRScalarIntegerDomain::LaceInt(int_layout)
    );
    assert_eq!(range.destination(), GenericLIRScalarIntegerDomain::Int32);

    let native = monomorphize_lir(&generic);
    let Some(int_layout) = int_layout else {
        let dump = dump_lir_program(&generic);
        assert!(dump.lines().any(|line| {
            line.starts_with("  Core.checked_int32(Int)")
                && line.contains("[range: LaceInt(layout unavailable) -> Int32,")
        }));
        let error =
            native.expect_err("native specialization needs a layout for the reachable Int input");
        let [diagnostic] = error.diagnostics() else {
            panic!("the missing layout should produce one readiness diagnostic")
        };
        assert_eq!(
            diagnostic.message(),
            "native specialization cannot represent Lace `Int` for the selected target"
        );
        return;
    };
    let sealed = native.expect("the target can represent both integer domains");
    let [operation] = sealed.compiler_operations() else {
        panic!("the call should make only the narrowing operation reachable")
    };
    assert_eq!(
        operation.environment_module_role(),
        EnvironmentModuleRole::Core
    );
    assert_eq!(
        operation.kind(),
        MonomorphicLIRCompilerOperationKind::ScalarBoundary(
            MonomorphicLIRScalarBoundaryOperation::CoreInt32FromLaceInt,
        )
    );
    let [parameter] = operation.parameters() else {
        panic!("the narrowing operation accepts one argument")
    };
    assert_eq!(parameter.type_(), MonomorphicLIRType::Int);
    assert_eq!(parameter.external_label(), None);

    let range = operation
        .scalar_range()
        .expect("the seal retains both domains");
    assert_eq!(
        range.source(),
        MonomorphicLIRScalarIntegerDomain::LaceInt(int_layout)
    );
    assert_eq!(
        range.destination(),
        MonomorphicLIRScalarIntegerDomain::Int32
    );

    // The signature names this exact Result application, whose payload slots
    // and error cases are the ones the backend will materialize.
    let outcome = operation
        .scalar_outcome()
        .expect("narrowing returns a checked outcome");
    assert_eq!(
        operation.result_type(),
        MonomorphicLIRType::Enum(outcome.result_enum())
    );
    let result = sealed
        .enum_definition(outcome.result_enum())
        .expect("Result should resolve");
    let error = sealed
        .enum_definition(outcome.integer_conversion_error_enum())
        .expect("IntegerConversionError should resolve");
    assert_eq!(
        result
            .payload_slot(outcome.success_payload())
            .unwrap()
            .type_(),
        MonomorphicLIRType::Int32
    );
    assert_eq!(
        result
            .payload_slot(outcome.failure_payload())
            .unwrap()
            .type_(),
        error.type_()
    );
    assert_eq!(
        error.case(outcome.below_minimum_case()).unwrap().name(),
        "BelowMinimum"
    );
    assert_eq!(
        error.case(outcome.above_maximum_case()).unwrap().name(),
        "AboveMaximum"
    );
}

#[test]
fn c_scalar_family_coexists_with_its_required_core_outcome_family() {
    let program = lower(
        CORE_SOURCE,
        Some(C_SOURCE),
        None,
        "import C\nfunc convert(value: Int) { let _ = C.int(value) }\n",
    );

    assert_scalar_inventory(
        &program,
        &[
            GenericLIRScalarBoundaryOperation::CoreInt32FromByte,
            GenericLIRScalarBoundaryOperation::CoreByteFromInt32,
            GenericLIRScalarBoundaryOperation::CoreInt32FromLaceInt,
            GenericLIRScalarBoundaryOperation::CIntFromLaceInt,
            GenericLIRScalarBoundaryOperation::CLaceIntFromCInt,
            GenericLIRScalarBoundaryOperation::CSizeFromLaceInt,
            GenericLIRScalarBoundaryOperation::CLaceIntFromCSize,
        ],
        true,
    );
    assert_eq!(program.target_carrier_declarations().len(), 3);
    assert_eq!(program.target_pointer_constructor_declarations().len(), 1);
}

#[test]
fn posix_scalar_family_retains_its_required_c_component_vocabulary() {
    let program = lower(
        CORE_SOURCE,
        Some(C_SOURCE),
        Some(POSIX_SOURCE),
        "import POSIX\nfunc convert(value: Int) { let _ = POSIX.ssize(value) }\n",
    );

    assert_scalar_inventory(
        &program,
        &[
            GenericLIRScalarBoundaryOperation::CoreInt32FromByte,
            GenericLIRScalarBoundaryOperation::CoreByteFromInt32,
            GenericLIRScalarBoundaryOperation::CoreInt32FromLaceInt,
            GenericLIRScalarBoundaryOperation::CIntFromLaceInt,
            GenericLIRScalarBoundaryOperation::CLaceIntFromCInt,
            GenericLIRScalarBoundaryOperation::CSizeFromLaceInt,
            GenericLIRScalarBoundaryOperation::CLaceIntFromCSize,
            GenericLIRScalarBoundaryOperation::POSIXSSizeFromLaceInt,
            GenericLIRScalarBoundaryOperation::POSIXLaceIntFromSSize,
        ],
        true,
    );
    assert_eq!(program.target_carrier_declarations().len(), 4);
    assert_eq!(program.target_pointer_constructor_declarations().len(), 1);
}

#[test]
fn full_standard_inventory_keeps_all_three_families_distinct() {
    let program = lower(
        CORE_SOURCE,
        Some(C_SOURCE),
        Some(POSIX_SOURCE),
        "import C\nimport POSIX\nfunc main() -> Int32 { return 0 }\n",
    );

    assert_eq!(program.compiler_operation_declarations().len(), 10);
    assert!(program
        .compiler_operation_declarations()
        .iter()
        .any(|operation| {
            operation.kind()
                == GenericLIRCompilerOperationKind::Target(GenericLIRTargetOperationKind::CEqual)
        }));
    assert_eq!(
        program
            .compiler_operation_declarations()
            .iter()
            .filter(|operation| matches!(
                operation.kind(),
                GenericLIRCompilerOperationKind::ScalarBoundary(_)
            ))
            .count(),
        9,
    );

    let dump = dump_lir_program(&program);
    assert!(dump.contains("compiler operations"));
    assert!(dump.contains("Core.int32"));
    assert!(dump.contains("[range: Byte -> Int32, outcome: total]"));
    assert!(dump.contains("C.size"));
    assert!(dump.contains("Target { carrier: CSize"));
    assert!(dump.contains("outcome: checked(Result enum<"));
}

#[test]
fn scalar_boundary_dumps_preserve_the_selected_int_layout_spelling() {
    let program = lower(
        CORE_SOURCE,
        Some(C_SOURCE),
        Some(POSIX_SOURCE),
        "import C
         import POSIX
         func narrow(value: Int) -> Core.Result<Int32, Core.IntegerConversionError> {
             return Core.checked_int32(value)
         }
         func to_c(value: Int) -> Core.Result<C.Int, Core.IntegerConversionError> {
             return C.int(value)
         }
         func from_posix(value: POSIX.SSize) -> Core.Result<Int, Core.IntegerConversionError> {
             return POSIX.lace_int(value)
         }",
    );
    let plan = plan_monomorphic_specializations(&program).expect("the scalar calls should plan");
    let native = monomorphize_lir(&program).expect("the scalar calls should seal");

    // Inspect a source and a destination that use the selected Lace Int
    // layout. The same spelling identifies that layout in every dump.
    let int = "LaceInt(LaceIntegerLayout { bit_width: 64, alignment_in_bytes: 8 })";
    let ranges = [
        ("Core.checked_int32", format!("[range: {int} -> Int32,")),
        (
            "C.int",
            format!("[range: {int} -> Target {{ carrier: CInt,"),
        ),
        ("POSIX.lace_int", format!("-> {int}, outcome: checked")),
    ];
    for (phase, dump) in [
        ("generic LIR", dump_lir_program(&program)),
        (
            "specialization plan",
            dump_monomorphization_plan(&program, &plan),
        ),
        (
            "type-specialized LIR",
            dump_type_specialized_lir(&program, &plan),
        ),
        ("monomorphic LIR", dump_monomorphic_lir(&native)),
    ] {
        for (operation, range) in &ranges {
            assert!(
                dump.lines()
                    .any(|line| line.contains(operation) && line.contains(range)),
                "{phase} should show {operation} with `{range}`",
            );
        }
    }
}

fn assert_scalar_inventory(
    program: &GenericLIRProgram,
    expected: &[GenericLIRScalarBoundaryOperation],
    expects_c_equal: bool,
) {
    let actual = program
        .compiler_operation_declarations()
        .iter()
        .filter_map(|operation| match operation.kind() {
            GenericLIRCompilerOperationKind::ScalarBoundary(operation) => Some(operation),
            GenericLIRCompilerOperationKind::Target(_) => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(actual, expected);
    assert_eq!(
        program
            .compiler_operation_declarations()
            .iter()
            .any(|operation| matches!(
                operation.kind(),
                GenericLIRCompilerOperationKind::Target(_)
            )),
        expects_c_equal,
    );
}

fn lower(
    core_source: &str,
    c_source: Option<&str>,
    posix_source: Option<&str>,
    primary_source: &str,
) -> GenericLIRProgram {
    let mut sources = SourceManager::new();
    let kernel = kernel_environment::parse_standard_kernel(&mut sources);
    // The selected component inventory includes complete Core source, so its
    // ordinary bodies require the same standard prelude as production.
    let prelude = parse_plain_module(
        &mut sources,
        EMBEDDED_PRELUDE_SOURCE_NAME,
        EMBEDDED_PRELUDE_SOURCE,
    )
    .expect("the standard prelude should parse");
    let core = parse_plain_module(&mut sources, "<lace-core>", core_source)
        .expect("the Core fixture should parse");
    let c = c_source.map(|source| {
        parse_plain_module(&mut sources, "<lace-c>", source).expect("the C fixture should parse")
    });
    let posix = posix_source.map(|source| {
        parse_plain_module(&mut sources, "<lace-posix>", source)
            .expect("the POSIX fixture should parse")
    });
    let posix_implementation = posix_source.map(|_| {
        parse_plain_module(
            &mut sources,
            "<lace-posix-implementation>",
            POSIX_IMPLEMENTATION_SOURCE,
        )
        .expect("the private POSIX fixture should parse")
    });
    let primary = parse_plain_module(&mut sources, "primary.lace", primary_source)
        .expect("the primary fixture should parse");

    let core_chunks = [ModuleSyntaxInput::new(1, core.module())];
    let c_chunks = c
        .as_ref()
        .map(|module| [ModuleSyntaxInput::new(2, module.module())]);
    let posix_chunks = posix
        .as_ref()
        .map(|module| [ModuleSyntaxInput::new(3, module.module())]);
    let posix_implementation_chunks = posix_implementation
        .as_ref()
        .map(|module| [ModuleSyntaxInput::new(4, module.module())]);
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let mut environments = vec![EnvironmentModuleSyntaxInput::new(
        EnvironmentModuleRole::Core,
        LogicalModuleSyntaxInput::new("Core", &core_chunks),
    )];
    if let Some(chunks) = &c_chunks {
        environments.push(EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::C,
            LogicalModuleSyntaxInput::new("C", chunks),
        ));
    }
    if let Some(chunks) = &posix_chunks {
        let mut environment = EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::POSIX,
            LogicalModuleSyntaxInput::new("POSIX", chunks),
        );
        if let Some(implementation_chunks) = &posix_implementation_chunks {
            environment = environment.with_private_implementation_chunks(implementation_chunks);
        }
        environments.push(environment);
    }

    let mut catalog = vec![KnownEnvironmentModule::new(
        EnvironmentModuleRole::Core,
        "Core",
    )];
    let mut available = vec![EnvironmentModuleRole::Core];
    if c_source.is_some() {
        catalog.push(KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C"));
        available.push(EnvironmentModuleRole::C);
    }
    if posix_source.is_some() {
        catalog.push(KnownEnvironmentModule::new(
            EnvironmentModuleRole::POSIX,
            "POSIX",
        ));
        available.push(EnvironmentModuleRole::POSIX);
    }

    let checked = check_semantic_program(
        lace_sema::KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new_for_target(
            resolve_target(Target::Host),
            Some(PreludeSyntaxInput::new(prelude.module())),
            &environments,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&catalog)
        .with_available_environment_modules(&available)
        .with_automatic_environment_imports(&[EnvironmentModuleRole::Core]),
    )
    .expect("the selected authenticated operation families should check");
    lower_checked_program(&checked)
        .expect("independently activated compiler-operation families should lower")
}
