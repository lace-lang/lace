//! Generic-LIR contracts for independently activated compiler-operation families.
//!
//! Core, C, and POSIX scalar boundaries share one phase-owned callable
//! representation without collapsing their component ownership. Core remains
//! independently activatable; C builds on Core; the complete production POSIX
//! component imports C for its descriptor-bearing public wrappers and composes
//! a private implementation part. These fixtures preserve that dependency
//! graph while ensuring representation-wide checks do not manufacture an
//! unrelated activation edge.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use lace_frontend_test_support::parse_plain_module;
use lace_ir::{
    dump_lir_program, lower_checked_program, GenericLIRCompilerOperationKind, GenericLIRProgram,
    GenericLIRScalarBoundaryOperation, GenericLIRTargetOperationKind,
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

#[test]
fn core_scalar_family_does_not_activate_c_target_metadata() {
    let program = lower(CORE_SOURCE, None, None, "");

    assert_scalar_inventory(
        &program,
        &[
            GenericLIRScalarBoundaryOperation::CoreInt32FromByte,
            GenericLIRScalarBoundaryOperation::CoreByteFromInt32,
        ],
        false,
    );
    assert!(program.target_carrier_declarations().is_empty());
    assert!(program.target_pointer_constructor_declarations().is_empty());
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

    assert_eq!(program.compiler_operation_declarations().len(), 9);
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
        8,
    );

    let dump = dump_lir_program(&program);
    assert!(dump.contains("compiler operations"));
    assert!(dump.contains("Core.int32"));
    assert!(dump.contains("[range: Byte -> Int32, outcome: total]"));
    assert!(dump.contains("C.size"));
    assert!(dump.contains("Target { carrier: CSize"));
    assert!(dump.contains("outcome: checked(Result enum<"));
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
