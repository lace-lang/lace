//! Specialization-planning contracts for partially static byte-region bounds.
//!
//! Generic LIR retains each literal start or count independently when the
//! source Array extent is still symbolic. Once a reachable call closes that
//! extent, planning must reject any literal that makes every execution of the
//! instance invalid—even when the other operand remains dynamic. These
//! black-box contracts stop at the planning boundary: native region adaptation
//! belongs to the LLVM adapter tests, while adversarial generic-graph
//! validation belongs to the publication validator's white-box contracts.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_ir::{lower_checked_program, plan_monomorphic_specializations, GenericLIRProgram};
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

#[test]
fn a_known_invalid_start_is_rejected_when_specialization_closes_the_extent() {
    let source = "import C\n\
         foreign(\"C\", symbol: \"inspect\")\n\
         unsafe func inspect(from bytes: C.ReadOnlyByteRegion) -> C.Int;\n\
         func select<N: Int>(bytes: Array<N, Byte>, count: Int) -> C.Int {\n\
             return unsafe inspect(from: C.read_only_byte_region(\n\
                 from: bytes, starting_at: 5, count: count))\n\
         }\n\
         func invoke(bytes: Array<4, Byte>, count: Int) -> C.Int {\n\
             return select<4>(bytes, count)\n\
         }\n";

    assert_partial_bound_fails(
        source,
        "required `0 <= start <= start + count <= 4`, found start 5 and count runtime",
    );
}

#[test]
fn a_known_invalid_count_is_rejected_when_specialization_closes_the_extent() {
    let source = "import C\n\
         foreign(\"C\", symbol: \"inspect\")\n\
         unsafe func inspect(from bytes: C.ReadOnlyByteRegion) -> C.Int;\n\
         func select<N: Int>(bytes: Array<N, Byte>, start: Int) -> C.Int {\n\
             return unsafe inspect(from: C.read_only_byte_region(\n\
                 from: bytes, starting_at: start, count: 5))\n\
         }\n\
         func invoke(bytes: Array<4, Byte>, start: Int) -> C.Int {\n\
             return select<4>(bytes, start)\n\
         }\n";

    assert_partial_bound_fails(
        source,
        "required `0 <= start <= start + count <= 4`, found start runtime and count 5",
    );
}

fn assert_partial_bound_fails(source: &str, expected_label: &str) {
    let generic = lower(source);
    let error = plan_monomorphic_specializations(&generic)
        .expect_err("the retained partial bound is impossible for Array<4, Byte>");
    let [diagnostic] = error.diagnostics() else {
        panic!("one invalid region bound should produce one focused diagnostic")
    };
    assert_eq!(
        diagnostic.message(),
        "foreign byte-region bounds are out of range after specialization",
    );
    assert_eq!(diagnostic.primary().message(), expected_label);
}

/// Lowers through the compiler-distributed Core and C authority surfaces.
///
/// The planning behavior depends on authenticated `Core.Byte` and C region
/// roles, so a synthetic Array or function signature would bypass the contract
/// whose retained evidence these tests observe.
fn lower(source: &str) -> GenericLIRProgram {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude = parse_plain_module(
        &mut sources,
        EMBEDDED_PRELUDE_SOURCE_NAME,
        EMBEDDED_PRELUDE_SOURCE,
    )
    .expect("the standard prelude should parse");
    let core = parse_plain_module(&mut sources, "<lace-core>", CORE_SOURCE)
        .expect("the compiler-distributed Core source should parse");
    let c = parse_plain_module(&mut sources, "<lace-c>", C_SOURCE)
        .expect("the compiler-distributed C source should parse");
    let primary = parse_plain_module(
        &mut sources,
        "foreign-byte-region-specialization.lace",
        source,
    )
    .expect("the region planning fixture should parse");
    let core_chunks = [ModuleSyntaxInput::new(0, core.module())];
    let c_chunks = [ModuleSyntaxInput::new(0, c.module())];
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let environment_modules = [
        EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::Core,
            LogicalModuleSyntaxInput::new("Core", &core_chunks),
        ),
        EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::C,
            LogicalModuleSyntaxInput::new("C", &c_chunks),
        ),
    ];
    let known = [
        KnownEnvironmentModule::new(EnvironmentModuleRole::Core, "Core"),
        KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C"),
    ];
    let available = [EnvironmentModuleRole::Core, EnvironmentModuleRole::C];
    let checked = check_semantic_program(
        lace_sema::KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new_for_target(
            resolve_target(Target::Host),
            Some(PreludeSyntaxInput::new(prelude.module())),
            &environment_modules,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&known)
        .with_available_environment_modules(&available)
        .with_automatic_environment_imports(&[EnvironmentModuleRole::Core]),
    )
    .expect("the authentic region planning fixture should pass semantic checking");

    lower_checked_program(&checked).expect("the region fixture should lower to generic LIR")
}
