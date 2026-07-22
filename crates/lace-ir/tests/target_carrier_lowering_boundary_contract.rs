//! Generic-LIR readiness contracts for authenticated target-owned types.
//!
//! Importing target-owned type metadata does not itself require a runtime
//! representation. Once a carrier or pointer enters a function signature or
//! storage, however, generic LIR would need to preserve target-dependent runtime
//! values. Direct uses stop at generic-LIR preflight. Pointer types used only by
//! aliases remain metadata, while an executable pointer specialization stops at
//! the same prepublication gate. A symbolic runtime type remains valid in a
//! generic template, but closing it to a carrier stops at the monomorphic seal.
//! Each owning boundary returns a focused source diagnostic and publishes no
//! partial program.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_ir::{
    dump_lir_program, lower_checked_program, monomorphize_lir, plan_monomorphic_specializations,
};
use lace_sema::{
    check_semantic_program, EnvironmentModuleRole, EnvironmentModuleSyntaxInput, KernelSyntaxInput,
    KnownEnvironmentModule, LogicalModuleSyntaxInput, ModuleSyntaxInput, ParsedScrapSyntaxInput,
    SemanticProgramInput,
};
use lace_source::SourceManager;

const C_SOURCE: &str = "target(c_int) type Int;\n\
                        target(c_size) type Size;\n\
                        target(c_raw_pointer) type RawPtr;\n\
                        target(c_pointer) type Ptr<T>;\n\
                        target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Bool;\n";

#[test]
fn an_unused_imported_carrier_inventory_does_not_change_generic_lir() {
    let without_import = check("func main() -> Int32 { return 0 }\n", false);
    let with_import = check("import C\nfunc main() -> Int32 { return 0 }\n", true);

    let plain = lower_checked_program(&without_import)
        .expect("ordinary source should lower to generic LIR");
    let imported = lower_checked_program(&with_import)
        .expect("unused target metadata should not require runtime lowering");

    assert_eq!(plain.functions().len(), imported.functions().len());
    assert_eq!(plain.modules().len(), imported.modules().len());
}

#[test]
fn a_reachable_target_integer_literal_stops_at_the_prepublication_gate() {
    let checked = check(
        "import C\n\
         func main() -> Int32 {\n\
             let _: C.Int = 0\n\
             return 0\n\
         }\n",
        true,
    );
    let error = lower_checked_program(&checked)
        .expect_err("target-carrier literals require the deferred issue-79 representation");
    let [diagnostic] = error.diagnostics() else {
        panic!("one reachable carrier literal should produce one focused diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "generic LIR cannot represent target-carrier integer literals yet"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this `C.Int` literal requires target-carrier lowering"
    );
}

#[test]
fn a_reachable_target_operation_owns_one_focal_lowering_diagnostic() {
    let checked = check(
        "import C\n\
         func main() -> Int32 {\n\
             let _ = C.equal(left: 0, right: 0)\n\
             return 0\n\
         }\n",
        true,
    );
    let error = lower_checked_program(&checked)
        .expect_err("C.equal awaits target-operation lowering in issue 79");
    let [diagnostic] = error.diagnostics() else {
        panic!("the operation call should suppress duplicate child-literal diagnostics");
    };

    assert_eq!(
        diagnostic.message(),
        "generic LIR cannot lower target operations yet"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this call to `C.equal` requires target-operation lowering"
    );
}

#[test]
fn carrier_local_storage_owns_its_literal_initializer_diagnostic() {
    let checked = check(
        "import C\n\
         func main() -> Int32 {\n\
             let value: C.Int = 0\n\
             return 0\n\
         }\n",
        true,
    );
    let error = lower_checked_program(&checked)
        .expect_err("named carrier storage stops before its initializer lowers");
    let [diagnostic] = error.diagnostics() else {
        panic!("the storage site should own one focused carrier diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "generic LIR cannot represent target-carrier runtime values yet"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "local storage type `C.Int` requires target-carrier lowering"
    );
}

#[test]
fn unused_target_pointer_type_metadata_does_not_block_ordinary_lowering() {
    let checked = check(
        "import C\n\
         alias IntPointer = C.Ptr<C.Int>\n\
         func main() -> Int32 { return 0 }\n",
        true,
    );

    lower_checked_program(&checked)
        .expect("an unused pointer alias is semantic metadata, not an executable pointer value");
}

#[test]
fn a_reachable_target_pointer_specialization_stops_before_lir_publication() {
    let checked = check(
        "import C\n\
         func token<T: Type>() -> Int32 { return 0 }\n\
         func main() -> Int32 { return token<C.Ptr<C.Int>>() }\n",
        true,
    );
    let error = lower_checked_program(&checked)
        .expect_err("generic LIR has no target-pointer compile-time term representation");
    let [diagnostic] = error.diagnostics() else {
        panic!("one reachable pointer specialization should produce one diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "generic LIR cannot preserve target-pointer type arguments yet"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this executable specialization uses `C.Ptr<C.Int>`"
    );
}

#[test]
fn a_target_pointer_runtime_parameter_stops_before_lir_publication() {
    let checked = check(
        "import C\nfunc consume(value: C.Ptr<C.Int>) -> Int32 { return 0 }\n",
        true,
    );
    let error = lower_checked_program(&checked)
        .expect_err("runtime pointer values have no generic-LIR representation in issue 192");
    let [diagnostic] = error.diagnostics() else {
        panic!("one runtime pointer parameter should produce one diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "generic LIR cannot represent target-pointer runtime values yet"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "runtime parameter type `C.Ptr<C.Int>` requires target-pointer lowering"
    );
}

#[test]
fn a_target_pointer_stored_field_stops_before_lir_publication() {
    let checked = check("import C\nstruct Box { let value: C.Ptr<C.Int> }\n", true);
    let error = lower_checked_program(&checked)
        .expect_err("stored pointer values have no generic-LIR representation in issue 192");
    let [diagnostic] = error.diagnostics() else {
        panic!("one pointer field should produce one diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "generic LIR cannot represent target-pointer runtime values yet"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "stored field type `C.Ptr<C.Int>` requires target-pointer lowering"
    );
}

#[test]
fn pointer_local_storage_owns_its_specialized_initializer_diagnostic() {
    let checked = check(
        "import C\n\
         func produce<T: Type>() -> T { return produce<T>() }\n\
         func main() -> Int32 {\n\
             let value: C.Ptr<C.Int> = produce<C.Ptr<C.Int>>()\n\
             return 0\n\
         }\n",
        true,
    );
    let error = lower_checked_program(&checked)
        .expect_err("named pointer storage should stop before its initializer lowers");
    let [diagnostic] = error.diagnostics() else {
        panic!("one pointer local should own one focused diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "generic LIR cannot represent target-pointer runtime values yet"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "local storage type `C.Ptr<C.Int>` requires target-pointer lowering"
    );
}

#[test]
fn a_compile_time_only_carrier_argument_preserves_identity_without_runtime_lowering() {
    let checked = check(
        "import C\n\
         func token<T: Type>() -> Int32 { return 0 }\n\
         func main() -> Int32 { return token<C.Int>() }\n",
        true,
    );
    let lowered = lower_checked_program(&checked)
        .expect("a type-only carrier argument does not materialize a carrier value");
    assert!(dump_lir_program(&lowered).contains("C.Int"));
    plan_monomorphic_specializations(&lowered)
        .expect("the closed carrier identity should remain a compile-time specialization key");
    monomorphize_lir(&lowered)
        .expect("a compile-time-only carrier identity should seal without runtime lowering");
}

#[test]
fn a_target_carrier_in_a_runtime_parameter_stops_before_lir_publication() {
    let checked = check(
        "import C\n\
         func consume(value: C.Int) -> Int32 { return 0 }\n",
        true,
    );
    let error = lower_checked_program(&checked)
        .expect_err("target-carrier runtime values are not represented before issue 79");
    let [diagnostic] = error.diagnostics() else {
        panic!("one runtime carrier use should produce one focused diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "generic LIR cannot represent target-carrier runtime values yet"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "runtime parameter type `C.Int` requires target-carrier lowering"
    );
    assert!(diagnostic.secondary_labels().is_empty());
}

#[test]
fn an_implementation_member_carrier_signature_stops_before_lir_publication() {
    let checked = check(
        "import C\n\
         implement C.Int {\n\
             func consume(value: C.Int) -> Int32 { return 0 }\n\
         }\n",
        true,
    );
    let error = lower_checked_program(&checked)
        .expect_err("implementation members require the complete signature preflight");
    let [diagnostic] = error.diagnostics() else {
        panic!("one implementation-member carrier use should produce one diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "generic LIR cannot represent target-carrier runtime values yet"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "runtime parameter type `C.Int` requires target-carrier lowering"
    );
}

#[test]
fn a_symbolic_runtime_type_closed_to_a_carrier_stops_at_the_monomorphic_seal() {
    let checked = check(
        "import C\n\
         func produce<T: Type>() -> T { return produce<T>() }\n\
         func main() -> Int32 {\n\
             let _ = produce<C.Int>()\n\
             return 0\n\
         }\n",
        true,
    );
    let lowered = lower_checked_program(&checked)
        .expect("the generic template has a valid symbolic runtime type");
    let error = monomorphize_lir(&lowered)
        .expect_err("closing the symbolic runtime type to C.Int needs target lowering");
    let [diagnostic] = error.diagnostics() else {
        panic!("one specialized carrier runtime type should produce one diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "monomorphic LIR cannot represent target-carrier runtime values yet"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "specialized runtime type `C.Int` requires target-carrier lowering"
    );
}

#[test]
fn a_target_carrier_runtime_result_uses_the_function_declaration_anchor() {
    let checked = check(
        "import C\n\
         func produce() -> C.Int { return produce() }\n",
        true,
    );
    let error = lower_checked_program(&checked)
        .expect_err("target-carrier runtime results need the deferred representation");
    let [diagnostic] = error.diagnostics() else {
        panic!("one runtime carrier result should produce one focused diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "generic LIR cannot represent target-carrier runtime values yet"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "runtime result type `C.Int` requires target-carrier lowering"
    );
}

#[test]
fn a_target_carrier_field_uses_the_same_focused_runtime_boundary() {
    let checked = check("import C\nstruct Box { let value: C.Int }\n", true);
    let error = lower_checked_program(&checked)
        .expect_err("stored target carriers need the deferred runtime representation");
    let [diagnostic] = error.diagnostics() else {
        panic!("one carrier field should produce one focused diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "generic LIR cannot represent target-carrier runtime values yet"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "stored field type `C.Int` requires target-carrier lowering"
    );
}

fn check(source: &str, activate_c: bool) -> lace_sema::CheckedProgram {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let c = activate_c.then(|| {
        parse_plain_module(&mut sources, "compiler-c-source.lace", C_SOURCE)
            .expect("the complete C carrier component should parse")
    });
    let primary = parse_plain_module(&mut sources, "primary.lace", source)
        .expect("the lowering-boundary fixture should parse");
    let c_chunks = c.as_ref().map(|c| [ModuleSyntaxInput::new(0, c.module())]);
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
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
    .expect("the target-carrier source should pass semantic checking")
}
