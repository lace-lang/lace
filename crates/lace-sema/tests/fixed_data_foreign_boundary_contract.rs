//! Black-box foreign-boundary contracts for the fixed data core.
//!
//! A private native representation makes `Core.Byte`, tuples, enums, Results,
//! and fixed Arrays executable inside Lace; it does not prove that the same
//! type has a C object representation or calling convention. Two source paths
//! must preserve that boundary. A direct foreign parameter or result asks
//! whether the value itself is ABI-admissible, while `C.Ptr<T>` asks whether
//! `T` has authenticated foreign-object evidence. Both paths must reject the
//! same ordinary Lace data types before lowering.
//!
//! A third path begins after both types are independently valid: passing a
//! checked Array value to an admitted `C.Ptr<C.Int>` parameter must still fail
//! ordinary call conversion. Fixed Arrays are especially important here
//! because inline storage must not create implicit array-to-pointer decay.
//! Each matrix entry therefore lives in an isolated primary module and expects
//! one diagnostic on its exact source expression or type. This keeps provider
//! sources blameless and prevents one rejection from masking a second cascade.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_sema::{
    check_semantic_program, EnvironmentModuleRole, EnvironmentModuleSyntaxInput, KernelSyntaxInput,
    KnownEnvironmentModule, LogicalModuleSyntaxInput, ModuleSyntaxInput, ParsedScrapSyntaxInput,
    PreludeSyntaxInput, SemanticError, SemanticProgramCheckError, SemanticProgramInput,
    EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{SourceID, SourceManager, Span};
use lace_target::{resolve_target, ForeignCallingConvention, Target};

const CORE_SOURCE: &str = include_str!("../../../stdlib/core.lace");
const C_SOURCE: &str = "target(c_int) type Int;\n\
                       target(c_size) type Size;\n\
                       target(c_raw_pointer) type RawPtr;\n\
                       target(c_pointer) type Ptr<Element: Type>;\n\
                       target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Bool;\n";

#[test]
fn fixed_core_data_is_rejected_in_each_direct_foreign_slot() {
    if !host_supports_c_foreign_calls() {
        return;
    }

    for (source, source_type, canonical_type) in [
        (
            "import C\n\
             foreign(\"C\", symbol: \"consume_byte\") unsafe func consumeByte(\
                 value: Byte\
             );\n",
            "Byte",
            "Core.Byte",
        ),
        (
            "import C\n\
             foreign(\"C\", symbol: \"consume_array\") unsafe func consumeArray(\
                 value: Array<2, Int32>\
             );\n",
            "Array<2, Int32>",
            "Core.Array<2, Int32>",
        ),
        (
            "import C\n\
             foreign(\"C\", symbol: \"produce_array\") unsafe func produceArray() \
                 -> Array<2, Int32>;\n",
            "Array<2, Int32>",
            "Core.Array<2, Int32>",
        ),
        (
            "import C\n\
             foreign(\"C\", symbol: \"consume_result\") unsafe func consumeResult(\
                 value: Core.Result<Int32, Int32>\
             );\n",
            "Core.Result<Int32, Int32>",
            "Core.Result<Int32, Int32>",
        ),
        (
            "import C\n\
             foreign(\"C\", symbol: \"produce_result\") unsafe func produceResult() \
                 -> Core.Result<Int32, Int32>;\n",
            "Core.Result<Int32, Int32>",
            "Core.Result<Int32, Int32>",
        ),
    ] {
        assert_direct_foreign_rejection(source, source_type, canonical_type);
    }
}

#[test]
fn fixed_core_data_types_cannot_become_c_pointees() {
    if !host_supports_c_foreign_calls() {
        return;
    }

    for (source, source_type, canonical_type) in [
        (
            "import C\n\
             func reject(value: C.Ptr<Byte>) -> Unit { return }\n",
            "Byte",
            "Core.Byte",
        ),
        (
            "import C\n\
             func reject(value: C.Ptr<Array<2, Int32>>) -> Unit { return }\n",
            "Array<2, Int32>",
            "Core.Array<2, Int32>",
        ),
        (
            "import C\n\
             func reject(value: C.Ptr<Tuple<Int32, Unit>>) -> Unit { return }\n",
            "Tuple<Int32, Unit>",
            "Tuple<Int32, Unit>",
        ),
        (
            "import C\n\
             enum Direction { case North; case South }\n\
             func reject(value: C.Ptr<Direction>) -> Unit { return }\n",
            "Direction",
            "Direction",
        ),
        (
            "import C\n\
             func reject(value: C.Ptr<Core.Result<Int32, Int32>>) -> Unit { return }\n",
            "Core.Result<Int32, Int32>",
            "Core.Result<Int32, Int32>",
        ),
    ] {
        assert_pointer_pointee_rejection(source, source_type, canonical_type);
    }
}

#[test]
fn fixed_arrays_do_not_decay_into_an_admissible_c_pointer_parameter() {
    if !host_supports_c_foreign_calls() {
        return;
    }

    let source = "import C\n\
                  foreign(\"C\", symbol: \"consume_pointer\") unsafe func consumePointer(\
                      value: C.Ptr<C.Int>\
                  );\n\
                  func reject(values: Array<2, Int32>) -> Unit {\n\
                      unsafe consumePointer(values)\n\
                      return\n\
                  }\n";
    let (error, primary_source) = check_error(source);
    let diagnostic = only_diagnostic(&error);

    assert_eq!(
        diagnostic.message(),
        "expected `C.Ptr<C.Int>`, found `Core.Array<2, Int32>`",
    );
    assert_eq!(
        diagnostic.primary().message(),
        "expression has the wrong type",
    );
    assert_primary_source_spelling(
        diagnostic.primary().span(),
        primary_source,
        source,
        "values",
    );
    assert!(diagnostic.secondary_labels().is_empty());
    assert!(diagnostic.notes().is_empty());
}

fn assert_direct_foreign_rejection(source: &str, source_type: &str, canonical_type: &str) {
    let (error, primary_source) = check_error(source);
    let diagnostic = only_diagnostic(&error);

    assert_eq!(
        diagnostic.message(),
        format!("type `{canonical_type}` is not admissible in a foreign function signature"),
    );
    assert_eq!(
        diagnostic.primary().message(),
        "use exact Unit or an authenticated C/POSIX object carrier",
    );
    assert_primary_source_spelling(
        diagnostic.primary().span(),
        primary_source,
        source,
        source_type,
    );
    assert!(diagnostic.secondary_labels().is_empty());
    assert!(diagnostic.notes().is_empty());
}

fn assert_pointer_pointee_rejection(source: &str, source_type: &str, canonical_type: &str) {
    let (error, primary_source) = check_error(source);
    let diagnostic = only_diagnostic(&error);

    assert_eq!(
        diagnostic.message(),
        format!("type `{canonical_type}` does not have a foreign object representation"),
    );
    assert_eq!(
        diagnostic.primary().message(),
        "only authenticated C/POSIX carriers and validated C.Ptr types are admitted",
    );
    assert_primary_source_spelling(
        diagnostic.primary().span(),
        primary_source,
        source,
        source_type,
    );
    assert!(diagnostic.secondary_labels().is_empty());
    assert!(diagnostic.notes().is_empty());
}

fn only_diagnostic(error: &SemanticError) -> &lace_diagnostics::Diagnostic {
    let [diagnostic] = error.diagnostics() else {
        panic!("one inadmissible fixed-data use should produce one focused diagnostic");
    };
    diagnostic
}

fn assert_primary_source_spelling(
    span: Span,
    primary_source: SourceID,
    source: &str,
    spelling: &str,
) {
    assert_eq!(
        span.source_id(),
        primary_source,
        "the primary module should own its foreign-boundary rejection",
    );
    let start = source
        .rfind(spelling)
        .unwrap_or_else(|| panic!("the fixture should contain `{spelling}`"));
    assert_eq!(span.start().offset(), start);
    assert_eq!(span.len(), spelling.len());
}

fn host_supports_c_foreign_calls() -> bool {
    let target = resolve_target(Target::Host);
    target.c_abi().is_some()
        && target
            .supported_foreign_calling_conventions()
            .contains(&ForeignCallingConvention::C)
}

fn check_error(source: &str) -> (SemanticError, SourceID) {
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
        .expect("the complete C component should parse");
    let primary = parse_plain_module(&mut sources, "fixed-data-foreign-boundary.lace", source)
        .expect("the primary boundary contract should parse");
    let primary_source = primary.source_id();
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
    let known_modules = [
        KnownEnvironmentModule::new(EnvironmentModuleRole::Core, "Core"),
        KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C"),
    ];
    let available_modules = [EnvironmentModuleRole::Core, EnvironmentModuleRole::C];
    let automatic_modules = [EnvironmentModuleRole::Core];

    let failure = check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new_for_target(
            resolve_target(Target::Host),
            Some(PreludeSyntaxInput::new(prelude.module())),
            &environment_modules,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&known_modules)
        .with_available_environment_modules(&available_modules)
        .with_automatic_environment_imports(&automatic_modules),
    )
    .expect_err("ordinary fixed data must remain outside the C object and signature closures");
    let SemanticProgramCheckError::Semantic(error) = failure else {
        panic!("the fixed-data matrix should have valid compiler integration structure");
    };
    (error, primary_source)
}
