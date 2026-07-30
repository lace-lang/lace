//! Foreign-boundary contract for ordinary Lace enum types.
//!
//! An enum can have a private native representation without acquiring a C
//! aggregate ABI. Foreign signature checking therefore rejects both
//! payload-free and payload-bearing nominal enums in parameter and result
//! positions before LLVM, even when every payload resembles a target carrier.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;
use lace_sema::{check_module, SemanticError};
use lace_source::Span;
use lace_target::{resolve_target, ForeignCallingConvention, Target};

#[test]
fn enums_do_not_acquire_a_foreign_aggregate_abi_from_their_private_layout() {
    if !host_supports_c_foreign_calls() {
        return;
    }

    for (source, offending_type) in [
        (
            "enum Direction { case North; case South }\n\
             foreign(\"C\", symbol: \"consume\") unsafe func consume(\
                 value: Direction\
             );\n",
            "Direction",
        ),
        (
            "enum Direction { case North; case South }\n\
             foreign(\"C\", symbol: \"produce\") unsafe func produce() -> Direction;\n",
            "Direction",
        ),
        (
            "enum Direction { case Code(C.Int); case Missing }\n\
             foreign(\"C\", symbol: \"consume\") unsafe func consume(\
                 value: Direction\
             );\n",
            "Direction",
        ),
        (
            "enum Direction { case Code(C.Int); case Missing }\n\
             foreign(\"C\", symbol: \"produce\") unsafe func produce() -> Direction;\n",
            "Direction",
        ),
    ] {
        let error = check_error(source);
        let diagnostic = only_diagnostic(&error);

        assert_eq!(
            diagnostic.message(),
            "type `Direction` is not admissible in a foreign function signature",
        );
        assert_eq!(
            diagnostic.primary().message(),
            "use exact Unit or an authenticated C/POSIX object carrier",
        );
        assert_span_matches(diagnostic.primary().span(), source, offending_type);
    }
}

fn host_supports_c_foreign_calls() -> bool {
    let target = resolve_target(Target::Host);
    target.c_abi().is_some()
        && target
            .supported_foreign_calling_conventions()
            .contains(&ForeignCallingConvention::C)
}

fn check_error(source: &str) -> SemanticError {
    let module = StandardKernelModule::parse("enum-foreign-abi-contract.lace", source);
    check_module(module.kernel_input(), module.module())
        .expect_err("an enum in a foreign signature should be rejected")
}

fn only_diagnostic(error: &SemanticError) -> &lace_diagnostics::Diagnostic {
    let [diagnostic] = error.diagnostics() else {
        panic!("one inadmissible enum position should produce one focused diagnostic");
    };
    diagnostic
}

fn assert_span_matches(span: Span, source: &str, spelling: &str) {
    let start = source
        .rfind(spelling)
        .unwrap_or_else(|| panic!("the fixture should contain `{spelling}`"));
    assert_eq!(span.start().offset(), start);
    assert_eq!(span.len(), spelling.len());
}
