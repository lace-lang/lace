//! Generic struct templates at the Generic-LIR publication boundary.
//!
//! Semantic checking owns parametric nominal identity and may accept a rigid
//! source template before any backend can lay out or monomorphize it. Generic
//! LIR currently identifies structs only by their source definition and would
//! erase the applied declaration environment. The lowerer must therefore stop
//! at one typed, source-anchored capability diagnostic rather than rejecting
//! valid Lace source in semantic analysis or silently publishing lossy IR.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;
use lace_ir::lower_checked_program;
use lace_sema::{check_module, CheckedProgram};

#[test]
fn a_checked_generic_struct_stops_before_lossy_generic_lir_publication() {
    let source = "struct Box<Value> { let value: Value }\n";
    let checked = checked_program(source);
    let error = lower_checked_program(&checked)
        .expect_err("Generic LIR cannot preserve generic nominal applications yet");
    let [diagnostic] = error.diagnostics() else {
        panic!(
            "one generic struct boundary should produce one focused diagnostic: {:#?}",
            error.diagnostics()
        );
    };

    assert_eq!(
        diagnostic.message(),
        "generic LIR cannot represent generic struct templates yet"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this struct's applied type arguments would be erased during lowering"
    );
    let span = diagnostic.primary().span();
    assert_eq!(&source[span.start().offset()..span.end().offset()], "Box");
}

fn checked_program(text: &str) -> CheckedProgram {
    let module = StandardKernelModule::parse(file!(), text);
    check_module(module.kernel_input(), module.module())
        .expect("a generic struct template should pass semantic analysis")
}
