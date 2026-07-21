//! Boundary contract for parsed-but-unchecked foreign declarations.
//!
//! `lace-syntax` can preserve the complete foreign declaration before semantic
//! ABI checking exists. Semantic analysis must reject that node atomically in
//! this increment: silently omitting it would make a successful checked program
//! lie about its source, while treating it as an ordinary function would grant
//! meaning that belongs to target-aware foreign checking.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;
use lace_sema::check_module;

#[test]
fn parsed_foreign_declarations_cannot_enter_checked_hir() {
    let module = StandardKernelModule::parse(
        file!(),
        "foreign(\"C\", symbol: \"read\") unsafe func read(in descriptor: Int32) -> Int32;\n",
    );
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("syntax recognition alone must not grant foreign callable meaning");
    let [diagnostic] = error.diagnostics() else {
        panic!("one parsed foreign declaration should produce one capability diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "foreign function semantic checking is not implemented yet"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "parsing preserves this declaration, but it cannot enter checked HIR yet"
    );
    assert_eq!(diagnostic.primary().span().start().offset(), 0);
    assert_eq!(diagnostic.primary().span().end().offset(), "foreign".len());
}
