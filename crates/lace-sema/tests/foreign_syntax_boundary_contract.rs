//! Boundary contract from parsed foreign syntax into checked HIR.
//!
//! Syntax recognition alone grants no linkage authority. Semantic checking
//! must validate the declaration against the selected target and publish it as
//! a dedicated foreign identity rather than silently omit it or impersonate an
//! ordinary Lace function definition.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;
use lace_sema::{check_module, DeclContentKind};
use lace_target::{resolve_target, ForeignCallingConvention, Target};

#[test]
fn a_parsed_unit_only_foreign_declaration_enters_checked_hir() {
    let target = resolve_target(Target::Host);
    if target.c_abi().is_none()
        || !target
            .supported_foreign_calling_conventions()
            .contains(&ForeignCallingConvention::C)
    {
        return;
    }

    let module = StandardKernelModule::parse(
        file!(),
        "foreign(\"C\", symbol: \"lace_tick\") unsafe func tick();\n",
    );
    let checked = check_module(module.kernel_input(), module.module())
        .expect("target-authenticated foreign syntax should enter checked HIR");
    let declarations = checked
        .foreign_functions()
        .declarations()
        .collect::<Vec<_>>();
    let [foreign] = declarations.as_slice() else {
        panic!("one source declaration should publish one foreign identity");
    };
    let [hir] = checked.primary_hir_module().foreign_functions() else {
        panic!("one checked foreign identity should have one HIR owner");
    };

    assert_eq!(hir.foreign_function(), foreign.id());
    assert_eq!(foreign.linkage().symbol().as_bytes(), b"lace_tick");
    assert!(matches!(
        checked
            .declarations()
            .content(foreign.declaration().content())
            .map(|content| content.kind()),
        Some(DeclContentKind::ForeignFunction(_)),
    ));
    assert!(checked.primary_hir_module().declarations().is_empty());
}
