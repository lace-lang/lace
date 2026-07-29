//! Public contracts for the source-backed structural type constructor registry.
//!
//! The kernel's `Tuple` declaration names one compiler-owned, variable-arity
//! structural family. Its authority comes from the trusted `tuple_type` role
//! and exact declaration identity, not from primitive-type classification or
//! from the spelling `Tuple` in an ordinary module.

use lace_frontend_test_support::parse_plain_module;
use lace_sema::{
    check_module, DeclContentKind, DeclOrigin, IndexedSyntaxKind, KernelStructuralTypeRole,
    KernelSyntaxInput, NameLookup, EMBEDDED_KERNEL_SOURCE, EMBEDDED_KERNEL_SOURCE_NAME,
};
use lace_source::SourceManager;

#[test]
fn checked_kernel_publishes_the_source_backed_tuple_family_declaration() {
    let mut sources = SourceManager::new();
    let kernel = parse_plain_module(
        &mut sources,
        EMBEDDED_KERNEL_SOURCE_NAME,
        EMBEDDED_KERNEL_SOURCE,
    )
    .expect("the embedded kernel should parse");
    let user = parse_plain_module(&mut sources, "empty-user.lace", "")
        .expect("the empty user module should parse");

    let checked = check_module(KernelSyntaxInput::new(kernel.module()), user.module())
        .expect("the complete kernel should check");
    let declarations = checked.declarations();
    let role = KernelStructuralTypeRole::Tuple;
    let declaration = checked
        .kernel()
        .structural_type_declarations()
        .declaration(role);
    let NameLookup::Unique(looked_up) =
        declarations.lookup_direct(declarations.kernel_scope(), role.declaration_name())
    else {
        panic!("the kernel should contain one direct `Tuple` declaration");
    };
    assert_eq!(declaration, looked_up.declaration());

    let content = declarations
        .content(declaration.content())
        .expect("the structural declaration registry should retain live content");
    let binding = declarations
        .binding(content.binding())
        .expect("the structural declaration should retain its source binding");
    let DeclOrigin::Kernel(syntax_id) = binding.origin() else {
        panic!("the structural role should retain trusted kernel provenance");
    };
    let syntax = declarations
        .syntax(syntax_id)
        .expect("the trusted structural declaration syntax should remain indexed");
    assert_eq!(
        syntax.kind(),
        IndexedSyntaxKind::KernelStructuralTypeDeclaration
    );
    let written_declaration = "kernel(tuple_type) type Tuple;";
    let declaration_start = EMBEDDED_KERNEL_SOURCE
        .find(written_declaration)
        .expect("the embedded kernel should contain its tuple-family claim");
    assert_eq!(syntax.origin().span().source_id(), kernel.source_id());
    assert_eq!(
        syntax.origin().span().start().offset(),
        declaration_start,
        "the registry must retain the exact trusted declaration occurrence"
    );
    assert_eq!(
        syntax.origin().span().end().offset(),
        declaration_start + written_declaration.len()
    );
    assert_eq!(binding.name().text(), Some("Tuple"));
    let name_span = binding
        .name()
        .written_span()
        .expect("the source-backed structural name should retain its span");
    assert_eq!(
        name_span.start().offset(),
        declaration_start + written_declaration.find("Tuple").unwrap()
    );

    let DeclContentKind::KernelStructuralType(structural) = content.kind() else {
        panic!("Tuple must not impersonate a primitive or nominal type");
    };
    assert_eq!(structural.role(), role);
}

#[test]
fn an_ordinary_same_spelled_type_cannot_impersonate_the_tuple_family() {
    let mut sources = SourceManager::new();
    let kernel = parse_plain_module(
        &mut sources,
        EMBEDDED_KERNEL_SOURCE_NAME,
        EMBEDDED_KERNEL_SOURCE,
    )
    .expect("the embedded kernel should parse");
    let user = parse_plain_module(&mut sources, "ordinary-tuple.lace", "struct Tuple {}\n")
        .expect("the ordinary same-spelled struct should parse");

    let checked = check_module(KernelSyntaxInput::new(kernel.module()), user.module())
        .expect("ordinary source may shadow a kernel name without gaining its authority");
    let declarations = checked.declarations();
    let authenticated = checked
        .kernel()
        .structural_type_declarations()
        .declaration(KernelStructuralTypeRole::Tuple);
    let NameLookup::Unique(ordinary) = declarations.lookup_direct(checked.module_scope(), "Tuple")
    else {
        panic!("the user module should contain its ordinary `Tuple` declaration");
    };

    assert_ne!(ordinary.declaration(), authenticated);
    let ordinary_content = declarations
        .content(ordinary.declaration().content())
        .expect("the ordinary declaration should retain live content");
    assert!(
        matches!(ordinary_content.kind(), DeclContentKind::Struct(_)),
        "same spelling must retain ordinary nominal meaning"
    );
    let authenticated_content = declarations
        .content(authenticated.content())
        .expect("the authenticated declaration should retain live content");
    assert!(
        matches!(
            authenticated_content.kind(),
            DeclContentKind::KernelStructuralType(_)
        ),
        "kernel authority remains attached to the exact registered declaration"
    );
}
