//! Public contracts for source-backed compiler-kernel primitive bindings.
//!
//! A parsed `kernel(role) type Name;` node is only a claim. Supplying the
//! parsed module through `KernelSyntaxInput` grants the trusted input role;
//! semantic validation then binds each exact syntax occurrence to one
//! canonical, program-owned primitive type term.

use lace_frontend_test_support::parse_plain_module;
use lace_sema::{
    check_module, check_module_with_scrap_input, BuiltinType, DeclContentKind, DeclOrigin,
    IndexedSyntaxKind, KernelPrimitiveTypeRole, KernelSyntaxInput, NameLookup,
    ParsedScrapSyntaxInput, EMBEDDED_KERNEL_SOURCE, EMBEDDED_KERNEL_SOURCE_NAME,
};
use lace_source::SourceManager;

#[test]
fn checked_kernel_publishes_complete_source_backed_primitive_roles() {
    let mut sources = SourceManager::new();
    let kernel = parse_plain_module(
        &mut sources,
        EMBEDDED_KERNEL_SOURCE_NAME,
        EMBEDDED_KERNEL_SOURCE,
    )
    .expect("the embedded kernel should parse as a plain module");
    let user = parse_plain_module(
        &mut sources,
        "kernel-binding-user.lace",
        "func answer() -> Int32 { return 42 }\n",
    )
    .expect("the user fixture should parse in the kernel source manager");

    let checked = check_module(KernelSyntaxInput::new(kernel.module()), user.module())
        .expect("the standard kernel and user module should check");
    let declarations = checked.declarations();
    let checked_kernel = checked.kernel();

    assert_eq!(checked_kernel.component_span(), kernel.module().span());
    assert_eq!(
        checked_kernel.declaration_scope(),
        declarations.kernel_scope()
    );
    for role in KernelPrimitiveTypeRole::ALL.iter().copied() {
        let declaration = checked_kernel
            .primitive_type_declarations()
            .declaration(role);
        let NameLookup::Unique(looked_up) =
            declarations.lookup_direct(declarations.kernel_scope(), role.declaration_name())
        else {
            panic!("kernel role {role:?} should have one direct declaration");
        };
        assert_eq!(declaration, looked_up.declaration());

        let content = declarations
            .content(declaration.content())
            .expect("the role registry must retain same-program content");
        let binding = declarations
            .binding(content.binding())
            .expect("the primitive content must retain its logical binding");
        let DeclOrigin::Kernel(syntax_id) = binding.origin() else {
            panic!("a primitive role must retain exact kernel syntax provenance");
        };
        let syntax = declarations
            .syntax(syntax_id)
            .expect("the kernel origin must resolve its indexed syntax");
        assert_eq!(
            syntax.kind(),
            IndexedSyntaxKind::KernelPrimitiveTypeDeclaration
        );
        let written_declaration = format!(
            "kernel({}) type {};",
            role.role_name(),
            role.declaration_name()
        );
        let declaration_start = EMBEDDED_KERNEL_SOURCE
            .find(&written_declaration)
            .expect("every role contract should name its standard source declaration");
        let name_start = declaration_start
            + written_declaration
                .find(role.declaration_name())
                .expect("the standard declaration should contain its exact name");
        assert_eq!(
            syntax.origin().span().source_id(),
            kernel.source_id(),
            "kernel provenance must not be replaced by user or synthetic source",
        );
        assert_eq!(
            declarations.declaration_span_for_binding(content.binding()),
            Some(syntax.origin().span()),
        );
        assert_eq!(
            syntax.origin().span().start().offset(),
            declaration_start,
            "kernel provenance must begin at the written role claim",
        );
        assert_eq!(
            syntax.origin().span().end().offset(),
            declaration_start + written_declaration.len(),
            "kernel provenance must cover the exact declaration text",
        );
        assert_eq!(
            binding.name().written_span().map(|span| span.source_id()),
            Some(kernel.source_id()),
        );
        let name_span = binding
            .name()
            .written_span()
            .expect("a source-backed primitive must retain its written name");
        assert_eq!(name_span.start().offset(), name_start);
        assert_eq!(
            name_span.end().offset(),
            name_start + role.declaration_name().len()
        );

        let DeclContentKind::BuiltinType(primitive) = content.kind() else {
            panic!("a primitive role must denote built-in type content");
        };
        assert_eq!(primitive.role(), role);
        assert_eq!(
            primitive.checked_type(),
            checked_type(&checked, role.builtin_type())
        );
    }
}

#[test]
fn declarationless_protocol_classifier_does_not_gain_a_kernel_name() {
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

    assert_eq!(
        checked
            .declarations()
            .lookup_direct(checked.kernel().declaration_scope(), "Protocol"),
        NameLookup::NotFound,
        "the internal Protocol classifier remains declarationless",
    );
}

#[test]
fn complete_kernel_is_required_by_the_all_scrap_context_single_module_api() {
    let mut sources = SourceManager::new();
    let kernel = parse_plain_module(
        &mut sources,
        EMBEDDED_KERNEL_SOURCE_NAME,
        EMBEDDED_KERNEL_SOURCE,
    )
    .expect("the embedded kernel should parse");
    let user = parse_plain_module(
        &mut sources,
        "all-scrap-context-user.lace",
        "func answer() -> Int32 { return 42 }\n",
    )
    .expect("the user module should parse after the kernel");

    let checked = check_module_with_scrap_input(
        KernelSyntaxInput::new(kernel.module()),
        0,
        user.module(),
        ParsedScrapSyntaxInput::new(&[], &[], &[]),
    )
    .expect("an empty explicit scrap inventory should preserve ordinary checking");

    assert_eq!(
        checked.primary_hir_module().module(),
        checked.primary_module().id()
    );
    assert_eq!(checked.kernel().component_span(), kernel.module().span());
}

fn checked_type(
    checked: &lace_sema::CheckedProgram,
    builtin: BuiltinType,
) -> lace_sema::CheckedTypeTerm {
    match builtin {
        BuiltinType::Type => checked.types().type_classifier(),
        BuiltinType::Protocol => checked.types().protocol_classifier(),
        BuiltinType::Unit => checked.types().unit(),
        BuiltinType::Bool => checked.types().bool_type(),
        BuiltinType::Int => checked.types().int(),
        BuiltinType::Int32 => checked.types().int32(),
    }
}
