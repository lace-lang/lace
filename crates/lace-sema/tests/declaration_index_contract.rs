//! Public contracts for indexed declaration identity and module-scope lookup.
//!
//! These tests deliberately observe semantic declarations only through
//! `lace_sema`'s public API. They protect the distinction between a name (which
//! may denote several declarations) and the stable declaration references that
//! checked HIR uses to identify one declaration.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;
use lace_sema::{
    check_module, CompileTimeTermStore, DeclOrigin, HIRDeclaration, HIRFunction, NameLookup,
    SpecializationArgument,
};

#[test]
fn overloaded_lookup_preserves_distinct_declaration_identities() {
    let module = parse_module(
        "func choose() -> Int32\n\
         {\n\
             return 0\n\
         }\n\
         func choose(value: Int32) -> Int32\n\
         {\n\
             return 1\n\
         }\n",
    );

    let checked = check_module(module.kernel_input(), module.module())
        .expect("both overloads should pass semantic analysis");
    let declarations = checked.declarations();
    let NameLookup::Overloaded(overloads) = declarations.lookup(checked.module_scope(), "choose")
    else {
        panic!("two declarations named `choose` should form an overload set");
    };

    assert_eq!(overloads.candidates().len(), 2);

    let first_declaration = overloads.candidates()[0].declaration();
    let second_declaration = overloads.candidates()[1].declaration();
    assert_ne!(first_declaration.content(), second_declaration.content());

    let first_content = declarations
        .content(first_declaration.content())
        .expect("the first declaration reference should address indexed content");
    let second_content = declarations
        .content(second_declaration.content())
        .expect("the second declaration reference should address indexed content");
    assert_ne!(first_content.binding(), second_content.binding());

    declarations
        .binding(first_content.binding())
        .expect("the first content should belong to an indexed binding");
    declarations
        .binding(second_content.binding())
        .expect("the second content should belong to an indexed binding");

    for declaration in [first_declaration, second_declaration] {
        assert!(
            declarations
                .substitution_environment(declaration.substitutions())
                .expect("a declaration reference should use an indexed substitution environment")
                .is_empty(),
            "an unspecialized top-level declaration should have no substitutions"
        );
    }
}

#[test]
fn unique_lookup_returns_a_structured_candidate() {
    let module = parse_module(
        "func identity(value: Int32) -> Int32\n\
         {\n\
             return 0\n\
         }\n",
    );

    let checked = check_module(module.kernel_input(), module.module())
        .expect("the function should pass semantic analysis");
    let NameLookup::Unique(candidate) = checked
        .declarations()
        .lookup(checked.module_scope(), "identity")
    else {
        panic!("a single declaration named `identity` should be a unique lookup result");
    };

    let declaration = candidate.declaration();
    assert!(checked
        .declarations()
        .content(declaration.content())
        .is_some());
    assert!(checked
        .declarations()
        .substitution_environment(declaration.substitutions())
        .expect("the candidate should carry an indexed substitution environment")
        .is_empty());
}

#[test]
fn hir_functions_refer_to_the_same_declarations_as_lookup() {
    let module = parse_module(
        "func choose() -> Int32\n\
         {\n\
             return 0\n\
         }\n\
         func choose(value: Int32) -> Int32\n\
         {\n\
             return 1\n\
         }\n\
         func identity(value: Int32) -> Int32\n\
         {\n\
             return 2\n\
         }\n",
    );

    let checked = check_module(module.kernel_input(), module.module())
        .expect("the functions should pass semantic analysis");
    let declarations = checked.declarations();
    let functions = checked
        .primary_hir_module()
        .declarations()
        .iter()
        .filter_map(|declaration| match declaration {
            HIRDeclaration::Function(function) => Some(function),
            HIRDeclaration::Generic(_) => None,
        })
        .collect::<Vec<_>>();

    let NameLookup::Overloaded(choose_overloads) =
        declarations.lookup(checked.module_scope(), "choose")
    else {
        panic!("the two `choose` functions should form an overload set");
    };
    for candidate in choose_overloads.candidates() {
        assert!(functions.iter().any(|function| {
            function.declaration_content() == candidate.declaration().content()
        }));
    }

    let NameLookup::Unique(identity_candidate) =
        declarations.lookup(checked.module_scope(), "identity")
    else {
        panic!("the `identity` function should have a unique lookup result");
    };
    let identity_function = functions
        .iter()
        .find(|function| function.name() == "identity")
        .expect("checked HIR should contain the `identity` function");
    assert_eq!(
        identity_function.declaration_content(),
        identity_candidate.declaration().content()
    );
}

#[test]
fn declaration_ids_cannot_resolve_in_a_different_program_owner() {
    let first_module = parse_module("func first() -> Int32 { return 0 }\n");
    let second_module = parse_module("func second() -> Int32 { return 0 }\n");
    let first = check_module(first_module.kernel_input(), first_module.module())
        .expect("the first program should check");
    let second = check_module(second_module.kernel_input(), second_module.module())
        .expect("the second program should check");
    let foreign_content = first_ordinary_function(&second).declaration_content();

    assert!(first.declarations().content(foreign_content).is_none());
}

#[test]
fn source_bindings_authoritatively_recover_names_locations_and_provenance() {
    let module = parse_module("func identity(value: Int32) -> Int32 { return value }\n");
    let checked = check_module(module.kernel_input(), module.module())
        .expect("the source function should check");
    let function = first_ordinary_function(&checked);
    let declarations = checked.declarations();
    let binding_id = declarations
        .content(function.declaration_content())
        .expect("the source function content should remain indexed")
        .binding();
    let binding = declarations
        .binding_for_reference(function.declaration())
        .expect("a declaration reference should recover its authoritative binding");

    assert_eq!(
        declarations.binding_for_content(function.declaration_content()),
        Some(binding)
    );
    assert_eq!(binding.name().text(), Some("identity"));
    assert_eq!(binding.name().written_span(), Some(function.name_span()));
    assert_eq!(binding.containing_scope(), checked.module_scope());

    let DeclOrigin::Source(syntax_id) = binding.origin() else {
        panic!("a source function should retain source provenance");
    };
    let syntax = declarations
        .syntax(syntax_id)
        .expect("source provenance should resolve to indexed syntax");
    assert_eq!(syntax.origin().span(), function.span());
    assert_eq!(
        declarations.declaration_span_for_binding(binding_id),
        Some(function.span())
    );
    assert_eq!(
        declarations.diagnostic_span_for_binding(binding_id),
        Some(function.name_span())
    );
}

#[test]
fn source_backed_kernel_bindings_retain_written_provenance_and_enclose_user_scopes() {
    let module = parse_module("func main() -> Int32 { return 0 }\n");
    let checked = check_module(module.kernel_input(), module.module())
        .expect("kernel types should be visible to source code");
    let declarations = checked.declarations();
    let NameLookup::Unique(candidate) = declarations.lookup(checked.module_scope(), "Int32") else {
        panic!("the module should inherit the kernel `Int32` declaration");
    };
    let binding = declarations
        .binding_for_reference(candidate.declaration())
        .expect("the kernel reference should recover its binding");
    let binding_id = declarations
        .content(candidate.declaration().content())
        .expect("the kernel content should remain indexed")
        .binding();

    assert_eq!(binding.name().text(), Some("Int32"));
    let DeclOrigin::Kernel(kernel_syntax) = binding.origin() else {
        panic!("the primitive binding should retain its trusted kernel syntax identity");
    };
    let written_name = binding
        .name()
        .written_span()
        .expect("the source-backed kernel name should retain its written span");

    assert_eq!(
        declarations
            .syntax(kernel_syntax)
            .expect("the kernel origin should resolve its indexed syntax")
            .origin()
            .span(),
        declarations
            .declaration_span_for_binding(binding_id)
            .expect("the source-backed primitive should retain its declaration span")
    );
    assert_eq!(binding.containing_scope(), declarations.kernel_scope());
    assert_eq!(
        declarations.diagnostic_span_for_binding(binding_id),
        Some(written_name)
    );
    assert_eq!(
        declarations
            .scope(declarations.prelude_scope())
            .expect("the prelude scope should exist")
            .parent(),
        Some(declarations.kernel_scope())
    );
    assert_eq!(
        declarations
            .scope(checked.module_scope())
            .expect("the module scope should exist")
            .parent(),
        Some(declarations.prelude_scope())
    );
}

#[test]
fn specialization_changes_content_selection_without_changing_binding_provenance() {
    let module = parse_module("func identity<T>(value: T) -> T { return value }\n");
    let mut checked = check_module(module.kernel_input(), module.module())
        .expect("the generic function should check");
    let Some(HIRDeclaration::Generic(generic)) =
        checked.primary_hir_module().declarations().first()
    else {
        panic!("identity should retain an explicit generic wrapper");
    };
    let HIRDeclaration::Function(function) = generic.inner_declaration() else {
        panic!("the generic wrapper should contain function content");
    };
    let generic_declaration = generic.declaration();
    let function_content = function.declaration_content();
    let binding_id = checked
        .declarations()
        .content(function_content)
        .expect("the generic function content should remain indexed")
        .binding();
    let source_origin = checked
        .declarations()
        .binding(binding_id)
        .expect("the source binding should resolve")
        .origin();
    let int32 = checked.types().int32().as_compile_time_term();
    let terms = CompileTimeTermStore::new();

    let specialized = checked
        .specialize_generic(
            &terms,
            generic_declaration,
            [SpecializationArgument::CompileTime(int32)],
        )
        .expect("identity<Int32> should specialize");

    assert_eq!(specialized.content(), function_content);
    let specialized_content = checked
        .declarations()
        .content(specialized.content())
        .expect("specialized content should remain indexed");
    assert_eq!(specialized_content.binding(), binding_id);
    let specialized_binding = checked
        .declarations()
        .binding_for_reference(specialized)
        .expect("specialization should recover the original logical binding");
    assert_eq!(specialized_binding.origin(), source_origin);
    assert_eq!(specialized_binding.name().text(), Some("identity"));
}

#[test]
fn duplicate_runtime_parameter_names_are_diagnosed_at_their_bindings() {
    let text = "func invalid(value: Int32, value: Int32) -> Int32 { return value }\n";
    let module = parse_module(text);
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("runtime parameter names must be unique");
    let first_offset = text.find("value").unwrap();
    let second_offset = text.rfind("value: Int32").unwrap();

    assert_eq!(error.diagnostics().len(), 1);
    assert_eq!(
        error.diagnostics()[0].message(),
        "duplicate internal parameter name `value`"
    );
    assert_eq!(
        error.diagnostics()[0].primary().span().start().offset(),
        second_offset
    );
    assert_eq!(error.diagnostics()[0].secondary_labels().len(), 1);
    assert_eq!(
        error.diagnostics()[0].secondary_labels()[0]
            .span()
            .start()
            .offset(),
        first_offset
    );
}

fn first_ordinary_function(program: &lace_sema::CheckedProgram) -> &HIRFunction {
    let Some(HIRDeclaration::Function(function)) =
        program.primary_hir_module().declarations().first()
    else {
        panic!("expected an ordinary function declaration");
    };

    function
}

fn parse_module(text: &str) -> StandardKernelModule {
    StandardKernelModule::parse(file!(), text)
}
