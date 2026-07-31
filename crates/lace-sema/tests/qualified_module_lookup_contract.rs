//! Black-box contracts for exact qualified lookup through module namespaces.
//!
//! A visible namespace selects one checked `ModuleID`; member lookup then
//! inspects only that module's direct declaration scope. These tests observe
//! the exact nominal types and `DeclRef`s retained in HIR so a spelling-based
//! approximation, a transitive search, or declaration flattening cannot pass
//! accidentally. They also preserve the complementary rule that value and
//! generic bindings shadow module namespaces before member elaboration begins.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_literate::DocumentCodeBlock;
use lace_sema::{
    check_semantic_program, CheckedModuleImportProvenance, CheckedProgram, CheckedTypeTerm,
    CompileTimeNormalForm, DeclRef, EnvironmentModuleRole, EnvironmentModuleSyntaxInput, FieldID,
    HIRCallExpression, HIRDeclaration, HIRExpression, HIRFunction, HIRGenericDeclaration,
    HIRModule, HIRPlace, HIRStatement, KernelSyntaxInput, KnownEnvironmentModule,
    LogicalModuleSyntaxInput, ModuleID, ModuleSyntaxInput, ParsedScrapSyntaxInput,
    PreludeSyntaxInput, SemanticError, SemanticProgramCheckError, SemanticProgramInput, StructID,
    TypeConvertibilityWitness, EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::{parse_resolved_declaration_scrap_reference, DeclarationSyntax};

const C_CARRIERS: &str = "target(c_int) type Int;\n\
                          target(c_size) type Size;\n\
                          target(c_raw_pointer) type RawPtr;\n\
                          target(c_pointer) type Ptr<T>;\n\
                          target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Bool;\n";
const POSIX_CARRIERS: &str = "target(posix_ssize) type SSize;\n";

const C_SOURCE: &str = "struct Item { let c_value: Int32 }\n\
     alias ItemAlias = Item\n\
     func identify(value: Int32) -> Int32 { return value }\n\
     func retain<T>(value: T) -> T { return value }\n\
     func choose(value: Int32) -> Int32 { return value }\n\
     func choose(value: Bool) -> Bool { return value }\n";

const POSIX_SOURCE: &str = "struct Item { let posix_value: Bool }\n\
     func identify(value: Int32) -> Int32 { return value }\n\
     func choose(value: Int32) -> Int32 { return value }\n\
     func choose(value: Bool) -> Bool { return value }\n";

const PRIMARY_SOURCE: &str = "import C\n\
     import POSIX\n\
     func use_c_item(value: C.Item) -> C.Item { return value }\n\
     func use_c_alias(value: C.ItemAlias) -> C.ItemAlias { return value }\n\
     func use_posix_item(value: POSIX.Item) -> POSIX.Item { return value }\n\
     func identity<T>(value: T) -> T { return value }\n\
     func retain_c(value: C.Item) -> C.Item { return C.retain(value) }\n\
     func explicit_c(value: C.Item) -> C.Item { return identity<C.Item>(value) }\n\
     func identify_c(value: Int32) -> Int32 { return C.identify(value) }\n\
     func identify_posix(value: Int32) -> Int32 { return POSIX.identify(value) }\n\
     func choose_c(value: Int32) -> Int32 { return C.choose(value) }\n\
     func choose_posix(value: Bool) -> Bool { return POSIX.choose(value) }\n";

#[test]
fn same_spelled_sibling_members_retain_exact_module_owned_identity() {
    let checked = check_fixture(C_SOURCE, POSIX_SOURCE, PRIMARY_SOURCE, "")
        .expect("qualified sibling types and calls should check");
    let c = checked
        .environment_module(EnvironmentModuleRole::C)
        .expect("C should be active");
    let posix = checked
        .environment_module(EnvironmentModuleRole::POSIX)
        .expect("POSIX should be active");
    let primary = checked
        .primary_module()
        .hir()
        .expect("primary HIR should exist");
    let c_hir = c.hir().expect("C HIR should exist");
    let posix_hir = posix.hir().expect("POSIX HIR should exist");
    let c_item = struct_named(&checked, c_hir, "Item");
    let posix_item = struct_named(&checked, posix_hir, "Item");
    let c_type = checked
        .struct_signature(c_item)
        .expect("C.Item should retain a signature")
        .checked_type();
    let posix_type = checked
        .struct_signature(posix_item)
        .expect("POSIX.Item should retain a signature")
        .checked_type();

    assert_ne!(c_item, posix_item);
    assert_ne!(c_type, posix_type);

    for (caller_name, expected_type) in [
        ("use_c_item", c_type),
        ("use_c_alias", c_type),
        ("use_posix_item", posix_type),
    ] {
        let caller = function_named(primary, caller_name);
        let [parameter] = caller.parameters() else {
            panic!("{caller_name} should retain one parameter");
        };

        assert_eq!(parameter.checked_type(), expected_type);
        assert_eq!(caller.return_type(), expected_type);
        assert_eq!(returned_expression(caller).checked_type(), expected_type);
    }

    for (caller_name, provider_hir, expected_module) in [
        ("identify_c", c_hir, c.id()),
        ("identify_posix", posix_hir, posix.id()),
    ] {
        let caller = function_named(primary, caller_name);
        let provider = function_named(provider_hir, "identify");
        let call = returned_call(caller);
        let [argument] = call.arguments() else {
            panic!("{caller_name} should pass one checked argument");
        };

        assert_eq!(argument.checked_type(), checked.types().int32());
        assert_eq!(call.checked_type(), checked.types().int32());
        assert_eq!(call.callee(), provider.declaration());
        assert_eq!(declaration_owner(&checked, call.callee()), expected_module);
    }

    assert_ne!(
        function_named(c_hir, "identify").declaration(),
        function_named(posix_hir, "identify").declaration(),
    );

    let inferred_generic = returned_call(function_named(primary, "retain_c"));
    assert_eq!(inferred_generic.checked_type(), c_type);
    assert_eq!(
        declaration_owner(&checked, inferred_generic.callee()),
        c.id(),
    );
    let explicit_generic = returned_call(function_named(primary, "explicit_c"));
    assert_eq!(explicit_generic.checked_type(), c_type);
}

#[test]
fn qualified_overloads_use_the_ordinary_candidate_pipeline() {
    let checked = check_fixture(C_SOURCE, POSIX_SOURCE, PRIMARY_SOURCE, "")
        .expect("qualified overloads should use argument-directed selection");
    let c = checked
        .environment_module(EnvironmentModuleRole::C)
        .expect("C should be active");
    let posix = checked
        .environment_module(EnvironmentModuleRole::POSIX)
        .expect("POSIX should be active");
    let primary = checked
        .primary_module()
        .hir()
        .expect("primary HIR should exist");
    let c_hir = c.hir().expect("C HIR should exist");
    let posix_hir = posix.hir().expect("POSIX HIR should exist");

    let c_call = returned_call(function_named(primary, "choose_c"));
    let posix_call = returned_call(function_named(primary, "choose_posix"));
    let c_selected = function_with_parameter_type(c_hir, "choose", checked.types().int32());
    let posix_selected =
        function_with_parameter_type(posix_hir, "choose", checked.types().bool_type());

    assert_eq!(c_call.callee(), c_selected.declaration());
    assert_eq!(c_call.checked_type(), checked.types().int32());
    assert_eq!(declaration_owner(&checked, c_call.callee()), c.id());
    assert_eq!(posix_call.callee(), posix_selected.declaration());
    assert_eq!(posix_call.checked_type(), checked.types().bool_type());
    assert_eq!(declaration_owner(&checked, posix_call.callee()), posix.id());
}

#[test]
fn qualified_lookup_searches_only_the_target_modules_direct_scope() {
    let c_source = "import POSIX\n";
    let posix_source = "struct Hidden {}\nfunc hidden() -> Unit { return }\n";

    for (primary_source, member) in [
        (
            "import C\nfunc bad(value: C.Int32) -> Unit { return }\n",
            "Int32",
        ),
        (
            "import C\nfunc bad(value: C.Hidden) -> Unit { return }\n",
            "Hidden",
        ),
        (
            "import C\nfunc bad() -> Unit { return C.hidden() }\n",
            "hidden",
        ),
    ] {
        let error = semantic_error(
            check_fixture(c_source, posix_source, primary_source, "")
                .expect_err("inherited and transitively imported names are not direct C members"),
        );
        let diagnostic = only_diagnostic(&error);

        assert_eq!(
            diagnostic.message(),
            format!("module `C` has no direct member `{member}`"),
        );
        assert_span_text(diagnostic.primary().span(), primary_source, member);
    }
}

#[test]
fn qualified_type_lookup_stops_at_parameter_local_and_generic_shadows() {
    let cases = [
        (
            "import C\n\
             struct Holder {}\n\
             func bad(C: Holder) -> Unit {\n\
                 let value: C.Item = C\n\
                 return\n\
             }\n",
            "function parameter `C` does not provide type members",
            "C.Item",
        ),
        (
            "import C\n\
             struct Holder {}\n\
             func bad(input: Holder) -> Unit {\n\
                 let C = input\n\
                 let value: C.Item = input\n\
                 return\n\
             }\n",
            "local binding `C` does not denote a type",
            "C",
        ),
        (
            "import C\n\
             struct Holder {}\n\
             func bad(input: Holder) -> Unit {\n\
                 let C = input\n\
                 input as C.Item\n\
             }\n",
            "local binding `C` does not denote a type",
            "C",
        ),
        (
            "import C\nfunc bad<C>(value: C.Item) -> Unit { return }\n",
            "generic parameter `C` does not provide type members",
            "C.Item",
        ),
    ];

    for (primary_source, expected_message, expected_span) in cases {
        let error = semantic_error(
            check_fixture("struct Item {}\n", "", primary_source, "")
                .expect_err("a nearer lexical binding must prevent module-namespace fallback"),
        );
        let diagnostic = only_diagnostic(&error);
        let expected_start = primary_source
            .rfind(expected_span)
            .expect("the fixture should contain its shadowed type expression");

        assert_eq!(diagnostic.message(), expected_message);
        assert_eq!(diagnostic.primary().span().start().offset(), expected_start);
        assert_eq!(
            diagnostic.primary().span().end().offset(),
            expected_start + expected_span.len(),
        );
    }
}

#[test]
fn lexical_shadows_win_while_a_root_namespace_beats_the_prelude() {
    let prelude_suffix = "struct C { let inherited: Int32 }\n";
    let c_source = "struct Item { let value: Int32 }\n\
         func missing() -> Int32 { return 1 }\n";
    let primary_source = "import C\n\
         struct Holder { let value: Int32 }\n\
         func qualified(value: C.Item) -> C.Item { return value }\n\
         func parameter(C: Holder) -> Int32 { return C.value }\n\
         func generic_shadow<C>(value: C) -> C { return value }\n\
         func local(input: Holder) -> Int32 {\n\
             let C = input\n\
             return C.value\n\
         }\n";
    let checked = check_fixture(c_source, "", primary_source, prelude_suffix)
        .expect("same-module bindings should shadow namespaces at their lexical tier");
    let c = checked
        .environment_module(EnvironmentModuleRole::C)
        .expect("C should be active");
    let primary = checked
        .primary_module()
        .hir()
        .expect("primary HIR should exist");
    let c_item = struct_named(&checked, c.hir().expect("C HIR should exist"), "Item");
    let c_item_type = checked
        .struct_signature(c_item)
        .expect("C.Item should retain a signature")
        .checked_type();
    let holder = struct_named(&checked, primary, "Holder");
    let holder_value = field_named(&checked, holder, "value");

    let qualified = function_named(primary, "qualified");
    assert_eq!(qualified.parameters()[0].checked_type(), c_item_type);
    assert_eq!(qualified.return_type(), c_item_type);

    let HIRExpression::StoredFieldProjection(parameter_projection) =
        strip_identity_coercions(returned_expression(function_named(primary, "parameter")))
    else {
        panic!("the parameter named C should retain ordinary stored-field meaning");
    };
    assert_eq!(parameter_projection.field(), holder_value);

    let HIRExpression::PlaceRead(local_read) =
        strip_identity_coercions(returned_expression(function_named(primary, "local")))
    else {
        panic!("the local named C should remain a projected place read");
    };
    let HIRPlace::Projected(local_place) = local_read.place() else {
        panic!("the local read should retain its stored-field path");
    };
    assert_eq!(
        local_place
            .projections()
            .last()
            .expect("the local place should retain its value projection")
            .as_stored_field()
            .expect("the local projection should select a nominal field")
            .field(),
        holder_value,
    );

    let generic = generic_named(primary, "generic_shadow");
    let inner = inner_function(generic);
    assert_eq!(inner.parameters()[0].checked_type(), inner.return_type());
}

#[test]
fn a_value_member_failure_never_retries_as_module_lookup() {
    let c_source = "func missing() -> Int32 { return 1 }\n";
    let primary_source = "import C\n\
         struct Holder { let value: Int32 }\n\
         func bad(C: Holder) -> Int32 { return C.missing }\n";
    let error = semantic_error(
        check_fixture(c_source, "", primary_source, "")
            .expect_err("the Holder value has no stored field named missing"),
    );
    let diagnostic = only_diagnostic(&error);

    assert_eq!(
        diagnostic.message(),
        "`Holder` has no visible stored field `missing`",
    );
    assert_span_text(diagnostic.primary().span(), primary_source, "missing");
}

#[test]
fn a_poisoned_local_blocks_module_call_fallback_without_a_cascade() {
    let c_source = "func helper() -> Unit { return }\n";
    let primary_source = "import C\n\
         func bad() -> Unit {\n\
             let C = []\n\
             C.helper()\n\
         }\n";
    let error = semantic_error(
        check_fixture(c_source, "", primary_source, "")
            .expect_err("the underconstrained initializer should poison its local meaning"),
    );
    let diagnostic = only_diagnostic(&error);

    assert_eq!(
        diagnostic.message(),
        "cannot infer the element type of an empty array literal",
    );
    assert_span_text(diagnostic.primary().span(), primary_source, "[]");
}

#[test]
fn local_shadows_remain_authoritative_in_qualified_generic_arguments() {
    let c_source = "struct Item {}\n";
    let valid_local_source = "import C\n\
         struct Holder {}\n\
         func identity<T>(value: T) -> T { return value }\n\
         func bad(input: Holder) -> Holder {\n\
             let C = input\n\
             return identity<C.Item>(input)\n\
         }\n";
    let valid_local_error = semantic_error(
        check_fixture(c_source, "", valid_local_source, "")
            .expect_err("a local value cannot become a module in a generic argument"),
    );
    let diagnostic = only_diagnostic(&valid_local_error);
    assert_eq!(
        diagnostic.message(),
        "local binding `C` does not denote a type",
    );
    let qualified_start = valid_local_source
        .rfind("C.Item")
        .expect("the generic argument should contain the shadowed base");
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        qualified_start,
    );
    assert_eq!(
        diagnostic.primary().span().end().offset(),
        qualified_start + "C".len(),
    );

    let poisoned_local_source = "import C\n\
         func identity<T>(value: T) -> T { return value }\n\
         func bad() -> Unit {\n\
             let C = []\n\
             identity<C.Item>(Unit)\n\
         }\n";
    let poisoned_local_error = semantic_error(
        check_fixture(c_source, "", poisoned_local_source, "")
            .expect_err("poisoned local meaning should suppress generic-member cascades"),
    );
    let diagnostic = only_diagnostic(&poisoned_local_error);
    assert_eq!(
        diagnostic.message(),
        "cannot infer the element type of an empty array literal",
    );
    assert_span_text(diagnostic.primary().span(), poisoned_local_source, "[]");
}

#[test]
fn unknown_and_wrong_kind_module_members_point_at_the_member_token() {
    let cases = [
        (
            "",
            "import C\nfunc bad() -> Unit { return C.missing() }\n",
            "module `C` has no direct member `missing`",
            "missing",
        ),
        (
            "func helper() -> Unit { return }\n",
            "import C\nfunc bad(value: C.helper) -> Unit { return }\n",
            "module member `C.helper` is not a type",
            "helper",
        ),
        (
            "struct Item {}\n",
            "import C\nfunc bad() -> Unit { return C.Item() }\n",
            "module member `C.Item` is not a directly callable function",
            "Item",
        ),
        (
            "func helper() -> Unit { return }\n",
            "import C\nfunc bad() -> Unit { C.helper }\n",
            "module member values are not implemented yet",
            "helper",
        ),
    ];

    for (c_source, primary_source, expected_message, member) in cases {
        let error = semantic_error(
            check_fixture(c_source, "", primary_source, "")
                .expect_err("the qualified member use should be rejected"),
        );
        let diagnostic = only_diagnostic(&error);

        assert_eq!(diagnostic.message(), expected_message);
        assert_span_text(diagnostic.primary().span(), primary_source, member);
    }
}

#[test]
fn qualified_explicit_type_and_value_arguments_retain_exact_module_identity() {
    let c_source = "struct Item {}\n\
         func retain<T>(value: T) -> T { return value }\n\
         func tag<N: Int32>(value: Int32) -> Int32 { return value }\n";
    let posix_source = "struct Item {}\n\
         func retain<T>(value: T) -> T { return value }\n";
    let primary_source = "import C\n\
         import POSIX\n\
         func identity<T>(value: T) -> T { return value }\n\
         func retain_c(value: C.Item) -> C.Item { return C.retain<C.Item>(value) }\n\
         func retain_posix(value: POSIX.Item) -> POSIX.Item\n\
         {\n\
             return POSIX.retain<POSIX.Item>(value)\n\
         }\n\
         func tag_c(value: Int32) -> Int32 { return C.tag<4>(value) }\n\
         func retain_local(value: C.Item) -> C.Item { return identity<C.Item>(value) }\n";
    let checked = check_fixture(c_source, posix_source, primary_source, "").expect(
        "qualified and unqualified explicit applications should share specialization rules",
    );
    let c = checked
        .environment_module(EnvironmentModuleRole::C)
        .expect("C should be active");
    let posix = checked
        .environment_module(EnvironmentModuleRole::POSIX)
        .expect("POSIX should be active");
    let primary = checked
        .primary_module()
        .hir()
        .expect("primary HIR should exist");
    let c_hir = c.hir().expect("C HIR should exist");
    let posix_hir = posix.hir().expect("POSIX HIR should exist");

    for (caller_name, generic, owner) in [
        ("retain_c", generic_named(c_hir, "retain"), c.id()),
        (
            "retain_posix",
            generic_named(posix_hir, "retain"),
            posix.id(),
        ),
        ("tag_c", generic_named(c_hir, "tag"), c.id()),
        (
            "retain_local",
            generic_named(primary, "identity"),
            primary.module(),
        ),
    ] {
        let call = returned_call(function_named(primary, caller_name));
        assert_eq!(
            call.callee().content(),
            inner_function(generic).declaration_content(),
        );
        assert_eq!(declaration_owner(&checked, call.callee()), owner);
    }

    let tag_call = returned_call(function_named(primary, "tag_c"));
    let tag_frame = checked
        .declarations()
        .substitution_environment(tag_call.callee().substitutions())
        .expect("the value-specialized call should retain its exact environment");
    assert_eq!(
        tag_frame.arguments(),
        &[CompileTimeNormalForm::Concrete(
            checked.types().int32_value(4),
        )],
    );
}

#[test]
fn qualified_explicit_generic_overloads_use_runtime_argument_evidence() {
    let c_source = "func choose<T>(value: Int32) -> Int32 { return value }\n\
         func choose<T>(value: Bool) -> Bool { return value }\n";
    let primary_source = "import C\n\
         func choose_int(value: Int32) -> Int32 { return C.choose<Int32>(value) }\n\
         func choose_bool(value: Bool) -> Bool { return C.choose<Int32>(value) }\n";
    let checked = check_fixture(c_source, "", primary_source, "")
        .expect("qualified overloads should retain ordinary candidate selection");
    let c = checked
        .environment_module(EnvironmentModuleRole::C)
        .expect("C should be active");
    let c_hir = c.hir().expect("C HIR should exist");
    let primary = checked
        .primary_module()
        .hir()
        .expect("primary HIR should exist");

    for (caller_name, parameter_type) in [
        ("choose_int", checked.types().int32()),
        ("choose_bool", checked.types().bool_type()),
    ] {
        let selected = generic_with_parameter_type(c_hir, "choose", parameter_type);
        let call = returned_call(function_named(primary, caller_name));
        assert_eq!(
            call.callee().content(),
            inner_function(selected).declaration_content(),
        );
        assert_eq!(declaration_owner(&checked, call.callee()), c.id());
    }
}

#[test]
fn qualified_explicit_application_cannot_reach_a_private_module_member() {
    let primary_source = "import C\nfunc bad() -> Int32 { return C.hidden<Int32>() }\n";
    let error = semantic_error(
        check_fixture_with_private_c(
            "",
            "func hidden<T>() -> Int32 { return 0 }\n",
            "",
            primary_source,
            "",
        )
        .expect_err("qualified application must project the target to exported declarations"),
    );
    let diagnostic = only_diagnostic(&error);

    assert_eq!(
        diagnostic.message(),
        "module `C` has no direct member `hidden`"
    );
    assert_span_text(diagnostic.primary().span(), primary_source, "hidden");
}

#[test]
fn qualified_explicit_application_diagnoses_wrong_kind_and_arity() {
    let cases = [
        (
            "func helper() -> Unit { return }\n",
            "import C\nfunc bad() -> Unit { return C.helper<Int32>() }\n",
            "`C.helper` does not accept explicit generic arguments",
            "C.helper<Int32>",
        ),
        (
            "func pair<T, U>() -> Unit { return }\n",
            "import C\nfunc bad() -> Unit { return C.pair<Int32>() }\n",
            "generic `C.pair` expects 2 arguments, but 1 was provided",
            "<Int32>",
        ),
    ];

    for (c_source, primary_source, expected_message, expected_span) in cases {
        let error = semantic_error(
            check_fixture(c_source, "", primary_source, "")
                .expect_err("the malformed qualified application should be rejected"),
        );
        let diagnostic = only_diagnostic(&error);
        assert_eq!(diagnostic.message(), expected_message);
        assert_span_text(diagnostic.primary().span(), primary_source, expected_span);
    }
}

#[test]
fn a_local_binding_shadows_a_module_in_qualified_explicit_application() {
    let c_source = "func retain<T>(value: T) -> T { return value }\n";
    let primary_source = "import C\n\
         struct Holder {}\n\
         func bad(holder: Holder, value: Int32) -> Int32 {\n\
             let C = holder\n\
             return C.retain<Int32>(value)\n\
         }\n";
    let error = semantic_error(
        check_fixture(c_source, "", primary_source, "")
            .expect_err("a nearer local value must prevent module-namespace fallback"),
    );
    let diagnostic = only_diagnostic(&error);

    assert_eq!(
        diagnostic.message(),
        "local binding `C` does not denote a type"
    );
    let shadowed_call = primary_source
        .rfind("C.retain")
        .expect("the fixture should contain its shadowed qualified call");
    assert_eq!(diagnostic.primary().span().start().offset(), shadowed_call);
    assert_eq!(diagnostic.primary().span().len(), 1);
}

#[test]
fn qualified_generic_struct_application_and_construction_preserve_target_carrier_type() {
    let checked = check_fixture(
        "struct Box<Value> { let value: Value }\n",
        "",
        "import C\n\
         func box(value: C.Int) -> C.Box<C.Int> {\n\
             return C.Box<C.Int>(value: value)\n\
         }\n",
        "",
    )
    .expect("qualified generic nominal construction should check");
    let function = function_named(
        checked
            .primary_module()
            .hir()
            .expect("primary HIR should exist"),
        "box",
    );
    let expression = strip_identity_coercions(returned_expression(function));
    let HIRExpression::StructConstruction(construction) = expression else {
        panic!("the qualified generic nominal call should be memberwise construction");
    };
    let [parameter] = function.parameters() else {
        panic!("the fixture function should retain its target-carrier parameter");
    };
    let [initializer] = construction.initializers() else {
        panic!("Box should retain one source-owned field initializer");
    };

    assert_eq!(construction.checked_type(), function.return_type());
    assert_eq!(initializer.value().checked_type(), parameter.checked_type());
}

#[test]
fn a_qualified_bare_generic_struct_requires_arguments_like_an_unqualified_one() {
    let primary_source = "import C\nfunc bad(value: C.Box) -> Unit { return () }\n";
    let error = semantic_error(
        check_fixture(
            "struct Box<Value> { let value: Value }\n",
            "",
            primary_source,
            "",
        )
        .expect_err("a qualified generic struct name requires an applied type"),
    );
    let diagnostic = only_diagnostic(&error);

    assert_eq!(
        diagnostic.message(),
        "generic struct `C.Box` requires type arguments"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "write `C.Box<...>` to select an applied type"
    );
    assert_span_text(diagnostic.primary().span(), primary_source, "C.Box");
}

#[test]
fn a_module_scope_literate_import_enables_exact_qualified_lookup() {
    let texts = [
        "<<module declarations>>\n",
        "<<module declarations>>=\n\
         import C\n\
         func use(value: C.Item) -> C.Item { return value }\n",
    ];
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude = parse_plain_module(
        &mut sources,
        EMBEDDED_PRELUDE_SOURCE_NAME,
        EMBEDDED_PRELUDE_SOURCE,
    )
    .expect("the embedded prelude should parse");
    let c = parse_plain_module(
        &mut sources,
        "qualified-literate-c.lace",
        format!("{C_CARRIERS}struct Item {{}}\n"),
    )
    .expect("the C fixture should parse");
    let lexed = texts
        .iter()
        .enumerate()
        .map(|(index, text)| {
            let source_id = sources.add_source(format!("qualified-literate-{index}.lace"), *text);
            let source = sources.source(source_id).expect("source should exist");
            let span = source
                .span(BytePosition::new(0), source.text().end_position())
                .expect("source should form one code block");
            lace_lex::lex_code_block(source, span).expect("literate source should lex")
        })
        .collect::<Vec<_>>();
    let chunks = lexed
        .iter()
        .map(lace_literate::chunk_code_block)
        .collect::<Vec<_>>();
    let graph = lace_literate::resolve_scraps_in_document(
        lexed
            .iter()
            .zip(&chunks)
            .map(|(code, chunks)| DocumentCodeBlock::new(code, chunks)),
    )
    .expect("the declaration scrap should resolve");
    let primary_module = lace_syntax::parse_module_chunk(
        &lexed[0],
        chunks[0]
            .module_chunk()
            .expect("the first block should contain module syntax"),
    )
    .expect("the module reference should parse");
    let [DeclarationSyntax::ScrapReference(reference)] = primary_module.declarations() else {
        panic!("the primary block should retain one declaration reference");
    };
    let parsed_reference = parse_resolved_declaration_scrap_reference(&lexed, &graph, 0, reference)
        .expect("the definition should parse as module declarations");
    let c_chunks = [ModuleSyntaxInput::new(3, c.module())];
    let primary_chunks = [ModuleSyntaxInput::new(0, &primary_module)];
    let environments = [EnvironmentModuleSyntaxInput::new(
        EnvironmentModuleRole::C,
        LogicalModuleSyntaxInput::new("C", &c_chunks),
    )];
    let catalog = [KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C")];
    let available = [EnvironmentModuleRole::C];
    let declaration_scraps = [parsed_reference];
    let checked = check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            Some(PreludeSyntaxInput::new(prelude.module())),
            &environments,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::new(&declaration_scraps, &[], &[]),
        )
        .with_known_environment_modules(&catalog)
        .with_available_environment_modules(&available),
    )
    .expect("a module-scope declaration scrap should contribute its import and function");
    let c_module = checked
        .environment_module(EnvironmentModuleRole::C)
        .expect("C should be active");
    let edge = checked
        .module_inventory()
        .module_imports()
        .edge(checked.primary_module().id(), c_module.id())
        .expect("the scrap import should retain one exact edge");
    let explicit_origin = edge
        .provenances()
        .iter()
        .find_map(|provenance| match provenance {
            CheckedModuleImportProvenance::Explicit { origin, .. } => Some(*origin),
            CheckedModuleImportProvenance::Automatic { .. } => None,
        })
        .expect("the scrap should retain explicit provenance");
    assert_eq!(explicit_origin.code_block_index(), 1);

    let c_hir = c_module.hir().expect("C HIR should exist");
    let c_item = struct_named(&checked, c_hir, "Item");
    let c_type = checked
        .struct_signature(c_item)
        .expect("C.Item should retain a signature")
        .checked_type();
    let use_function = function_named(
        checked
            .primary_module()
            .hir()
            .expect("primary HIR should exist"),
        "use",
    );

    assert_eq!(use_function.parameters()[0].checked_type(), c_type);
    assert_eq!(use_function.return_type(), c_type);
}

fn check_fixture(
    c_source: &str,
    posix_source: &str,
    primary_source: &str,
    prelude_suffix: &str,
) -> Result<CheckedProgram, SemanticProgramCheckError> {
    check_fixture_with_private_c(c_source, "", posix_source, primary_source, prelude_suffix)
}

fn check_fixture_with_private_c(
    c_source: &str,
    c_private_source: &str,
    posix_source: &str,
    primary_source: &str,
    prelude_suffix: &str,
) -> Result<CheckedProgram, SemanticProgramCheckError> {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude_text = format!("{EMBEDDED_PRELUDE_SOURCE}\n{prelude_suffix}");
    let prelude = parse_plain_module(&mut sources, EMBEDDED_PRELUDE_SOURCE_NAME, prelude_text)
        .expect("the prelude fixture should parse");
    let c = parse_plain_module(
        &mut sources,
        "qualified-c.lace",
        format!("{C_CARRIERS}{c_source}"),
    )
    .expect("the C fixture should parse");
    let c_private = parse_plain_module(&mut sources, "qualified-c-private.lace", c_private_source)
        .expect("the private C fixture should parse");
    let posix = parse_plain_module(
        &mut sources,
        "qualified-posix.lace",
        format!("{POSIX_CARRIERS}{posix_source}"),
    )
    .expect("the POSIX fixture should parse");
    let primary = parse_plain_module(&mut sources, "qualified-primary.lace", primary_source)
        .expect("the primary fixture should parse");
    let c_chunks = [ModuleSyntaxInput::new(3, c.module())];
    let c_private_chunks = [ModuleSyntaxInput::new(5, c_private.module())];
    let posix_chunks = [ModuleSyntaxInput::new(4, posix.module())];
    let primary_chunks = [ModuleSyntaxInput::new(7, primary.module())];
    let environments = [
        EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::C,
            LogicalModuleSyntaxInput::new("C", &c_chunks),
        )
        .with_private_implementation_chunks(&c_private_chunks),
        EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::POSIX,
            LogicalModuleSyntaxInput::new("POSIX", &posix_chunks),
        ),
    ];
    let catalog = [
        KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C"),
        KnownEnvironmentModule::new(EnvironmentModuleRole::POSIX, "POSIX"),
    ];
    let available = [EnvironmentModuleRole::C, EnvironmentModuleRole::POSIX];

    check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            Some(PreludeSyntaxInput::new(prelude.module())),
            &environments,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&catalog)
        .with_available_environment_modules(&available),
    )
}

fn semantic_error(error: SemanticProgramCheckError) -> SemanticError {
    match error {
        SemanticProgramCheckError::Semantic(error) => error,
        other => panic!("the fixture expected a source diagnostic, found {other}"),
    }
}

fn only_diagnostic(error: &SemanticError) -> &lace_diagnostics::Diagnostic {
    let [diagnostic] = error.diagnostics() else {
        panic!("the fixture should produce one focused diagnostic");
    };
    diagnostic
}

fn function_named<'module>(module: &'module HIRModule, name: &str) -> &'module HIRFunction {
    module
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == name => Some(function),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("expected an ordinary function named `{name}`"))
}

fn generic_named<'module>(
    module: &'module HIRModule,
    name: &str,
) -> &'module HIRGenericDeclaration {
    module
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Generic(generic) if generic.name() == name => Some(generic),
            HIRDeclaration::Generic(_) | HIRDeclaration::Function(_) => None,
        })
        .unwrap_or_else(|| panic!("expected a generic declaration named `{name}`"))
}

fn inner_function(generic: &HIRGenericDeclaration) -> &HIRFunction {
    let HIRDeclaration::Function(function) = generic.inner_declaration() else {
        panic!("the generic fixture should wrap a function");
    };
    function
}

fn generic_with_parameter_type<'module>(
    module: &'module HIRModule,
    name: &str,
    parameter_type: CheckedTypeTerm,
) -> &'module HIRGenericDeclaration {
    module
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Generic(generic) if generic.name() == name => {
                let function = inner_function(generic);
                (function.parameters().len() == 1
                    && function.parameters()[0].checked_type() == parameter_type)
                    .then_some(generic)
            }
            HIRDeclaration::Generic(_) | HIRDeclaration::Function(_) => None,
        })
        .unwrap_or_else(|| {
            panic!("expected generic `{name}` overload with parameter type {parameter_type:?}")
        })
}

fn function_with_parameter_type<'module>(
    module: &'module HIRModule,
    name: &str,
    parameter_type: CheckedTypeTerm,
) -> &'module HIRFunction {
    module
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Function(function)
                if function.name() == name
                    && function.parameters().len() == 1
                    && function.parameters()[0].checked_type() == parameter_type =>
            {
                Some(function)
            }
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| {
            panic!("expected `{name}` overload with parameter type {parameter_type:?}")
        })
}

fn returned_expression(function: &HIRFunction) -> &HIRExpression {
    let statement = function
        .body()
        .statements()
        .last()
        .expect("the fixture function should contain a return statement");
    let HIRStatement::Return(statement) = statement else {
        panic!("the fixture function should end in a return statement");
    };
    statement.expression()
}

fn returned_call(function: &HIRFunction) -> &HIRCallExpression {
    let HIRExpression::Call(call) = strip_identity_coercions(returned_expression(function)) else {
        panic!("the fixture function should return a checked direct call");
    };
    call
}

fn strip_identity_coercions(mut expression: &HIRExpression) -> &HIRExpression {
    while let HIRExpression::Coercion(coercion) = expression {
        if !matches!(coercion.witness(), TypeConvertibilityWitness::Identity(_)) {
            break;
        }
        expression = coercion.operand();
    }
    expression
}

fn struct_named(program: &CheckedProgram, module: &HIRModule, name: &str) -> StructID {
    module
        .nominal_structs()
        .iter()
        .copied()
        .find(|structure| {
            program
                .structs()
                .definition(*structure)
                .is_ok_and(|definition| definition.name() == name)
        })
        .unwrap_or_else(|| panic!("expected a nominal struct named `{name}`"))
}

fn field_named(program: &CheckedProgram, structure: StructID, name: &str) -> FieldID {
    program
        .structs()
        .field_named(structure, name)
        .expect("the nominal owner should resolve")
        .unwrap_or_else(|| panic!("expected stored field `{name}`"))
        .id()
}

fn declaration_owner(program: &CheckedProgram, declaration: DeclRef) -> ModuleID {
    program
        .declarations()
        .binding_for_reference(declaration)
        .expect("a selected HIR declaration should remain indexed")
        .module()
}

fn assert_span_text(span: Span, source: &str, expected: &str) {
    let expected_start = source
        .find(expected)
        .unwrap_or_else(|| panic!("source should contain `{expected}`"));
    assert_eq!(span.start().offset(), expected_start);
    assert_eq!(span.end().offset(), expected_start + expected.len());
}
