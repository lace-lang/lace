//! Public contracts for checking the Lace prelude through the ordinary front end.
//!
//! Prelude syntax owns ordinary source spans and semantic declarations, but it
//! occupies a scope and HIR module between the irreducible kernel and user
//! modules. Compiler-known behavior is bound to validated declaration
//! identities published atomically with that checked prelude.
//!
//! User operator expressions reach the standard wrappers through ordinary
//! overload selection. When both the `Int` and `Int32` wrappers accept the
//! operands, overload selection decides between them, and an `Int32` result
//! reaches an `Int` position through the prelude's conversion. The selection
//! contracts pin which wrapper each context selects. Where two ranking rules
//! would select the same wrapper, a user overload pair that relies on that
//! conversion pins which rule applies first.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_literate::TokenRange;
use lace_sema::KernelSyntaxInput;
use lace_sema::{
    check_modules_with_prelude_and_scraps, CheckedProgram, CheckedTypeTerm, DeclContentKind,
    DeclOrigin, DeclRef, HIRCallExpression, HIRDeclaration, HIRExpression, HIRFunction,
    HIRStatement, KernelIntrinsic, ModuleSyntaxInput, NameLookup, OperatorMetadataProviderSource,
    PrecedenceAssociativity, PrecedenceComparison, PreludeSyntaxInput, ProtocolSignature,
    SemanticError, SemanticFact, SemanticQuery, SynthesizedDeclRole, TypeConvertibilityWitness,
    EMBEDDED_PRELUDE_SOURCE,
};
use lace_source::{BytePosition, SourceID, SourceManager, Span};
use lace_syntax::{ModuleSyntax, OperatorFixity};

const PRELUDE_NAME: &str = "<lace-prelude>";
const STANDARD_PRELUDE: &str = EMBEDDED_PRELUDE_SOURCE;

#[test]
fn checked_prelude_publishes_the_validated_conversion_role_and_provenance() {
    let fixture = Fixture::new(STANDARD_PRELUDE, "func main() -> Int32 { return 0 }\n");
    let checked = fixture.check().expect("the standard prelude should check");
    let prelude = checked
        .prelude()
        .expect("prelude checking should publish one complete checked prelude");
    let role = prelude.roles().implicit_conversion();
    let protocol = protocol_signature(&checked, role.constructor());

    assert_eq!(
        checked
            .prelude_module()
            .expect("the prelude module record should be present")
            .source_chunks()[0]
            .span()
            .source_id(),
        fixture.prelude_source,
    );
    assert_eq!(
        usize::from(!checked.primary_hir_module().declarations().is_empty()),
        1,
        "user HIR remains a separate module"
    );
    assert_eq!(protocol.constructor(), role.constructor());
    assert_eq!(protocol.declaration(), role.interface());
    assert_eq!(
        checked
            .protocols()
            .constructor(role.constructor())
            .expect("the role constructor should be program-owned")
            .parameter_count(),
        2,
        "the complete interface arity includes `This`"
    );

    let [this, destination] = protocol.parameters() else {
        panic!("the conversion role should have the complete [This, Destination] telescope");
    };
    assert_eq!(this.declaration(), role.this_parameter());
    assert_eq!(destination.declaration(), role.destination_parameter());
    assert_eq!(this.declared_type(), checked.types().type_classifier());
    assert_eq!(
        destination.declared_type(),
        checked.types().type_classifier()
    );

    let [requirement] = protocol.requirements() else {
        panic!("the conversion role should contain exactly one requirement");
    };
    assert_eq!(requirement.ordinal(), 0);
    assert_eq!(
        requirement.contract().exposed_declaration(),
        role.conversion_requirement()
    );
    assert!(requirement.contract().generic_parameters().is_empty());
    assert_eq!(requirement.contract().signature().parameters().len(), 1);
    assert_eq!(
        requirement.contract().signature().parameters()[0].external_label(),
        None
    );
    assert_eq!(
        requirement.contract().signature().parameters()[0].checked_type(),
        this.type_term().expect("`This` should denote a rigid type")
    );
    assert_eq!(
        requirement.contract().signature().return_type(),
        destination
            .type_term()
            .expect("`Destination` should denote a rigid type")
    );

    assert_prelude_origin(&checked, role.interface(), fixture.prelude_source);
    assert_prelude_origin(
        &checked,
        role.destination_parameter(),
        fixture.prelude_source,
    );
    assert_prelude_origin(
        &checked,
        role.conversion_requirement(),
        fixture.prelude_source,
    );

    let this_binding = checked
        .declarations()
        .binding_for_reference(role.this_parameter())
        .expect("the role's `This` identity should resolve");
    let DeclOrigin::Synthesized(this_origin) = this_binding.origin() else {
        panic!("`This` should be synthesized rather than prelude syntax");
    };
    assert_eq!(
        this_origin.role(),
        SynthesizedDeclRole::InterfaceThisParameter
    );

    let requirement_content = checked
        .declarations()
        .content(role.conversion_requirement().content())
        .expect("the conversion requirement should retain indexed content");
    let DeclContentKind::FunctionRequirement(requirement_data) = requirement_content.kind() else {
        panic!("the conversion role should identify callable requirement content");
    };
    let [receiver] = requirement_data.parameters() else {
        panic!("the conversion requirement should have exactly one receiver");
    };
    assert_eq!(
        checked
            .declarations()
            .binding(*receiver)
            .expect("the receiver binding should resolve")
            .name()
            .text(),
        Some("this")
    );

    let main = unique_in_scope(&checked, checked.module_scope(), "main");
    let main_binding = checked.declarations().binding_for_reference(main).unwrap();
    let DeclOrigin::Source(main_syntax) = main_binding.origin() else {
        panic!("the user function should retain source provenance");
    };
    assert_eq!(
        checked
            .declarations()
            .syntax(main_syntax)
            .unwrap()
            .origin()
            .span()
            .source_id(),
        fixture.user_source
    );
}

#[test]
fn checked_prelude_publishes_exact_standard_int32_operator_roles() {
    let fixture = Fixture::new(STANDARD_PRELUDE, "");
    let checked = fixture.check().expect("the standard prelude should check");
    let roles = checked
        .prelude()
        .expect("prelude checking should publish complete roles")
        .roles()
        .standard_int32_operators();
    let closure = checked
        .provider_visibility_context(
            checked
                .prelude_module()
                .expect("the fixture supplies a prelude module")
                .declaration_scope(),
        )
        .expect("the prelude scope owns one provider closure")
        .module_closure();
    let metadata = checked.operator_metadata();

    for (name, identity, associativity) in [
        (
            "MultiplicationPrecedence",
            roles.multiplication_precedence(),
            PrecedenceAssociativity::Left,
        ),
        (
            "AdditionPrecedence",
            roles.addition_precedence(),
            PrecedenceAssociativity::Left,
        ),
        (
            "ComparisonPrecedence",
            roles.comparison_precedence(),
            PrecedenceAssociativity::None,
        ),
    ] {
        assert_eq!(
            metadata.precedence_group_named(closure, name).unwrap(),
            Some(identity),
            "the public role should retain the exact named group identity"
        );
        assert_eq!(
            metadata.precedence_group(identity).unwrap().associativity(),
            associativity
        );
        assert_embedded_prelude_providers(
            &checked,
            metadata.precedence_group_providers(identity).unwrap(),
        );
    }
    assert_eq!(
        metadata
            .compare_precedence(
                closure,
                roles.multiplication_precedence(),
                roles.addition_precedence(),
            )
            .unwrap(),
        PrecedenceComparison::Higher
    );
    assert_eq!(
        metadata
            .compare_precedence(
                closure,
                roles.addition_precedence(),
                roles.comparison_precedence(),
            )
            .unwrap(),
        PrecedenceComparison::Higher
    );

    for (spelling, role, precedence, intrinsic) in [
        (
            "+",
            roles.addition(),
            roles.addition_precedence(),
            KernelIntrinsic::CheckedAddInt32,
        ),
        (
            "-",
            roles.subtraction(),
            roles.addition_precedence(),
            KernelIntrinsic::CheckedSubtractInt32,
        ),
        (
            "*",
            roles.multiplication(),
            roles.multiplication_precedence(),
            KernelIntrinsic::CheckedMultiplyInt32,
        ),
        (
            "/",
            roles.division(),
            roles.multiplication_precedence(),
            KernelIntrinsic::CheckedDivideInt32,
        ),
        (
            "%",
            roles.remainder(),
            roles.multiplication_precedence(),
            KernelIntrinsic::CheckedRemainderInt32,
        ),
        (
            "<",
            roles.less_than(),
            roles.comparison_precedence(),
            KernelIntrinsic::SignedLessThanInt32,
        ),
    ] {
        assert_eq!(
            metadata
                .operator_declared(closure, OperatorFixity::Infix, spelling)
                .unwrap(),
            Some(role.operator())
        );
        assert_eq!(
            metadata
                .operator(role.operator())
                .unwrap()
                .precedence_group(),
            Some(precedence)
        );
        assert_eq!(
            metadata.operator_for_callable(role.function()).unwrap(),
            Some(role.operator())
        );
        assert_prelude_origin(&checked, role.function(), fixture.prelude_source);
        assert_embedded_prelude_providers(
            &checked,
            metadata.operator_providers(role.operator()).unwrap(),
        );
        assert_exact_kernel_wrapper(
            &checked,
            checked_function(&checked, role.function()),
            intrinsic,
        );
    }
}

#[test]
fn checked_prelude_publishes_the_exact_standard_int_operator_roles() {
    let fixture = Fixture::new(STANDARD_PRELUDE, "");
    let checked = fixture.check().expect("the standard prelude should check");
    let compiler_roles = checked
        .prelude()
        .expect("prelude checking should publish complete roles")
        .roles();
    let int32_roles = compiler_roles.standard_int32_operators();
    let int_roles = compiler_roles.standard_int_operators();
    let closure = checked
        .provider_visibility_context(
            checked
                .prelude_module()
                .expect("the fixture supplies a prelude module")
                .declaration_scope(),
        )
        .expect("the prelude scope owns one provider closure")
        .module_closure();
    let metadata = checked.operator_metadata();

    for (spelling, int_role, int32_role, precedence, intrinsic) in [
        (
            "+",
            int_roles.addition(),
            int32_roles.addition(),
            int32_roles.addition_precedence(),
            KernelIntrinsic::CheckedAddInt,
        ),
        (
            "-",
            int_roles.subtraction(),
            int32_roles.subtraction(),
            int32_roles.addition_precedence(),
            KernelIntrinsic::CheckedSubtractInt,
        ),
        (
            "*",
            int_roles.multiplication(),
            int32_roles.multiplication(),
            int32_roles.multiplication_precedence(),
            KernelIntrinsic::CheckedMultiplyInt,
        ),
        (
            "<",
            int_roles.less_than(),
            int32_roles.less_than(),
            int32_roles.comparison_precedence(),
            KernelIntrinsic::SignedLessThanInt,
        ),
    ] {
        assert_eq!(
            int_role.operator(),
            int32_role.operator(),
            "Int and Int32 overloads share authenticated operator metadata",
        );
        assert_eq!(
            metadata
                .operator(int_role.operator())
                .expect("the role's operator belongs to this program")
                .precedence_group(),
            Some(precedence),
        );
        assert_eq!(
            metadata
                .operator_declared(closure, OperatorFixity::Infix, spelling)
                .unwrap(),
            Some(int_role.operator()),
        );
        assert_eq!(
            metadata.operator_for_callable(int_role.function()).unwrap(),
            Some(int_role.operator()),
        );
        assert_prelude_origin(&checked, int_role.function(), fixture.prelude_source);
        assert_exact_kernel_wrapper(
            &checked,
            checked_function(&checked, int_role.function()),
            intrinsic,
        );
    }
}

#[test]
fn runtime_standard_operators_select_the_exact_prelude_role_functions() {
    let fixture = Fixture::new(
        STANDARD_PRELUDE,
        "func add(left: Int32, right: Int32) -> Int32 { return left + right }\n\
         func subtract(left: Int32, right: Int32) -> Int32 { return left - right }\n\
         func multiply(left: Int32, right: Int32) -> Int32 { return left * right }\n\
         func divide(left: Int32, right: Int32) -> Int32 { return left / right }\n\
         func remainder(left: Int32, right: Int32) -> Int32 { return left % right }\n\
         func less_than(left: Int32, right: Int32) -> Bool { return left < right }\n",
    );
    let checked = fixture
        .check()
        .expect("ordinary runtime source should select every standard operator");
    let roles = checked
        .prelude()
        .expect("standard checking should publish prelude roles")
        .roles()
        .standard_int32_operators();

    for (function_name, role) in [
        ("add", roles.addition()),
        ("subtract", roles.subtraction()),
        ("multiply", roles.multiplication()),
        ("divide", roles.division()),
        ("remainder", roles.remainder()),
        ("less_than", roles.less_than()),
    ] {
        let call = returned_call(user_function_named(&checked, function_name));
        assert_eq!(call.callee(), role.function());
        assert_eq!(
            call.call_site().operator_declaration(),
            Some(role.operator())
        );
    }
}

#[test]
fn runtime_int_operators_select_only_their_exact_int_prelude_wrappers() {
    let fixture = Fixture::new(
        STANDARD_PRELUDE,
        "func add_int(left: Int, right: Int) -> Int { return left + right }\n\
         func subtract_int(left: Int, right: Int) -> Int { return left - right }\n\
         func multiply_int(left: Int, right: Int) -> Int { return left * right }\n\
         func less_than_int(left: Int, right: Int) -> Bool { return left < right }\n",
    );
    let checked = fixture
        .check()
        .expect("ordinary Int operators should select the standard wrappers");
    let roles = checked
        .prelude()
        .expect("standard checking should publish prelude roles")
        .roles()
        .standard_int_operators();

    for (function_name, role) in [
        ("add_int", roles.addition()),
        ("subtract_int", roles.subtraction()),
        ("multiply_int", roles.multiplication()),
        ("less_than_int", roles.less_than()),
    ] {
        let call = returned_call(user_function_named(&checked, function_name));
        assert_eq!(call.callee(), role.function());
        assert_eq!(
            call.call_site().operator_declaration(),
            Some(role.operator()),
        );
    }
}

#[test]
fn literal_products_default_to_int_unless_int32_is_expected_or_supplied() {
    let fixture = Fixture::new(
        STANDARD_PRELUDE,
        "func take_int32(value: Int32) -> Int32 { return value }\n\
         func take_int(value: Int) -> Int { return value }\n\
         func unannotated() -> Int {\n\
             let product = 3 * 4\n\
             return product\n\
         }\n\
         func annotated() -> Int32 {\n\
             let product: Int32 = 3 * 4\n\
             return product\n\
         }\n\
         func returned() -> Int32 { return 3 * 4 }\n\
         func int32_argument() -> Int32 { return take_int32(3 * 4) }\n\
         func nested() -> Int32 { return (2 * 3) * 4 }\n\
         func int_argument() -> Int { return take_int(3 * 4) }\n\
         func int32_operand(three: Int32) -> Int { return take_int(three * 4) }\n",
    );
    let checked = fixture
        .check()
        .expect("every literal-product context should select one standard wrapper");
    let roles = checked
        .prelude()
        .expect("standard checking should publish prelude roles")
        .roles();
    let int_product = roles.standard_int_operators().multiplication().function();
    let int32_product = roles.standard_int32_operators().multiplication().function();

    // With no expected type and no typed operand, both products apply equally
    // to these Int32-representable literal operands, and the integer-literal
    // default selects Int.
    let unannotated = bound_call(user_function_named(&checked, "unannotated"));
    assert_eq!(unannotated.callee(), int_product);
    assert_eq!(unannotated.checked_type(), checked.types().int());

    // In `take_int(3 * 4)`, the literal operands also leave the products tied
    // on argument evidence, so the expected Int result decides next: it prefers
    // the Int product's identity result over the Int32 product's widening
    // before the literal default is consulted. Because the default would also
    // select Int here, the ranking-order test
    // `expected_result_evidence_precedes_the_integer_literal_default` pins that
    // order with overloads on which the two rules disagree.
    let int_argument = returned_call(user_function_named(&checked, "int_argument"));
    assert_eq!(first_argument_call(int_argument).callee(), int_product);

    // An expected Int32 result excludes the Int product, including for a
    // product nested inside another contextual product.
    let annotated = bound_call(user_function_named(&checked, "annotated"));
    assert_eq!(annotated.callee(), int32_product);
    let returned = returned_call(user_function_named(&checked, "returned"));
    assert_eq!(returned.callee(), int32_product);
    let int32_argument = returned_call(user_function_named(&checked, "int32_argument"));
    assert_eq!(first_argument_call(int32_argument).callee(), int32_product);
    let nested = returned_call(user_function_named(&checked, "nested"));
    assert_eq!(nested.callee(), int32_product);
    assert_eq!(first_argument_call(nested).callee(), int32_product);

    // In `take_int(three * 4)`, the products tie on the literal, but the Int32
    // product accepts the Int32 operand by identity and the Int product only
    // through a conversion. Argument evidence therefore selects the Int32
    // product even though Int is expected, so its result is widened only after
    // it has been checked.
    let int32_operand = returned_call(user_function_named(&checked, "int32_operand"));
    let [argument] = int32_operand.arguments() else {
        panic!("the Int consumer should receive one argument");
    };
    let HIRExpression::Coercion(widening) = strip_identity_coercions(argument.value()) else {
        panic!("the Int32 product should reach the Int parameter through a conversion");
    };
    let TypeConvertibilityWitness::UserDefined(witness) = widening.witness() else {
        panic!("the Int32 product should be widened by the standard conversion");
    };
    assert_eq!(witness.source_type(), checked.types().int32());
    assert_eq!(witness.destination_type(), checked.types().int());
    let HIRExpression::Call(product) = strip_identity_coercions(widening.operand()) else {
        panic!("the widened operand should be the ordinary product call");
    };
    assert_eq!(product.callee(), int32_product);
}

#[test]
fn expected_result_evidence_precedes_the_integer_literal_default() {
    // The matrix above cannot show which ranking rule decides when literal
    // operands leave the products tied on argument evidence in an Int
    // position. In `take_int(3 * 4)`, the expected-result rule and the
    // integer-literal default would both select Int multiplication. In
    // `take_int(three * 4)`, argument evidence selects Int32 multiplication
    // before either rule applies. On the `choose` overloads below, the two
    // rules disagree. The literal argument materializes equally well as Int32
    // or as Int, so the overloads tie on argument evidence. An expected Int
    // result then favors `choose(value: Int32)`, whose result needs no
    // conversion, over `choose(value: Int)`, whose Int32 result needs the
    // prelude's conversion. The integer-literal default favors
    // `choose(value: Int)`.
    for declarations in [
        "func choose(value: Int32) -> Int { return 1 }\n\
         func choose(value: Int) -> Int32 { return 2 }\n",
        "func choose(value: Int) -> Int32 { return 2 }\n\
         func choose(value: Int32) -> Int { return 1 }\n",
    ] {
        let fixture = Fixture::new(
            STANDARD_PRELUDE,
            &format!(
                "{declarations}\
                 func expected_int() -> Int {{ return choose(7) }}\n\
                 func context_free() -> Int {{\n\
                     let selected = choose(7)\n\
                     return selected\n\
                 }}\n"
            ),
        );
        let checked = fixture
            .check()
            .expect("each call should select one overload in either declaration order");
        let int32_parameter =
            user_overload_with_parameter_type(&checked, "choose", checked.types().int32());
        let int_parameter =
            user_overload_with_parameter_type(&checked, "choose", checked.types().int());

        // A default-first ranking would select `choose(value: Int)` here and
        // widen its Int32 result. The call is therefore read beneath the
        // result conversion, whatever its witness, so that a wrong winner fails
        // on its callee.
        let expected_int = user_function_named(&checked, "expected_int");
        let [HIRStatement::Return(return_statement)] = expected_int.body().statements() else {
            panic!("the expected-result fixture should contain one return");
        };
        let HIRExpression::Coercion(result) = return_statement.expression() else {
            panic!("the selected call's result should retain its conversion evidence");
        };
        let HIRExpression::Call(call) = result.operand() else {
            panic!("the result conversion should wrap the selected call");
        };
        assert_eq!(
            call.callee(),
            int32_parameter.declaration(),
            "the expected Int result must decide before the integer-literal default",
        );
        assert!(
            matches!(result.witness(), TypeConvertibilityWitness::Identity(_)),
            "the selected overload's Int result should need no conversion",
        );

        // Either overload's result can initialize the unannotated binding and
        // then reach the Int return, so a wrong winner would still type-check
        // and fail only on its callee.
        let context_free = bound_call(user_function_named(&checked, "context_free"));
        assert_eq!(
            context_free.callee(),
            int_parameter.declaration(),
            "with no expected result, the integer-literal default must decide",
        );
    }
}

#[test]
fn user_modules_inherit_prelude_names_but_cannot_replace_compiler_roles() {
    let visible = Fixture::new(
        STANDARD_PRELUDE,
        "func retain<Source: ImplicitlyConvertibleTo<Int32>>(value: Source) -> Source {\n\
             return value\n\
         }\n",
    );
    visible
        .check()
        .expect("a user generic constraint should resolve the prelude interface");

    let shadowed = Fixture::new(
        STANDARD_PRELUDE,
        "interface ImplicitlyConvertibleTo<Shadow: Type> {}\n",
    );
    let checked = shadowed
        .check()
        .expect("a nearer user declaration may shadow the prelude spelling");
    let role = checked
        .prelude()
        .expect("the checked prelude should be published")
        .roles()
        .implicit_conversion();
    let prelude_lookup = unique_in_scope(
        &checked,
        checked.declarations().prelude_scope(),
        "ImplicitlyConvertibleTo",
    );
    let user_lookup = unique_in_scope(&checked, checked.module_scope(), "ImplicitlyConvertibleTo");

    assert_eq!(role.interface(), prelude_lookup);
    assert_ne!(role.interface(), user_lookup);
    assert_prelude_origin(&checked, role.interface(), shadowed.prelude_source);
    assert!(matches!(
        checked
            .declarations()
            .binding_for_reference(user_lookup)
            .expect("the user shadow should resolve")
            .origin(),
        DeclOrigin::Source(_)
    ));
}

#[test]
fn prelude_cannot_see_user_declarations_and_reports_its_virtual_source() {
    let prelude = format!(
        "{STANDARD_PRELUDE}func cannot_see_user(value: UserOnly) -> Int32 {{ return 0 }}\n"
    );
    let fixture = Fixture::new(&prelude, "interface UserOnly {}\n");
    let error = fixture
        .check()
        .expect_err("the prelude scope must not inherit declarations from a user module");
    let [diagnostic] = error.diagnostics() else {
        panic!("the inaccessible type should produce one focused diagnostic");
    };

    assert_eq!(diagnostic.message(), "unknown type `UserOnly`");
    assert_eq!(
        diagnostic.primary().span(),
        occurrence_span(fixture.prelude_source, &prelude, "UserOnly")
    );
    assert_eq!(
        fixture
            .sources
            .source(diagnostic.primary().span().source_id())
            .expect("the diagnostic source should remain registered")
            .name(),
        PRELUDE_NAME
    );
}

#[test]
fn malformed_conversion_role_reports_a_stable_prelude_diagnostic() {
    let prelude = "interface ImplicitlyConvertibleTo<Destination: Type>\n\
                   {\n\
                       func convert_implicitly(this) -> This\n\
                   }\n";
    let fixture = Fixture::new(prelude, "");
    let error = fixture
        .check()
        .expect_err("the compiler role requires a Destination result");
    let [diagnostic] = error.diagnostics() else {
        panic!("one malformed role should produce one focused diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "invalid prelude role `ImplicitlyConvertibleTo`"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "conversion requirement must return `Destination`"
    );
    assert_eq!(
        diagnostic.primary().span(),
        occurrence_span(fixture.prelude_source, prelude, "This")
    );
}

#[test]
fn labeled_conversion_receivers_do_not_redefine_the_compiler_known_role() {
    assert_eq!(
        STANDARD_PRELUDE
            .matches("func convert_implicitly(this)")
            .count(),
        2,
        "the standard requirement and implementation must share the unlabeled contract"
    );
    let malformed = STANDARD_PRELUDE.replace(
        "func convert_implicitly(this)",
        "func convert_implicitly(using this)",
    );
    assert_ne!(
        malformed, STANDARD_PRELUDE,
        "the fixture must label the requirement and its implementation"
    );

    assert_invalid_role(
        &malformed,
        "",
        "ImplicitlyConvertibleTo",
        "conversion requirement receiver must be unlabeled",
    );
}

#[test]
fn malformed_standard_operator_metadata_is_rejected_before_roles_are_published() {
    for (old, new, role, detail) in [
        (
            "precedence AdditionPrecedence\n{\n    higher_than: ComparisonPrecedence\n    associativity: left\n}",
            "precedence AdditionPrecedence\n{\n    higher_than: ComparisonPrecedence\n    associativity: none\n}",
            "AdditionPrecedence",
            "standard precedence group has the wrong associativity",
        ),
        (
            "infix operator + : AdditionPrecedence",
            "infix operator + : ComparisonPrecedence",
            "Int32.+",
            "standard operator is attached to the wrong precedence group",
        ),
    ] {
        let malformed = STANDARD_PRELUDE.replacen(old, new, 1);
        assert_ne!(malformed, STANDARD_PRELUDE, "fixture mutation must apply");
        assert_invalid_role(&malformed, "", role, detail);
    }
}

#[test]
fn malformed_standard_operator_signature_and_kernel_meaning_are_rejected() {
    for (old, new, detail) in [
        (
            "infix func +(left: Int32, right: Int32) -> Int32",
            "infix func +(left: Int32, right: Int32) -> Bool",
            "prelude must define exactly one nongeneric wrapper with the standard signature",
        ),
        (
            "return __lace_checked_add_int32(left, right)",
            "return __lace_checked_subtract_int32(left, right)",
            "standard wrapper must return the corresponding kernel call with its parameters in order",
        ),
        (
            "return __lace_checked_add_int32(left, right)",
            "return __lace_checked_add_int32(right, left)",
            "standard wrapper must return the corresponding kernel call with its parameters in order",
        ),
    ] {
        let malformed = STANDARD_PRELUDE.replacen(old, new, 1);
        assert_ne!(malformed, STANDARD_PRELUDE, "fixture mutation must apply");
        assert_invalid_role(&malformed, "", "Int32.+", detail);
    }
}

#[test]
fn a_same_spelled_prelude_function_cannot_satisfy_kernel_wrapper_validation() {
    let ordinary_impostor =
        "func __lace_checked_add_int32(shadow left: Int32, right: Int32) -> Int32 { return left }\n";
    let malformed = format!("{ordinary_impostor}{STANDARD_PRELUDE}").replacen(
        "return __lace_checked_add_int32(left, right)",
        "return __lace_checked_add_int32(shadow: left, right)",
        1,
    );
    assert_ne!(
        malformed,
        format!("{ordinary_impostor}{STANDARD_PRELUDE}"),
        "the wrapper call must select the ordinary labeled overload",
    );

    assert_invalid_role(
        &malformed,
        "",
        "Int32.+",
        "standard wrapper must return the corresponding kernel call with its parameters in order",
    );
}

#[test]
fn standard_precedence_identity_cannot_be_supplied_by_user_source() {
    let malformed = STANDARD_PRELUDE.replacen(
        "precedence AdditionPrecedence\n{",
        "precedence RenamedAdditionPrecedence\n{",
        1,
    );
    let user = "precedence AdditionPrecedence {\n\
                    higher_than: ComparisonPrecedence\n\
                    associativity: left\n\
                }\n";

    let fixture = Fixture::new(&malformed, user);
    let error = fixture
        .check()
        .expect_err("user metadata must not satisfy a prelude-owned reference");
    assert!(
        error.diagnostics().iter().all(|diagnostic| {
            diagnostic.message() == "unknown precedence group `AdditionPrecedence`"
                && diagnostic.primary().span().source_id() == fixture.prelude_source
        }),
        "prelude metadata resolves only through the prelude's base closure",
    );
}

#[test]
fn checked_prelude_roles_are_owned_by_their_checked_program() {
    let fixture = Fixture::new(STANDARD_PRELUDE, "");
    let first = fixture.check().expect("the first program should check");
    let second = fixture.check().expect("the second program should check");
    let first_role = first.prelude().unwrap().roles().implicit_conversion();
    let second_role = second.prelude().unwrap().roles().implicit_conversion();
    let first_operators = first.prelude().unwrap().roles().standard_int32_operators();
    let second_operators = second.prelude().unwrap().roles().standard_int32_operators();

    assert_ne!(first_role.interface(), second_role.interface());
    assert_ne!(first_role.constructor(), second_role.constructor());
    assert_ne!(
        first_operators.addition_precedence(),
        second_operators.addition_precedence()
    );
    assert_ne!(
        first_operators.addition().operator(),
        second_operators.addition().operator()
    );
    assert_ne!(
        first_operators.addition().function(),
        second_operators.addition().function()
    );
    assert!(first
        .declarations()
        .binding_for_reference(second_role.interface())
        .is_none());
    assert!(first
        .protocols()
        .constructor(second_role.constructor())
        .is_none());
    assert!(first
        .declarations()
        .binding_for_reference(second_operators.addition().function())
        .is_none());
    assert!(first
        .operator_metadata()
        .operator(second_operators.addition().operator())
        .is_err());
}

struct Fixture {
    sources: SourceManager,
    kernel: lace_frontend_test_support::ParsedPlainModule,
    prelude_source: SourceID,
    user_source: SourceID,
    prelude: ModuleSyntax,
    user: ModuleSyntax,
}

impl Fixture {
    fn new(prelude_text: &str, user_text: &str) -> Self {
        let mut sources = SourceManager::new();
        let kernel = parse_standard_kernel(&mut sources);
        let prelude_source = sources.add_source(PRELUDE_NAME, prelude_text);
        let user_source = sources.add_source("user.lace", user_text);
        let prelude = parse_module(&sources, prelude_source);
        let user = parse_module(&sources, user_source);

        Self {
            sources,
            kernel,
            prelude_source,
            user_source,
            prelude,
            user,
        }
    }

    fn check(&self) -> Result<CheckedProgram, SemanticError> {
        check_modules_with_prelude_and_scraps(
            KernelSyntaxInput::new(self.kernel.module()),
            PreludeSyntaxInput::new(&self.prelude),
            &[ModuleSyntaxInput::new(0, &self.user)],
            &[],
            &[],
        )
    }
}

fn parse_module(sources: &SourceManager, source_id: SourceID) -> ModuleSyntax {
    let source = sources
        .source(source_id)
        .expect("fixture source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the fixture should form one source span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("fixture should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("fixture should parse")
}

fn protocol_signature(
    checked: &CheckedProgram,
    constructor: lace_sema::ProtocolConstructorID,
) -> &ProtocolSignature {
    let record = checked
        .semantic_database()
        .record(SemanticQuery::ProtocolSignature(constructor))
        .expect("the role interface should retain a protocol-signature fact");
    let SemanticFact::ProtocolSignature(signature) = record.fact() else {
        panic!("the protocol query should contain the matching semantic fact");
    };

    signature
}

fn checked_function(checked: &CheckedProgram, declaration: DeclRef) -> &HIRFunction {
    let record = checked
        .semantic_database()
        .record(SemanticQuery::CheckedFunction(declaration.content()))
        .expect("a published standard wrapper should retain its checked-function fact");
    let SemanticFact::CheckedFunction(Some(function)) = record.fact() else {
        panic!("the standard wrapper query should contain checked HIR");
    };

    function
}

fn user_function_named<'program>(
    checked: &'program CheckedProgram,
    name: &str,
) -> &'program HIRFunction {
    checked
        .primary_hir_module()
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == name => Some(function),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("expected one user function named `{name}`"))
}

/// Returns the user overload of `name` whose single parameter has
/// `parameter_type`.
fn user_overload_with_parameter_type<'program>(
    checked: &'program CheckedProgram,
    name: &str,
    parameter_type: CheckedTypeTerm,
) -> &'program HIRFunction {
    checked
        .primary_hir_module()
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Function(function)
                if function.name() == name
                    && matches!(
                        function.parameters(),
                        [parameter] if parameter.checked_type() == parameter_type
                    ) =>
            {
                Some(function)
            }
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| {
            panic!("expected one user `{name}` overload with the requested parameter type")
        })
}

fn returned_call(function: &HIRFunction) -> &HIRCallExpression {
    let [HIRStatement::Return(return_statement)] = function.body().statements() else {
        panic!("the operator fixture should contain one return")
    };
    let HIRExpression::Call(call) = strip_identity_coercions(return_statement.expression()) else {
        panic!("the operator fixture should return one ordinary call")
    };

    call
}

fn bound_call(function: &HIRFunction) -> &HIRCallExpression {
    let [HIRStatement::Binding(binding), HIRStatement::Return(_)] = function.body().statements()
    else {
        panic!("the binding fixture should bind one value and then return")
    };
    let HIRExpression::Call(call) = strip_identity_coercions(binding.initializer()) else {
        panic!("the binding fixture should initialize from one ordinary call")
    };

    call
}

fn first_argument_call(call: &HIRCallExpression) -> &HIRCallExpression {
    let Some(argument) = call.arguments().first() else {
        panic!("the call fixture should supply at least one argument")
    };
    let HIRExpression::Call(argument_call) = strip_identity_coercions(argument.value()) else {
        panic!("the first argument should be one ordinary call")
    };

    argument_call
}

fn assert_exact_kernel_wrapper(
    checked: &CheckedProgram,
    function: &HIRFunction,
    expected_intrinsic: KernelIntrinsic,
) {
    let [left, right] = function.parameters() else {
        panic!("a standard binary wrapper should expose two parameters");
    };
    let [HIRStatement::Return(return_statement)] = function.body().statements() else {
        panic!("a standard wrapper should contain one explicit return");
    };
    let HIRExpression::Call(call) = strip_identity_coercions(return_statement.expression()) else {
        panic!("a standard wrapper should return one direct call");
    };
    let content = checked
        .declarations()
        .content(call.callee().content())
        .expect("the kernel callee should resolve");
    let DeclContentKind::KernelIntrinsic(intrinsic) = content.kind() else {
        panic!("a standard wrapper should call kernel-intrinsic content");
    };

    assert_eq!(
        call.callee(),
        checked
            .kernel()
            .intrinsic_declarations()
            .declaration(expected_intrinsic),
        "a standard wrapper must call the trusted declaration, not a same-spelled callable",
    );
    assert_eq!(intrinsic.intrinsic(), expected_intrinsic);
    assert!(call.evidence_arguments().is_empty());
    let [left_argument, right_argument] = call.arguments() else {
        panic!("a binary kernel call should retain two arguments");
    };
    for (argument, parameter) in [(left_argument, left), (right_argument, right)] {
        let HIRExpression::ParameterReference(reference) =
            strip_identity_coercions(argument.value())
        else {
            panic!("each kernel operand should directly reference its wrapper parameter");
        };
        assert_eq!(reference.declaration(), parameter.declaration());
    }
}

fn strip_identity_coercions(mut expression: &HIRExpression) -> &HIRExpression {
    while let HIRExpression::Coercion(coercion) = expression {
        let TypeConvertibilityWitness::Identity(_) = coercion.witness() else {
            break;
        };
        expression = coercion.operand();
    }
    expression
}

fn assert_embedded_prelude_providers(
    checked: &CheckedProgram,
    providers: &[lace_sema::OperatorMetadataProviderID],
) {
    let [provider] = providers else {
        panic!("a standard role should have exactly one metadata provider");
    };
    assert!(matches!(
        checked
            .operator_metadata()
            .provider(*provider)
            .expect("a standard provider should resolve")
            .source(),
        OperatorMetadataProviderSource::EmbeddedPrelude { .. }
    ));
}

fn assert_invalid_role(prelude: &str, user: &str, role: &str, detail: &str) {
    let fixture = Fixture::new(prelude, user);
    let error = fixture
        .check()
        .expect_err("a malformed compiler-known prelude role must reject checking");
    let diagnostic = error
        .diagnostics()
        .iter()
        .find(|diagnostic| diagnostic.message() == format!("invalid prelude role `{role}`"))
        .unwrap_or_else(|| {
            panic!(
                "expected invalid `{role}` role diagnostic, got {:?}",
                error
                    .diagnostics()
                    .iter()
                    .map(|diagnostic| diagnostic.message())
                    .collect::<Vec<_>>()
            )
        });
    assert_eq!(diagnostic.primary().message(), detail);
}

fn unique_in_scope(checked: &CheckedProgram, scope: lace_sema::ScopeID, name: &str) -> DeclRef {
    let NameLookup::Unique(candidate) = checked.declarations().lookup(scope, name) else {
        panic!("`{name}` should resolve uniquely in the requested scope");
    };

    candidate.declaration()
}

fn assert_prelude_origin(checked: &CheckedProgram, declaration: DeclRef, source_id: SourceID) {
    let binding = checked
        .declarations()
        .binding_for_reference(declaration)
        .expect("the role identity should resolve to a declaration binding");
    let DeclOrigin::Prelude(syntax_id) = binding.origin() else {
        panic!("the role declaration should retain prelude provenance");
    };

    assert_eq!(
        checked
            .declarations()
            .syntax(syntax_id)
            .expect("prelude provenance should resolve to indexed syntax")
            .origin()
            .span()
            .source_id(),
        source_id
    );
}

fn occurrence_span(source_id: SourceID, text: &str, needle: &str) -> Span {
    let start = text
        .rfind(needle)
        .unwrap_or_else(|| panic!("fixture should contain `{needle}`"));
    Span::new(
        source_id,
        BytePosition::new(start),
        BytePosition::new(start + needle.len()),
    )
    .expect("an occurrence should form a valid span")
}
