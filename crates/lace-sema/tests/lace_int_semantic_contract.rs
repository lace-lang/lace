//! Black-box contracts for target-selected Lace `Int` semantics.
//!
//! `Int` is a source-authenticated Core primitive whose physical width belongs
//! to the selected Lace target layout. Integer syntax remains contextual until
//! an ordinary expected type or a generic telescope slot fixes its meaning.
//! These tests protect that join: signed source values use the full asymmetric
//! range, explicit call and nominal arguments materialize only after their slot
//! is known, `Int` never borrows `Int32` identity, and rigid value arguments
//! remain symbolic when forwarded through a nominal application.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_literate::TokenRange;
use lace_sema::{
    check_modules_with_prelude_and_scraps, CheckedProgram, CompileTimeNormalForm, HIRDeclaration,
    HIRExpression, HIRFunction, HIRGenericDeclaration, HIRStatement, KernelSyntaxInput,
    ModuleSyntaxInput, NeutralCompileTimeTerm, PreludeSyntaxInput, TypeConvertibilityWitness,
    TypeData, EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn ordinary_int_literals_obey_the_selected_signed_64_bit_range() {
    let checked = check(
        "func minimum() -> Int { return -9_223_372_036_854_775_808 }\n\
         func maximum() -> Int { return 9_223_372_036_854_775_807 }\n\
         func minimum32() -> Int32 { return -2_147_483_648 }\n\
         func negative_zero() -> Int { return -0 }\n",
    );

    assert_returned_integer(
        function_named(&checked, "minimum"),
        "-9_223_372_036_854_775_808",
        i128::from(i64::MIN),
        checked.types().int(),
    );
    assert_returned_integer(
        function_named(&checked, "maximum"),
        "9_223_372_036_854_775_807",
        i128::from(i64::MAX),
        checked.types().int(),
    );
    assert_returned_integer(
        function_named(&checked, "minimum32"),
        "-2_147_483_648",
        i128::from(i32::MIN),
        checked.types().int32(),
    );
    assert_returned_integer(
        function_named(&checked, "negative_zero"),
        "-0",
        0,
        checked.types().int(),
    );
}

#[test]
fn explicit_call_arguments_materialize_against_each_exact_telescope_slot() {
    for declarations in [
        "func value<N: Int>() -> Int { return N }\n\
         func value<N: Int32>() -> Int32 { return N }\n",
        "func value<N: Int32>() -> Int32 { return N }\n\
         func value<N: Int>() -> Int { return N }\n",
    ] {
        let checked = check(&format!(
            "{declarations}\
             func selected_int() -> Int {{ return value<-9_223_372_036_854_775_808>() }}\n\
             func selected_int32() -> Int32 {{ return value<-2_147_483_648>() }}\n",
        ));
        let int_generic = generic_with_parameter_type(&checked, "value", checked.types().int());
        let int32_generic = generic_with_parameter_type(&checked, "value", checked.types().int32());
        let int_call = returned_call(function_named(&checked, "selected_int"));
        let int32_call = returned_call(function_named(&checked, "selected_int32"));
        let int_value = only_concrete_argument(&checked, int_call);
        let int32_value = only_concrete_argument(&checked, int32_call);

        assert_eq!(
            int_call.callee().content(),
            inner_function(int_generic).declaration_content(),
        );
        assert_eq!(int_call.checked_type(), checked.types().int());
        assert_eq!(
            int_value.as_signed_integer(),
            Some((checked.types().int().type_id(), 64, i128::from(i64::MIN))),
        );

        assert_eq!(
            int32_call.callee().content(),
            inner_function(int32_generic).declaration_content(),
        );
        assert_eq!(int32_call.checked_type(), checked.types().int32());
        assert_eq!(
            int32_value.as_signed_integer(),
            Some((checked.types().int32().type_id(), 32, i128::from(i32::MIN))),
        );

        assert_eq!(
            checked.declarations().substitution_environment_count(),
            4,
            "only the empty frame, prelude conversion specialization, and the two selected call frames should be published",
        );
    }
}

#[test]
fn dependent_telescope_slots_contextualize_after_earlier_type_arguments() {
    let checked = check(
        "func value<T: Type, N: T>() -> T { return N }\n\
         func selected_int() -> Int { return value<Int, -1>() }\n\
         func selected_int32() -> Int32 { return value<Int32, -1>() }\n",
    );

    for (function_name, expected_type, expected_width) in [
        ("selected_int", checked.types().int(), 64),
        ("selected_int32", checked.types().int32(), 32),
    ] {
        let call = returned_call(function_named(&checked, function_name));
        let frame = checked
            .declarations()
            .substitution_environment(call.callee().substitutions())
            .expect("the dependent generic call should retain its argument frame");
        let [CompileTimeNormalForm::Concrete(type_argument), CompileTimeNormalForm::Concrete(value_argument)] =
            frame.arguments()
        else {
            panic!("the dependent telescope should normalize both arguments");
        };

        assert_eq!(type_argument.as_type_value(), Some(expected_type.type_id()));
        assert_eq!(
            value_argument.as_signed_integer(),
            Some((expected_type.type_id(), expected_width, -1)),
        );
        assert_eq!(call.checked_type(), expected_type);
    }

    let source = "func value<T: Type, N: T>() -> T { return N }\n\
         func invalid() -> Bool { return value<Bool, -1>() }\n";
    let error = check_result(source).expect_err("Bool cannot contextualize an integer argument");
    let [diagnostic] = error.diagnostics() else {
        panic!("the wrong-kind dependent argument should produce one diagnostic");
    };
    let marked_start = source
        .rfind("-1")
        .expect("the fixture should contain its marked integer");

    assert_eq!(
        diagnostic.message(),
        "integer generic argument 2 to `value` requires an `Int` or `Int32` parameter",
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this integer cannot satisfy the candidate's parameter type",
    );
    assert_eq!(diagnostic.primary().span().start().offset(), marked_start);
    assert_eq!(diagnostic.primary().span().len(), 2);
}

#[test]
fn nominal_value_arguments_support_concrete_values_and_rigid_forwarding() {
    let checked = check(
        "struct Cell<N: Int> { let marker: Unit }\n\
         enum Tag<N: Int> { case only }\n\
         func concrete_cell(value: Cell<-1>) -> Unit { return }\n\
         func concrete_tag(value: Tag<4>) -> Unit { return }\n\
         func forward<N: Int>(value: Cell<N>) -> Cell<N> { return value }\n",
    );

    let cell_type = function_named(&checked, "concrete_cell").parameters()[0].checked_type();
    let TypeData::Struct(cell) = checked
        .types()
        .data(cell_type.type_id())
        .expect("the concrete parameter type should resolve")
    else {
        panic!("Cell<-1> should remain a nominal struct application");
    };
    let CompileTimeNormalForm::Concrete(cell_argument) =
        only_frame_argument(&checked, cell.declaration())
    else {
        panic!("the concrete struct argument should normalize");
    };
    assert_eq!(
        cell_argument.as_signed_integer(),
        Some((checked.types().int().type_id(), 64, -1)),
    );

    let tag_type = function_named(&checked, "concrete_tag").parameters()[0].checked_type();
    let TypeData::Enum(tag) = checked
        .types()
        .data(tag_type.type_id())
        .expect("the concrete enum parameter type should resolve")
    else {
        panic!("Tag<4> should remain a nominal enum application");
    };
    let CompileTimeNormalForm::Concrete(tag_argument) =
        only_frame_argument(&checked, tag.declaration())
    else {
        panic!("the concrete enum argument should normalize");
    };
    assert_eq!(
        tag_argument.as_signed_integer(),
        Some((checked.types().int().type_id(), 64, 4)),
    );

    let forward = generic_named(&checked, "forward");
    let HIRDeclaration::Function(inner) = forward.inner_declaration() else {
        panic!("the generic should contain function content");
    };
    let TypeData::Struct(forwarded_cell) = checked
        .types()
        .data(inner.parameters()[0].checked_type().type_id())
        .expect("the forwarded parameter type should resolve")
    else {
        panic!("Cell<N> should remain a nominal struct application");
    };
    assert_eq!(
        only_frame_argument(&checked, forwarded_cell.declaration()),
        &CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(
            forward.parameters()[0].declaration(),
        )),
    );
}

#[test]
fn out_of_range_int_values_are_rejected_at_their_source_argument() {
    for (source, message, label, marked) in [
        (
            "func bad() -> Int { return 9_223_372_036_854_775_808 }\n",
            "integer literal is outside the `Int` range",
            "this literal cannot be represented as `Int`",
            "9_223_372_036_854_775_808",
        ),
        (
            "func value<N: Int>() -> Int { return N }\n\
             func bad() -> Int { return value<-9_223_372_036_854_775_809>() }\n",
            "integer generic argument 1 to `value` is outside the `Int` range",
            "this integer cannot be represented as `Int`",
            "-9_223_372_036_854_775_809",
        ),
        (
            "func value<N: Int32>() -> Int32 { return N }\n\
             func bad() -> Int32 { return value<-2_147_483_649>() }\n",
            "integer generic argument 1 to `value` is outside the `Int32` range",
            "this integer cannot be represented as `Int32`",
            "-2_147_483_649",
        ),
    ] {
        let error = check_result(source).expect_err("the out-of-range integer should fail");
        let [diagnostic] = error.diagnostics() else {
            panic!("one selected integer contract should emit one diagnostic");
        };
        let marked_start = source
            .rfind(marked)
            .expect("the fixture should contain its marked integer");

        assert_eq!(diagnostic.message(), message);
        assert_eq!(diagnostic.primary().message(), label);
        assert_eq!(diagnostic.primary().span().start().offset(), marked_start);
        assert_eq!(diagnostic.primary().span().len(), marked.len());
    }
}

fn only_concrete_argument(
    checked: &CheckedProgram,
    call: &lace_sema::HIRCallExpression,
) -> lace_sema::ConcreteValue {
    let frame = checked
        .declarations()
        .substitution_environment(call.callee().substitutions())
        .expect("the selected generic call should retain one argument frame");
    let [CompileTimeNormalForm::Concrete(value)] = frame.arguments() else {
        panic!("the selected call should retain one concrete integer argument");
    };
    *value
}

fn only_frame_argument(
    checked: &CheckedProgram,
    declaration: lace_sema::DeclRef,
) -> &CompileTimeNormalForm {
    let frame = checked
        .declarations()
        .substitution_environment(declaration.substitutions())
        .expect("the applied nominal type should retain its argument frame");
    let [argument] = frame.arguments() else {
        panic!("the applied nominal type should retain exactly one argument");
    };
    argument
}

fn assert_returned_integer(
    function: &HIRFunction,
    expected_text: &str,
    expected_value: i128,
    expected_type: lace_sema::CheckedTypeTerm,
) {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the fixture should contain one return statement");
    };
    let HIRExpression::IntegerLiteral(literal) = statement.expression() else {
        panic!("the return context should directly materialize its integer");
    };
    assert_eq!(literal.text(), expected_text);
    assert_eq!(literal.value(), expected_value);
    assert_eq!(literal.checked_type(), expected_type);
}

fn returned_call(function: &HIRFunction) -> &lace_sema::HIRCallExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the fixture should contain one return statement");
    };
    let expression = match statement.expression() {
        HIRExpression::Coercion(coercion) => {
            let TypeConvertibilityWitness::Identity(_) = coercion.witness() else {
                panic!("the selected call should satisfy the return type by identity");
            };
            coercion.operand()
        }
        expression => expression,
    };
    let HIRExpression::Call(call) = expression else {
        panic!("the return context should retain one selected generic call");
    };
    call
}

fn function_named<'program>(
    program: &'program CheckedProgram,
    name: &str,
) -> &'program HIRFunction {
    program
        .primary_hir_module()
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == name => Some(function),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("expected an ordinary function named `{name}`"))
}

fn generic_named<'program>(
    program: &'program CheckedProgram,
    name: &str,
) -> &'program HIRGenericDeclaration {
    program
        .primary_hir_module()
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Generic(generic) if generic.name() == name => Some(generic),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("expected a generic declaration named `{name}`"))
}

fn generic_with_parameter_type<'program>(
    program: &'program CheckedProgram,
    name: &str,
    parameter_type: lace_sema::CheckedTypeTerm,
) -> &'program HIRGenericDeclaration {
    program
        .primary_hir_module()
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Generic(generic)
                if generic.name() == name
                    && matches!(
                        generic.parameters(),
                        [parameter] if parameter.declared_type() == parameter_type
                    ) =>
            {
                Some(generic)
            }
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| {
            panic!("expected a generic `{name}` overload with the selected parameter type")
        })
}

fn inner_function(generic: &HIRGenericDeclaration) -> &HIRFunction {
    let HIRDeclaration::Function(function) = generic.inner_declaration() else {
        panic!("the generic wrapper should contain function content");
    };
    function
}

fn check(text: &str) -> CheckedProgram {
    check_result(text).expect("the Lace Int fixture should check")
}

fn check_result(text: &str) -> Result<CheckedProgram, lace_sema::SemanticError> {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude = parse_named_module(
        &mut sources,
        EMBEDDED_PRELUDE_SOURCE_NAME,
        EMBEDDED_PRELUDE_SOURCE,
    );
    let module = parse_named_module(&mut sources, "lace-int-semantic-contract.lace", text);

    check_modules_with_prelude_and_scraps(
        KernelSyntaxInput::new(kernel.module()),
        PreludeSyntaxInput::new(&prelude),
        &[ModuleSyntaxInput::new(0, &module)],
        &[],
        &[],
    )
}

fn parse_named_module(sources: &mut SourceManager, source_name: &str, text: &str) -> ModuleSyntax {
    let source_id = sources.add_source(source_name, text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk)
        .expect("test source should parse as a module")
}
