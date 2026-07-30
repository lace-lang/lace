//! Public semantic contracts for straight-line local assignment.
//!
//! Assignment selects one existing writable place before checking its value.
//! Checked HIR preserves that exact place identity and the fully converted
//! replacement expression. It does not model a second read of the destination
//! or synthesize storage operations; SSA versioning belongs to later lowering.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::{parse_standard_kernel, StandardKernelModule};
use lace_literate::TokenRange;
use lace_sema::KernelSyntaxInput;
use lace_sema::{
    check_module, check_modules_with_prelude_and_scraps, dump_hir_program, CheckedProgram,
    HIRAssignmentStatement, HIRCallExpression, HIRDeclaration, HIRExpression, HIRFunction,
    HIRStatement, ModuleSyntaxInput, PreludeSyntaxInput, SemanticError, TypeConvertibilityWitness,
    EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::ModuleSyntax;

#[test]
fn successive_assignments_retain_one_place_and_read_it_on_each_right_hand_side() {
    let source = "func next(value: Int32) -> Int32 { return value }\n\
                  func advance(input: Int32) -> Int32 {\n\
                      var current = input;\n\
                      (current) = next(current)\n\
                      current = next(current)\n\
                      return current\n\
                  }\n";
    let checked = check(source);
    let advance = direct_function_named(&checked, "advance");
    let [HIRStatement::Binding(binding), HIRStatement::Assignment(first), HIRStatement::Assignment(second), HIRStatement::Return(returned)] =
        advance.body().statements()
    else {
        panic!("advance should retain its binding, two writes, and final return");
    };
    let local = binding
        .pattern()
        .introduced_local()
        .expect("current should introduce one local place");

    for assignment in [first, second] {
        let Some(destination) = assignment.destination().as_local() else {
            panic!("the assignment should target an unprojected local");
        };
        assert_eq!(destination.binding(), local.id());
        assert_eq!(destination.stored_type(), checked.types().int32());
        assert!(destination.capabilities().is_readable());
        assert!(destination.capabilities().is_writable());
        assert_eq!(assignment.value().checked_type(), local.stored_type());

        let call = as_call(assignment.value());
        let [argument] = call.arguments() else {
            panic!("next should receive the current local value");
        };
        assert_place_read(argument.value(), local.id());
    }
    assert_place_read(returned.expression(), local.id());

    assert_eq!(
        dump_hir_program(&checked),
        concat!(
            "module\n",
            "  function next(value: Int32) -> Int32\n",
            "    block\n",
            "      return\n",
            "        coercion identity : Int32\n",
            "          parameter value : Int32\n",
            "  function advance(input: Int32) -> Int32\n",
            "    block\n",
            "      var current local#0 : Int32\n",
            "        parameter input : Int32\n",
            "      assign local#0 : Int32\n",
            "        coercion identity : Int32\n",
            "          call next : Int32\n",
            "            coercion identity : Int32\n",
            "              read local#0 : Int32\n",
            "      assign local#0 : Int32\n",
            "        coercion identity : Int32\n",
            "          call next : Int32\n",
            "            coercion identity : Int32\n",
            "              read local#0 : Int32\n",
            "      return\n",
            "        coercion identity : Int32\n",
            "          read local#0 : Int32\n",
        )
    );
}

#[test]
fn generic_and_unit_assignments_keep_their_canonical_stored_types() {
    let checked = check(
        "func replace<T>(first: T, second: T) -> T {\n\
             var current = first\n\
             current = second\n\
             return current\n\
         }\n\
         func replace_unit(first: Unit, second: Unit) -> Unit {\n\
             var current = first\n\
             current = second\n\
             return current\n\
         }\n",
    );

    for function in [
        generic_function_named(&checked, "replace"),
        direct_function_named(&checked, "replace_unit"),
    ] {
        let [HIRStatement::Binding(binding), HIRStatement::Assignment(assignment), HIRStatement::Return(returned)] =
            function.body().statements()
        else {
            panic!("each replacement function should retain one local version change");
        };
        let local = binding
            .pattern()
            .introduced_local()
            .expect("the replacement local should be named");
        let Some(destination) = assignment.destination().as_local() else {
            panic!("the replacement assignment should target its local directly");
        };

        assert_eq!(destination.binding(), local.id());
        assert_eq!(assignment.value().checked_type(), local.stored_type());
        assert_place_read(returned.expression(), local.id());
    }
}

#[test]
fn an_assignment_value_retains_selected_user_defined_conversion_evidence() {
    let source = "func widen(value: Int32) -> Int {\n\
                      var result: Int = 0\n\
                      result = value\n\
                      return result\n\
                  }\n";
    let checked = PreludeFixture::new(source)
        .check()
        .expect("the embedded prelude should provide Int32-to-Int conversion");
    let widen = direct_function_named(&checked, "widen");
    let assignment = assignment_at(widen, 1);
    let HIRExpression::Coercion(coercion) = assignment.value() else {
        panic!("the replacement should retain its contextual conversion");
    };
    let TypeConvertibilityWitness::UserDefined(witness) = coercion.witness() else {
        panic!("Int32-to-Int should use the selected prelude implementation");
    };

    assert_eq!(witness.source_type(), checked.types().int32());
    assert_eq!(witness.destination_type(), checked.types().int());
    assert_eq!(coercion.operand().checked_type(), checked.types().int32());
}

#[test]
fn an_assignment_stored_type_guides_right_hand_overload_selection() {
    for declarations in [
        "func choose() -> Int { return 0 }\nfunc choose() -> Int32 { return 0 }\n",
        "func choose() -> Int32 { return 0 }\nfunc choose() -> Int { return 0 }\n",
    ] {
        let source = format!(
            "{declarations}func caller() -> Int32 {{\n\
                 var selected: Int32 = 0\n\
                 selected = choose()\n\
                 return selected\n\
             }}\n"
        );
        let checked = check(&source);
        let caller = direct_function_named(&checked, "caller");
        let call = as_call(assignment_at(caller, 1).value());

        assert_eq!(call.checked_type(), checked.types().int32());
        assert_eq!(
            checked
                .primary_hir_module()
                .declarations()
                .iter()
                .filter_map(|declaration| match declaration {
                    HIRDeclaration::Function(function)
                        if function.name() == "choose"
                            && function.return_type() == checked.types().int32() =>
                    {
                        Some(function.declaration())
                    }
                    HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
                })
                .next(),
            Some(call.callee())
        );
    }
}

#[test]
fn assignment_rejects_read_only_and_non_place_destinations_by_category() {
    assert_diagnostic(
        "func invalid() -> Int32 { let value: Int32 = 0\nvalue = 1\nreturn value }\n",
        "cannot assign to immutable local `value`",
        "this place was introduced by `let` and is read-only",
        "value = 1",
        "value".len(),
    );
    assert_diagnostic(
        "func invalid(value: Int32) -> Int32 { value = 1\nreturn value }\n",
        "cannot assign to value parameter `value`",
        "only an `inout` parameter designates writable caller storage",
        "value = 1",
        "value".len(),
    );
    assert_diagnostic(
        "func invalid() -> Int32 { 1 = 2\nreturn 0 }\n",
        "assignment destination must be a writable place",
        "this expression does not designate a writable storage place",
        "1 = 2",
        1,
    );
    assert_diagnostic(
        "func make() -> Int32 { return 0 }\nfunc invalid() -> Int32 { make() = 2\nreturn 0 }\n",
        "assignment destination must be a writable place",
        "a call result is a value, not a place",
        "make() = 2",
        "make()".len(),
    );
    assert_diagnostic(
        "func invalid(value: Int32) -> Int32 { value.field = 2\nreturn value }\n",
        "member access on non-struct values is not implemented yet",
        "this base has type `Int32`; only stored-field lookup on nominal structs is currently supported",
        "value.field = 2",
        "value".len(),
    );
}

#[test]
fn unknown_future_and_poisoned_destinations_preserve_focused_recovery() {
    assert_diagnostic(
        "func invalid() -> Int32 { missing = 1\nreturn 0 }\n",
        "unknown name `missing`",
        "name is not bound in this scope",
        "missing = 1",
        "missing".len(),
    );
    assert_diagnostic(
        "func invalid() -> Int32 { future = 1\nvar future: Int32 = 0\nreturn future }\n",
        "use of local binding `future` before its introduction",
        "this use occurs before the local enters scope",
        "future = 1",
        "future".len(),
    );

    let source = "func invalid() -> Int32 {\n\
                      var recovered = []\n\
                      recovered = also_missing\n\
                      return 0\n\
                  }\n";
    let module = parse_module(source);
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("the underconstrained initializer should poison its local meaning");
    let [diagnostic] = error.diagnostics() else {
        panic!("the poisoned destination should suppress a right-hand-side cascade");
    };
    assert_eq!(
        diagnostic.message(),
        "cannot infer the element type of an empty array literal"
    );
}

#[test]
fn assignment_values_are_checked_against_the_exact_stored_type() {
    let source = "func invalid() -> Int32 { var value: Int32 = 0\nvalue = ()\nreturn value }\n";
    let module = parse_module(source);
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("Unit cannot replace the Int32 stored value");
    let [diagnostic] = error.diagnostics() else {
        panic!("the mismatched value should produce one focused diagnostic");
    };
    let value_start = source
        .rfind("()")
        .expect("the assignment should contain Unit");

    assert_eq!(diagnostic.message(), "expected `Int32`, found `Unit`");
    assert_eq!(
        diagnostic.primary().message(),
        "expression has the wrong type"
    );
    assert_source_extent(diagnostic.primary().span(), value_start, 2);
}

#[test]
fn conditional_bodies_allow_writes_to_their_own_and_enclosing_locals() {
    let valid = check(
        "func valid(condition: Bool) -> Int32 {\n\
             if condition { var local: Int32 = 1\nlocal = 2 }\n\
             return 0\n\
         }\n",
    );
    let valid = direct_function_named(&valid, "valid");
    let [HIRStatement::Conditional(conditional), HIRStatement::Return(_)] =
        valid.body().statements()
    else {
        panic!("the valid fixture should retain its conditional and return");
    };
    let [arm] = conditional.arms() else {
        panic!("the conditional should have one arm");
    };
    assert!(matches!(
        arm.body().statements(),
        [HIRStatement::Binding(_), HIRStatement::Assignment(_)]
    ));

    let enclosing = check(
        "func update(condition: Bool, replacement: Int32) -> Int32 {\n\
             var outer: Int32 = 0\n\
             if condition { outer = replacement }\n\
             return outer\n\
         }\n",
    );
    let update = direct_function_named(&enclosing, "update");
    let [HIRStatement::Binding(binding), HIRStatement::Conditional(conditional), HIRStatement::Return(returned)] =
        update.body().statements()
    else {
        panic!("update should retain its local, conditional write, and return");
    };
    let outer = binding
        .pattern()
        .introduced_local()
        .expect("outer should introduce one mutable place");
    let [arm] = conditional.arms() else {
        panic!("the update conditional should have one arm");
    };
    let [HIRStatement::Assignment(assignment)] = arm.body().statements() else {
        panic!("the arm should retain its enclosing-place assignment");
    };
    let Some(destination) = assignment.destination().as_local() else {
        panic!("the conditional assignment should target its outer local directly");
    };

    assert_eq!(destination.binding(), outer.id());
    assert_place_read(returned.expression(), outer.id());
}

fn assignment_at(function: &HIRFunction, index: usize) -> &HIRAssignmentStatement {
    let Some(HIRStatement::Assignment(assignment)) = function.body().statements().get(index) else {
        panic!("statement {index} should be a checked assignment");
    };
    assignment
}

fn as_call(expression: &HIRExpression) -> &HIRCallExpression {
    let expression = strip_identity_coercions(expression);
    let HIRExpression::Call(call) = expression else {
        panic!("the replacement expression should remain a call");
    };
    call
}

fn assert_place_read(expression: &HIRExpression, expected: lace_sema::LocalBindingID) {
    let expression = strip_identity_coercions(expression);
    let HIRExpression::PlaceRead(read) = expression else {
        panic!("the expression should read a checked local place");
    };
    let Some(place) = read.place().as_local() else {
        panic!("the expression should read an unprojected local place");
    };
    assert_eq!(place.binding(), expected);
}

fn strip_identity_coercions(mut expression: &HIRExpression) -> &HIRExpression {
    while let HIRExpression::Coercion(coercion) = expression {
        assert!(matches!(
            coercion.witness(),
            TypeConvertibilityWitness::Identity(_)
        ));
        expression = coercion.operand();
    }
    expression
}

fn assert_diagnostic(
    source: &str,
    message: &str,
    label: &str,
    unique_context: &str,
    extent: usize,
) {
    let module = parse_module(source);
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("the assignment should be rejected");
    let [diagnostic] = error.diagnostics() else {
        panic!("the invalid assignment should produce one focused diagnostic");
    };
    let start = source
        .find(unique_context)
        .unwrap_or_else(|| panic!("the fixture should contain `{unique_context}`"));

    assert_eq!(diagnostic.message(), message);
    assert_eq!(diagnostic.primary().message(), label);
    assert_source_extent(diagnostic.primary().span(), start, extent);
}

fn assert_source_extent(span: Span, start: usize, length: usize) {
    assert_eq!(span.start().offset(), start);
    assert_eq!(span.end().offset(), start + length);
}

fn direct_function_named<'program>(
    program: &'program CheckedProgram,
    expected_name: &str,
) -> &'program HIRFunction {
    program
        .primary_hir_module()
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == expected_name => {
                Some(function)
            }
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("checked HIR should contain `{expected_name}`"))
}

fn generic_function_named<'program>(
    program: &'program CheckedProgram,
    expected_name: &str,
) -> &'program HIRFunction {
    program
        .primary_hir_module()
        .declarations()
        .iter()
        .find_map(|declaration| {
            let HIRDeclaration::Generic(generic) = declaration else {
                return None;
            };
            let HIRDeclaration::Function(function) = generic.inner_declaration() else {
                return None;
            };
            (function.name() == expected_name).then_some(function)
        })
        .unwrap_or_else(|| panic!("checked HIR should contain generic `{expected_name}`"))
}

fn check(source: &str) -> CheckedProgram {
    let module = parse_module(source);
    check_module(module.kernel_input(), module.module())
        .expect("the local-assignment contract source should check")
}

fn parse_module(source: &str) -> StandardKernelModule {
    StandardKernelModule::parse(file!(), source)
}

fn parse_source(sources: &SourceManager, source_id: lace_source::SourceID) -> ModuleSyntax {
    let source = sources.source(source_id).expect("test source should exist");
    let span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the complete source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
    lace_syntax::parse_module_chunk(&lexed, module).expect("test source should parse")
}

struct PreludeFixture {
    _sources: SourceManager,
    kernel: lace_frontend_test_support::ParsedPlainModule,
    prelude: ModuleSyntax,
    user: ModuleSyntax,
}

impl PreludeFixture {
    fn new(user_source: &str) -> Self {
        let mut sources = SourceManager::new();
        let kernel = parse_standard_kernel(&mut sources);
        let prelude_source =
            sources.add_source(EMBEDDED_PRELUDE_SOURCE_NAME, EMBEDDED_PRELUDE_SOURCE);
        let user_source =
            sources.add_source("local-assignment-conversion-contract.lace", user_source);
        let prelude = parse_source(&sources, prelude_source);
        let user = parse_source(&sources, user_source);

        Self {
            _sources: sources,
            kernel,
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
