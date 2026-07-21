//! Public semantic contracts for annotated and wildcard immutable bindings.
//!
//! A simple binding has two independent jobs. Its optional annotation supplies
//! an expected data type to ordinary expression checking, while its pattern
//! decides whether the resulting value receives local identity and storage.
//! Named patterns therefore publish a typed read-only place; wildcard patterns
//! evaluate the same checked initializer but structurally contain no local.
//!
//! These tests observe canonical stored types, explicit place reads and
//! conversion evidence, overload selection, recovery, and the generalized HIR
//! shape. Generic `T` supplies the compile-time wildcard case because ordinary
//! declaration-backed type expressions remain the separate capability tracked
//! by later implementation.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::{parse_standard_kernel, StandardKernelModule};
use lace_literate::TokenRange;
use lace_sema::KernelSyntaxInput;
use lace_sema::{
    check_module, check_modules_with_prelude_and_scraps, dump_hir_program, CheckedProgram,
    HIRBindingPattern, HIRBindingStatement, HIRCallExpression, HIRDeclaration, HIRExpression,
    HIRFunction, HIRGenericDeclaration, HIRLocalBinding, HIRStatement, ModuleSyntaxInput,
    PreludeSyntaxInput, SemanticError, TypeConvertibilityWitness, EMBEDDED_PRELUDE_SOURCE,
    EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{BytePosition, SourceID, SourceManager, Span};
use lace_syntax::ModuleSyntax;

#[test]
fn an_ascribed_named_integer_uses_the_canonical_int32_stored_type() {
    let source = "func answer() -> Int32 {\n\
                      let value: Int32 = 7\n\
                      return value\n\
                  }\n";
    let checked = check(source);
    let answer = unique_function_named(&checked, "answer");
    let binding = binding_at(answer, 0);
    let local = introduced_local(binding);
    let HIRExpression::IntegerLiteral(initializer) = binding.initializer() else {
        panic!("the expected Int32 type should materialize the integer literal directly");
    };

    assert_eq!(local.stored_type(), checked.types().int32());
    assert_eq!(initializer.checked_type(), checked.types().int32());
    assert_eq!(local.id().ordinal(), 0);
    assert_source_extent(
        binding.pattern().span(),
        source.find("value: Int32").unwrap(),
        "value: Int32".len(),
    );
}

#[test]
fn an_alias_annotation_canonicalizes_before_converting_one_place_read() {
    let source = "alias Wide = Int\n\
                  func widen(value: Int32) -> Int {\n\
                      let source = value\n\
                      let widened: Wide = source\n\
                      return widened\n\
                  }\n";
    let checked = PreludeFixture::new(source)
        .check()
        .expect("the embedded prelude should supply the direct widening conversion");
    let widen = unique_function_named(&checked, "widen");
    let source_binding = binding_at(widen, 0);
    let widened_binding = binding_at(widen, 1);
    let source_local = introduced_local(source_binding);
    let widened_local = introduced_local(widened_binding);
    let conversion = user_defined_conversion(widened_binding.initializer());
    let HIRExpression::PlaceRead(read) = conversion.operand() else {
        panic!("contextual conversion should consume one explicit read of `source`");
    };
    let Some(source_place) = read.place().as_local() else {
        panic!("the ascribed source read should remain an unprojected local");
    };

    assert_eq!(source_local.stored_type(), checked.types().int32());
    assert_eq!(widened_local.stored_type(), checked.types().int());
    assert_eq!(conversion.checked_type(), checked.types().int());
    assert_eq!(source_place.binding(), source_local.id());
    assert_eq!(source_place.stored_type(), checked.types().int32());
    assert_eq!(checked.protocols().witness_count(), 1);
    assert_source_extent(
        widened_binding.pattern().span(),
        source.find("widened: Wide").unwrap(),
        "widened: Wide".len(),
    );
}

#[test]
fn an_annotated_wildcard_converts_once_without_consuming_a_local_ordinal() {
    let source = "func flow(value: Int32) -> Int32 {\n\
                      let first = value\n\
                      let _: Int = first\n\
                      let second: Int32 = 0\n\
                      return second\n\
                  }\n";
    let checked = PreludeFixture::new(source)
        .check()
        .expect("the annotated wildcard should use the ordinary widening conversion");
    let flow = unique_function_named(&checked, "flow");
    let first = binding_at(flow, 0);
    let wildcard = binding_at(flow, 1);
    let second = binding_at(flow, 2);
    let first_local = introduced_local(first);
    let second_local = introduced_local(second);
    let conversion = user_defined_conversion(wildcard.initializer());
    let HIRExpression::PlaceRead(read) = conversion.operand() else {
        panic!("the selected conversion should wrap exactly one place read");
    };
    let Some(place) = read.place().as_local() else {
        panic!("the converted wildcard operand should read an unprojected local");
    };

    assert_wildcard_pattern(wildcard, source, "let _: Int = first", "_: Int");
    assert_eq!(first_local.id().ordinal(), 0);
    assert_eq!(second_local.id().ordinal(), 1);
    assert_eq!(place.binding(), first_local.id());
    assert_eq!(conversion.checked_type(), checked.types().int());
    assert_eq!(checked.protocols().witness_count(), 1);
}

#[test]
fn unannotated_wildcards_synthesize_place_data_and_compile_time_terms() {
    let source = "func discard_each<T>(value: Int) -> Unit {\n\
                      let source = value\n\
                      let _ = source\n\
                      let _ = 7\n\
                      let _ = T\n\
                      let after = 0\n\
                  }\n";
    let checked = check(source);
    let generic = unique_generic_named(&checked, "discard_each");
    let [type_parameter] = generic.parameters() else {
        panic!("discard_each should retain its type parameter");
    };
    let HIRDeclaration::Function(function) = generic.inner_declaration() else {
        panic!("discard_each should contain one checked function");
    };
    let source_binding = binding_at(function, 0);
    let place_wildcard = binding_at(function, 1);
    let integer_wildcard = binding_at(function, 2);
    let generic_wildcard = binding_at(function, 3);
    let after_binding = binding_at(function, 4);
    let source_local = introduced_local(source_binding);

    assert_wildcard_pattern(place_wildcard, source, "let _ = source", "_");
    assert_wildcard_pattern(integer_wildcard, source, "let _ = 7", "_");
    assert_wildcard_pattern(generic_wildcard, source, "let _ = T", "_");
    assert_eq!(source_local.id().ordinal(), 0);
    assert_eq!(introduced_local(after_binding).id().ordinal(), 1);

    let HIRExpression::PlaceRead(read) = place_wildcard.initializer() else {
        panic!("discarding a readable local should retain its place read");
    };
    let Some(place) = read.place().as_local() else {
        panic!("the discarded local value should not contain a field path");
    };
    assert_eq!(place.binding(), source_local.id());
    assert_eq!(read.checked_type(), checked.types().int());

    let HIRExpression::IntegerLiteral(integer) = integer_wildcard.initializer() else {
        panic!("an unannotated integer wildcard should use the default Int type");
    };
    assert_eq!(integer.checked_type(), checked.types().int());

    let HIRExpression::ParameterReference(type_term) = generic_wildcard.initializer() else {
        panic!("generic T should remain an ordinary compile-time parameter term");
    };
    assert_eq!(type_term.declaration(), type_parameter.declaration());
    assert_eq!(type_term.checked_type(), checked.types().type_classifier());
}

#[test]
fn named_and_wildcard_ascriptions_reject_non_data_destinations() {
    let source = "func named<T>() -> Int32 {\n\
                      let value: Type = T\n\
                      return 0\n\
                  }\n\
                  func wildcard<T>() -> Int32 {\n\
                      let _: Type = T\n\
                      return 0\n\
                  }\n";
    let module = parse_module(source);
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("a binding annotation cannot choose the non-data Type classifier");
    let [named, wildcard] = error.diagnostics() else {
        panic!("each non-data destination should produce one focused diagnostic");
    };
    let type_offsets = source
        .match_indices(": Type")
        .map(|(offset, _)| offset + 2)
        .collect::<Vec<_>>();
    assert_eq!(type_offsets.len(), 2);

    for (diagnostic, type_offset) in [named, wildcard].into_iter().zip(type_offsets) {
        assert_eq!(
            diagnostic.message(),
            "binding type ascription must denote a data type"
        );
        assert_eq!(diagnostic.primary().message(), "`Type` is not a data type");
        assert_source_extent(diagnostic.primary().span(), type_offset, "Type".len());
    }
}

#[test]
fn a_valid_ascription_publishes_typed_recovery_without_name_or_type_cascades() {
    let source = "func invalid() -> Int32 {\n\
                      let recovered: Int32 = missing\n\
                      let _ = recovered\n\
                      return recovered\n\
                  }\n";
    let module = parse_module(source);
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("the missing initializer should remain the only source error");
    let [diagnostic] = error.diagnostics() else {
        panic!("typed recovery should prevent cascades from later uses of `recovered`");
    };

    assert_eq!(diagnostic.message(), "unknown name `missing`");
    assert_eq!(
        diagnostic.primary().message(),
        "name is not bound in this scope"
    );
    assert_source_extent(
        diagnostic.primary().span(),
        source.find("missing").unwrap(),
        "missing".len(),
    );
}

#[test]
fn a_valid_ascription_survives_an_underconstrained_initializer_without_cascades() {
    let source = "func underconstrained<T>(value: Int32) -> Int32 { return value }\n\
                  func invalid(value: Int32) -> Int32 {\n\
                      let recovered: Int32 = underconstrained(value)\n\
                      let _: Int32 = recovered\n\
                      return recovered\n\
                  }\n";
    let module = parse_module(source);
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("the call provides no evidence for its generic type argument");
    let [diagnostic] = error.diagnostics() else {
        panic!("typed initializer-error recovery should prevent later name or type cascades");
    };

    assert_eq!(
        diagnostic.message(),
        "cannot infer generic argument `T` for `underconstrained`"
    );
    assert_source_extent(
        diagnostic.primary().span(),
        source.find("underconstrained(value)").unwrap(),
        "underconstrained(value)".len(),
    );
    assert!(error.diagnostics().iter().all(|diagnostic| {
        !diagnostic.message().contains("unknown name")
            && !diagnostic.message().contains("cannot convert")
    }));
}

#[test]
fn an_active_local_shadows_a_same_named_type_during_annotation_lookup() {
    let source = "func invalid() -> Int32 {\n\
                      let Int32 = 1\n\
                      let value: Int32 = 2\n\
                      return value\n\
                  }\n";
    let module = parse_module(source);
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("the active local must prevent fallback to the builtin Int32 declaration");
    let [diagnostic] = error.diagnostics() else {
        panic!("the local category error should own recovery for the later binding");
    };

    assert_eq!(
        diagnostic.message(),
        "local binding `Int32` does not denote a type"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this name resolves to a local place storing `Int`"
    );
    assert_source_extent(
        diagnostic.primary().span(),
        source.rfind("Int32 = 2").unwrap(),
        "Int32".len(),
    );
    let [introduction] = diagnostic.secondary_labels() else {
        panic!("the category error should identify the shadowing local");
    };
    assert_source_extent(
        introduction.span(),
        source.find("Int32 = 1").unwrap(),
        "Int32".len(),
    );
}

#[test]
fn a_named_binding_does_not_shadow_the_type_in_its_own_annotation() {
    let source = "func shadow() -> Int32 {\n\
                      let Int32: Int32 = 7\n\
                      return Int32\n\
                  }\n";
    let checked = check(source);
    let shadow = unique_function_named(&checked, "shadow");
    let binding = binding_at(shadow, 0);
    let local = introduced_local(binding);
    let HIRExpression::IntegerLiteral(initializer) = binding.initializer() else {
        panic!("the outer builtin Int32 should contextualize the initializer");
    };

    assert_eq!(local.name(), "Int32");
    assert_eq!(local.stored_type(), checked.types().int32());
    assert_eq!(initializer.checked_type(), checked.types().int32());
}

#[test]
fn a_binding_ascription_supplies_expected_result_context_to_overload_selection() {
    for declarations in [
        "func choose() -> Int { return 0 }\n\
         func choose() -> Int32 { return 0 }\n",
        "func choose() -> Int32 { return 0 }\n\
         func choose() -> Int { return 0 }\n",
    ] {
        let source = format!(
            "{declarations}func caller() -> Int32 {{\n\
                 let selected: Int32 = choose()\n\
                 return selected\n\
             }}\n"
        );
        let checked = check(&source);
        let caller = unique_function_named(&checked, "caller");
        let binding = binding_at(caller, 0);
        let call = identity_coercion_operand_as_call(binding.initializer());
        let selected = ordinary_functions_named(&checked, "choose")
            .into_iter()
            .find(|function| function.return_type() == checked.types().int32())
            .expect("one overload should return Int32");

        assert_eq!(call.callee(), selected.declaration());
        assert_eq!(call.checked_type(), checked.types().int32());
        assert_eq!(
            introduced_local(binding).stored_type(),
            checked.types().int32()
        );
        assert_eq!(checked.protocols().witness_count(), 0);
    }
}

#[test]
fn generalized_binding_hir_has_a_deterministic_named_and_wildcard_dump() {
    let source = "func shape() -> Int32 {\n\
                      let first: Int32 = 7\n\
                      let _ = first\n\
                      let second: Int32 = 8\n\
                      return second\n\
                  }\n";
    let first = check(source);
    let second = check(source);
    let first_dump = dump_hir_program(&first);

    assert_eq!(first_dump, dump_hir_program(&second));
    assert_eq!(
        first_dump,
        concat!(
            "module\n",
            "  function shape -> Int32\n",
            "    block\n",
            "      let first local#0 : Int32\n",
            "        integer 7 : Int32\n",
            "      binding _\n",
            "        read local#0 : Int32\n",
            "      let second local#1 : Int32\n",
            "        integer 8 : Int32\n",
            "      return\n",
            "        coercion identity : Int32\n",
            "          read local#1 : Int32\n",
        )
    );
}

fn binding_at(function: &HIRFunction, index: usize) -> &HIRBindingStatement {
    let Some(HIRStatement::Binding(binding)) = function.body().statements().get(index) else {
        panic!("statement {index} should be a generalized binding statement");
    };
    binding
}

fn introduced_local(binding: &HIRBindingStatement) -> &HIRLocalBinding {
    binding
        .pattern()
        .introduced_local()
        .expect("this binding should have a named pattern")
}

fn assert_wildcard_pattern(
    binding: &HIRBindingStatement,
    source: &str,
    unique_context: &str,
    expected_pattern: &str,
) {
    assert!(matches!(
        binding.pattern(),
        HIRBindingPattern::Wildcard { .. }
    ));
    assert!(
        binding.pattern().introduced_local().is_none(),
        "a wildcard pattern must structurally contain no local identity or place"
    );
    let context_start = source
        .find(unique_context)
        .unwrap_or_else(|| panic!("fixture should contain `{unique_context}`"));
    let pattern_start = context_start
        + unique_context
            .find(expected_pattern)
            .expect("the binding context should contain its pattern");
    assert_source_extent(
        binding.pattern().span(),
        pattern_start,
        expected_pattern.len(),
    );
}

fn user_defined_conversion(expression: &HIRExpression) -> &lace_sema::HIRCoercionExpression {
    let HIRExpression::Coercion(conversion) = expression else {
        panic!("the annotated initializer should retain explicit conversion HIR");
    };
    let TypeConvertibilityWitness::UserDefined(witness) = conversion.witness() else {
        panic!("Int32-to-Int should select the prelude-defined conversion edge");
    };

    assert_eq!(witness.source_type(), conversion.operand().checked_type());
    assert_eq!(witness.destination_type(), conversion.checked_type());
    conversion
}

fn identity_coercion_operand_as_call(expression: &HIRExpression) -> &HIRCallExpression {
    let HIRExpression::Coercion(coercion) = expression else {
        panic!("expected-result overload selection should retain identity evidence");
    };
    let TypeConvertibilityWitness::Identity(identity) = coercion.witness() else {
        panic!("the selected Int32 result should require only identity evidence");
    };
    assert_eq!(identity.type_term(), coercion.checked_type());
    let HIRExpression::Call(call) = coercion.operand() else {
        panic!("the identity evidence should wrap the selected call");
    };
    call
}

fn unique_function_named<'program>(
    checked: &'program CheckedProgram,
    name: &str,
) -> &'program HIRFunction {
    let mut functions = ordinary_functions_named(checked, name).into_iter();
    let function = functions
        .next()
        .unwrap_or_else(|| panic!("checked HIR should contain `{name}`"));
    assert!(functions.next().is_none(), "`{name}` should be unique");
    function
}

fn ordinary_functions_named<'program>(
    checked: &'program CheckedProgram,
    name: &str,
) -> Vec<&'program HIRFunction> {
    checked
        .modules()
        .iter()
        .flat_map(|module| module.declarations())
        .filter_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == name => Some(function),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .collect()
}

fn unique_generic_named<'program>(
    checked: &'program CheckedProgram,
    name: &str,
) -> &'program HIRGenericDeclaration {
    let mut generics = checked
        .modules()
        .iter()
        .flat_map(|module| module.declarations())
        .filter_map(|declaration| match declaration {
            HIRDeclaration::Generic(generic) if generic.name() == name => Some(generic),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        });
    let generic = generics
        .next()
        .unwrap_or_else(|| panic!("checked HIR should contain generic `{name}`"));
    assert!(
        generics.next().is_none(),
        "generic `{name}` should be unique"
    );
    generic
}

fn check(source: &str) -> CheckedProgram {
    let module = parse_module(source);
    check_module(module.kernel_input(), module.module())
        .expect("the binding contract source should check")
}

fn assert_source_extent(span: Span, expected_start: usize, expected_len: usize) {
    assert_eq!(span.start().offset(), expected_start);
    assert_eq!(span.len(), expected_len);
}

fn parse_module(source: &str) -> StandardKernelModule {
    StandardKernelModule::parse(file!(), source)
}

fn parse_source(sources: &SourceManager, source_id: SourceID) -> ModuleSyntax {
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form one valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk)
        .expect("the binding contract source should parse")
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
            sources.add_source("ascribed-binding-conversion-contract.lace", user_source);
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
