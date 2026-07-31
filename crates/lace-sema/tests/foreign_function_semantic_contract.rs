//! Public semantic contracts for source-declared foreign functions.
//!
//! A foreign declaration is an ordinary Lace callable with an implementation
//! supplied outside Lace. Semantic checking must preserve that logical
//! callable contract while separately deriving target-authenticated linkage
//! and ABI evidence. In particular, direct `Unit` parameters remain part of
//! lookup, calls, and HIR even though the ABI lowering view erases their value
//! slots. These tests keep the three representations visibly separate and
//! exercise foreign declarations through the same effect and overload paths as
//! ordinary functions.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::{parse_standard_kernel, StandardKernelEnvironment, StandardKernelModule};
use lace_frontend_test_support::parse_plain_module;
use lace_literate::DocumentCodeBlock;
use lace_sema::{
    check_module, check_modules_with_prelude_and_scraps, check_modules_with_scrap_input,
    check_semantic_program, dump_hir_program, CallableEffects, CheckedProgram, ConformanceEvidence,
    DeclContentKind, EnvironmentModuleRole, EnvironmentModuleSyntaxInput,
    ForeignABICompatibilitySignature, ForeignABILoweringSignature, ForeignABIResult,
    ForeignABIValueType, ForeignFunctionID, ForeignFunctionStore, HIRCallAuthorization,
    HIRCallExpression, HIRDeclaration, HIRExpression, HIRFunction, HIRStatement, KernelSyntaxInput,
    KnownEnvironmentModule, LogicalModuleSyntaxInput, ModuleSyntaxInput, ParsedScrapSyntaxInput,
    PreludeSyntaxInput, SemanticError, SemanticProgramCheckError, SemanticProgramInput,
    TargetCarrier, TargetOperation, TypeConvertibilityWitness, EMBEDDED_PRELUDE_SOURCE,
};
use lace_source::{BytePosition, SourceID, SourceManager, Span};
use lace_syntax::{parse_resolved_declaration_scrap_reference, DeclarationSyntax};
use lace_target::{resolve_target, ForeignCallingConvention, Target};

const C_SOURCE: &str = "target(c_int) type Int;\n\
                        target(c_size) type Size;\n\
                        target(c_raw_pointer) type RawPtr;\n\
                        target(c_pointer) type Ptr<T>;\n\
                        target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Bool;\n";
const POSIX_SOURCE: &str = "target(posix_ssize) type SSize;\n";

// ## Linkage Is Target Evidence, Not An Import
//
// Decoding these literals is compile-time metadata work. It neither creates a
// runtime String nor introduces an import edge to a source module named `C`.

#[test]
fn a_unit_only_foreign_declaration_decodes_linkage_without_importing_c() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let text = "foreign(\"C\", symbol: \"lace_tick\") unsafe func tick();\n";
    let checked = check_plain(text);
    let foreign = only_foreign(&checked);
    let linkage = foreign.linkage();

    assert_eq!(foreign_store(&checked).declaration_count(), 1);
    assert_eq!(linkage.target_description(), checked.target_description());
    assert_eq!(linkage.calling_convention(), ForeignCallingConvention::C);
    assert_eq!(linkage.symbol().as_bytes(), b"lace_tick");
    assert_eq!(foreign.signature().parameters(), []);
    assert_eq!(foreign.signature().return_type(), checked.types().unit());
    assert_eq!(foreign.signature().effects(), CallableEffects::UNSAFE);
    let lowering: &ForeignABILoweringSignature = foreign.abi_lowering_signature();
    let compatibility: &ForeignABICompatibilitySignature = foreign.abi_compatibility_signature();
    assert_eq!(lowering.parameters(), []);
    assert_eq!(lowering.result(), ForeignABIResult::Void);
    assert_eq!(compatibility.parameter_types(), []);
    assert_eq!(compatibility.result(), ForeignABIResult::Void,);
    assert!(checked
        .environment_module(EnvironmentModuleRole::C)
        .is_none());
    assert!(checked
        .module_inventory()
        .module_imports()
        .direct_imports(checked.primary_module().id())
        .next()
        .is_none());
}

#[test]
fn linkage_decoding_retains_source_spans_and_exact_utf8_symbol_bytes() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let text = r#"foreign("\u{43}", symbol: "line\\quote\"apostrophe\'\n\r\t\u{e9}") unsafe func invoke();
"#;
    let checked = check_plain(text);
    let linkage = only_foreign(&checked).linkage();

    assert_eq!(linkage.calling_convention(), ForeignCallingConvention::C);
    assert_eq!(
        linkage.symbol().as_bytes(),
        b"line\\quote\"apostrophe'\n\r\t\xc3\xa9",
    );
    assert_span_matches(linkage.calling_convention_span(), text, r#""\u{43}""#, 0);
    assert_span_matches(
        linkage.symbol_span(),
        text,
        r#""line\\quote\"apostrophe\'\n\r\t\u{e9}""#,
        0,
    );

    let raw = check_plain("foreign(\"C\", symbol: \"café\") unsafe func raw_symbol();\n");
    let escaped = check_plain(
        r#"foreign("C", symbol: "caf\u{e9}") unsafe func escaped_symbol();
"#,
    );
    assert_eq!(
        only_foreign(&raw).linkage().symbol().as_bytes(),
        only_foreign(&escaped).linkage().symbol().as_bytes(),
        "foreign symbol identity is decoded UTF-8, not source spelling",
    );
}

#[test]
fn hir_dump_escapes_decoded_symbol_metadata_without_losing_unicode() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let checked = check_plain(
        r#"foreign("C", symbol: "line\nquote\"backtick`separator\u{2028}paragraph\u{2029}slash\\é") unsafe func emit(in input: Unit, value: Unit);
"#,
    );
    let dump = dump_hir_program(&checked);

    assert!(
        dump.contains(
            r#"unsafe foreign function emit [c symbol: "line\nquote\"backtick\u{60}separator\u{2028}paragraph\u{2029}slash\\é"](in input: Unit, value: Unit) -> Unit"#,
        ),
        "foreign HIR should render decoded metadata losslessly and on one line:\n{dump}",
    );
    assert!(
        !dump.contains("line\nquote"),
        "a decoded line feed must be escaped rather than splitting HIR metadata",
    );
    assert!(!dump.contains('\u{2028}'));
    assert!(!dump.contains('\u{2029}'));
    assert!(!dump.contains('`'));
}

#[test]
fn malformed_linkage_values_are_rejected_at_the_decoding_boundary() {
    for (text, message, offending) in [
        (
            r#"foreign("c", symbol: "name") unsafe func invalid();
"#,
            "unknown foreign calling convention `c`",
            r#""c""#,
        ),
        (
            r#"foreign("C", symbol: "") unsafe func invalid();
"#,
            "foreign symbol cannot be empty",
            r#""""#,
        ),
        (
            r#"foreign("C", symbol: "bad\0symbol") unsafe func invalid();
"#,
            "foreign symbol cannot contain a NUL byte",
            r#"\0"#,
        ),
        (
            "foreign(\"C\", symbol: \"bad\0symbol\") unsafe func invalid();\n",
            "foreign symbol cannot contain a NUL byte",
            "\0",
        ),
        (
            r#"foreign("C", symbol: "bad\u{0}symbol") unsafe func invalid();
"#,
            "foreign symbol cannot contain a NUL byte",
            r#"\u{0}"#,
        ),
        (
            r#"foreign("C", symbol: "bad\q") unsafe func invalid();
"#,
            "unknown escape in string literal",
            r#"\q"#,
        ),
        (
            r#"foreign("C", symbol: "é\q") unsafe func invalid();
"#,
            "unknown escape in string literal",
            r#"\q"#,
        ),
        (
            r#"foreign("C", symbol: "bad\u{é}") unsafe func invalid();
"#,
            "Unicode escape contains a non-hexadecimal digit",
            "é",
        ),
        (
            r#"foreign("C", symbol: "bad\u{}") unsafe func invalid();
"#,
            "Unicode escape cannot be empty",
            r#"\u{}"#,
        ),
        (
            r#"foreign("C", symbol: "bad\u{d800}") unsafe func invalid();
"#,
            "Unicode escape does not denote a scalar value",
            r#"\u{d800}"#,
        ),
        (
            r#"foreign("C", symbol: "bad\u{110000}") unsafe func invalid();
"#,
            "Unicode escape is above U+10FFFF",
            r#"\u{110000}"#,
        ),
        (
            r#"foreign("C", symbol: "bad\u{12") unsafe func invalid();
"#,
            "Unicode escape is missing its closing `}`",
            r#"\u{12"#,
        ),
        (
            r#"foreign("C", symbol: "bad\u{1234567}") unsafe func invalid();
"#,
            "Unicode escape may contain at most six hexadecimal digits",
            "7",
        ),
    ] {
        let error = check_plain_error(text);
        let diagnostic = only_diagnostic(&error);

        assert_eq!(diagnostic.message(), message);
        assert_span_matches(diagnostic.primary().span(), text, offending, 0);
    }
}

#[test]
fn unknown_calling_convention_diagnostics_escape_decoded_metadata() {
    let error = check_plain_error(
        r#"foreign("bad\nbacktick`separator\u{2028}paragraph\u{2029}cc", symbol: "valid") unsafe func invalid();
"#,
    );
    let diagnostic = only_diagnostic(&error);

    assert_eq!(
        diagnostic.message(),
        r#"unknown foreign calling convention `bad\nbacktick\u{60}separator\u{2028}paragraph\u{2029}cc`"#,
    );
    assert!(
        !diagnostic.message().contains("bad\nbacktick"),
        "the decoded line feed must not split diagnostic metadata"
    );
    assert!(!diagnostic.message().contains('\u{2028}'));
    assert!(!diagnostic.message().contains('\u{2029}'));
}

// ## Placement Follows The Expanded Declaration Site
//
// A declaration scrap retains broad module grammar at its definition. Its
// reference site nevertheless decides semantic placement, so the same foreign
// syntax is valid at a module root and invalid inside an implementation.

#[test]
fn a_module_root_declaration_scrap_publishes_foreign_hir_from_its_definition() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let texts = [
        "<<foreign declarations>>\n",
        "<<foreign declarations>>=\n\
         foreign(\"C\", symbol: \"scrap_symbol\") unsafe func from_scrap();\n",
    ];
    let (result, definition_source) = check_literate_foreign(&texts, false);
    let checked = result.expect("a module-root declaration scrap should admit foreign syntax");
    let foreign = only_foreign(&checked);

    assert_eq!(foreign.module(), checked.primary_module().id());
    assert_eq!(foreign.declaration_span().source_id(), definition_source);
    assert_eq!(only_foreign_hir(&checked).foreign_function(), foreign.id());
}

#[test]
fn an_implementation_declaration_scrap_cannot_smuggle_in_a_foreign_function() {
    let texts = [
        "foreign(\"C\", symbol: \"valid_sibling\") unsafe func valid_sibling();\n\
         implement Unit { <<members>> }\n",
        "<<members>>=\n\
         foreign(\"C\", symbol: \"nested_symbol\") unsafe func nested();\n",
    ];
    let (result, definition_source) = check_literate_foreign(&texts, true);
    let error = result.expect_err("expanded foreign syntax remains outside module scope");
    let diagnostic = only_diagnostic(&error);

    assert_eq!(
        diagnostic.message(),
        "foreign function declarations are only allowed at module scope",
    );
    assert_eq!(
        diagnostic.primary().message(),
        "move this foreign declaration to its module root",
    );
    assert_eq!(diagnostic.primary().span().source_id(), definition_source);
}

#[test]
fn the_compiler_prelude_cannot_declare_foreign_functions_or_publish_a_partial_batch() {
    let foreign_prelude =
        "foreign(\"C\", symbol: \"prelude_symbol\") unsafe func prelude_foreign();\n";
    let prelude_source = format!("{EMBEDDED_PRELUDE_SOURCE}\n{foreign_prelude}");
    let primary_source =
        "foreign(\"C\", symbol: \"primary_symbol\") unsafe func primary_foreign();\n\
         func invoke() -> Unit { return unsafe primary_foreign() }\n";
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude = parse_plain_module(&mut sources, "foreign-prelude.lace", &prelude_source)
        .expect("the authority-boundary prelude should parse");
    let primary = parse_plain_module(&mut sources, "foreign-primary.lace", primary_source)
        .expect("the valid primary sibling should parse");
    let primary_modules = [ModuleSyntaxInput::new(0, primary.module())];

    let error = check_modules_with_prelude_and_scraps(
        KernelSyntaxInput::new(kernel.module()),
        PreludeSyntaxInput::new(prelude.module()),
        &primary_modules,
        &[],
        &[],
    )
    .expect_err("prelude source must not acquire foreign-linkage authority");
    let diagnostic = only_diagnostic(&error);

    assert_eq!(
        diagnostic.message(),
        "the compiler prelude cannot declare foreign functions",
    );
    assert_span_matches(diagnostic.primary().span(), &prelude_source, "foreign", 0);
}

// ## Logical, Lowering, And Compatibility Views
//
// The logical signature answers Lace lookup and type checking. The lowering
// signature identifies which already-evaluated logical operands have native
// payloads. The ordinal-free projection is the shape later used for symbol
// compatibility; labels and erased logical ordinals belong in neither ABI
// type sequence.

#[test]
fn admitted_carriers_publish_one_exact_identity_and_three_signature_views() {
    if !host_supports_c_and_posix_foreign_calls() {
        return;
    }
    let source = "import C\n\
                  import POSIX\n\
                  alias CInt = C.Int\n\
                  alias CSize = C.Size\n\
                  foreign(\"C\", symbol: \"lace_exchange\") unsafe func exchange(\
                      first leading: Unit,\
                      in descriptor: CInt,\
                      middle separator: Unit,\
                      count: CSize,\
                      raw: C.RawPtr,\
                      typed: C.Ptr<C.Int>,\
                      nested: C.Ptr<C.Ptr<C.Size>>,\
                      status: POSIX.SSize\
                  ) -> C.Int;\n";
    let checked = check_target_program(source);
    let hir = only_foreign_hir(&checked);
    let id: ForeignFunctionID = hir.foreign_function();
    let foreign = checked
        .foreign_function(id)
        .expect("the HIR identity should resolve through the program-owned store");

    assert_eq!(foreign_store(&checked).declaration_count(), 1);
    assert_eq!(foreign.id(), id);
    assert_eq!(foreign.declaration(), hir.declaration());
    assert_eq!(foreign.module(), checked.primary_module().id());
    assert_eq!(foreign.declaration_span(), hir.declaration_span());
    assert_eq!(foreign.name_span(), hir.name_span());
    assert_eq!(foreign.signature_span(), hir.signature_span());
    assert_eq!(foreign.terminator_span(), hir.terminator_span());
    assert_eq!(foreign.signature(), hir.signature());
    assert_eq!(foreign.linkage(), hir.linkage());
    assert_eq!(
        foreign.abi_lowering_signature(),
        hir.abi_lowering_signature(),
    );
    assert_eq!(
        foreign.abi_compatibility_signature(),
        hir.abi_compatibility_signature(),
    );

    let content = checked
        .declarations()
        .content(foreign.declaration().content())
        .expect("the exact foreign DeclRef should resolve through declaration content");
    let DeclContentKind::ForeignFunction(content) = content.kind() else {
        panic!("a foreign declaration must not impersonate an ordinary function");
    };
    assert_eq!(content.foreign_function(), id);
    assert!(checked
        .function_definition(foreign.declaration().content())
        .is_none());
    assert!(checked.primary_hir_module().declarations().is_empty());

    let logical = foreign.signature();
    assert_eq!(logical.parameters().len(), 8);
    assert_eq!(
        logical
            .parameters()
            .iter()
            .map(|parameter| parameter.external_label())
            .collect::<Vec<_>>(),
        [
            Some("first"),
            Some("in"),
            Some("middle"),
            None,
            None,
            None,
            None,
            None,
        ],
    );
    assert_eq!(
        logical.parameters()[0].checked_type(),
        checked.types().unit()
    );
    assert_eq!(
        logical.parameters()[2].checked_type(),
        checked.types().unit()
    );
    assert_eq!(logical.effects(), CallableEffects::UNSAFE);

    let parameters = hir.parameters();
    assert_eq!(parameters.len(), logical.parameters().len());
    assert_eq!(parameters[0].internal_name(), "leading");
    assert_eq!(parameters[0].external_label().unwrap(), "first");
    assert_eq!(parameters[1].internal_name(), "descriptor");
    assert_eq!(parameters[1].external_label().unwrap(), "in");
    assert_eq!(parameters[2].internal_name(), "separator");

    let target = checked.target_description();
    let c_abi = target
        .c_abi()
        .expect("the C test target should expose ABI facts");
    let posix_abi = target
        .posix_abi()
        .expect("the POSIX test target should expose ABI facts");
    let lowering: &ForeignABILoweringSignature = foreign.abi_lowering_signature();
    let compatibility: &ForeignABICompatibilitySignature = foreign.abi_compatibility_signature();
    let slots = lowering.parameters();
    assert_eq!(
        slots
            .iter()
            .map(|slot| slot.logical_parameter_ordinal())
            .collect::<Vec<_>>(),
        [1, 3, 4, 5, 6, 7],
    );
    assert_eq!(
        slots[0].abi_type(),
        ForeignABIValueType::Integer(c_abi.int())
    );
    assert_eq!(
        slots[1].abi_type(),
        ForeignABIValueType::Integer(c_abi.size())
    );
    for slot in &slots[2..5] {
        assert_eq!(
            slot.abi_type(),
            ForeignABIValueType::Pointer(c_abi.pointer())
        );
    }
    assert_eq!(
        slots[5].abi_type(),
        ForeignABIValueType::Integer(posix_abi.ssize()),
    );
    assert_eq!(
        lowering.result(),
        ForeignABIResult::Direct(ForeignABIValueType::Integer(c_abi.int())),
    );
    assert_eq!(
        compatibility.parameter_types(),
        slots.iter().map(|slot| slot.abi_type()).collect::<Vec<_>>(),
    );
    assert_eq!(compatibility.result(), lowering.result(),);
}

#[test]
fn unit_parameter_count_stays_logical_while_abi_compatibility_erases_it() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let checked = check_plain(
        "foreign(\"C\", symbol: \"zero\") unsafe func zero();\n\
         foreign(\"C\", symbol: \"one\") unsafe func one(in value: Unit) -> Unit;\n",
    );
    let [zero_hir, one_hir] = checked.primary_hir_module().foreign_functions() else {
        panic!("the fixture should preserve both foreign declarations in source order");
    };
    let zero = checked
        .foreign_function(zero_hir.foreign_function())
        .unwrap();
    let one = checked
        .foreign_function(one_hir.foreign_function())
        .unwrap();

    assert_ne!(zero.signature(), one.signature());
    assert_eq!(zero.signature().parameters(), []);
    assert_eq!(one.signature().parameters().len(), 1);
    assert_eq!(one.signature().parameters()[0].external_label(), Some("in"));
    assert_eq!(
        one.signature().parameters()[0].checked_type(),
        checked.types().unit()
    );
    assert_eq!(zero.abi_lowering_signature().parameters(), []);
    assert_eq!(one.abi_lowering_signature().parameters(), []);
    assert_eq!(
        zero.abi_lowering_signature().result(),
        ForeignABIResult::Void,
    );
    assert_eq!(
        one.abi_lowering_signature().result(),
        ForeignABIResult::Void,
    );
    assert_eq!(
        zero.abi_compatibility_signature(),
        one.abi_compatibility_signature(),
        "logical Unit arity must not leak into symbol compatibility",
    );
}

#[test]
fn equal_decoded_symbols_with_incompatible_abi_shapes_reject_program_publication() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let error = check_target_program_error(
        "import C\n\
         foreign(\"C\", symbol: \"shared_é\") unsafe func narrow(value: C.Int) -> C.Int;\n\
         foreign(\"\\u{43}\", symbol: \"shared_\\u{e9}\") unsafe func wide(value: C.Size);\n",
    );
    let [diagnostic] = error.diagnostics() else {
        panic!("the later incompatible occurrence should produce one diagnostic");
    };
    assert!(diagnostic.message().contains("shared_é"));
    assert_eq!(diagnostic.secondary_labels().len(), 1);
    assert!(diagnostic
        .notes()
        .iter()
        .any(|note| note.message().contains("ABI result")));
    assert!(diagnostic
        .notes()
        .iter()
        .any(|note| note.message().contains("ABI parameter slot 1")));
}

#[test]
fn foreign_function_ids_are_rejected_by_a_different_checked_program() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let first = check_plain("foreign(\"C\", symbol: \"first_symbol\") unsafe func first();\n");
    let second = check_plain("foreign(\"C\", symbol: \"second_symbol\") unsafe func second();\n");
    let first_id = only_foreign(&first).id();

    assert!(second.foreign_function(first_id).is_none());
    assert!(second.foreign_functions().get(first_id).is_none());
}

// ## Calls Reuse Ordinary Lookup, Labels, And Effects

#[test]
fn an_authorized_call_retains_the_exact_foreign_callee_and_every_logical_argument() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let source = "import C\n\
                  foreign(\"C\", symbol: \"dispatch\") unsafe func dispatch(\
                      in first: Unit,\
                      number value: C.Int,\
                      middle second: Unit,\
                      size count: C.Size,\
                      last third: Unit\
                  );\n\
                  func before() -> Unit { return }\n\
                  func between() -> Unit { return }\n\
                  func after() -> Unit { return }\n\
                  func invoke(value: C.Int, count: C.Size) -> Unit {\n\
                      unsafe dispatch(\
                          in: before(),\
                          number: value,\
                          middle: between(),\
                          size: count,\
                          last: after()\
                      )\n\
                      return\n\
                  }\n";
    let checked = check_target_program(source);
    let foreign = only_foreign(&checked);
    let invoke = function_named(&checked, "invoke");
    let call = expression_statement_call(invoke);

    assert_eq!(call.callee(), foreign.declaration());
    assert_eq!(call.checked_type(), checked.types().unit());
    let HIRCallAuthorization::ExplicitUnsafe { marker_span } = call.authorization() else {
        panic!("the selected unsafe foreign callable needs exact authorization evidence");
    };
    assert_span_matches(marker_span, source, "unsafe", 1);
    assert_eq!(call.arguments().len(), 5);
    assert_eq!(
        nested_call(call.arguments()[0].value()).callee(),
        function_named(&checked, "before").declaration(),
    );
    assert_eq!(
        nested_call(call.arguments()[2].value()).callee(),
        function_named(&checked, "between").declaration(),
    );
    assert_eq!(
        nested_call(call.arguments()[4].value()).callee(),
        function_named(&checked, "after").declaration(),
    );
    assert_eq!(
        foreign
            .abi_lowering_signature()
            .parameters()
            .iter()
            .map(|slot| slot.logical_parameter_ordinal())
            .collect::<Vec<_>>(),
        [1, 3],
        "ABI erasure must not decide which logical argument expressions exist",
    );
}

#[test]
fn effect_authorization_partitions_ordinary_and_foreign_overloads() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let source = "func choose(in value: Unit) -> Unit { return }\n\
                  foreign(\"C\", symbol: \"choose_unsafe\") unsafe func choose(in value: Unit);\n\
                  func safe_use(value: Unit) -> Unit { return choose(in: value) }\n\
                  func foreign_use(value: Unit) -> Unit { return unsafe choose(in: value) }\n";
    let checked = check_plain(source);
    let foreign = only_foreign(&checked);
    let safe_call = returned_call(function_named(&checked, "safe_use"));
    let foreign_call = returned_call(function_named(&checked, "foreign_use"));

    assert_ne!(safe_call.callee(), foreign.declaration());
    assert_eq!(safe_call.authorization(), HIRCallAuthorization::Unmarked);
    assert_eq!(foreign_call.callee(), foreign.declaration());
    assert!(matches!(
        foreign_call.authorization(),
        HIRCallAuthorization::ExplicitUnsafe { .. }
    ));
}

#[test]
fn an_exact_foreign_requirement_match_enters_checked_conformance_evidence() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let source = "foreign(\"C\", symbol: \"release_symbol\") unsafe func release();\n\
                  interface Resource { unsafe func release() -> Unit }\n\
                  implement Resource for Int32 {}\n\
                  func retain<T: Resource>(value: T) -> T { return value }\n\
                  func use(value: Int32) -> Int32 { return retain(value) }\n";
    let checked = check_plain(source);
    let foreign = only_foreign(&checked);
    let call = returned_call(function_named(&checked, "use"));
    let [ConformanceEvidence::Concrete(witness)] = call.evidence_arguments() else {
        panic!("the concrete Resource application should retain one selected witness");
    };
    let witness = checked
        .protocols()
        .witness(*witness)
        .expect("checked HIR evidence should resolve through the protocol store");
    let [mapping] = witness.requirement_implementations() else {
        panic!("Resource evidence should map its sole requirement");
    };

    assert_eq!(
        mapping.implementation(),
        foreign.declaration(),
        "the witness must retain the exact selected foreign declaration",
    );
    let content = checked
        .declarations()
        .content(mapping.implementation().content())
        .expect("the selected foreign declaration should remain indexed");
    let DeclContentKind::ForeignFunction(selected) = content.kind() else {
        panic!("the witness target should remain a distinct foreign callable");
    };
    assert_eq!(selected.foreign_function(), foreign.id());
    assert_eq!(foreign.signature().effects(), CallableEffects::UNSAFE);
    assert_eq!(foreign.linkage().symbol().as_bytes(), b"release_symbol");
}

#[test]
fn an_exact_compiler_operation_requirement_match_enters_checked_conformance_evidence() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let c_source = format!(
        "{C_SOURCE}\
         interface TargetEquality {{\n\
             func equal(left lhs: Int, right rhs: Int) -> Bool\n\
         }}\n\
         implement TargetEquality for Unit {{}}\n\
         func retain<T: TargetEquality>(value: T) -> T {{ return value }}\n"
    );
    let checked = check_program_with_environment_sources(
        &c_source,
        POSIX_SOURCE,
        "import C\n\
         func use(value: Unit) -> Unit { return C.retain(value) }\n",
    )
    .expect("an authenticated target operation may satisfy an exact callable requirement");
    let call = returned_call(function_named(&checked, "use"));
    let [ConformanceEvidence::Concrete(witness)] = call.evidence_arguments() else {
        panic!("the concrete TargetEquality application should retain one selected witness");
    };
    let witness = checked
        .protocols()
        .witness(*witness)
        .expect("checked HIR evidence should resolve through the protocol store");
    let [mapping] = witness.requirement_implementations() else {
        panic!("TargetEquality evidence should map its sole requirement");
    };
    let operation = checked
        .target_facilities()
        .operation(TargetOperation::CEqual)
        .expect("the C environment should authenticate C.equal");

    assert_eq!(
        mapping.implementation(),
        operation.declaration(),
        "the witness must retain the exact authenticated target operation",
    );
    let content = checked
        .declarations()
        .content(mapping.implementation().content())
        .expect("the selected target operation should remain indexed");
    let DeclContentKind::CompilerOperation(selected) = content.kind() else {
        panic!("the witness target should remain a distinct target operation");
    };
    assert_eq!(selected.operation(), operation.id());
    assert_eq!(operation.signature().effects(), CallableEffects::SAFE);
}

#[test]
fn an_ordinary_unsafe_function_and_equivalent_foreign_function_redeclare_each_other() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let error = check_plain_error(
        "unsafe func collide(value: Unit) -> Unit { return }\n\
         foreign(\"C\", symbol: \"collide_external\") unsafe func collide(value: Unit);\n",
    );

    assert_eq!(
        error
            .diagnostics()
            .iter()
            .map(|diagnostic| diagnostic.message())
            .collect::<Vec<_>>(),
        ["duplicate declaration `collide`"],
        "foreign declarations participate in ordinary redeclaration validation",
    );
}

#[test]
fn a_qualified_call_selects_foreign_identity_from_an_imported_environment_module() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let c_source = format!(
        "{C_SOURCE}\
         foreign(\"C\", symbol: \"c_external\") unsafe func external(in value: Int) -> Int;\n"
    );
    let checked = check_program_with_environment_sources(
        &c_source,
        POSIX_SOURCE,
        "import C\n\
         func invoke(value: C.Int) -> C.Int { return unsafe C.external(in: value) }\n",
    )
    .expect("an imported environment foreign declaration should be callable");
    let c_module = checked
        .environment_module(EnvironmentModuleRole::C)
        .expect("the written import should activate exact C module identity");
    let [foreign_hir] = c_module
        .hir()
        .expect("the imported C module should retain HIR")
        .foreign_functions()
    else {
        panic!("the C module should retain its one foreign declaration");
    };
    let foreign = checked
        .foreign_function(foreign_hir.foreign_function())
        .unwrap();
    let call = returned_call(function_named(&checked, "invoke"));

    assert_eq!(foreign.module(), c_module.id());
    assert_eq!(call.callee(), foreign.declaration());
    assert_eq!(call.callee_name(), "C.external");
    assert!(matches!(
        call.authorization(),
        HIRCallAuthorization::ExplicitUnsafe { .. }
    ));
}

#[test]
fn an_unmarked_foreign_call_uses_the_ordinary_unsafe_diagnostic() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let text = "foreign(\"C\", symbol: \"tick\") unsafe func tick();\n\
                func invoke() -> Unit { return tick() }\n";
    let error = check_plain_error(text);
    let diagnostic = only_diagnostic(&error);

    assert_eq!(
        diagnostic.message(),
        "call to unsafe function `tick` requires an `unsafe` marker",
    );
    assert_span_matches(diagnostic.primary().span(), text, "tick", 2);
}

// ## Invalid Declarations Fail Before Publication Or Body Cascades

#[test]
fn foreign_surface_restrictions_are_owned_by_semantic_preflight() {
    for (text, message) in [
        (
            "foreign(\"C\", symbol: \"generic\") unsafe func generic<T: Type>(value: T) -> T;\n",
            "foreign function declarations cannot be generic",
        ),
        (
            "foreign(\"C\", symbol: \"receiver\") unsafe func receiver(this);\n",
            "foreign function declarations cannot declare a `this` receiver",
        ),
        (
            "foreign(\"C\", symbol: \"receiver\") unsafe func receiver(this: Unit);\n",
            "foreign function declarations cannot declare a `this` receiver",
        ),
        (
            "foreign(\"C\", symbol: \"receiver\") unsafe func receiver(to this: Unit);\n",
            "foreign function declarations cannot declare a `this` receiver",
        ),
    ] {
        let error = check_plain_error(text);
        assert_eq!(only_diagnostic(&error).message(), message);
    }
}

#[test]
fn this_is_valid_as_an_external_label_when_the_internal_name_is_not_a_receiver() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let checked = check_plain(
        "foreign(\"C\", symbol: \"labeled\") unsafe func labeled(this value: Unit);\n\
         func invoke(value: Unit) -> Unit { return unsafe labeled(this: value) }\n",
    );
    let foreign = only_foreign(&checked);

    assert_eq!(foreign.parameters()[0].external_label(), Some("this"));
    assert_eq!(foreign.parameters()[0].internal_name(), "value");
    assert_eq!(
        returned_call(function_named(&checked, "invoke")).callee(),
        foreign.declaration(),
    );
}

#[test]
fn forward_aliases_normalize_before_foreign_abi_admissibility() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let checked = check_target_program(
        "import C\n\
         foreign(\"C\", symbol: \"identity\") unsafe func identity(value: CInt) -> CInt;\n\
         alias CInt = C.Int\n",
    );
    let foreign = only_foreign(&checked);
    let c_int = checked
        .target_facilities()
        .carrier(TargetCarrier::CInt)
        .expect("the exact imported C.Int carrier should authenticate")
        .checked_type();

    assert_eq!(foreign.signature().parameters()[0].checked_type(), c_int);
    assert_eq!(foreign.signature().return_type(), c_int);
}

#[test]
fn an_unknown_foreign_parameter_type_does_not_add_an_abi_diagnostic_or_call_cascade() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let error = check_plain_error(
        "foreign(\"C\", symbol: \"good\") unsafe func good();\n\
         foreign(\"C\", symbol: \"bad\") unsafe func bad(value: Missing);\n\
         func invoke() -> Unit { return unsafe good() }\n",
    );

    assert_eq!(
        error
            .diagnostics()
            .iter()
            .map(|diagnostic| diagnostic.message())
            .collect::<Vec<_>>(),
        ["unknown type `Missing`"],
        "poisoned type resolution must suppress ABI and downstream call diagnostics",
    );
}

#[test]
fn surface_and_linkage_failures_precede_deeper_foreign_checks() {
    for (text, expected, offending) in [
        (
            r#"foreign("C", symbol: "bad\q") unsafe func invalid<T: Type>(value: T);
"#,
            "foreign function declarations cannot be generic",
            "<T: Type>",
        ),
        (
            r#"foreign("C", symbol: "é\q") unsafe func invalid(value: Missing);
"#,
            "unknown escape in string literal",
            r#"\q"#,
        ),
    ] {
        let error = check_plain_error(text);
        let diagnostic = only_diagnostic(&error);

        assert_eq!(diagnostic.message(), expected);
        assert_span_matches(diagnostic.primary().span(), text, offending, 0);
    }
}

#[test]
fn ordinary_lace_types_are_not_foreign_abi_carriers() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    for (declarations, checked_type_name) in [
        ("", "Int"),
        ("", "Int32"),
        ("", "Bool"),
        ("", "Func () -> Unit"),
        ("struct Empty {}\n", "Empty"),
        ("struct UnitBox { let value: Unit }\n", "UnitBox"),
    ] {
        let text = format!(
            "{declarations}foreign(\"C\", symbol: \"invalid\") unsafe func invalid(value: {checked_type_name});\n"
        );
        let error = check_plain_error(&text);
        let diagnostic = only_diagnostic(&error);

        assert_eq!(
            diagnostic.message(),
            format!("type `{checked_type_name}` is not admissible in a foreign function signature"),
        );
    }
}

#[test]
fn a_carrier_name_requires_its_exact_explicit_module_import() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let error = check_target_program_error(
        "foreign(\"C\", symbol: \"consume\") unsafe func consume(value: C.Int);\n",
    );
    let diagnostic = only_diagnostic(&error);

    assert_eq!(
        diagnostic.message(),
        "qualified type base `C` is not a visible module namespace",
    );
}

#[test]
fn one_invalid_foreign_declaration_aborts_the_batch_without_call_cascades() {
    let text = "foreign(\"C\", symbol: \"good\") unsafe func good();\n\
                foreign(\"C\", symbol: \"bad\") unsafe func bad<T: Type>(value: T);\n\
                func invoke() -> Unit { return unsafe good() }\n";
    let error = check_plain_error(text);

    assert_eq!(
        error
            .diagnostics()
            .iter()
            .map(|diagnostic| diagnostic.message())
            .collect::<Vec<_>>(),
        ["foreign function declarations cannot be generic"],
        "foreign preflight failure must suppress unknown-call and missing-signature cascades",
    );
}

#[test]
fn imported_module_names_still_conflict_with_same_root_foreign_declarations() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let error = check_target_program_error(
        "import C\nforeign(\"C\", symbol: \"foreign_C\") unsafe func C();\n",
    );
    let diagnostic = error
        .diagnostics()
        .iter()
        .find(|diagnostic| {
            diagnostic.message()
                == "module namespace `C` conflicts with a declaration of the same name"
        })
        .expect("foreign indexing must participate in import namespace collision checking");

    assert!(diagnostic
        .secondary_labels()
        .iter()
        .any(|label| label.message() == "same-root declaration is here"));
}

// ## Public-Boundary Fixture Support

fn host_supports_c_foreign_calls() -> bool {
    let target = resolve_target(Target::Host);
    target.c_abi().is_some()
        && target
            .supported_foreign_calling_conventions()
            .contains(&ForeignCallingConvention::C)
}

fn host_supports_c_and_posix_foreign_calls() -> bool {
    host_supports_c_foreign_calls() && resolve_target(Target::Host).posix_abi().is_some()
}

fn foreign_store(program: &CheckedProgram) -> &ForeignFunctionStore {
    program.foreign_functions()
}

fn only_foreign(program: &CheckedProgram) -> &lace_sema::CheckedForeignFunction {
    let hir = only_foreign_hir(program);
    program
        .foreign_function(hir.foreign_function())
        .expect("the sole HIR foreign identity should resolve")
}

fn only_foreign_hir(program: &CheckedProgram) -> &lace_sema::HIRForeignFunction {
    let [foreign] = program.primary_hir_module().foreign_functions() else {
        panic!("the fixture should retain exactly one foreign HIR declaration");
    };
    foreign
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
        .unwrap_or_else(|| panic!("expected ordinary function `{name}`"))
}

fn returned_call(function: &HIRFunction) -> &HIRCallExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the fixture function should contain one return statement");
    };
    nested_call(statement.expression())
}

fn expression_statement_call(function: &HIRFunction) -> &HIRCallExpression {
    let [HIRStatement::Expression(statement), HIRStatement::Return(_)] =
        function.body().statements()
    else {
        panic!("the caller should retain one call statement followed by a bare return");
    };
    nested_call(statement.expression())
}

fn nested_call(mut expression: &HIRExpression) -> &HIRCallExpression {
    while let HIRExpression::Coercion(coercion) = expression {
        let TypeConvertibilityWitness::Identity(_) = coercion.witness() else {
            break;
        };
        expression = coercion.operand();
    }
    let HIRExpression::Call(call) = expression else {
        panic!("the checked expression should retain one exact direct call");
    };
    call
}

fn only_diagnostic(error: &SemanticError) -> &lace_diagnostics::Diagnostic {
    let [diagnostic] = error.diagnostics() else {
        panic!("the focused invalid fixture should produce one diagnostic");
    };
    diagnostic
}

fn assert_span_matches(span: Span, text: &str, spelling: &str, ordinal: usize) {
    let start = text
        .match_indices(spelling)
        .nth(ordinal)
        .map(|(start, _)| start)
        .unwrap_or_else(|| panic!("fixture should contain occurrence {ordinal} of `{spelling}`"));
    assert_eq!(span.start().offset(), start);
    assert_eq!(span.len(), spelling.len());
}

fn check_plain(text: &str) -> CheckedProgram {
    let module = StandardKernelModule::parse(file!(), text);
    check_module(module.kernel_input(), module.module())
        .expect("the foreign semantic contract fixture should check")
}

fn check_plain_error(text: &str) -> SemanticError {
    let module = StandardKernelModule::parse(file!(), text);
    check_module(module.kernel_input(), module.module())
        .expect_err("the invalid foreign semantic contract fixture should fail")
}

fn check_literate_foreign(
    texts: &[&str; 2],
    nested_in_implementation: bool,
) -> (Result<CheckedProgram, SemanticError>, SourceID) {
    let mut environment = StandardKernelEnvironment::new();
    let lexed = texts
        .iter()
        .enumerate()
        .map(|(index, text)| {
            let source_id = environment
                .sources_mut()
                .add_source(format!("foreign-literate-{index}.lace"), *text);
            let source = environment
                .sources()
                .source(source_id)
                .expect("the registered literate block should exist");
            let span = source
                .span(BytePosition::new(0), source.text().end_position())
                .expect("the literate block should form one source span");
            lace_lex::lex_code_block(source, span).expect("the literate block should lex")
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
    let module = lace_syntax::parse_module_chunk(
        &lexed[0],
        chunks[0]
            .module_chunk()
            .expect("the reference block should contain module syntax"),
    )
    .expect("the declaration scrap reference should parse");
    let reference = if nested_in_implementation {
        let [DeclarationSyntax::Foreign(_), DeclarationSyntax::Implementation(implementation)] =
            module.declarations()
        else {
            panic!("the nested fixture should retain its valid sibling and implementation");
        };
        let [DeclarationSyntax::ScrapReference(reference)] = implementation.body().declarations()
        else {
            panic!("the implementation should retain one declaration scrap reference");
        };
        reference
    } else {
        let [DeclarationSyntax::ScrapReference(reference)] = module.declarations() else {
            panic!("the module-root fixture should retain one declaration scrap reference");
        };
        reference
    };
    let parsed_reference = parse_resolved_declaration_scrap_reference(&lexed, &graph, 0, reference)
        .expect("the broad declaration scrap definition should parse");
    let modules = [ModuleSyntaxInput::new(0, &module)];
    let declaration_scraps = [parsed_reference];
    let definition_source = lexed[1].span().source_id();
    let result = check_modules_with_scrap_input(
        environment.kernel_input(),
        &modules,
        ParsedScrapSyntaxInput::new(&declaration_scraps, &[], &[]),
    );

    (result, definition_source)
}

fn check_target_program(text: &str) -> CheckedProgram {
    check_target_program_result(text).expect("the foreign target-carrier fixture should check")
}

fn check_target_program_error(text: &str) -> SemanticError {
    match check_target_program_result(text)
        .expect_err("the invalid foreign target-carrier fixture should fail")
    {
        SemanticProgramCheckError::Semantic(error) => error,
        other => panic!("the fixture expected source diagnostics, found {other}"),
    }
}

fn check_target_program_result(text: &str) -> Result<CheckedProgram, SemanticProgramCheckError> {
    check_program_with_environment_sources(C_SOURCE, POSIX_SOURCE, text)
}

fn check_program_with_environment_sources(
    c_source: &str,
    posix_source: &str,
    primary_source: &str,
) -> Result<CheckedProgram, SemanticProgramCheckError> {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let c = parse_plain_module(&mut sources, "foreign-contract-c.lace", c_source)
        .expect("the complete C target component should parse");
    let posix = parse_plain_module(&mut sources, "foreign-contract-posix.lace", posix_source)
        .expect("the complete POSIX target component should parse");
    let primary = parse_plain_module(
        &mut sources,
        "foreign-contract-primary.lace",
        primary_source,
    )
    .expect("the foreign contract primary source should parse");
    let c_chunks = [ModuleSyntaxInput::new(0, c.module())];
    let posix_chunks = [ModuleSyntaxInput::new(1, posix.module())];
    let primary_chunks = [ModuleSyntaxInput::new(2, primary.module())];
    let environment_modules = [
        EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::C,
            LogicalModuleSyntaxInput::new("C", &c_chunks),
        ),
        EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::POSIX,
            LogicalModuleSyntaxInput::new("POSIX", &posix_chunks),
        ),
    ];
    let known_modules = [
        KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C"),
        KnownEnvironmentModule::new(EnvironmentModuleRole::POSIX, "POSIX"),
    ];
    let available_modules = [EnvironmentModuleRole::C, EnvironmentModuleRole::POSIX];

    check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new_for_target(
            resolve_target(Target::Host),
            None,
            &environment_modules,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&known_modules)
        .with_available_environment_modules(&available_modules),
    )
}
