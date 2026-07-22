//! Public contracts for artifact-wide foreign-symbol compatibility.
//!
//! A source-declared foreign function has both a logical Lace signature and a
//! target-authenticated ABI shape. Linkage compatibility is concerned only
//! with the latter: every declaration of the same decoded symbol in an
//! artifact must agree about what crosses the selected ABI, even when the
//! declarations use different Lace names, labels, aliases, or erased `Unit`
//! positions. These tests exercise both semantic-program integration and the
//! phase-neutral ordered validator intended for future multi-input artifacts.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::{parse_plain_module, ParsedPlainModule};
use lace_sema::{
    check_semantic_program, validate_foreign_symbol_contracts,
    CheckedForeignSymbolContractOccurrence, CheckedProgram, EnvironmentModuleRole,
    EnvironmentModuleSyntaxInput, ForeignABIResult, ForeignABIValueType,
    ForeignSymbolContractDifference, KnownEnvironmentModule, LogicalModuleSyntaxInput,
    ModuleSyntaxInput, ParsedScrapSyntaxInput, SemanticError, SemanticProgramCheckError,
    SemanticProgramInput,
};
use lace_source::{SourceManager, Span};
use lace_target::{resolve_target, ForeignCallingConvention, Target};

const C_SOURCE: &str = "target(c_int) type Int;\n\
                        target(c_size) type Size;\n\
                        target(c_raw_pointer) type RawPtr;\n\
                        target(c_pointer) type Ptr<T>;\n\
                        target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Bool;\n";
const POSIX_SOURCE: &str = "target(posix_ssize) type SSize;\n";

// ## Compatibility Discards Logical-Only Structure
//
// The public occurrence stream is already in artifact comparison order. Its
// ABI view must not re-introduce logical parameter ordinals or source naming
// details that later implementation intentionally removed.

#[test]
fn compatible_exact_symbols_ignore_names_labels_aliases_and_erased_unit_positions() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let source = r#"import C
alias Descriptor = C.Int
foreign("C", symbol: "shared_é") unsafe func first(
    before ignored_before: Unit,
    in descriptor: Descriptor,
    middle ignored_middle: Unit,
    raw untyped: C.RawPtr,
    typed concrete: C.Ptr<C.Int>,
    after ignored_after: Unit
);
foreign("\u{43}", symbol: "shared_\u{e9}") unsafe func second(
    input other_descriptor: C.Int,
    pointer other_typed: C.Ptr<C.Int>,
    address other_address: C.RawPtr
) -> Unit;
"#;
    let checked = check_target_program(source);
    let occurrences = checked
        .foreign_symbol_contract_occurrences()
        .collect::<Vec<_>>();

    let [first, second] = occurrences.as_slice() else {
        panic!("both compatible declarations should remain distinct occurrences");
    };
    assert_eq!(first.symbol().as_bytes(), b"shared_\xc3\xa9");
    assert_eq!(first.symbol(), second.symbol());
    assert_eq!(first.target_description(), checked.target_description());
    assert_eq!(first.calling_convention(), ForeignCallingConvention::C);
    assert_eq!(
        first.abi_compatibility_signature(),
        second.abi_compatibility_signature(),
    );
    assert_eq!(first.origin().module(), checked.primary_module().id());
    assert_eq!(second.origin().module(), checked.primary_module().id());
    assert_ne!(
        first.origin().foreign_function(),
        second.origin().foreign_function(),
        "compatible linkage does not merge distinct Lace declarations",
    );
    assert!(validate_foreign_symbol_contracts(occurrences).is_ok());
}

#[test]
fn zero_parameters_and_several_direct_unit_parameters_share_the_void_contract() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let checked = check_target_program(
        "foreign(\"C\", symbol: \"unit_only\") unsafe func zero() -> Unit;\n\
         foreign(\"C\", symbol: \"unit_only\") unsafe func several(\
             first before: Unit,\
             in middle: Unit,\
             last after: Unit\
         );\n",
    );
    let declarations = checked
        .foreign_functions()
        .declarations()
        .collect::<Vec<_>>();
    let [zero, several] = declarations.as_slice() else {
        panic!("the fixture should retain both distinct logical declarations");
    };

    assert!(zero.signature().parameters().is_empty());
    assert_eq!(several.signature().parameters().len(), 3);
    assert_eq!(
        several
            .parameters()
            .iter()
            .map(|parameter| parameter.external_label())
            .collect::<Vec<_>>(),
        [Some("first"), Some("in"), Some("last")],
    );
    assert_eq!(
        zero.abi_compatibility_signature(),
        several.abi_compatibility_signature(),
    );
    assert_eq!(zero.abi_compatibility_signature().parameter_types(), []);
    assert_eq!(
        zero.abi_compatibility_signature().result(),
        ForeignABIResult::Void,
    );
}

#[test]
fn byte_distinct_unicode_symbols_do_not_share_a_contract_bucket() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let checked = check_target_program(
        "import C\n\
         foreign(\"C\", symbol: \"café\") unsafe func composed() -> C.Int;\n\
         foreign(\"C\", symbol: \"cafe\\u{301}\") unsafe func decomposed() -> C.Size;\n",
    );
    let occurrences = checked
        .foreign_symbol_contract_occurrences()
        .collect::<Vec<_>>();

    assert_eq!(occurrences.len(), 2);
    assert_ne!(occurrences[0].symbol(), occurrences[1].symbol());
    assert_ne!(
        occurrences[0].abi_compatibility_signature(),
        occurrences[1].abi_compatibility_signature(),
    );
    assert!(validate_foreign_symbol_contracts(occurrences).is_ok());
}

// ## The Validator Owns Explicit Artifact-Unit Order
//
// Today one semantic program is one compilation input. The validator accepts
// caller-ordered occurrences instead of depending on that temporary boundary,
// so a later artifact assembler can flatten several independently checked
// inputs without recreating compatibility logic.

#[test]
fn independent_programs_can_supply_compatible_occurrences_to_one_validator() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let (first, second) = check_two_programs_with_shared_sources(
        "import C\nforeign(\"C\", symbol: \"shared_pointer\") unsafe func first(before: Unit, value: C.RawPtr);\n",
        "import C\nforeign(\"C\", symbol: \"shared_pointer\") unsafe func second(in ignored: Unit, pointer: C.Ptr<C.Int>, after: Unit);\n",
    );

    let first_occurrence = only_occurrence(&first);
    let second_occurrence = only_occurrence(&second);
    assert_eq!(
        first_occurrence.abi_compatibility_signature(),
        second_occurrence.abi_compatibility_signature(),
    );
    assert_ne!(
        first_occurrence.origin().program(),
        second_occurrence.origin().program(),
        "independent semantic checks retain distinct origin owners",
    );
    assert!(first_occurrence
        .origin()
        .foreign_function()
        .belongs_to_program(first_occurrence.origin().program()));
    assert!(!first_occurrence
        .origin()
        .foreign_function()
        .belongs_to_program(second_occurrence.origin().program()));
    assert!(validate_foreign_symbol_contracts(
        first
            .foreign_symbol_contract_occurrences()
            .chain(second.foreign_symbol_contract_occurrences()),
    )
    .is_ok());
}

#[test]
fn conflicts_report_every_difference_in_stable_abi_order() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let (first, conflicting) = check_two_programs_with_shared_sources(
        "import C\nforeign(\"C\", symbol: \"changed_shape\") unsafe func first(value: C.Int) -> C.Int;\n",
        "import C\nforeign(\"C\", symbol: \"changed_shape\") unsafe func second(value: C.Size, extra: C.Int);\n",
    );
    let target = first.target_description();
    let c_abi = target
        .c_abi()
        .expect("the guarded target should expose C ABI facts");
    let int = ForeignABIValueType::Integer(c_abi.int());
    let size = ForeignABIValueType::Integer(c_abi.size());

    let conflicts = validate_foreign_symbol_contracts(
        first
            .foreign_symbol_contract_occurrences()
            .chain(conflicting.foreign_symbol_contract_occurrences()),
    )
    .expect_err("the same symbol cannot acquire a different ABI shape");
    let [conflict] = conflicts.conflicts() else {
        panic!("one later incompatible occurrence should produce one conflict");
    };
    assert_eq!(
        conflict.first().origin().program(),
        only_occurrence(&first).origin().program()
    );
    assert_eq!(
        conflict.conflicting().origin().program(),
        only_occurrence(&conflicting).origin().program(),
    );
    assert_eq!(
        conflict.differences(),
        [
            ForeignSymbolContractDifference::Result {
                first: ForeignABIResult::Direct(int),
                conflicting: ForeignABIResult::Void,
            },
            ForeignSymbolContractDifference::ParameterCount {
                first: 1,
                conflicting: 2,
            },
            ForeignSymbolContractDifference::ParameterType {
                abi_slot: 1,
                first: int,
                conflicting: size,
            },
        ],
        "result, arity, then each shared ABI slot is the diagnostic order",
    );

    let reversed = validate_foreign_symbol_contracts(
        conflicting
            .foreign_symbol_contract_occurrences()
            .chain(first.foreign_symbol_contract_occurrences()),
    )
    .expect_err("reversing artifact units changes ownership, not compatibility");
    let [reversed] = reversed.conflicts() else {
        panic!("the reversed stream should retain one conflict");
    };
    assert_eq!(
        reversed.first().origin().program(),
        only_occurrence(&conflicting).origin().program(),
    );
    assert_eq!(
        reversed.conflicting().origin().program(),
        only_occurrence(&first).origin().program(),
    );
    assert_eq!(reversed.first().symbol(), reversed.conflicting().symbol());
    assert_eq!(
        reversed.differences(),
        [
            ForeignSymbolContractDifference::Result {
                first: ForeignABIResult::Void,
                conflicting: ForeignABIResult::Direct(int),
            },
            ForeignSymbolContractDifference::ParameterCount {
                first: 2,
                conflicting: 1,
            },
            ForeignSymbolContractDifference::ParameterType {
                abi_slot: 1,
                first: size,
                conflicting: int,
            },
        ],
    );
}

#[test]
fn every_later_incompatible_occurrence_is_anchored_to_the_first() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let (first, second, third) = check_three_programs_with_shared_sources(
        "import C\nforeign(\"C\", symbol: \"common\") unsafe func first(value: C.Int);\n",
        "import C\nforeign(\"C\", symbol: \"common\") unsafe func second(value: C.Size);\n",
        "foreign(\"C\", symbol: \"common\") unsafe func third();\n",
    );
    let first_id = only_occurrence(&first).origin().foreign_function();

    let conflicts = validate_foreign_symbol_contracts(
        first
            .foreign_symbol_contract_occurrences()
            .chain(second.foreign_symbol_contract_occurrences())
            .chain(third.foreign_symbol_contract_occurrences()),
    )
    .expect_err("both later declarations conflict with the first contract");

    assert_eq!(conflicts.conflicts().len(), 2);
    assert!(conflicts.conflicts().iter().all(|conflict| conflict
        .first()
        .origin()
        .foreign_function()
        == first_id));
    assert_eq!(
        conflicts.conflicts()[0]
            .conflicting()
            .origin()
            .foreign_function(),
        only_occurrence(&second).origin().foreign_function(),
    );
    assert_eq!(
        conflicts.conflicts()[1]
            .conflicting()
            .origin()
            .foreign_function(),
        only_occurrence(&third).origin().foreign_function(),
    );
}

#[test]
fn equally_sized_signed_and_unsigned_integer_carriers_still_conflict() {
    if !host_supports_c_and_posix_foreign_calls() {
        return;
    }
    let (unsigned, signed) = check_two_programs_with_shared_sources(
        "import C\nforeign(\"C\", symbol: \"signedness_matters\") unsafe func unsigned(value: C.Size);\n",
        "import POSIX\nforeign(\"C\", symbol: \"signedness_matters\") unsafe func signed(value: POSIX.SSize);\n",
    );
    let target = unsigned.target_description();
    let c_size_layout = target
        .c_abi()
        .expect("the guarded target should expose C ABI facts")
        .size();
    let posix_ssize_layout = target
        .posix_abi()
        .expect("the guarded target should expose POSIX ABI facts")
        .ssize();
    assert_eq!(c_size_layout.bit_width(), posix_ssize_layout.bit_width());
    assert_eq!(
        c_size_layout.alignment_in_bytes(),
        posix_ssize_layout.alignment_in_bytes(),
    );
    assert_ne!(
        c_size_layout.signedness(),
        posix_ssize_layout.signedness(),
        "signedness distinguishes otherwise equal physical integer layouts",
    );
    let c_size = ForeignABIValueType::Integer(c_size_layout);
    let posix_ssize = ForeignABIValueType::Integer(posix_ssize_layout);

    let conflicts = validate_foreign_symbol_contracts(
        unsigned
            .foreign_symbol_contract_occurrences()
            .chain(signed.foreign_symbol_contract_occurrences()),
    )
    .expect_err("same-width integer carriers with different signedness conflict");
    let [conflict] = conflicts.conflicts() else {
        panic!("the later signed declaration should produce one conflict");
    };
    assert_eq!(
        conflict.differences(),
        [ForeignSymbolContractDifference::ParameterType {
            abi_slot: 1,
            first: c_size,
            conflicting: posix_ssize,
        }],
    );
}

// ## Semantic Integration Uses Logical Inventory Order
//
// Every admitted logical module participates regardless of imports or lexical
// visibility. Physical source registration and hash-map iteration are not
// permitted to decide which declaration is the diagnostic anchor.

#[test]
fn environment_modules_are_compared_before_primary_source_even_with_later_source_ids() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let environment_source = format!(
        "{C_SOURCE}foreign(\"C\", symbol: \"cross_module\") unsafe func environment_contract();\n"
    );
    let primary_source =
        "foreign(\"C\", symbol: \"cross_module\") unsafe func primary_contract() -> Unit;\n";
    let compatible = check_cross_module_program_with_primary_registered_first(
        &environment_source,
        primary_source,
    )
    .expect("visibility is irrelevant to compatible artifact linkage");
    let occurrences = compatible
        .foreign_symbol_contract_occurrences()
        .collect::<Vec<_>>();
    assert_eq!(occurrences.len(), 2);
    assert_eq!(
        occurrences[0].origin().module(),
        compatible
            .environment_module(EnvironmentModuleRole::C)
            .expect("the C component should be admitted")
            .id(),
    );
    assert_eq!(
        occurrences[1].origin().module(),
        compatible.primary_module().id()
    );
    assert!(compatible
        .module_inventory()
        .module_imports()
        .direct_imports(compatible.primary_module().id())
        .next()
        .is_none());
    assert!(
        occurrences[1].origin().symbol_span().source_id().index()
            < occurrences[0].origin().symbol_span().source_id().index()
    );
}

#[test]
fn cross_module_conflict_labels_follow_inventory_order_not_source_id_or_visibility() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let environment_source = format!(
        "{C_SOURCE}foreign(\"C\", symbol: \"cross_module_conflict\") unsafe func environment_contract() -> Int;\n"
    );
    let primary_source =
        "foreign(\"C\", symbol: \"cross_module_conflict\") unsafe func primary_contract();\n";
    let error = check_cross_module_program_with_primary_registered_first(
        &environment_source,
        primary_source,
    )
    .expect_err("all admitted modules participate without an import edge");
    let error = semantic_source_error(error);
    let diagnostic = only_diagnostic(&error);

    assert!(diagnostic.message().contains("cross_module_conflict"));
    assert_span_matches(
        diagnostic.primary().span(),
        primary_source,
        "\"cross_module_conflict\"",
        0,
    );
    let [first] = diagnostic.secondary_labels() else {
        panic!("the first logical occurrence should be retained as secondary evidence");
    };
    assert_span_matches(
        first.span(),
        &environment_source,
        "\"cross_module_conflict\"",
        0,
    );
    assert!(diagnostic.primary().span().source_id().index() < first.span().source_id().index());
}

#[test]
fn multiple_symbol_conflicts_follow_declaration_order_not_symbol_order() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let source = "import C\n\
                  foreign(\"C\", symbol: \"z_symbol\") unsafe func z_first(value: C.Int);\n\
                  foreign(\"C\", symbol: \"a_symbol\") unsafe func a_first(value: C.Int);\n\
                  foreign(\"C\", symbol: \"z_symbol\") unsafe func z_later(value: C.Size);\n\
                  foreign(\"C\", symbol: \"a_symbol\") unsafe func a_later(value: C.Size);\n";
    let error = check_target_program_error(source);
    let [z_conflict, a_conflict] = error.diagnostics() else {
        panic!("each later incompatible declaration should produce one diagnostic");
    };

    assert!(z_conflict.message().contains("z_symbol"));
    assert!(a_conflict.message().contains("a_symbol"));
    assert_span_matches(z_conflict.primary().span(), source, "\"z_symbol\"", 1);
    assert_span_matches(a_conflict.primary().span(), source, "\"a_symbol\"", 1);
    assert_span_matches(
        z_conflict.secondary_labels()[0].span(),
        source,
        "\"z_symbol\"",
        0,
    );
    assert_span_matches(
        a_conflict.secondary_labels()[0].span(),
        source,
        "\"a_symbol\"",
        0,
    );
}

#[test]
fn semantic_diagnostics_preserve_complete_structured_difference_order() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let source = "import C\n\
                  foreign(\"C\", symbol: \"changed_shape\") unsafe func first(value: C.Int) -> C.Int;\n\
                  foreign(\"C\", symbol: \"changed_shape\") unsafe func later(value: C.Size, extra: C.Int);\n";
    let error = check_target_program_error(source);
    let diagnostic = only_diagnostic(&error);

    assert_span_matches(diagnostic.primary().span(), source, "\"changed_shape\"", 1);
    let [anchor] = diagnostic.secondary_labels() else {
        panic!("the diagnostic should retain the first exact-symbol occurrence");
    };
    assert_span_matches(anchor.span(), source, "\"changed_shape\"", 0);
    let notes = diagnostic
        .notes()
        .iter()
        .map(|note| note.message())
        .collect::<Vec<_>>();
    assert_eq!(notes.len(), 3);
    assert!(notes[0].starts_with("ABI result differs:"));
    assert!(notes[1].starts_with("ABI parameter count differs:"));
    assert!(notes[2].starts_with("ABI parameter slot 1 differs:"));
}

#[test]
fn logical_chunk_and_declaration_order_override_physical_source_registration_order() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let first_chunk = "import C\n\
                       foreign(\"C\", symbol: \"chunk_shared\") unsafe func anchor(value: C.Int);\n";
    let later_chunk =
        "foreign(\"C\", symbol: \"chunk_shared\") unsafe func first_conflict(value: C.Size);\n\
                       foreign(\"C\", symbol: \"chunk_shared\") unsafe func second_conflict();\n";
    let error = semantic_source_error(
        check_multi_chunk_program_with_later_chunk_registered_first(first_chunk, later_chunk)
            .expect_err("both later chunk declarations conflict with the logical anchor"),
    );
    let [first_conflict, second_conflict] = error.diagnostics() else {
        panic!("each later declaration should retain its own ordered conflict");
    };

    assert_span_matches(
        first_conflict.primary().span(),
        later_chunk,
        "\"chunk_shared\"",
        0,
    );
    assert_span_matches(
        second_conflict.primary().span(),
        later_chunk,
        "\"chunk_shared\"",
        1,
    );
    for diagnostic in [first_conflict, second_conflict] {
        let [anchor] = diagnostic.secondary_labels() else {
            panic!("every later conflict should point to the first logical occurrence");
        };
        assert_span_matches(anchor.span(), first_chunk, "\"chunk_shared\"", 0);
        assert!(
            diagnostic.primary().span().source_id().index() < anchor.span().source_id().index(),
            "the earlier SourceID belongs to the later logical chunk in this fixture",
        );
    }
}

#[test]
fn diagnostics_escape_decoded_symbol_text_without_splitting_lines() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let source = r#"import C
foreign("C", symbol: "line\nquote\"backtick`separator\u{2028}") unsafe func first(value: C.Int);
foreign("C", symbol: "line\nquote\"backtick`separator\u{2028}") unsafe func second(value: C.Size);
"#;
    let error = check_target_program_error(source);
    let diagnostic = only_diagnostic(&error);

    assert!(diagnostic
        .message()
        .contains(r#"line\nquote\"backtick\u{60}separator\u{2028}"#));
    assert!(!diagnostic.message().contains('\n'));
    assert_eq!(
        diagnostic.message().matches('`').count(),
        2,
        "only the diagnostic's outer metadata delimiters remain literal",
    );
    assert!(!diagnostic.message().contains('\u{2028}'));
}

// ## Fixture Support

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

fn only_occurrence(program: &CheckedProgram) -> CheckedForeignSymbolContractOccurrence<'_> {
    let mut occurrences = program.foreign_symbol_contract_occurrences();
    let occurrence = occurrences
        .next()
        .expect("the fixture should retain one foreign occurrence");
    assert!(occurrences.next().is_none());
    occurrence
}

fn only_diagnostic(error: &SemanticError) -> &lace_diagnostics::Diagnostic {
    let [diagnostic] = error.diagnostics() else {
        panic!("the focused invalid fixture should produce one diagnostic");
    };
    diagnostic
}

fn semantic_source_error(error: SemanticProgramCheckError) -> SemanticError {
    match error {
        SemanticProgramCheckError::Semantic(error) => error,
        other => panic!("the fixture expected source diagnostics, found {other}"),
    }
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

fn check_target_program(source: &str) -> CheckedProgram {
    check_target_program_result(source)
        .expect("the foreign-symbol compatibility fixture should check")
}

fn check_target_program_error(source: &str) -> SemanticError {
    semantic_source_error(
        check_target_program_result(source)
            .expect_err("the incompatible foreign-symbol fixture should fail"),
    )
}

fn check_target_program_result(source: &str) -> Result<CheckedProgram, SemanticProgramCheckError> {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let c = parse_plain_module(&mut sources, "foreign-symbol-c.lace", C_SOURCE)
        .expect("the complete C target component should parse");
    let posix = parse_plain_module(&mut sources, "foreign-symbol-posix.lace", POSIX_SOURCE)
        .expect("the complete POSIX target component should parse");
    let primary = parse_plain_module(&mut sources, "foreign-symbol-primary.lace", source)
        .expect("the foreign-symbol primary source should parse");
    check_parsed_program(&kernel, &c, &posix, &primary)
}

fn check_two_programs_with_shared_sources(
    first_source: &str,
    second_source: &str,
) -> (CheckedProgram, CheckedProgram) {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let c = parse_plain_module(&mut sources, "shared-source-c.lace", C_SOURCE)
        .expect("the C component should parse");
    let posix = parse_plain_module(&mut sources, "shared-source-posix.lace", POSIX_SOURCE)
        .expect("the POSIX component should parse");
    let first = parse_plain_module(&mut sources, "shared-source-first.lace", first_source)
        .expect("the first artifact input should parse");
    let second = parse_plain_module(&mut sources, "shared-source-second.lace", second_source)
        .expect("the second artifact input should parse");

    (
        check_parsed_program(&kernel, &c, &posix, &first)
            .expect("the first independent program should check"),
        check_parsed_program(&kernel, &c, &posix, &second)
            .expect("the second independent program should check"),
    )
}

fn check_three_programs_with_shared_sources(
    first_source: &str,
    second_source: &str,
    third_source: &str,
) -> (CheckedProgram, CheckedProgram, CheckedProgram) {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let c = parse_plain_module(&mut sources, "three-source-c.lace", C_SOURCE)
        .expect("the C component should parse");
    let posix = parse_plain_module(&mut sources, "three-source-posix.lace", POSIX_SOURCE)
        .expect("the POSIX component should parse");
    let first = parse_plain_module(&mut sources, "three-source-first.lace", first_source)
        .expect("the first artifact input should parse");
    let second = parse_plain_module(&mut sources, "three-source-second.lace", second_source)
        .expect("the second artifact input should parse");
    let third = parse_plain_module(&mut sources, "three-source-third.lace", third_source)
        .expect("the third artifact input should parse");

    (
        check_parsed_program(&kernel, &c, &posix, &first)
            .expect("the first independent program should check"),
        check_parsed_program(&kernel, &c, &posix, &second)
            .expect("the second independent program should check"),
        check_parsed_program(&kernel, &c, &posix, &third)
            .expect("the third independent program should check"),
    )
}

fn check_parsed_program(
    kernel: &ParsedPlainModule,
    c: &ParsedPlainModule,
    posix: &ParsedPlainModule,
    primary: &ParsedPlainModule,
) -> Result<CheckedProgram, SemanticProgramCheckError> {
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
        lace_sema::KernelSyntaxInput::new(kernel.module()),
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

fn check_cross_module_program_with_primary_registered_first(
    environment_source: &str,
    primary_source: &str,
) -> Result<CheckedProgram, SemanticProgramCheckError> {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let primary = parse_plain_module(&mut sources, "cross-module-primary.lace", primary_source)
        .expect("the primary module should parse first");
    let c = parse_plain_module(&mut sources, "cross-module-c.lace", environment_source)
        .expect("the environment module should parse second");
    let posix = parse_plain_module(&mut sources, "cross-module-posix.lace", POSIX_SOURCE)
        .expect("the POSIX component should parse");

    assert!(primary.source_id().index() < c.source_id().index());
    check_parsed_program(&kernel, &c, &posix, &primary)
}

fn check_multi_chunk_program_with_later_chunk_registered_first(
    first_chunk_source: &str,
    later_chunk_source: &str,
) -> Result<CheckedProgram, SemanticProgramCheckError> {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let c = parse_plain_module(&mut sources, "multi-chunk-c.lace", C_SOURCE)
        .expect("the C component should parse");
    let posix = parse_plain_module(&mut sources, "multi-chunk-posix.lace", POSIX_SOURCE)
        .expect("the POSIX component should parse");
    let later_chunk =
        parse_plain_module(&mut sources, "multi-chunk-later.lace", later_chunk_source)
            .expect("the later logical chunk should parse first physically");
    let first_chunk =
        parse_plain_module(&mut sources, "multi-chunk-first.lace", first_chunk_source)
            .expect("the first logical chunk should parse second physically");
    assert!(later_chunk.source_id().index() < first_chunk.source_id().index());

    let c_chunks = [ModuleSyntaxInput::new(0, c.module())];
    let posix_chunks = [ModuleSyntaxInput::new(1, posix.module())];
    let primary_chunks = [
        ModuleSyntaxInput::new(40, first_chunk.module()),
        ModuleSyntaxInput::new(80, later_chunk.module()),
    ];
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
        lace_sema::KernelSyntaxInput::new(kernel.module()),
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
