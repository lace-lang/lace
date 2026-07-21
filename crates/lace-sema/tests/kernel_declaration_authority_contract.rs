//! Semantic authority contracts for parsed kernel declarations.
//!
//! The syntax layer intentionally preserves `kernel(role)` declarations from
//! any module-shaped source. Semantic checking must not confuse that ability to
//! parse a claim with permission to define compiler-owned primitive meaning.

use lace_literate::TokenRange;
use lace_sema::{
    check_module, check_modules_with_prelude_and_scraps, ModuleSyntaxInput, PreludeSyntaxInput,
    EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{BytePosition, SourceID, SourceManager};
use lace_syntax::ModuleSyntax;

const MESSAGE: &str = "`kernel` declarations require compiler-owned source";
const LABEL: &str = "this source domain cannot grant kernel authority";

#[test]
fn user_source_cannot_claim_kernel_type_or_callable_authority() {
    let source = "kernel(int32_type) type Int32;\n\
                  kernel(checked_add_int32) func __lace_checked_add_int32(left: Int32, right: Int32) -> Int32;\n";
    let mut sources = SourceManager::new();
    let (source_id, module) = parse_named_module(&mut sources, "user-kernel-claim.lace", source);
    let error = check_module(&module).expect_err("user kernel claims must be rejected");

    assert_eq!(error.diagnostics().len(), 2);
    assert_kernel_authority_diagnostic(
        &error.diagnostics()[0],
        source_id,
        source.find("kernel").unwrap(),
    );
    let second_marker = source.rfind("kernel").unwrap();
    assert_kernel_authority_diagnostic(&error.diagnostics()[1], source_id, second_marker);

    assert!(
        error
            .diagnostics()
            .iter()
            .all(|diagnostic| diagnostic.message() == MESSAGE),
        "rejected source claims must not allocate declarations that trigger derived diagnostics"
    );
}

#[test]
fn a_kernel_display_filename_does_not_upgrade_ordinary_user_source() {
    let source = "kernel(unit_type) type Unit;\n";
    let mut sources = SourceManager::new();
    let (source_id, module) = parse_named_module(&mut sources, "<lace-kernel>", source);
    let error = check_module(&module)
        .expect_err("a display filename must not grant compiler-owned source authority");
    let [diagnostic] = error.diagnostics() else {
        panic!("the forged filename should produce one focused authority diagnostic");
    };

    assert_kernel_authority_diagnostic(diagnostic, source_id, 0);
}

#[test]
fn ordinary_prelude_source_cannot_gain_authority_by_copying_a_kernel_spelling() {
    let copied_claim =
        "kernel(checked_add_int32) func __lace_checked_add_int32(left: Int32, right: Int32) -> Int32;\n";
    let prelude_source = format!("{EMBEDDED_PRELUDE_SOURCE}\n{copied_claim}");
    let mut sources = SourceManager::new();
    let (prelude_source_id, prelude) =
        parse_named_module(&mut sources, EMBEDDED_PRELUDE_SOURCE_NAME, &prelude_source);
    let (_, user) = parse_named_module(
        &mut sources,
        "user.lace",
        "func main() -> Int32 { return 0 }\n",
    );

    let error = check_modules_with_prelude_and_scraps(
        PreludeSyntaxInput::new(&prelude),
        &[ModuleSyntaxInput::new(0, &user)],
        &[],
        &[],
    )
    .expect_err("ordinary prelude source must not declare compiler-owned primitives");
    let [diagnostic] = error.diagnostics() else {
        panic!(
            "the copied spelling should produce exactly one authority diagnostic, got {:?}",
            error.diagnostics()
        );
    };

    assert_kernel_authority_diagnostic(
        diagnostic,
        prelude_source_id,
        prelude_source.find(copied_claim).unwrap(),
    );
}

fn assert_kernel_authority_diagnostic(
    diagnostic: &lace_diagnostics::Diagnostic,
    source_id: SourceID,
    marker_offset: usize,
) {
    assert_eq!(diagnostic.message(), MESSAGE);
    assert_eq!(diagnostic.primary().message(), LABEL);
    assert_eq!(diagnostic.primary().span().source_id(), source_id);
    assert_eq!(diagnostic.primary().span().start().offset(), marker_offset);
    assert_eq!(
        diagnostic.primary().span().end().offset(),
        marker_offset + "kernel".len()
    );
    assert!(diagnostic.secondary_labels().is_empty());
}

fn parse_named_module(
    sources: &mut SourceManager,
    source_name: &str,
    source_text: &str,
) -> (SourceID, ModuleSyntax) {
    let source_id = sources.add_source(source_name, source_text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
    let module = lace_syntax::parse_module_chunk(&lexed, module_chunk)
        .expect("kernel authority contract source should parse");

    (source_id, module)
}
