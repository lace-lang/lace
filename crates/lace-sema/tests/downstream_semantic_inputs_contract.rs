//! Public contracts for semantic inputs consumed after checking has finished.
//!
//! Lowering begins from user-module HIR, but generic lowering also needs
//! compile-time evaluation, definitions outside that presentation root, and
//! the metadata that pairs a generic wrapper with its inner declaration. A
//! checked program owns those inputs and publishes focused read-only queries;
//! downstream crates need not decode the semantic query database themselves.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_sema::KernelSyntaxInput;

use lace_literate::TokenRange;
use lace_sema::{
    check_module, check_modules_with_prelude_and_scraps, CheckedProgram, CompileTimeIntrinsic,
    CompileTimeNormalForm, CompileTimeNormalizationError, CompileTimeTerm, CompileTimeTermStore,
    DeclContentKind, DeclRef, HIRDeclaration, HIRGenericDeclaration, ModuleSyntaxInput, NameLookup,
    NeutralCompileTimeTerm, PreludeSyntaxInput, SemanticError, EMBEDDED_PRELUDE_SOURCE,
};
use lace_source::{BytePosition, SourceID, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn program_owned_normalization_remains_available_after_checking() {
    let checked = check("func value<N: Int32>() -> Int32 { return N }\n");
    let value = generic_named(&checked, "value");
    let parameter = &value.parameters()[0];
    let normalizer = checked.compile_time_normalizer();
    let empty = normalizer.empty_environment();

    assert_eq!(
        normalizer
            .normalize(
                CompileTimeTerm::Concrete(checked.types().int32_value(4)),
                &empty,
            )
            .expect("a program-owned concrete value should normalize"),
        CompileTimeNormalForm::Concrete(checked.types().int32_value(4))
    );
    assert_eq!(
        normalizer
            .normalize(parameter.term(), &empty)
            .expect("a checked HIR parameter should remain a valid rigid term"),
        CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(
            parameter.declaration()
        ))
    );
}

#[test]
fn an_explicit_term_store_remains_a_separate_normalization_boundary() {
    let checked = check("func main() -> Int32 { return 0 }\n");
    let mut terms = CompileTimeTermStore::new();
    let sum = terms
        .intrinsic_application(
            CompileTimeIntrinsic::IntegerAdd,
            [
                CompileTimeTerm::Concrete(checked.types().int32_value(3)),
                CompileTimeTerm::Concrete(checked.types().int32_value(1)),
            ],
        )
        .expect("integer addition has exactly two operands");
    let foreign_normalizer = checked.compile_time_normalizer_with_terms(&terms);
    let foreign_empty = foreign_normalizer.empty_environment();

    assert_eq!(
        foreign_normalizer
            .normalize(sum, &foreign_empty)
            .expect("the explicit owner should resolve its compound handle"),
        CompileTimeNormalForm::Concrete(checked.types().int32_value(4))
    );

    let owned_normalizer = checked.compile_time_normalizer();
    let owned_empty = owned_normalizer.empty_environment();
    assert!(matches!(
        owned_normalizer
            .normalize(sum, &owned_empty)
            .expect_err("the program-owned evaluator must not resolve a foreign compound"),
        CompileTimeNormalizationError::CompoundTermFromAnotherStore { .. }
    ));
}

#[test]
fn function_definitions_cover_module_prelude_and_implementation_members() {
    let fixture = Fixture::new(
        "func module_value() -> Int32 { return 2 }\n\
         implement Int32 {\n\
             func implementation_value(this) -> Int32 { return this }\n\
         }\n",
    );
    let checked = fixture
        .check()
        .expect("all three function ownership domains should check");
    let prelude = checked
        .prelude()
        .expect("the explicit dependency should produce checked prelude HIR");
    let module_declaration = unique_in_scope(&checked, checked.module_scope(), "module_value");
    let prelude_declaration =
        unique_in_scope(&checked, prelude.declaration_scope(), "prelude_value");
    let implementation_declaration = unique_in_scope(
        &checked,
        implementation_member_scope_containing(&checked, "implementation_value"),
        "implementation_value",
    );

    assert_eq!(
        checked
            .function_definition(module_declaration.content())
            .expect("the module function should have a checked definition")
            .name(),
        "module_value"
    );
    assert_eq!(
        checked
            .function_definition(prelude_declaration.content())
            .expect("the prelude function should have a checked definition")
            .name(),
        "prelude_value"
    );
    assert_eq!(
        checked
            .function_definition(implementation_declaration.content())
            .expect("the implementation member should have a checked definition")
            .name(),
        "implementation_value"
    );

    assert_eq!(
        checked.primary_hir_module().declarations().len(),
        1,
        "user-module HIR remains the source-root view rather than a definition inventory"
    );
    assert!(
        checked
            .module(prelude.module_id())
            .and_then(|module| module.hir())
            .expect("checked prelude identity should resolve to HIR")
            .declarations()
            .iter()
            .any(|declaration| {
                matches!(
                    declaration,
                    HIRDeclaration::Function(function)
                        if function.declaration() == prelude_declaration
                )
            }),
        "the fixture function should remain in prelude HIR rather than user HIR"
    );
}

#[test]
fn generic_signature_pairs_each_wrapper_with_its_inner_function() {
    let checked = check("func identity<T>(value: T) -> T { return value }\n");
    let identity = generic_named(&checked, "identity");
    let HIRDeclaration::Function(inner) = identity.inner_declaration() else {
        panic!("the generic wrapper should retain its inner function")
    };
    let signature = checked
        .generic_signature(identity.declaration())
        .expect("the generic wrapper should expose its checked telescope");

    assert_eq!(signature.declaration(), identity.declaration());
    assert_eq!(signature.inner_declaration(), inner.declaration());
    assert_eq!(signature.parameters().len(), identity.parameters().len());
    assert!(
        checked.generic_signature(inner.declaration()).is_none(),
        "the inner callable is not itself a generic wrapper"
    );
    assert_eq!(
        checked
            .function_definition(inner.declaration_content())
            .expect("the paired inner declaration should identify its definition"),
        inner
    );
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

fn implementation_member_scope_containing(
    program: &CheckedProgram,
    member_name: &str,
) -> lace_sema::ScopeID {
    program
        .declarations()
        .implementation_bindings()
        .iter()
        .filter_map(|binding| program.declarations().binding(*binding))
        .filter_map(|binding| program.declarations().content(binding.outermost_content()))
        .filter_map(|content| match content.kind() {
            DeclContentKind::Implementation(implementation) => Some(implementation.member_scope()),
            _ => None,
        })
        .find(|scope| {
            !matches!(
                program.declarations().lookup_direct(*scope, member_name),
                NameLookup::NotFound
            )
        })
        .unwrap_or_else(|| panic!("an implementation should declare `{member_name}`"))
}

fn unique_in_scope(program: &CheckedProgram, scope: lace_sema::ScopeID, name: &str) -> DeclRef {
    let NameLookup::Unique(candidate) = program.declarations().lookup(scope, name) else {
        panic!("`{name}` should resolve uniquely in its declaration scope")
    };

    candidate.declaration()
}

fn check(text: &str) -> CheckedProgram {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let source_id = sources.add_source("downstream-semantic-inputs-contract.lace", text);
    let module = parse_module(&sources, source_id);

    check_module(KernelSyntaxInput::new(kernel.module()), &module)
        .expect("the semantic-input fixture should check")
}

struct Fixture {
    _sources: SourceManager,
    kernel: lace_frontend_test_support::ParsedPlainModule,
    prelude: ModuleSyntax,
    user: ModuleSyntax,
}

impl Fixture {
    fn new(user_text: &str) -> Self {
        let mut sources = SourceManager::new();
        let kernel = parse_standard_kernel(&mut sources);
        let prelude_text =
            format!("{EMBEDDED_PRELUDE_SOURCE}\nfunc prelude_value() -> Int32 {{ return 1 }}\n");
        let prelude_source = sources.add_source("<test-prelude>", prelude_text);
        let user_source = sources.add_source("downstream-semantic-inputs-contract.lace", user_text);
        let prelude = parse_module(&sources, prelude_source);
        let user = parse_module(&sources, user_source);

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

fn parse_module(sources: &SourceManager, source_id: SourceID) -> ModuleSyntax {
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed_code_block =
        lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed_code_block);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed_code_block.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed_code_block, module_chunk)
        .expect("test source should parse as a module")
}
