//! Public contracts for checking the Lace prelude through the ordinary front end.
//!
//! Prelude syntax owns ordinary source spans and semantic declarations, but it
//! occupies a scope and HIR module between the irreducible kernel and user
//! modules. Compiler-known behavior is bound to validated declaration
//! identities published atomically with that checked prelude.

use lace_literate::TokenRange;
use lace_sema::{
    check_modules_with_prelude_and_scraps, CheckedProgram, DeclContentKind, DeclOrigin, DeclRef,
    ModuleSyntaxInput, NameLookup, PreludeSyntaxInput, ProtocolSignature, SemanticError,
    SemanticFact, SemanticQuery, SynthesizedDeclRole,
};
use lace_source::{BytePosition, SourceID, SourceManager, Span};
use lace_syntax::ModuleSyntax;

const PRELUDE_NAME: &str = "<lace-prelude>";
const STANDARD_PRELUDE: &str = "interface ImplicitlyConvertibleTo<Destination: Type>\n\
                               {\n\
                                   func convert_implicitly(this) -> Destination\n\
                               }\n";

#[test]
fn checked_prelude_publishes_the_validated_conversion_role_and_provenance() {
    let fixture = Fixture::new(STANDARD_PRELUDE, "func main() -> Int32 { return 0 }\n");
    let checked = fixture.check().expect("the standard prelude should check");
    let prelude = checked
        .prelude()
        .expect("prelude checking should publish one complete checked prelude");
    let role = prelude.roles().implicit_conversion();
    let protocol = protocol_signature(&checked, role.constructor());

    assert_eq!(prelude.module().span().source_id(), fixture.prelude_source);
    assert_eq!(
        checked.modules().len(),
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
    assert_eq!(
        requirement.contract().signature().parameter_types(),
        &[this.type_term().expect("`This` should denote a rigid type")]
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
fn checked_prelude_roles_are_owned_by_their_checked_program() {
    let fixture = Fixture::new(STANDARD_PRELUDE, "");
    let first = fixture.check().expect("the first program should check");
    let second = fixture.check().expect("the second program should check");
    let first_role = first.prelude().unwrap().roles().implicit_conversion();
    let second_role = second.prelude().unwrap().roles().implicit_conversion();

    assert_ne!(first_role.interface(), second_role.interface());
    assert_ne!(first_role.constructor(), second_role.constructor());
    assert!(first
        .declarations()
        .binding_for_reference(second_role.interface())
        .is_none());
    assert!(first
        .protocols()
        .constructor(second_role.constructor())
        .is_none());
}

struct Fixture {
    sources: SourceManager,
    prelude_source: SourceID,
    user_source: SourceID,
    prelude: ModuleSyntax,
    user: ModuleSyntax,
}

impl Fixture {
    fn new(prelude_text: &str, user_text: &str) -> Self {
        let mut sources = SourceManager::new();
        let prelude_source = sources.add_source(PRELUDE_NAME, prelude_text);
        let user_source = sources.add_source("user.lace", user_text);
        let prelude = parse_module(&sources, prelude_source);
        let user = parse_module(&sources, user_source);

        Self {
            sources,
            prelude_source,
            user_source,
            prelude,
            user,
        }
    }

    fn check(&self) -> Result<CheckedProgram, SemanticError> {
        check_modules_with_prelude_and_scraps(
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
