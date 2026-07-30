//! Public concrete-syntax contracts for payload-free enums and narrow matches.
//!
//! Enum bodies and match bodies are not general declaration or statement
//! blocks. The former preserves one ordered sequence of payload-free cases.
//! The latter separates pattern labels from statement or expression bodies so
//! semantic checking can compare every arm without reconstructing boundaries
//! from source order.

use lace_literate::{DocumentCodeBlock, TokenRange};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::{
    parse_resolved_enum_body_scrap_reference, DeclarationSyntax, EnumBodyElementSyntax,
    EnumCaseDeclarationSyntax, ExpressionSyntax, MatchArmPatternSyntax, MatchArmSyntax,
    ModuleSyntax, StatementSyntax,
};

#[test]
fn payload_free_enum_declarations_preserve_stable_case_occurrences() {
    let module = parse_module(
        "enum Direction {\n\
             case North\n\
             case South;\n\
             case East\n\
             case West\n\
         }\n\
         enum Impossible {}\n\
         enum Generic<T> { case Empty }\n",
    );
    let [DeclarationSyntax::Enum(direction), DeclarationSyntax::Enum(impossible), DeclarationSyntax::Enum(generic)] =
        module.declarations()
    else {
        panic!("the module should contain three enum declarations");
    };

    assert_eq!(direction.enum_token().text(), "enum");
    assert_eq!(direction.name().text(), "Direction");
    assert!(direction.generic_parameters().is_none());
    assert_eq!(direction.body().left_brace().text(), "{");
    assert_eq!(direction.body().right_brace().text(), "}");
    assert_eq!(
        direction
            .body()
            .elements()
            .iter()
            .map(enum_case)
            .map(|case| case.name().text())
            .collect::<Vec<_>>(),
        ["North", "South", "East", "West"],
    );
    assert!(enum_case(&direction.body().elements()[0])
        .terminator()
        .semicolon()
        .is_none());
    assert_eq!(
        enum_case(&direction.body().elements()[1])
            .terminator()
            .semicolon()
            .expect("the explicit terminator should remain source-faithful")
            .text(),
        ";",
    );
    assert!(impossible.body().elements().is_empty());
    assert!(
        generic.generic_parameters().is_some(),
        "syntax should preserve the generic surface owned by its later semantic milestone"
    );
    assert_eq!(
        enum_case(&generic.body().elements()[0]).name().text(),
        "Empty"
    );
}

#[test]
fn enum_body_scraps_preserve_nested_case_provenance() {
    let texts = [
        "enum Direction {\n    <<directions>>\n}\n",
        "<<directions>>+=\ncase North\n<<remaining>>\n",
        "<<directions>>+=\ncase South\n",
        "<<remaining>>=\ncase East\n",
    ];
    let (lexed, graph, module) = parse_resolved_document(&texts);
    let [DeclarationSyntax::Enum(direction)] = module.declarations() else {
        panic!("the module should contain one enum declaration");
    };
    let [EnumBodyElementSyntax::ScrapReference(directions)] = direction.body().elements() else {
        panic!("Direction should preserve its enum-body scrap reference");
    };

    let parsed = parse_resolved_enum_body_scrap_reference(&lexed, &graph, 0, directions)
        .expect("direction definitions should parse under enum-body grammar");
    let [first, second] = parsed.definition_bodies() else {
        panic!("the appending scrap should retain both definitions");
    };
    let [EnumBodyElementSyntax::Case(north), EnumBodyElementSyntax::ScrapReference(remaining)] =
        first.body().elements()
    else {
        panic!("the first definition should retain North and its nested reference");
    };
    let [EnumBodyElementSyntax::Case(south)] = second.body().elements() else {
        panic!("the second definition should retain South");
    };
    assert_eq!(north.name().text(), "North");
    assert_eq!(south.name().text(), "South");

    let nested = parse_resolved_enum_body_scrap_reference(&lexed, &graph, 1, remaining)
        .expect("the nested definition should use enum-body grammar");
    let [EnumBodyElementSyntax::Case(east)] = nested.definition_bodies()[0].body().elements()
    else {
        panic!("the nested definition should retain East");
    };
    assert_eq!(east.name().text(), "East");
    assert_eq!(east.span().source_id(), lexed[3].span().source_id());
}

#[test]
fn statement_matches_preserve_direct_case_and_general_arm_forms() {
    let module = parse_module(
        "func classify(direction: Direction) -> Int32 {\n\
             match direction {\n\
             default:\n\
                 return 9\n\
             case .North:\n\
                 return 1\n\
             case Direction.South:\n\
                 return 2\n\
             case _:\n\
                 return 3\n\
             }\n\
         }\n",
    );
    let [StatementSyntax::Match(statement)] = only_function(&module).body().statements() else {
        panic!("the function should contain one match statement");
    };

    assert_eq!(statement.match_token().text(), "match");
    assert!(matches!(
        statement.scrutinee(),
        ExpressionSyntax::Identifier(identifier) if identifier.name().text() == "direction"
    ));
    let [default, north, south, wildcard] = statement.arms() else {
        panic!("the match should retain four source-ordered arms");
    };
    assert!(matches!(
        default.pattern(),
        MatchArmPatternSyntax::Default(_)
    ));
    assert!(default.head().case_token().is_none());
    assert_eq!(default.head().colon().text(), ":");
    assert_implicit_case(north, None, "North");
    assert_implicit_case(south, Some("Direction"), "South");
    assert!(matches!(
        wildcard.pattern(),
        MatchArmPatternSyntax::Wildcard(_)
    ));
    assert_eq!(default.body().statements().len(), 1);
    assert_eq!(north.body().statements().len(), 1);
    assert_eq!(south.body().statements().len(), 1);
    assert_eq!(wildcard.body().statements().len(), 1);
}

#[test]
fn match_expressions_keep_one_expression_result_per_pattern() {
    let module = parse_module(
        "func classify(direction: Direction) -> Int32 {\n\
             return match direction {\n\
             case .North: 1\n\
             case .South: 2\n\
             default: 3\n\
             }\n\
         }\n",
    );
    let [StatementSyntax::Return(returned)] = only_function(&module).body().statements() else {
        panic!("the function should contain one return statement");
    };
    let ExpressionSyntax::Match(expression) = returned
        .expression()
        .expect("the return should retain its match expression")
    else {
        panic!("the return operand should be a match expression");
    };

    assert_eq!(expression.arms().len(), 3);
    for arm in expression.arms() {
        assert!(matches!(
            arm.expression(),
            ExpressionSyntax::IntegerLiteral(_)
        ));
    }
}

#[test]
fn contextual_match_calls_and_arm_body_scraps_keep_their_ordinary_grammars() {
    let module = parse_module(
        "func contextual(direction: Direction) -> Int32 {\n\
             match()\n\
             match direction {\n\
             case .North:\n\
                 <<north statements>>\n\
             default:\n\
                 case = 1\n\
                 case.member()\n\
                 default + 1\n\
                 return match(direction)\n\
             }\n\
         }\n",
    );
    let [StatementSyntax::Expression(call), StatementSyntax::Match(statement)] =
        only_function(&module).body().statements()
    else {
        panic!("a bare call and a structural match should remain distinct statements");
    };
    assert!(matches!(call.expression(), ExpressionSyntax::Call(_)));

    let [north, default] = statement.arms() else {
        panic!("the structural match should retain two arms");
    };
    assert!(matches!(
        north.body().statements(),
        [StatementSyntax::ScrapReference(_)]
    ));
    let [StatementSyntax::Assignment(_), StatementSyntax::Expression(member_call), StatementSyntax::Expression(infix), StatementSyntax::Return(returned)] =
        default.body().statements()
    else {
        panic!("contextual case/default expressions should remain ordinary arm-body statements");
    };
    assert!(matches!(
        member_call.expression(),
        ExpressionSyntax::Call(_)
    ));
    assert!(matches!(
        infix.expression(),
        ExpressionSyntax::InfixOperatorSequence(_)
    ));
    assert!(matches!(
        returned.expression(),
        Some(ExpressionSyntax::Call(_))
    ));

    let expression_module = parse_module(
        "func contextualExpression(direction: Direction) -> Int32 {\n\
             return match direction {\n\
             case .North: case.member()\n\
             default: default + 1\n\
             }\n\
         }\n",
    );
    let [StatementSyntax::Return(returned)] = only_function(&expression_module).body().statements()
    else {
        panic!("the expression fixture should contain one return");
    };
    let Some(ExpressionSyntax::Match(expression)) = returned.expression() else {
        panic!("the return should retain its match expression");
    };
    let [north_value, default_value] = expression.arms() else {
        panic!("the match expression should retain two contextual results");
    };
    assert!(matches!(
        north_value.expression(),
        ExpressionSyntax::Call(_)
    ));
    assert!(matches!(
        default_value.expression(),
        ExpressionSyntax::InfixOperatorSequence(_)
    ));
}

#[test]
fn enum_and_match_parsers_reject_surface_owned_by_later_milestones() {
    assert_parse_error(
        "enum Optional { case Some(Int32) }\n",
        "enum case payloads are not implemented yet",
    );
    assert_parse_error(
        "func classify(direction: Direction) -> Int32 {\n\
             match direction { case .North where true: return 1 default: return 2 }\n\
         }\n",
        "match guards are not implemented yet",
    );
    assert_parse_error(
        "func classify(direction: Direction) -> Int32 {\n\
             match direction { <<direction arms>> }\n\
         }\n",
        "match-arm scraps are not implemented yet",
    );
    assert_parse_error(
        "func classify(direction: Direction) -> Int32 {\n\
             match direction { case .North(value): return value default: return 0 }\n\
         }\n",
        "enum case payload patterns are not implemented yet",
    );
    assert_parse_error(
        "func classify(direction: Direction) -> Int32 {\n\
             match direction {\n\
             case .North:\n\
             case .South:\n\
                 return 1\n\
             default:\n\
                 return 0\n\
             }\n\
         }\n",
        "multiple case labels per match arm are not implemented yet",
    );
    assert_parse_error(
        "func classify(direction: Direction) -> Int32 {\n\
             return match direction {\n\
             case .North:\n\
             case .South: 1\n\
             default: 0\n\
             }\n\
         }\n",
        "multiple case labels per match arm are not implemented yet",
    );
}

fn assert_implicit_case(arm: &MatchArmSyntax, qualification: Option<&str>, case_name: &str) {
    let MatchArmPatternSyntax::EnumCase(pattern) = arm.pattern() else {
        panic!("the arm should retain a direct enum-case pattern");
    };
    assert_eq!(
        pattern
            .qualification()
            .map(|identifier| identifier.name().text()),
        qualification,
    );
    assert_eq!(
        arm.head()
            .case_token()
            .expect("an exact pattern should retain `case`")
            .text(),
        "case"
    );
    assert_eq!(arm.head().colon().text(), ":");
    assert_eq!(pattern.case_name().text(), case_name);
}

fn only_function(module: &ModuleSyntax) -> &lace_syntax::FunctionDeclarationSyntax {
    let [DeclarationSyntax::Function(function)] = module.declarations() else {
        panic!("the module should contain one function declaration");
    };
    function
}

fn enum_case(element: &EnumBodyElementSyntax) -> &EnumCaseDeclarationSyntax {
    let EnumBodyElementSyntax::Case(case) = element else {
        panic!("the direct enum fixture should contain only cases");
    };
    case
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("enum-match-syntax-contract.lace", text);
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

fn parse_resolved_document(
    texts: &[&str],
) -> (
    Vec<lace_lex::LexedCodeBlock>,
    lace_literate::ResolvedScrapGraph,
    ModuleSyntax,
) {
    let mut sources = SourceManager::new();
    let lexed = texts
        .iter()
        .enumerate()
        .map(|(index, text)| {
            let source_id = sources.add_source(format!("enum-block-{index}.lace"), *text);
            let source = sources.source(source_id).expect("test source should exist");
            let span = source
                .span(BytePosition::new(0), source.text().end_position())
                .expect("the code block should form a valid span");
            lace_lex::lex_code_block(source, span).expect("test source should lex")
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
    .expect("test scraps should resolve");
    let module = lace_syntax::parse_module_chunk(
        &lexed[0],
        chunks[0]
            .module_chunk()
            .expect("the first block should contain the module chunk"),
    )
    .expect("the first block should parse as a module");

    (lexed, graph, module)
}

fn assert_parse_error(text: &str, expected_message: &str) {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("invalid-enum-match.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let error = lace_syntax::parse_module_chunk(
        &lexed,
        chunks
            .module_chunk()
            .unwrap_or(TokenRange::new(0, lexed.tokens().len())),
    )
    .expect_err("the deferred surface should be diagnosed");

    assert_eq!(error.diagnostic().message(), expected_message);
}
