//! Public semantic contracts for payload-free nominal closed sums.
//!
//! A **nominal enum identity** belongs to one source declaration, while an
//! **enum case identity** combines that owner with the case's flattened ordinal.
//! Direct and literate case syntax therefore form one stable store inventory
//! without turning cases into lexical declarations or separately nameable
//! types. Construction produces the owning enum type, and ordinary value
//! copying, parameter passage, and return preserve that same nominal identity.
//!
//! Visibility is a use-site projection over the complete store. It publishes
//! visible case identities plus only the fact that additional inhabited cases
//! exist; hidden names, counts, payloads, spans, and identities do not escape.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::{StandardKernelEnvironment, StandardKernelModule};
use lace_literate::DocumentCodeBlock;
use lace_sema::{
    check_module, check_modules_with_scrap_input, CheckedProgram, DeclContentKind,
    DeclarationVisibility, HIRDeclaration, HIRExpression, HIRFunction, HIRFunctionCompletion,
    HIRMatchPattern, HIRStatement, ModuleSyntaxInput, NameLookup, ParsedScrapSyntaxInput,
    SemanticError, StructCopyableClosureMembership, StructRuntimeReadiness, SyntaxID, TypeData,
};
use lace_source::{BytePosition, Span};
use lace_syntax::{
    parse_resolved_enum_body_scrap_reference, DeclarationSyntax, EnumBodyElementSyntax,
    ModuleSyntax, ParsedEnumBodyScrapReference,
};

#[test]
fn enum_and_case_identities_are_owner_qualified_and_source_stable() {
    let checked = check(
        "enum First { case Same; case Other }\n\
         enum Second { case Same }\n\
         func make() -> First { return First.Same() }\n\
         func preserve(value: First) -> First { return value }\n",
    );
    let first = enum_named(&checked, "First");
    let second = enum_named(&checked, "Second");
    let [first_same, first_other] = first.cases() else {
        panic!("First should retain two cases");
    };
    let [second_same] = second.cases() else {
        panic!("Second should retain one case");
    };

    assert_ne!(first.id(), second.id());
    assert_eq!(first_same.id().owner(), first.id());
    assert_eq!(first_other.id().owner(), first.id());
    assert_eq!(second_same.id().owner(), second.id());
    assert_ne!(first_same.id(), second_same.id());
    assert_eq!(first_same.id().ordinal(), 0);
    assert_eq!(first_other.id().ordinal(), 1);
    assert_ne!(first_same.source().syntax(), first_other.source().syntax());

    let NameLookup::Unique(first_binding) = checked
        .declarations()
        .lookup(checked.module_scope(), "First")
    else {
        panic!("First should retain one nominal declaration binding");
    };
    assert!(matches!(
        checked
            .declarations()
            .content(first_binding.declaration().content())
            .expect("the selected First content should exist")
            .kind(),
        DeclContentKind::Enum(content) if content.enum_id() == first.id()
    ));

    let construction = returned_enum_construction(function_named(&checked, "make"));
    assert_eq!(construction.case(), first_same.id());
    assert!(matches!(
        checked.types().data(construction.checked_type().type_id()),
        Some(TypeData::Enum(data)) if data.enum_id() == first.id()
    ));
}

#[test]
fn enum_signatures_join_nominal_identity_declaration_and_canonical_type() {
    let checked = check("enum Direction { case North; case South }\n");
    let direction = enum_named(&checked, "Direction");
    let signature = checked
        .enum_signature(direction.id())
        .expect("a healthy checked enum should publish one signature fact");

    assert_eq!(signature.enum_id(), direction.id());
    assert!(matches!(
        checked
            .declarations()
            .content(signature.declaration().content())
            .expect("the signature declaration should retain indexed content")
            .kind(),
        DeclContentKind::Enum(content) if content.enum_id() == direction.id()
    ));
    assert!(matches!(
        checked.types().data(signature.checked_type().type_id()),
        Some(TypeData::Enum(data))
            if data.enum_id() == direction.id()
                && data.declaration() == signature.declaration()
    ));
}

#[test]
fn construction_copy_parameter_and_return_keep_one_nominal_type() {
    let checked = check(
        "enum Direction { case North; case South }\n\
         func relay(value: Direction) -> Direction { return value }\n\
         func choose() -> Direction {\n\
             let original = Direction.North()\n\
             let copy = original\n\
             return relay(copy)\n\
         }\n",
    );
    let direction = enum_named(&checked, "Direction");
    let relay = function_named(&checked, "relay");
    let choose = function_named(&checked, "choose");

    for function in [relay, choose] {
        assert!(matches!(
            checked.types().data(function.return_type().type_id()),
            Some(TypeData::Enum(data)) if data.enum_id() == direction.id()
        ));
    }
}

#[test]
fn payload_free_enums_are_ready_copyable_struct_leaves() {
    let checked = check(
        "enum Direction { case North; case South }\n\
         struct Compass { let direction: Direction }\n\
         func duplicate(value: Compass) -> Compass {\n\
             let copy = value\n\
             return copy\n\
         }\n\
         func make() -> Compass {\n\
             return Compass(direction: Direction.North())\n\
         }\n",
    );
    let compass = checked
        .structs()
        .definitions()
        .find(|definition| definition.name() == "Compass")
        .expect("Compass should retain one nominal struct definition");

    assert_eq!(
        checked.struct_runtime_readiness(compass.id()),
        Some(&StructRuntimeReadiness::Ready)
    );
    assert_eq!(
        checked.struct_copyable_closure_membership(compass.id()),
        Some(&StructCopyableClosureMembership::Member)
    );
}

#[test]
fn nested_enum_body_scraps_flatten_in_resolver_order_with_leaf_provenance() {
    let texts = [
        "enum Direction {\ncase North\n<<middle>>\ncase West\n}\n",
        "<<middle>>+=\ncase South\n<<center>>\n",
        "<<middle>>+=\ncase East\n",
        "<<center>>=\ncase Center\n",
    ];
    let parsed = parse_enum_scrap_document(&texts);
    let modules = [ModuleSyntaxInput::new(0, &parsed.module)];
    let scrap_input =
        ParsedScrapSyntaxInput::empty().with_enum_body_references(&parsed.enum_body_scraps);
    let checked =
        check_modules_with_scrap_input(parsed.environment.kernel_input(), &modules, scrap_input)
            .expect("the resolved enum-body scraps should form one complete definition");
    let direction = enum_named(&checked, "Direction");
    let [north, south, center, east, west] = direction.cases() else {
        panic!("the flattened enum should retain all five cases");
    };

    assert_eq!(
        direction
            .cases()
            .iter()
            .map(|case| case.name())
            .collect::<Vec<_>>(),
        ["North", "South", "Center", "East", "West"],
    );
    for (ordinal, case) in direction.cases().iter().enumerate() {
        assert_eq!(case.id().owner(), direction.id());
        assert_eq!(case.id().ordinal(), ordinal);
    }

    assert!(north.source().is_direct());
    assert_eq!(south.source().expansion_path().len(), 1);
    assert_eq!(center.source().expansion_path().len(), 2);
    assert_eq!(east.source().expansion_path().len(), 1);
    assert!(west.source().is_direct());
    assert_eq!(
        center.source().expansion_path()[0].reference().raw_name(),
        "middle"
    );
    assert_eq!(
        center.source().expansion_path()[1].reference().raw_name(),
        "center"
    );

    let leaf_code_blocks = direction
        .cases()
        .iter()
        .map(|case| {
            checked
                .declarations()
                .syntax(case.source().syntax())
                .expect("each case should retain indexed leaf syntax")
                .origin()
                .code_block_index()
        })
        .collect::<Vec<_>>();
    assert_eq!(leaf_code_blocks, [0, 1, 3, 2, 0]);
}

#[test]
fn a_use_site_inventory_hides_case_details_behind_one_opaque_fact() {
    let checked = check("enum Direction { case North; case South; case East }\n");
    let direction = enum_named(&checked, "Direction");
    let [north, south, east] = direction.cases() else {
        panic!("Direction should retain three implementation-known cases");
    };
    let visibility = SelectedSyntaxVisibility::new([direction.syntax(), north.source().syntax()]);
    let inventory = checked
        .enums()
        .case_use_site_inventory(direction.id(), &visibility)
        .expect("the enum should form one use-site case inventory");

    assert_eq!(inventory.enum_id(), direction.id());
    assert_eq!(
        inventory.visible_potentially_inhabited_cases(),
        [north.id()]
    );
    assert!(inventory.has_additional_potentially_inhabited_cases());
    assert_eq!(
        checked
            .enums()
            .visible_case_named(direction.id(), "South", &visibility)
            .expect("the enum owner should be local"),
        None,
    );
    assert_eq!(
        checked
            .enums()
            .visible_case_named(direction.id(), "Missing", &visibility)
            .expect("the enum owner should be local"),
        None,
    );
    assert!(!inventory
        .visible_potentially_inhabited_cases()
        .contains(&south.id()));
    assert!(!inventory
        .visible_potentially_inhabited_cases()
        .contains(&east.id()));
}

#[test]
fn duplicate_cases_point_back_to_the_first_owner_local_spelling() {
    let source = "enum Direction { case North; case North }\n";
    let error = check_error(source);
    let [diagnostic] = error.diagnostics() else {
        panic!("one duplicate case should produce one focused diagnostic");
    };

    assert_eq!(diagnostic.message(), "duplicate enum case `North`");
    assert_eq!(
        diagnostic.primary().message(),
        "this case name is already used by the same enum"
    );
    assert_source_extent(
        diagnostic.primary().span(),
        source.rfind("North").unwrap(),
        "North",
    );
    let [first] = diagnostic.secondary_labels() else {
        panic!("the duplicate diagnostic should identify the first case");
    };
    assert_eq!(first.message(), "first declared here");
    assert_source_extent(first.span(), source.find("North").unwrap(), "North");
}

#[test]
fn case_operations_require_direct_payload_free_invocation() {
    let cases = [
        (
            "enum Direction { case North }\n\
             func invalid() -> Direction { return Direction.North }\n",
            "enum case construction requires a direct call",
        ),
        (
            "enum Direction { case North }\n\
             func invalid() -> Direction { return Direction.Missing() }\n",
            "enum `Direction` has no visible case named `Missing`",
        ),
        (
            "enum Direction { case North }\n\
             func invalid() -> Direction { return Direction.North(1) }\n",
            "enum case `Direction.North` expects 0 arguments, but 1 was provided",
        ),
    ];

    for (source, expected_message) in cases {
        let error = check_error(source);
        let [diagnostic] = error.diagnostics() else {
            panic!("each invalid case operation should produce one focused diagnostic");
        };
        assert_eq!(diagnostic.message(), expected_message);
    }
}

#[test]
fn exact_cases_outrank_general_arms_independently_of_source_order() {
    let checked = check(
        "enum Direction { case North; case South; case East }\n\
         func statementFirst(value: Direction) -> Int32 {\n\
             match value {\n\
             default: return 9\n\
             case .North: return 1\n\
             case .South: return 2\n\
             }\n\
         }\n\
         func statementLast(value: Direction) -> Int32 {\n\
             match value {\n\
             case .North: return 1\n\
             case .South: return 2\n\
             default: return 9\n\
             }\n\
         }\n\
         func expressionFirst(value: Direction) -> Int32 {\n\
             return match value {\n\
             default: 9\n\
             case .North: 1\n\
             case .South: 2\n\
             }\n\
         }\n\
         func expressionLast(value: Direction) -> Int32 {\n\
             return match value {\n\
             case .North: 1\n\
             case .South: 2\n\
             default: 9\n\
             }\n\
         }\n",
    );
    let direction = enum_named(&checked, "Direction");
    let [north, south, east] = direction.cases() else {
        panic!("Direction should retain three cases");
    };
    let statement_first = match_statement(function_named(&checked, "statementFirst"));
    let statement_last = match_statement(function_named(&checked, "statementLast"));
    let expression_first = returned_match_expression(function_named(&checked, "expressionFirst"));
    let expression_last = returned_match_expression(function_named(&checked, "expressionLast"));

    for (case, expected) in [
        (north.id(), Some(north.id())),
        (south.id(), Some(south.id())),
        (east.id(), None),
    ] {
        assert_eq!(
            selected_statement_pattern(statement_first, case).enum_case(),
            expected
        );
        assert_eq!(
            selected_statement_pattern(statement_last, case).enum_case(),
            expected
        );
        assert_eq!(
            selected_expression_pattern(expression_first, case).enum_case(),
            expected
        );
        assert_eq!(
            selected_expression_pattern(expression_last, case).enum_case(),
            expected
        );
    }
    assert_eq!(statement_first.decision().exact_decisions().len(), 2);
    assert_eq!(statement_last.decision().exact_decisions().len(), 2);
    assert_eq!(expression_first.checked_type(), checked.types().int32());
    assert_eq!(expression_last.checked_type(), checked.types().int32());
}

#[test]
fn exact_coverage_and_empty_enum_matches_are_exhaustive() {
    let checked = check(
        "enum Direction { case North; case South }\n\
         enum Empty {}\n\
         func classify(value: Direction) -> Int32 {\n\
             match value {\n\
             case Direction.North: return 1\n\
             case .South: return 2\n\
             }\n\
         }\n\
         func absurdStatement(value: Empty) -> Int32 { match value {} }\n\
         func absurdExpression(value: Empty) -> Int32 { return match value {} }\n",
    );
    let classify = match_statement(function_named(&checked, "classify"));
    assert_eq!(classify.decision().exact_decisions().len(), 2);
    assert_eq!(classify.decision().fallback_arm(), None);
    assert!(!classify.control_flow_summary().has_normal_continuation());

    let absurd_statement = function_named(&checked, "absurdStatement");
    let empty_statement = match_statement(absurd_statement);
    assert!(empty_statement.arms().is_empty());
    assert!(empty_statement.decision().exact_decisions().is_empty());
    assert_eq!(empty_statement.decision().fallback_arm(), None);
    assert!(!empty_statement
        .control_flow_summary()
        .has_normal_continuation());
    assert!(matches!(
        absurd_statement.completion(),
        HIRFunctionCompletion::ClosingBraceUnreachable
    ));

    let empty_expression = returned_match_expression(function_named(&checked, "absurdExpression"));
    assert!(empty_expression.arms().is_empty());
    assert_eq!(empty_expression.checked_type(), checked.types().int32());
}

#[test]
fn context_free_match_arm_synthesis_has_no_first_arm_authority() {
    let checked = check(
        "enum Direction { case North; case South }\n\
         func first(value: Direction) -> Int {\n\
             let result = match value { case .North: 1 case .South: 2 }\n\
             return result\n\
         }\n\
         func reversed(value: Direction) -> Int {\n\
             let result = match value { case .South: 2 case .North: 1 }\n\
             return result\n\
         }\n",
    );

    for name in ["first", "reversed"] {
        let [HIRStatement::Binding(binding), HIRStatement::Return(_)] =
            function_named(&checked, name).body().statements()
        else {
            panic!("{name} should bind and return one synthesized match value");
        };
        let HIRExpression::Match(expression) = binding.initializer() else {
            panic!("the binding initializer should remain a match expression");
        };
        assert_eq!(expression.checked_type(), checked.types().int());
    }
}

#[test]
fn invalid_match_shapes_produce_focused_diagnostics() {
    let cases = [
        (
            "func f(value: Int32) -> Int32 { match value { default: return 1 } }\n",
            "match scrutinee must have an enum type",
        ),
        (
            "enum Direction { case North; case South }\n\
             func f(value: Direction) -> Int32 {\n\
                 match value {\n\
                 case .Missing: return 1\n\
                 default: return 2\n\
                 }\n\
             }\n",
            "enum `Direction` has no visible case named `Missing`",
        ),
        (
            "enum Direction { case North }\n\
             enum State { case Ready }\n\
             func f(value: Direction) -> Int32 {\n\
                 match value {\n\
                 case State.Ready: return 1\n\
                 case _: return 2\n\
                 }\n\
             }\n",
            "case `State.Ready` cannot match `Direction`",
        ),
        (
            "enum Direction { case North; case South }\n\
             func f(value: Direction) -> Int32 {\n\
                 match value {\n\
                 case .North: return 1\n\
                 case .North: return 2\n\
                 default: return 3\n\
                 }\n\
             }\n",
            "duplicate match pattern `.North`",
        ),
        (
            "enum Direction { case North; case South }\n\
             func f(value: Direction) -> Int32 {\n\
                 match value {\n\
                 default: return 1\n\
                 case _: return 2\n\
                 }\n\
             }\n",
            "duplicate wildcard match pattern",
        ),
        (
            "enum Direction { case North; case South }\n\
             func f(value: Direction) -> Int32 {\n\
                 match value { case .North: return 1 }\n\
             }\n",
            "non-exhaustive match",
        ),
        (
            "enum Direction { case North; case South }\n\
             func f(value: Direction) -> Int32 {\n\
                 match value {\n\
                 case .North: return 1\n\
                 case .South: return 2\n\
                 default: return 3\n\
                 }\n\
             }\n",
            "unreachable match arm",
        ),
        (
            "enum Direction { case North; case South }\n\
             func f(value: Direction) -> Int32 {\n\
                 return match value { case .North: 1 case .South: true }\n\
             }\n",
            "expected `Int32`, found `Bool`",
        ),
    ];

    for (source, expected_message) in cases {
        let error = check_error(source);
        assert!(
            error
                .diagnostics()
                .iter()
                .any(|diagnostic| diagnostic.message() == expected_message),
            "missing `{expected_message}` diagnostic for:\n{source}\nobserved: {:?}",
            error
                .diagnostics()
                .iter()
                .map(|diagnostic| diagnostic.message())
                .collect::<Vec<_>>(),
        );
    }
}

#[test]
fn repeated_exact_match_patterns_always_point_to_the_first_spelling() {
    let source = "enum Direction { case North; case South }\n\
                  func f(value: Direction) -> Int32 {\n\
                      match value {\n\
                      case .North: return 1\n\
                      case .North: return 2\n\
                      case .North: return 3\n\
                      default: return 4\n\
                      }\n\
                  }\n";
    let error = check_error(source);
    let diagnostics = error
        .diagnostics()
        .iter()
        .filter(|diagnostic| diagnostic.message() == "duplicate match pattern `.North`")
        .collect::<Vec<_>>();
    assert_eq!(diagnostics.len(), 2);

    let pattern_offsets = source
        .match_indices(".North")
        .map(|(offset, _)| offset)
        .collect::<Vec<_>>();
    assert_eq!(pattern_offsets.len(), 3);
    for (diagnostic, duplicate_offset) in diagnostics.iter().zip(&pattern_offsets[1..]) {
        assert_source_extent(diagnostic.primary().span(), *duplicate_offset, ".North");
        let [first] = diagnostic.secondary_labels() else {
            panic!("every duplicate should identify the first equivalent pattern");
        };
        assert_eq!(first.message(), "first equivalent pattern written here");
        assert_source_extent(first.span(), pattern_offsets[0], ".North");
    }
}

#[test]
fn candidate_coercion_context_reaches_every_match_arm() {
    let checked = check(
        "enum Direction { case North; case South }\n\
         func accept(value: Int32) -> Int32 { return value }\n\
         func classify(value: Direction) -> Int32 {\n\
             return accept(match value {\n\
                 case .North: 1\n\
                 case .South: 2\n\
             })\n\
         }\n",
    );
    let [HIRStatement::Return(statement)] =
        function_named(&checked, "classify").body().statements()
    else {
        panic!("classify should contain one return");
    };
    let expression = strip_identity_coercions(statement.expression());
    let HIRExpression::Call(call) = expression else {
        panic!("the return should retain the selected accept call");
    };
    let [argument] = call.arguments() else {
        panic!("accept should retain one argument");
    };
    let HIRExpression::Match(expression) = argument.value() else {
        panic!("candidate application should materialize the deferred match");
    };
    assert_eq!(expression.checked_type(), checked.types().int32());
    assert!(expression
        .arms()
        .iter()
        .all(|arm| arm.expression().checked_type() == checked.types().int32()));
}

#[test]
fn incompatible_and_empty_context_free_match_results_are_order_independent() {
    let source = "enum Direction { case North; case South }\n\
                  enum Empty {}\n\
                  func first(value: Direction, integer: Int32, boolean: Bool) {\n\
                      let result = match value {\n\
                          case .North: integer\n\
                          case .South: boolean\n\
                      }\n\
                  }\n\
                  func reversed(value: Direction, integer: Int32, boolean: Bool) {\n\
                      let result = match value {\n\
                          case .South: boolean\n\
                          case .North: integer\n\
                      }\n\
                  }\n\
                  func empty(value: Empty) { let result = match value {} }\n";
    let error = check_error(source);
    let messages = error
        .diagnostics()
        .iter()
        .map(|diagnostic| diagnostic.message())
        .collect::<Vec<_>>();
    assert_eq!(
        messages
            .iter()
            .filter(|message| **message == "match expression arms do not produce one type")
            .count(),
        2
    );
    assert_eq!(
        messages
            .iter()
            .filter(|message| {
                **message == "cannot infer the result type of an empty match expression"
            })
            .count(),
        1
    );
    for diagnostic in error.diagnostics().iter().filter(|diagnostic| {
        diagnostic.message() == "match expression arms do not produce one type"
    }) {
        let labels = diagnostic
            .secondary_labels()
            .iter()
            .map(|label| label.message())
            .collect::<Vec<_>>();
        assert!(labels.iter().any(|label| label.contains("`Int32`")));
        assert!(labels.iter().any(|label| label.contains("`Bool`")));
    }
}

#[test]
fn statement_match_arms_isolate_sibling_locals_and_preserve_outer_identity() {
    let checked = check(
        "enum Direction { case North; case South }\n\
         func scoped(value: Direction) -> Int {\n\
             var outer = 0\n\
             match value {\n\
             case .North:\n\
                 let branch = 1\n\
                 outer = branch\n\
             case .South:\n\
                 let branch = 2\n\
                 outer = branch\n\
             }\n\
             return outer\n\
         }\n",
    );
    let [HIRStatement::Binding(outer), HIRStatement::Match(statement), HIRStatement::Return(returned)] =
        function_named(&checked, "scoped").body().statements()
    else {
        panic!("scoped should retain outer binding, match, and return");
    };
    let outer_id = outer
        .pattern()
        .introduced_local()
        .expect("outer should introduce one local")
        .id();
    let branch_ids = statement
        .arms()
        .iter()
        .map(|arm| {
            let [HIRStatement::Binding(binding), HIRStatement::Assignment(assignment)] =
                arm.body().statements()
            else {
                panic!("each arm should retain one local binding and outer assignment");
            };
            let branch = binding
                .pattern()
                .introduced_local()
                .expect("branch should introduce one local")
                .id();
            assert_eq!(
                assignment.destination().root_local().binding(),
                outer_id,
                "both arms should update the same outer local identity"
            );
            branch
        })
        .collect::<Vec<_>>();
    assert_eq!(outer_id.ordinal(), 0);
    assert_eq!(
        branch_ids
            .iter()
            .map(|binding| binding.ordinal())
            .collect::<Vec<_>>(),
        [1, 2]
    );
    assert_ne!(branch_ids[0], branch_ids[1]);

    let HIRExpression::PlaceRead(read) = strip_identity_coercions(returned.expression()) else {
        panic!("the suffix should read the still-visible outer binding");
    };
    assert_eq!(read.place().root_local().binding(), outer_id);
}

#[test]
fn statement_match_arm_locals_do_not_escape_their_arm() {
    let source = "enum Direction { case North; case South }\n\
                  func invalid(value: Direction) -> Int {\n\
                      match value {\n\
                      case .North: let branch = 1\n\
                      case .South: let branch = 2\n\
                      }\n\
                      return branch\n\
                  }\n";
    let error = check_error(source);
    assert!(error
        .diagnostics()
        .iter()
        .any(|diagnostic| diagnostic.message() == "unknown name `branch`"));
}

#[test]
fn match_scrutinee_calls_are_retained_once_outside_arm_decisions() {
    let checked = check(
        "enum Direction { case North; case South }\n\
         func identity(value: Direction) -> Direction { return value }\n\
         func statement(value: Direction) -> Int {\n\
             match identity(value) {\n\
             case .North: return 1\n\
             case .South: return 2\n\
             }\n\
         }\n\
         func expression(value: Direction) -> Int32 {\n\
             return match identity(value) {\n\
             case .North: 1\n\
             case .South: 2\n\
             }\n\
         }\n",
    );
    let statement = match_statement(function_named(&checked, "statement"));
    assert!(matches!(statement.scrutinee(), HIRExpression::Call(_)));
    assert_eq!(
        statement
            .arms()
            .iter()
            .flat_map(|arm| arm.body().statements())
            .map(count_statement_calls)
            .sum::<usize>(),
        0
    );

    let expression = returned_match_expression(function_named(&checked, "expression"));
    assert!(matches!(expression.scrutinee(), HIRExpression::Call(_)));
    assert_eq!(
        expression
            .arms()
            .iter()
            .map(|arm| count_expression_calls(arm.expression()))
            .sum::<usize>(),
        0
    );
}

#[test]
fn statement_match_flow_unions_returning_and_continuing_arms() {
    let checked = check(
        "enum Direction { case North; case South }\n\
         func mixed(value: Direction) -> Int32 {\n\
             match value {\n\
             case .North: return 1\n\
             case .South: let continued = 2\n\
             }\n\
             return 3\n\
         }\n",
    );
    let [HIRStatement::Match(statement), HIRStatement::Return(_)] =
        function_named(&checked, "mixed").body().statements()
    else {
        panic!("mixed should retain a match and reachable suffix return");
    };
    assert!(statement.control_flow_summary().has_normal_continuation());
    assert!(!statement.arms()[0]
        .body()
        .control_flow_summary()
        .has_normal_continuation());
    assert!(statement.arms()[1]
        .body()
        .control_flow_summary()
        .has_normal_continuation());
}

struct SelectedSyntaxVisibility {
    visible: Vec<SyntaxID>,
}

impl SelectedSyntaxVisibility {
    fn new(visible: impl IntoIterator<Item = SyntaxID>) -> Self {
        Self {
            visible: visible.into_iter().collect(),
        }
    }
}

impl DeclarationVisibility for SelectedSyntaxVisibility {
    fn is_declaration_visible(&self, syntax: SyntaxID) -> bool {
        self.visible.contains(&syntax)
    }
}

fn enum_named<'program>(
    checked: &'program CheckedProgram,
    expected_name: &str,
) -> &'program lace_sema::EnumDefinition {
    checked
        .enums()
        .definitions()
        .find(|definition| definition.name() == expected_name)
        .unwrap_or_else(|| panic!("checked semantics should contain enum `{expected_name}`"))
}

fn function_named<'program>(
    checked: &'program CheckedProgram,
    expected_name: &str,
) -> &'program HIRFunction {
    checked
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

fn returned_enum_construction(
    function: &HIRFunction,
) -> &lace_sema::HIREnumCaseConstructionExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the function should contain one return");
    };
    let HIRExpression::Coercion(coercion) = statement.expression() else {
        panic!("the return should retain identity conversion evidence");
    };
    let HIRExpression::EnumCaseConstruction(construction) = coercion.operand() else {
        panic!("the returned operand should construct an enum case");
    };
    construction
}

fn match_statement(function: &HIRFunction) -> &lace_sema::HIRMatchStatement {
    let [HIRStatement::Match(statement)] = function.body().statements() else {
        panic!("the function should contain one match statement");
    };
    statement
}

fn returned_match_expression(function: &HIRFunction) -> &lace_sema::HIRMatchExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the function should contain one return statement");
    };
    let match_expression = match statement.expression() {
        HIRExpression::Match(expression) => expression.as_ref(),
        HIRExpression::Coercion(coercion) => {
            let HIRExpression::Match(expression) = coercion.operand() else {
                panic!("the returned operand should remain a match expression");
            };
            expression.as_ref()
        }
        _ => panic!("the returned value should remain a match expression"),
    };
    match_expression
}

fn selected_statement_pattern(
    statement: &lace_sema::HIRMatchStatement,
    case: lace_sema::EnumCaseID,
) -> &HIRMatchPattern {
    let selected = statement
        .decision()
        .selected_arm(case)
        .expect("an exhaustive match should select every case");
    statement.arms()[selected.index()].pattern()
}

fn selected_expression_pattern(
    expression: &lace_sema::HIRMatchExpression,
    case: lace_sema::EnumCaseID,
) -> &HIRMatchPattern {
    let selected = expression
        .decision()
        .selected_arm(case)
        .expect("an exhaustive match should select every case");
    expression.arms()[selected.index()].pattern()
}

fn strip_identity_coercions(mut expression: &HIRExpression) -> &HIRExpression {
    while let HIRExpression::Coercion(coercion) = expression {
        expression = coercion.operand();
    }
    expression
}

fn count_statement_calls(statement: &HIRStatement) -> usize {
    match statement {
        HIRStatement::Expression(statement) => count_expression_calls(statement.expression()),
        HIRStatement::Binding(statement) => count_expression_calls(statement.initializer()),
        HIRStatement::Assignment(statement) => {
            count_place_preparation_calls(statement.destination())
                + count_expression_calls(statement.value())
        }
        HIRStatement::Conditional(statement) => {
            statement
                .arms()
                .iter()
                .map(|arm| {
                    count_expression_calls(arm.condition())
                        + arm
                            .body()
                            .statements()
                            .iter()
                            .map(count_statement_calls)
                            .sum::<usize>()
                })
                .sum::<usize>()
                + statement.else_block().map_or(0, |body| {
                    body.statements().iter().map(count_statement_calls).sum()
                })
        }
        HIRStatement::Match(statement) => {
            count_expression_calls(statement.scrutinee())
                + statement
                    .arms()
                    .iter()
                    .flat_map(|arm| arm.body().statements())
                    .map(count_statement_calls)
                    .sum::<usize>()
        }
        HIRStatement::While(statement) => {
            count_expression_calls(statement.condition())
                + statement
                    .body()
                    .statements()
                    .iter()
                    .map(count_statement_calls)
                    .sum::<usize>()
        }
        HIRStatement::Return(statement) => count_expression_calls(statement.expression()),
        HIRStatement::ScrapReference(statement) => statement
            .definition_bodies()
            .iter()
            .flat_map(|body| body.statements())
            .map(count_statement_calls)
            .sum(),
    }
}

fn count_expression_calls(expression: &HIRExpression) -> usize {
    match expression {
        HIRExpression::Call(call) => {
            1 + call
                .arguments()
                .iter()
                .map(|argument| count_expression_calls(argument.value()))
                .sum::<usize>()
        }
        HIRExpression::Coercion(coercion) => count_expression_calls(coercion.operand()),
        HIRExpression::StoredFieldProjection(projection) => {
            count_expression_calls(projection.base())
        }
        HIRExpression::TupleElementProjection(projection) => {
            count_expression_calls(projection.base())
        }
        HIRExpression::StructConstruction(construction) => construction
            .initializers()
            .iter()
            .map(|initializer| count_expression_calls(initializer.value()))
            .sum(),
        HIRExpression::Tuple(tuple) => tuple.elements().iter().map(count_expression_calls).sum(),
        HIRExpression::Array(array) => array.elements().iter().map(count_expression_calls).sum(),
        HIRExpression::RepeatedArray(array) => count_expression_calls(array.element()),
        HIRExpression::ArrayCount(projection) => projection
            .base()
            .as_value()
            .map(count_expression_calls)
            .unwrap_or(0),
        HIRExpression::ArrayIndex(selection) => {
            count_expression_calls(selection.base()) + count_expression_calls(selection.index())
        }
        HIRExpression::StringCodeUnitCount(observation) => {
            1 + count_expression_calls(observation.operand())
        }
        HIRExpression::StringCodeUnit(observation) => {
            1 + count_expression_calls(observation.operand())
                + count_expression_calls(observation.index())
        }
        HIRExpression::Match(expression) => {
            count_expression_calls(expression.scrutinee())
                + expression
                    .arms()
                    .iter()
                    .map(|arm| count_expression_calls(arm.expression()))
                    .sum::<usize>()
        }
        HIRExpression::EnumCaseConstruction(construction) => construction
            .initializers()
            .iter()
            .map(|initializer| count_expression_calls(initializer.value()))
            .sum(),
        HIRExpression::Error(_)
        | HIRExpression::Unit(_)
        | HIRExpression::BooleanLiteral(_)
        | HIRExpression::IntegerLiteral(_)
        | HIRExpression::StringLiteral(_)
        | HIRExpression::ParameterReference(_) => 0,
        HIRExpression::PlaceRead(read) => count_place_preparation_calls(read.place()),
    }
}

fn count_place_preparation_calls(place: &lace_sema::HIRPlace) -> usize {
    place
        .projections()
        .iter()
        .filter_map(lace_sema::HIRPlaceProjection::as_array_element)
        .map(|selection| count_expression_calls(selection.index()))
        .sum()
}

fn check(source: &str) -> CheckedProgram {
    let module = parse_module(source);
    check_module(module.kernel_input(), module.module())
        .expect("the payload-free enum contract should check")
}

fn check_error(source: &str) -> SemanticError {
    let module = parse_module(source);
    check_module(module.kernel_input(), module.module())
        .expect_err("the invalid payload-free enum should be diagnosed")
}

fn parse_module(source: &str) -> StandardKernelModule {
    StandardKernelModule::parse(file!(), source)
}

struct ParsedEnumScrapDocument {
    environment: StandardKernelEnvironment,
    module: ModuleSyntax,
    enum_body_scraps: Vec<ParsedEnumBodyScrapReference>,
}

/// Resolves the nested enum-body scraps used by the provenance contract.
///
/// The parser preserves one record per reference occurrence. Semantic
/// flattening must join those records recursively while retaining the code
/// block that owns each leaf case syntax.
fn parse_enum_scrap_document(texts: &[&str]) -> ParsedEnumScrapDocument {
    let mut environment = StandardKernelEnvironment::new();
    let sources = environment.sources_mut();
    let lexed_code_blocks = texts
        .iter()
        .enumerate()
        .map(|(index, text)| {
            let source_id = sources.add_source(format!("enum-scrap-block-{index}.lace"), *text);
            let source = sources.source(source_id).expect("test source should exist");
            let span = source
                .span(BytePosition::new(0), source.text().end_position())
                .expect("the test source should form one code block");

            lace_lex::lex_code_block(source, span).expect("test source should lex")
        })
        .collect::<Vec<_>>();
    let chunks = lexed_code_blocks
        .iter()
        .map(lace_literate::chunk_code_block)
        .collect::<Vec<_>>();
    let graph = lace_literate::resolve_scraps_in_document(
        lexed_code_blocks
            .iter()
            .zip(&chunks)
            .map(|(code, chunks)| DocumentCodeBlock::new(code, chunks)),
    )
    .expect("the enum-body scraps should resolve");
    let module = lace_syntax::parse_module_chunk(
        &lexed_code_blocks[0],
        chunks[0]
            .module_chunk()
            .expect("the first block should contain the enum module"),
    )
    .expect("the enum module should parse");
    let [DeclarationSyntax::Enum(enumeration)] = module.declarations() else {
        panic!("the module should contain exactly one enum declaration");
    };
    let [EnumBodyElementSyntax::Case(_), EnumBodyElementSyntax::ScrapReference(middle_reference), EnumBodyElementSyntax::Case(_)] =
        enumeration.body().elements()
    else {
        panic!("the enum body should retain direct cases around the middle scrap");
    };
    let middle =
        parse_resolved_enum_body_scrap_reference(&lexed_code_blocks, &graph, 0, middle_reference)
            .expect("the appending middle definitions should parse as enum cases");
    let [first_middle, _second_middle] = middle.definition_bodies() else {
        panic!("middle should retain both appending definition bodies");
    };
    let [EnumBodyElementSyntax::Case(_), EnumBodyElementSyntax::ScrapReference(center_reference)] =
        first_middle.body().elements()
    else {
        panic!("the first middle definition should contain South and center");
    };
    let center = parse_resolved_enum_body_scrap_reference(
        &lexed_code_blocks,
        &graph,
        first_middle.code_block_index(),
        center_reference,
    )
    .expect("the nested center definition should parse as enum cases");

    ParsedEnumScrapDocument {
        environment,
        module,
        enum_body_scraps: vec![middle, center],
    }
}

fn assert_source_extent(actual: Span, expected_offset: usize, expected_text: &str) {
    assert_eq!(actual.start().offset(), expected_offset);
    assert_eq!(actual.end().offset(), expected_offset + expected_text.len());
}
