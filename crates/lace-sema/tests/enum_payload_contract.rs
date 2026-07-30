//! Black-box semantic contracts for non-generic enum payloads.
//!
//! Payload slots are checked meaning owned by an enum signature, not fields or
//! lexical declarations. Each slot therefore has an owner-qualified identity,
//! an optional external construction label, and one checked data type. Direct
//! case construction must match that exact ordered label shape before checking
//! any operand. Successful HIR then retains one checked initializer per exact
//! slot in declaration and left-to-right evaluation order.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::{StandardKernelEnvironment, StandardKernelModule};
use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_literate::DocumentCodeBlock;
use lace_sema::{
    check_module, check_modules_with_scrap_input, dump_hir_program, CheckedProgram,
    DeclContentKind, DeclarationVisibility, EnumID, HIRDeclaration, HIRExpression, HIRFunction,
    HIRStatement, ModuleSyntaxInput, NameLookup, ParsedScrapSyntaxInput, SemanticError, SyntaxID,
    TypeConvertibilityWitness,
};
use lace_source::BytePosition;
use lace_syntax::{DeclarationSyntax, EnumBodyElementSyntax};

#[test]
fn signatures_and_hir_retain_exact_owner_qualified_payload_slots() {
    let checked = check(
        "enum First {\n\
             case Same(value: Int32, Bool, _: Int32)\n\
             case Empty\n\
         }\n\
         enum Second { case Same(value: Int32) }\n\
         func first() -> Int32 { return 1 }\n\
         func flag() -> Bool { return true }\n\
         func makeFirst() -> First {\n\
             return First.Same(value: first(), flag(), 3)\n\
         }\n\
         func makeSecond() -> Second { return Second.Same(value: 4) }\n",
    );
    let first = enum_named(&checked, "First");
    let second = enum_named(&checked, "Second");
    let first_signature = checked
        .enum_signature(first)
        .expect("First should retain one checked signature");
    let second_signature = checked
        .enum_signature(second)
        .expect("Second should retain one checked signature");
    let first_same = checked
        .enums()
        .definition(first)
        .expect("First should retain its cases")
        .cases()[0]
        .id();
    let second_same = checked
        .enums()
        .definition(second)
        .expect("Second should retain its cases")
        .cases()[0]
        .id();
    let first_slots = first_signature
        .payload_for_case(first_same)
        .expect("First.Same should belong to the signature");
    let second_slots = second_signature
        .payload_for_case(second_same)
        .expect("Second.Same should belong to the signature");

    assert_eq!(first_slots.len(), 3);
    assert_eq!(second_slots.len(), 1);
    assert_eq!(
        first_slots
            .iter()
            .map(|slot| slot.external_label())
            .collect::<Vec<_>>(),
        [Some("value"), None, None],
    );
    assert_eq!(
        first_slots
            .iter()
            .map(|slot| slot.checked_type())
            .collect::<Vec<_>>(),
        [
            checked.types().int32(),
            checked.types().bool_type(),
            checked.types().int32(),
        ],
    );
    for (ordinal, slot) in first_slots.iter().enumerate() {
        assert_eq!(slot.id().case(), first_same);
        assert_eq!(slot.id().owner(), first);
        assert_eq!(slot.id().ordinal(), ordinal);
    }
    assert_ne!(first_slots[0].id(), second_slots[0].id());
    assert!(
        first_signature.payload_for_case(second_same).is_none(),
        "a signature must reject a same-named case owned by another enum",
    );
    assert!(
        first_signature
            .payload_for_case(
                checked
                    .enums()
                    .definition(first)
                    .expect("First should retain Empty")
                    .cases()[1]
                    .id(),
            )
            .expect("First.Empty belongs to the signature")
            .is_empty(),
        "a payload-free case has an empty semantic slot sequence",
    );

    let construction = returned_construction(function_named(&checked, "makeFirst"));
    assert_eq!(construction.case(), first_same);
    assert_eq!(construction.initializers().len(), 3);
    for (initializer, slot) in construction.initializers().iter().zip(first_slots) {
        assert_eq!(initializer.slot(), slot.id());
        assert_eq!(initializer.value().checked_type(), slot.checked_type());
    }
    let HIRExpression::Call(first_call) =
        strip_identity_coercions(construction.initializers()[0].value())
    else {
        panic!("the first payload initializer should remain one call");
    };
    let HIRExpression::Call(flag_call) =
        strip_identity_coercions(construction.initializers()[1].value())
    else {
        panic!("the second payload initializer should remain one call");
    };
    assert_eq!(first_call.callee_name(), "first");
    assert_eq!(flag_call.callee_name(), "flag");

    let dump = dump_hir_program(&checked);
    let payload_zero = dump
        .find("payload 0")
        .expect("HIR dump should render the first exact slot");
    let first_call = dump[payload_zero..]
        .find("call first")
        .map(|offset| payload_zero + offset)
        .expect("the first payload should contain its one call");
    let payload_one = dump[first_call..]
        .find("payload 1")
        .map(|offset| first_call + offset)
        .expect("the second payload should follow the first");
    let flag_call = dump[payload_one..]
        .find("call flag")
        .map(|offset| payload_one + offset)
        .expect("the second payload should contain its one call");
    let payload_two = dump[flag_call..]
        .find("payload 2")
        .map(|offset| flag_call + offset)
        .expect("the final payload should follow both calls");
    assert!(
        payload_zero < first_call
            && first_call < payload_one
            && payload_one < flag_call
            && flag_call < payload_two,
        "HIR presentation must preserve exact left-to-right payload evaluation order",
    );
}

#[test]
fn label_shape_is_decided_before_any_payload_operand_is_elaborated() {
    let text = "enum Message { case Routed(from: Int32, to: Int32) }\n\
                func invalid() -> Message {\n\
                    return Message.Routed(to: missing, from: unknown)\n\
                }\n";
    let error = check_error(text);
    let diagnostic = only_diagnostic(&error);

    assert_eq!(
        diagnostic.message(),
        "argument labels are out of declaration order"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "label `to` appears before required label `from`"
    );
    assert_label_text(diagnostic.primary(), text, "to");
    let [slot] = diagnostic.secondary_labels() else {
        panic!("the diagnostic should retain the blocking payload declaration");
    };
    assert_eq!(slot.message(), "required enum payload slot declared here");
    assert_label_text(slot, text, "from");
}

#[test]
fn enum_payload_diagnostics_keep_call_and_declaration_evidence() {
    struct Case {
        call: &'static str,
        message: &'static str,
        primary: &'static str,
        secondary: &'static str,
    }

    let cases = [
        Case {
            call: "Message.Routed(1, true)",
            message: "missing argument label `from`",
            primary: "1",
            secondary: "from",
        },
        Case {
            call: "Message.Routed(from: 1, extra: true)",
            message: "unexpected argument label `extra`",
            primary: "extra",
            secondary: "Bool",
        },
        Case {
            call: "Message.Routed(from: true, false)",
            message: "expected `Int32`, found `Bool`",
            primary: "true",
            secondary: "Int32",
        },
    ];

    for case in cases {
        let text = format!(
            "enum Message {{ case Routed(from: Int32, Bool) }}\n\
             func invalid() -> Message {{ return {} }}\n",
            case.call,
        );
        let error = check_error(&text);
        let diagnostic = only_diagnostic(&error);
        assert_eq!(diagnostic.severity(), Severity::Error);
        assert_eq!(diagnostic.message(), case.message);
        assert_label_text(diagnostic.primary(), &text, case.primary);
        let [declaration] = diagnostic.secondary_labels() else {
            panic!(
                "`{}` should retain payload declaration evidence",
                case.message
            );
        };
        assert_label_text(declaration, &text, case.secondary);
    }
}

#[test]
fn enum_payload_arity_diagnostics_distinguish_missing_and_excess_arguments() {
    let cases = [
        (
            "Message.Routed(from: 1)",
            "enum case `Message.Routed` expects 2 arguments, but 1 was provided",
            ")",
            "Bool",
        ),
        (
            "Message.Routed(from: 1, true, 3)",
            "enum case `Message.Routed` expects 2 arguments, but 3 were provided",
            "3",
            "Routed",
        ),
        (
            "Message.Empty(1)",
            "enum case `Message.Empty` expects 0 arguments, but 1 was provided",
            "1",
            "Empty",
        ),
    ];

    for (call, expected_message, primary, secondary) in cases {
        let text = format!(
            "enum Message {{ case Routed(from: Int32, Bool)\n case Empty }}\n\
             func invalid() -> Message {{ return {call} }}\n",
        );
        let error = check_error(&text);
        let diagnostic = only_diagnostic(&error);
        assert_eq!(diagnostic.message(), expected_message);
        assert_label_text(diagnostic.primary(), &text, primary);
        let [declaration] = diagnostic.secondary_labels() else {
            panic!("arity diagnostics should retain declaration evidence");
        };
        assert_label_text(declaration, &text, secondary);
    }
}

#[test]
fn bare_payload_case_access_does_not_suggest_an_invalid_empty_call() {
    let text = "enum Message { case Value(value: Int32) }\n\
                func invalid() -> Message { return Message.Value }\n";
    let error = check_error(text);
    let diagnostic = only_diagnostic(&error);

    assert_eq!(
        diagnostic.message(),
        "enum case construction requires a direct call"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "call this enum case with its declared payload values"
    );
    assert!(
        !diagnostic.primary().message().contains("()"),
        "guidance for a payload-bearing case must not propose an empty call",
    );
}

#[test]
fn payload_annotation_checking_supports_forward_nominal_and_alias_types() {
    let checked = check(
        "enum Event { case Moved(destination: Point, PointAlias) }\n\
         alias PointAlias = Point\n\
         struct Point { let coordinate: Int32 }\n",
    );
    let event = enum_named(&checked, "Event");
    let event_case = checked
        .enums()
        .definition(event)
        .expect("Event should retain one case")
        .cases()[0]
        .id();
    let point = checked
        .structs()
        .definitions()
        .find(|definition| definition.name() == "Point")
        .expect("Point should retain one definition")
        .id();
    let point_type = checked
        .struct_signature(point)
        .expect("Point should retain one signature")
        .checked_type();
    let slots = checked
        .enum_signature(event)
        .expect("Event should retain one signature")
        .payload_for_case(event_case)
        .expect("Event.Moved should retain its payload");

    assert_eq!(slots.len(), 2);
    assert!(slots.iter().all(|slot| slot.checked_type() == point_type));
}

#[test]
fn invalid_and_duplicate_payload_declarations_keep_independent_source_evidence() {
    let duplicate_text = "enum Message { case Repeated(value: Int32, value: Bool) }\n";
    let duplicate = check_error(duplicate_text);
    let diagnostic = only_diagnostic(&duplicate);
    assert_eq!(diagnostic.message(), "duplicate enum payload label `value`");
    assert_eq!(
        diagnostic.primary().message(),
        "this construction label is already used by the same case"
    );
    let [first] = diagnostic.secondary_labels() else {
        panic!("a duplicate payload label should point to the first declaration");
    };
    assert_eq!(first.message(), "first declared here");
    assert_ne!(first.span(), diagnostic.primary().span());

    let invalid_text = "enum Broken { case Value(unknown: Missing, nonData: Type) }\n";
    let invalid = check_error(invalid_text);
    let [unknown, non_data] = invalid.diagnostics() else {
        panic!("both independently invalid payload annotations should be diagnosed");
    };
    assert_eq!(unknown.message(), "unknown type `Missing`");
    assert_label_text(unknown.primary(), invalid_text, "Missing");
    assert_eq!(
        non_data.message(),
        "enum payload annotation must denote a data type"
    );
    assert_eq!(non_data.primary().message(), "`Type` is not a data type");
    assert_label_text(non_data.primary(), invalid_text, "Type");
}

#[test]
fn use_site_case_visibility_never_projects_hidden_payload_shape() {
    let checked = check(
        "enum Message {\n\
             case Public(value: Int32)\n\
             case Secret(code: Int32, Bool)\n\
         }\n",
    );
    let message = enum_named(&checked, "Message");
    let definition = checked
        .enums()
        .definition(message)
        .expect("Message should retain its complete compiler-private definition");
    let [public, secret] = definition.cases() else {
        panic!("Message should retain both cases internally");
    };
    let visibility = SelectedSyntaxVisibility::new([definition.syntax(), public.source().syntax()]);
    let inventory = checked
        .enums()
        .case_use_site_inventory(message, &visibility)
        .expect("the local enum should produce one use-site projection");

    assert_eq!(inventory.visible_cases(), [public.id()]);
    assert!(inventory.has_additional_inhabited_cases());
    assert!(checked
        .enums()
        .visible_case_named(message, "Secret", &visibility)
        .expect("the enum owner belongs to this program")
        .is_none());
    assert!(
        !inventory.visible_cases().contains(&secret.id()),
        "the projection retains neither hidden case identity nor payload facts",
    );
}

#[test]
fn scrap_defined_payload_slots_join_their_flattened_case_identity() {
    let texts = [
        "enum Message { <<message cases>> }\n",
        "<<message cases>>=\ncase Value(value: Int32, Bool)\ncase Empty\n",
    ];
    let mut environment = StandardKernelEnvironment::new();
    let lexed = texts
        .iter()
        .enumerate()
        .map(|(index, text)| {
            let source_id = environment
                .sources_mut()
                .add_source(format!("enum-payload-scrap-{index}.lace"), *text);
            let source = environment
                .sources()
                .source(source_id)
                .expect("the scrap source should exist");
            let span = source
                .span(BytePosition::new(0), source.text().end_position())
                .expect("the complete source should form one code block");
            lace_lex::lex_code_block(source, span).expect("the scrap source should lex")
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
    .expect("the enum-body scrap should resolve");
    let module = lace_syntax::parse_module_chunk(
        &lexed[0],
        chunks[0]
            .module_chunk()
            .expect("the first block should contain the module"),
    )
    .expect("the enum module should parse");
    let [DeclarationSyntax::Enum(message)] = module.declarations() else {
        panic!("the module should contain one enum");
    };
    let [EnumBodyElementSyntax::ScrapReference(reference)] = message.body().elements() else {
        panic!("Message should retain one case-position scrap");
    };
    let parsed =
        lace_syntax::parse_resolved_enum_body_scrap_reference(&lexed, &graph, 0, reference)
            .expect("the payload cases should parse under enum-body grammar");
    let modules = [ModuleSyntaxInput::new(0, &module)];
    let scraps = [parsed];
    let checked = check_modules_with_scrap_input(
        environment.kernel_input(),
        &modules,
        ParsedScrapSyntaxInput::empty().with_enum_body_references(&scraps),
    )
    .expect("scrap-defined payload slots should check");
    let message = enum_named(&checked, "Message");
    let definition = checked
        .enums()
        .definition(message)
        .expect("Message should retain flattened cases");
    let [value, empty] = definition.cases() else {
        panic!("the scrap should contribute Value and Empty");
    };
    assert_eq!(value.id().ordinal(), 0);
    assert_eq!(empty.id().ordinal(), 1);
    let signature = checked
        .enum_signature(message)
        .expect("Message should retain one checked signature");
    assert_eq!(
        signature
            .payload_for_case(value.id())
            .expect("Value belongs to Message")
            .iter()
            .map(|slot| (slot.id().ordinal(), slot.external_label()))
            .collect::<Vec<_>>(),
        [(0, Some("value")), (1, None)],
    );
    assert!(signature
        .payload_for_case(empty.id())
        .expect("Empty belongs to Message")
        .is_empty());
}

fn check(text: &str) -> CheckedProgram {
    let module = parse_module(text);
    check_module(module.kernel_input(), module.module())
        .expect("the valid enum-payload fixture should check")
}

fn check_error(text: &str) -> SemanticError {
    let module = parse_module(text);
    check_module(module.kernel_input(), module.module())
        .expect_err("the invalid enum-payload fixture should be diagnosed")
}

fn only_diagnostic(error: &SemanticError) -> &Diagnostic {
    let [diagnostic] = error.diagnostics() else {
        panic!("one payload defect should produce one focused diagnostic");
    };
    diagnostic
}

fn enum_named(program: &CheckedProgram, name: &str) -> EnumID {
    let NameLookup::Unique(candidate) = program.declarations().lookup(program.module_scope(), name)
    else {
        panic!("the fixture should contain one nominal enum named `{name}`");
    };
    let content = program
        .declarations()
        .content(candidate.declaration().content())
        .expect("the enum lookup result should resolve");
    let DeclContentKind::Enum(enumeration) = content.kind() else {
        panic!("`{name}` should denote nominal enum content");
    };
    enumeration.enum_id()
}

fn function_named<'program>(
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

fn returned_construction(function: &HIRFunction) -> &lace_sema::HIREnumCaseConstructionExpression {
    let [HIRStatement::Return(returned)] = function.body().statements() else {
        panic!("the fixture function should contain one return");
    };
    let HIRExpression::EnumCaseConstruction(construction) =
        strip_identity_coercions(returned.expression())
    else {
        panic!("the returned operand should be one enum construction");
    };
    construction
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

fn assert_label_text(label: &Label, source: &str, expected: &str) {
    let start = label.span().start().offset();
    let end = label.span().end().offset();
    assert_eq!(&source[start..end], expected);
}

fn parse_module(text: &str) -> StandardKernelModule {
    StandardKernelModule::parse(file!(), text)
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
