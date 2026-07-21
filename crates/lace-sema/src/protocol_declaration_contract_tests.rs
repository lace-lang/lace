//! Index-phase contracts for protocol-first declaration identity.
//!
//! Semantic checking consumes this identity graph through separate demand-driven
//! facts. These tests deliberately stop after declaration indexing so they can
//! state the graph's invariants without coupling them to protocol signatures,
//! implementation headers, or conformance templates.

use super::*;

use lace_source::SourceManager;
use lace_syntax::{DeclarationSyntax, ModuleSyntax};

#[test]
fn interface_index_has_a_complete_telescope_and_owned_requirement_graph() {
    let module = parse_module(
        "interface Collection<Element: Type, N: Int>\n\
             where This: Printable\n\
         {\n\
             func zeta(this, value: Element)\n\
             func alpha(this) -> Int\n\
         }\n",
    );
    let checker = index_module(&module);
    let declarations = &checker.declarations;
    let module_scope = declarations.module_scope();
    let interface_declaration = unique_declaration(declarations, module_scope, "Collection");
    let interface_content = declarations
        .content(interface_declaration.content())
        .expect("interface lookup should expose indexed generic content");
    let DeclContentKind::Generic(generic) = interface_content.kind() else {
        panic!("every interface should expose a generic outer content layer");
    };
    let protocol_content_id = generic.inner_content();
    let protocol_content = declarations
        .content(protocol_content_id)
        .expect("the generic interface layer should wrap protocol content");
    let DeclContentKind::Protocol(protocol) = protocol_content.kind() else {
        panic!("an interface's inner content should be explicitly protocol content");
    };

    assert_eq!(
        declaration_names(declarations, generic.parameters()),
        ["This", "Element", "N"]
    );
    assert_eq!(generic.parameters()[0], protocol.this_parameter());
    assert_eq!(interface_content.binding(), protocol_content.binding());
    assert_eq!(
        protocol_content.outer_content(),
        Some(interface_declaration.content())
    );

    // The telescope is built in final order. Each parameter annotation sees
    // exactly the earlier prefix, while the requirement scope sees all three.
    let [this_binding_id, element_binding_id, n_binding_id] = generic.parameters() else {
        panic!("Collection should have one synthesized and two written parameters");
    };
    let this_parameter = generic_parameter(declarations, *this_binding_id);
    let element_parameter = generic_parameter(declarations, *element_binding_id);
    let n_parameter = generic_parameter(declarations, *n_binding_id);
    let this_visible_scope = declarations
        .binding(*this_binding_id)
        .expect("This should retain a binding")
        .containing_scope();
    let element_visible_scope = declarations
        .binding(*element_binding_id)
        .expect("Element should retain a binding")
        .containing_scope();

    assert_eq!(this_parameter.ordinal(), 0);
    assert_eq!(this_parameter.annotation_scope(), module_scope);
    assert_eq!(element_parameter.ordinal(), 1);
    assert_eq!(element_parameter.annotation_scope(), this_visible_scope);
    assert_eq!(n_parameter.ordinal(), 2);
    assert_eq!(n_parameter.annotation_scope(), element_visible_scope);
    assert_eq!(
        declarations
            .binding(*n_binding_id)
            .expect("N should retain a binding")
            .containing_scope(),
        generic.parameter_scope()
    );
    assert_eq!(
        declarations
            .scope(this_visible_scope)
            .expect("the first telescope prefix should be indexed")
            .parent(),
        Some(module_scope)
    );
    assert_eq!(
        declarations
            .scope(element_visible_scope)
            .expect("the second telescope prefix should be indexed")
            .parent(),
        Some(this_visible_scope)
    );
    assert_eq!(
        declarations
            .scope(generic.parameter_scope())
            .expect("the complete telescope scope should be indexed")
            .parent(),
        Some(element_visible_scope)
    );
    assert!(matches!(
        declarations.lookup(module_scope, "This"),
        NameLookup::NotFound
    ));
    assert_unique_binding(
        declarations,
        element_parameter.annotation_scope(),
        "This",
        *this_binding_id,
    );
    assert!(matches!(
        declarations.lookup(element_parameter.annotation_scope(), "Element"),
        NameLookup::NotFound
    ));
    assert_unique_binding(
        declarations,
        n_parameter.annotation_scope(),
        "Element",
        *element_binding_id,
    );
    for (name, binding) in [
        ("This", *this_binding_id),
        ("Element", *element_binding_id),
        ("N", *n_binding_id),
    ] {
        assert_unique_binding(declarations, generic.parameter_scope(), name, binding);
    }

    assert_eq!(
        declarations
            .scope(protocol.requirement_scope())
            .expect("the protocol requirement scope should be indexed")
            .parent(),
        Some(generic.parameter_scope())
    );
    assert_eq!(
        declaration_names(declarations, protocol.requirements()),
        ["zeta", "alpha"],
        "requirement order follows source rather than lexical spelling"
    );
    assert!(matches!(
        declarations.lookup(module_scope, "zeta"),
        NameLookup::NotFound
    ));

    let [zeta_binding_id, alpha_binding_id] = protocol.requirements() else {
        panic!("Collection should retain both requirements in source order");
    };
    for (ordinal, binding_id) in [zeta_binding_id, alpha_binding_id].into_iter().enumerate() {
        let binding = declarations
            .binding(*binding_id)
            .expect("a requirement binding should remain indexed");
        assert_eq!(binding.containing_scope(), protocol.requirement_scope());
        assert_unique_binding(
            declarations,
            protocol.requirement_scope(),
            binding.name().text().expect("requirements are named"),
            *binding_id,
        );

        let content = declarations
            .content(binding.outermost_content())
            .expect("requirement content should remain indexed");
        let DeclContentKind::FunctionRequirement(requirement) = content.kind() else {
            panic!("a bodyless requirement must not masquerade as function content");
        };
        assert_eq!(content.binding(), *binding_id);
        assert_eq!(requirement.protocol_content(), protocol_content_id);
        assert_eq!(requirement.ordinal(), ordinal);
        assert_eq!(
            declarations
                .scope(requirement.parameter_scope())
                .expect("the requirement parameter scope should be indexed")
                .parent(),
            Some(protocol.requirement_scope())
        );

        for (parameter_ordinal, parameter_binding_id) in
            requirement.parameters().iter().copied().enumerate()
        {
            let parameter_binding = declarations
                .binding(parameter_binding_id)
                .expect("a requirement parameter should remain indexed");
            assert_eq!(
                parameter_binding.containing_scope(),
                requirement.parameter_scope()
            );
            let parameter_content = declarations
                .content(parameter_binding.outermost_content())
                .expect("requirement parameter content should remain indexed");
            let DeclContentKind::FunctionRequirementParameter(parameter) = parameter_content.kind()
            else {
                panic!("requirement parameters need content distinct from function parameters");
            };
            assert_eq!(parameter.requirement_content(), binding.outermost_content());
            assert_eq!(parameter.ordinal(), parameter_ordinal);
        }
    }

    let constructor_id = checker
        .protocols
        .constructor_for_declaration(interface_declaration)
        .expect("interface indexing should register its nominal constructor");
    assert_eq!(
        checker
            .protocols
            .constructor_for_declaration(interface_declaration),
        Some(constructor_id),
        "repeated declaration-to-constructor lookup should preserve identity"
    );
    let constructor = checker
        .protocols
        .constructor(constructor_id)
        .expect("the registered constructor identity should resolve");
    assert_eq!(constructor.declaration(), interface_declaration);
    assert_eq!(constructor.parameter_count(), 3);
    assert_eq!(
        constructor.requirements(),
        &[
            declarations
                .binding(*zeta_binding_id)
                .unwrap()
                .outermost_content(),
            declarations
                .binding(*alpha_binding_id)
                .unwrap()
                .outermost_content(),
        ]
    );

    assert_interface_origins_and_anchors(
        &module,
        declarations,
        interface_content.binding(),
        *this_binding_id,
        *element_binding_id,
        *zeta_binding_id,
    );
}

#[test]
fn a_generic_requirement_wraps_its_contract_under_the_complete_interface_scope() {
    let module = parse_module(
        "interface Transform<Input: Type> {\n\
             func apply<Output: Type>(this, value: Input) -> Output\n\
         }\n",
    );
    let checker = index_module(&module);
    let declarations = &checker.declarations;
    let interface_declaration =
        unique_declaration(declarations, declarations.module_scope(), "Transform");
    let interface_content = declarations
        .content(interface_declaration.content())
        .expect("Transform should expose generic protocol content");
    let DeclContentKind::Generic(interface_generic) = interface_content.kind() else {
        panic!("an interface always exposes its complete generic telescope");
    };
    let protocol_content_id = interface_generic.inner_content();
    let protocol = protocol_content_by_id(declarations, protocol_content_id);
    let [requirement_binding_id] = protocol.requirements() else {
        panic!("Transform should own its generic apply requirement");
    };
    let requirement_binding = declarations
        .binding(*requirement_binding_id)
        .expect("the generic requirement binding should resolve");
    assert_eq!(requirement_binding.name().text(), Some("apply"));
    assert_eq!(
        requirement_binding.containing_scope(),
        protocol.requirement_scope()
    );

    let requirement_generic_content_id = requirement_binding.outermost_content();
    let requirement_generic_content = declarations
        .content(requirement_generic_content_id)
        .expect("the generic requirement's exposed content should resolve");
    let DeclContentKind::Generic(requirement_generic) = requirement_generic_content.kind() else {
        panic!("a generic requirement should expose a generic outer layer");
    };
    assert_eq!(
        requirement_generic_content.binding(),
        *requirement_binding_id
    );
    assert_eq!(requirement_generic_content.outer_content(), None);
    assert_eq!(
        declaration_names(declarations, requirement_generic.parameters()),
        ["Output"]
    );

    let output_binding_id = requirement_generic.parameters()[0];
    let output_parameter = generic_parameter(declarations, output_binding_id);
    assert_eq!(output_parameter.ordinal(), 0);
    assert_eq!(
        output_parameter.annotation_scope(),
        protocol.requirement_scope()
    );
    assert_unique_binding(
        declarations,
        output_parameter.annotation_scope(),
        "This",
        interface_generic.parameters()[0],
    );
    assert_unique_binding(
        declarations,
        output_parameter.annotation_scope(),
        "Input",
        interface_generic.parameters()[1],
    );
    assert!(matches!(
        declarations.lookup(output_parameter.annotation_scope(), "Output"),
        NameLookup::NotFound
    ));
    assert_unique_binding(
        declarations,
        requirement_generic.parameter_scope(),
        "Output",
        output_binding_id,
    );

    let requirement_content_id = requirement_generic.inner_content();
    let requirement_content = declarations
        .content(requirement_content_id)
        .expect("the generic wrapper should navigate to its callable contract");
    let DeclContentKind::FunctionRequirement(requirement) = requirement_content.kind() else {
        panic!("the generic inner declaration should remain a bodyless requirement");
    };
    assert_eq!(requirement_content.binding(), *requirement_binding_id);
    assert_eq!(
        requirement_content.outer_content(),
        Some(requirement_generic_content_id)
    );
    assert_eq!(requirement.protocol_content(), protocol_content_id);
    assert_eq!(requirement.ordinal(), 0);
    assert_eq!(
        declarations
            .scope(requirement.parameter_scope())
            .expect("the positional parameter scope should remain indexed")
            .parent(),
        Some(requirement_generic.parameter_scope())
    );
    assert_eq!(
        declaration_names(declarations, requirement.parameters()),
        ["this", "value"]
    );
    for (ordinal, parameter_binding_id) in requirement.parameters().iter().copied().enumerate() {
        let parameter_binding = declarations.binding(parameter_binding_id).unwrap();
        let parameter_content = declarations
            .content(parameter_binding.outermost_content())
            .unwrap();
        let DeclContentKind::FunctionRequirementParameter(parameter) = parameter_content.kind()
        else {
            panic!("generic requirement parameters remain requirement-owned content");
        };
        assert_eq!(parameter.requirement_content(), requirement_content_id);
        assert_eq!(parameter.ordinal(), ordinal);
    }

    assert_unique_binding(
        declarations,
        protocol.requirement_scope(),
        "apply",
        *requirement_binding_id,
    );
    let constructor_id = checker
        .protocols
        .constructor_for_declaration(interface_declaration)
        .expect("Transform should register one nominal constructor");
    assert_eq!(
        checker
            .protocols
            .constructor(constructor_id)
            .unwrap()
            .requirements(),
        &[requirement_generic_content_id],
        "the constructor records the generic requirement's exposed identity"
    );
}

#[test]
fn a_written_this_parameter_is_rejected_before_interface_identity_is_visible() {
    let text = "interface Broken<This: Type> { func value(this) }\n";
    let module = parse_module(text);
    let checker = index_module(&module);

    assert!(matches!(
        checker
            .declarations
            .lookup(checker.declarations.module_scope(), "Broken"),
        NameLookup::NotFound
    ));
    assert_eq!(checker.protocols.constructor_count(), 0);
    assert!(checker.diagnostics.iter().any(|diagnostic| {
        diagnostic.message().contains("This")
            && diagnostic.primary().span().start().offset() == text.find("This").unwrap()
    }));
}

#[test]
fn protocol_and_implementation_graphs_ignore_top_level_source_placement() {
    let before = parse_module(
        "interface Printable { func render(this) -> Int32 }\n\
         implement Printable for Int32 {\n\
             func render(this) -> Int32 { return 0 }\n\
         }\n\
         func sentinel() -> Int32 { return 0 }\n",
    );
    let after = parse_module(
        "func sentinel() -> Int32 { return 0 }\n\
         implement Printable for Int32 {\n\
             func render(this) -> Int32 { return 0 }\n\
         }\n\
         interface Printable { func render(this) -> Int32 }\n",
    );
    let before_checker = index_module(&before);
    let after_checker = index_module(&after);
    let expected = ProtocolImplementationSnapshot {
        interface_parameters: vec!["This".to_owned()],
        requirements: vec!["render".to_owned()],
        implementation_kinds: vec![ImplementationKind::Conformance],
        implementation_members: vec![vec!["render".to_owned()]],
        conformance_count: 1,
    };

    assert_eq!(semantic_snapshot(&before_checker), expected);
    assert_eq!(semantic_snapshot(&after_checker), expected);
    assert_stable_routes_within_program(&before_checker);
    assert_stable_routes_within_program(&after_checker);
}

#[test]
fn anonymous_implementations_separate_all_and_automatic_conformance_inventories() {
    let module = parse_module(
        "implement Int32 {\n\
             func helper(this: Int32) -> Int32 { return 0 }\n\
         }\n\
         implement Printable for Int32 {\n\
             func render(this) -> Int32 { return 0 }\n\
         }\n",
    );
    let checker = index_module(&module);
    let declarations = &checker.declarations;
    let module_scope = declarations.module_scope();
    let [plain_binding_id, conformance_binding_id] = declarations.implementation_bindings() else {
        panic!("both implementation forms should enter the all-implementation inventory");
    };

    assert_eq!(
        declarations.conformance_implementation_bindings_in_scope(module_scope),
        &[*conformance_binding_id]
    );
    for name in ["implement", "helper", "render"] {
        assert!(matches!(
            declarations.lookup(module_scope, name),
            NameLookup::NotFound
        ));
    }

    let plain = implementation_content(declarations, *plain_binding_id);
    let conformance = implementation_content(declarations, *conformance_binding_id);
    assert_eq!(plain.kind(), ImplementationKind::Plain);
    assert_eq!(conformance.kind(), ImplementationKind::Conformance);
    assert_eq!(plain.telescope_scope(), module_scope);
    assert_eq!(
        declarations
            .scope(plain.member_scope())
            .expect("the plain member scope should be indexed")
            .parent(),
        Some(module_scope)
    );
    let [helper_binding_id] = plain.direct_members() else {
        panic!("the plain implementation should retain its direct helper member");
    };
    assert_eq!(
        declarations
            .binding(*helper_binding_id)
            .expect("the plain direct member should retain identity")
            .containing_scope(),
        plain.member_scope()
    );
    assert!(matches!(
        declarations
            .content(
                declarations
                    .binding(*helper_binding_id)
                    .unwrap()
                    .outermost_content()
            )
            .unwrap()
            .kind(),
        DeclContentKind::Function(_)
    ));
    assert_unique_binding(
        declarations,
        plain.member_scope(),
        "helper",
        *helper_binding_id,
    );
    assert_direct_unique_binding(
        declarations,
        plain.member_scope(),
        "helper",
        *helper_binding_id,
    );

    let [DeclarationSyntax::Implementation(plain_syntax), DeclarationSyntax::Implementation(conformance_syntax)] =
        module.declarations()
    else {
        panic!("the source fixture should contain its two implementations");
    };
    for (binding_id, syntax) in [
        (*plain_binding_id, plain_syntax),
        (*conformance_binding_id, conformance_syntax),
    ] {
        let binding = declarations
            .binding(binding_id)
            .expect("an anonymous implementation should retain stable identity");
        assert!(matches!(binding.name(), DeclName::Anonymous));
        let DeclOrigin::Source(syntax_id) = binding.origin() else {
            panic!("source implementations should retain source provenance");
        };
        let indexed_syntax = declarations
            .syntax(syntax_id)
            .expect("implementation provenance should resolve");
        assert_eq!(
            indexed_syntax.kind(),
            IndexedSyntaxKind::ImplementationDeclaration
        );
        assert_eq!(indexed_syntax.origin().span(), syntax.span());
        assert_eq!(
            declarations.declaration_span_for_binding(binding_id),
            Some(syntax.span())
        );
        assert_eq!(
            declarations.diagnostic_span_for_binding(binding_id),
            Some(syntax.span()),
            "anonymous source declarations use their full declaration as the deliberate fallback anchor"
        );
    }
}

#[test]
fn a_generic_implementation_owns_source_ordered_members_under_its_telescope() {
    let module = parse_module(
        "implement<T: Type> Printable for T {\n\
             func map(this, value: T) -> T { return value }\n\
             func map(this) -> T { return this }\n\
         }\n",
    );
    let checker = index_module(&module);
    let declarations = &checker.declarations;
    let [implementation_binding_id] = declarations.implementation_bindings() else {
        panic!("the generic implementation should have one anonymous identity");
    };
    let binding = declarations.binding(*implementation_binding_id).unwrap();
    let outer_content = declarations.content(binding.outermost_content()).unwrap();
    let DeclContentKind::Generic(generic) = outer_content.kind() else {
        panic!("a generic implementation should expose its generic wrapper");
    };
    assert_eq!(declaration_names(declarations, generic.parameters()), ["T"]);

    let implementation_content_id = generic.inner_content();
    let implementation = implementation_content_by_id(declarations, implementation_content_id);
    assert_eq!(implementation.kind(), ImplementationKind::Conformance);
    assert_eq!(implementation.telescope_scope(), generic.parameter_scope());
    assert_eq!(
        declarations
            .scope(implementation.member_scope())
            .expect("the member scope should be indexed")
            .parent(),
        Some(generic.parameter_scope())
    );
    assert_unique_binding(
        declarations,
        implementation.member_scope(),
        "T",
        generic.parameters()[0],
    );
    assert!(matches!(
        declarations.lookup(declarations.module_scope(), "T"),
        NameLookup::NotFound
    ));

    assert_eq!(
        declaration_names(declarations, implementation.direct_members()),
        ["map", "map"]
    );
    let [first_member, second_member] = implementation.direct_members() else {
        panic!("both direct members should remain in source order");
    };
    let source_ordered_parameter_counts = [first_member, second_member]
        .into_iter()
        .map(|member_id| {
            let member = declarations.binding(*member_id).unwrap();
            let content = declarations.content(member.outermost_content()).unwrap();
            let DeclContentKind::Function(function) = content.kind() else {
                panic!("a direct map declaration should retain function content");
            };
            function.parameters().len()
        })
        .collect::<Vec<_>>();
    assert_eq!(
        source_ordered_parameter_counts,
        [2, 1],
        "direct-member order follows the distinguishable source signatures"
    );
    for member_id in [first_member, second_member] {
        let member = declarations
            .binding(*member_id)
            .expect("a direct member should retain stable identity");
        assert_eq!(member.containing_scope(), implementation.member_scope());
        assert!(matches!(
            declarations
                .content(member.outermost_content())
                .unwrap()
                .kind(),
            DeclContentKind::Function(_)
        ));
    }

    let NameLookup::Overloaded(overloads) =
        declarations.lookup(implementation.member_scope(), "map")
    else {
        panic!("same-named direct members should form an unordered overload set");
    };
    assert_eq!(overloads.candidates().len(), 2);
    assert_eq!(
        overloads
            .candidates()
            .iter()
            .map(|candidate| {
                declarations
                    .content(candidate.declaration().content())
                    .unwrap()
                    .binding()
            })
            .collect::<Vec<_>>(),
        [*first_member, *second_member]
    );
    assert!(matches!(
        declarations.lookup(declarations.module_scope(), "map"),
        NameLookup::NotFound
    ));
}

#[test]
fn nested_implementation_identity_and_members_remain_isolated_from_the_outer_body() {
    let module = parse_module(
        "implement Int32 {\n\
             func outer_first(this: Int32) -> Int32 { return 0 }\n\
             implement Printable for Int32 {\n\
                 func nested_only(this) -> Int32 { return 1 }\n\
             }\n\
             func outer_last(this: Int32) -> Int32 { return 2 }\n\
         }\n",
    );
    let checker = index_module(&module);
    let declarations = &checker.declarations;
    let module_scope = declarations.module_scope();
    let [outer_binding_id, nested_binding_id] = declarations.implementation_bindings() else {
        panic!("outer and nested implementations should have distinct anonymous identities");
    };
    let outer = implementation_content(declarations, *outer_binding_id);
    let nested = implementation_content(declarations, *nested_binding_id);

    assert_eq!(outer.kind(), ImplementationKind::Plain);
    assert_eq!(nested.kind(), ImplementationKind::Conformance);
    assert_eq!(outer.telescope_scope(), module_scope);
    assert_eq!(nested.telescope_scope(), outer.member_scope());
    assert_eq!(
        declarations
            .binding(*nested_binding_id)
            .expect("the nested anonymous binding should remain indexed")
            .containing_scope(),
        outer.member_scope()
    );
    assert_eq!(
        declarations
            .scope(nested.member_scope())
            .expect("the nested implementation member scope should remain indexed")
            .parent(),
        Some(outer.member_scope())
    );

    assert_eq!(
        declaration_names(declarations, outer.direct_members()),
        ["outer_first", "outer_last"],
        "the nested anonymous implementation is not a named outer member"
    );
    assert_eq!(
        declaration_names(declarations, nested.direct_members()),
        ["nested_only"]
    );
    assert!(!outer.direct_members().contains(nested_binding_id));
    assert_eq!(
        declarations.conformance_implementation_bindings_in_scope(module_scope),
        &[],
        "the outer plain implementation creates no module conformance candidate"
    );
    assert_eq!(
        declarations.conformance_implementation_bindings_in_scope(outer.member_scope()),
        &[*nested_binding_id],
        "the nested conformance belongs to the outer implementation's lexical scope"
    );

    let [nested_member_id] = nested.direct_members() else {
        panic!("the nested implementation should own its one direct function");
    };
    assert_eq!(
        declarations
            .binding(*nested_member_id)
            .expect("the nested member binding should resolve")
            .containing_scope(),
        nested.member_scope()
    );
    assert_direct_unique_binding(
        declarations,
        nested.member_scope(),
        "nested_only",
        *nested_member_id,
    );
    assert!(matches!(
        declarations.lookup(outer.member_scope(), "nested_only"),
        NameLookup::NotFound
    ));
    assert!(matches!(
        declarations.lookup_direct(nested.member_scope(), "outer_first"),
        NameLookup::NotFound
    ));
    assert_unique_binding(
        declarations,
        nested.member_scope(),
        "outer_first",
        outer.direct_members()[0],
    );
    for name in ["outer_first", "nested_only", "outer_last"] {
        assert!(matches!(
            declarations.lookup(module_scope, name),
            NameLookup::NotFound
        ));
    }
}

fn assert_interface_origins_and_anchors(
    module: &ModuleSyntax,
    declarations: &DeclarationIndex,
    interface_binding_id: DeclBindingID,
    this_binding_id: DeclBindingID,
    written_parameter_id: DeclBindingID,
    requirement_binding_id: DeclBindingID,
) {
    let [DeclarationSyntax::Interface(interface)] = module.declarations() else {
        panic!("the source fixture should contain one interface");
    };
    let interface_binding = declarations.binding(interface_binding_id).unwrap();
    let DeclOrigin::Source(interface_syntax_id) = interface_binding.origin() else {
        panic!("an interface binding should retain source provenance");
    };
    let indexed_interface = declarations.syntax(interface_syntax_id).unwrap();
    assert_eq!(
        indexed_interface.kind(),
        IndexedSyntaxKind::InterfaceDeclaration
    );
    assert_eq!(indexed_interface.origin().span(), interface.span());
    assert_eq!(
        interface_binding.name().written_span(),
        Some(interface.name().span())
    );
    assert_eq!(
        declarations.declaration_span_for_binding(interface_binding_id),
        Some(interface.span())
    );

    let this_binding = declarations.binding(this_binding_id).unwrap();
    assert_eq!(this_binding.name().text(), Some("This"));
    assert_eq!(this_binding.name().written_span(), None);
    let DeclOrigin::Synthesized(this_origin) = this_binding.origin() else {
        panic!("This should retain synthesized provenance");
    };
    assert_eq!(this_origin.parent(), interface_binding_id);
    assert_eq!(
        this_origin.role(),
        SynthesizedDeclRole::InterfaceThisParameter
    );
    assert_eq!(
        this_origin.diagnostic_anchor(),
        Some(interface.name().span())
    );
    assert_eq!(
        declarations.declaration_span_for_binding(this_binding_id),
        None
    );
    assert_eq!(
        declarations.diagnostic_span_for_binding(this_binding_id),
        Some(interface.name().span())
    );

    for (binding_id, expected_kind) in [
        (written_parameter_id, IndexedSyntaxKind::GenericParameter),
        (
            requirement_binding_id,
            IndexedSyntaxKind::FunctionRequirement,
        ),
    ] {
        let binding = declarations.binding(binding_id).unwrap();
        let DeclOrigin::Source(syntax_id) = binding.origin() else {
            panic!("written interface declarations should retain source provenance");
        };
        assert_eq!(
            declarations.syntax(syntax_id).unwrap().kind(),
            expected_kind
        );
    }
}

#[derive(Debug, Eq, PartialEq)]
struct ProtocolImplementationSnapshot {
    interface_parameters: Vec<String>,
    requirements: Vec<String>,
    implementation_kinds: Vec<ImplementationKind>,
    implementation_members: Vec<Vec<String>>,
    conformance_count: usize,
}

fn semantic_snapshot(checker: &SemanticChecker<'_>) -> ProtocolImplementationSnapshot {
    let declarations = &checker.declarations;
    let interface = unique_declaration(declarations, declarations.module_scope(), "Printable");
    let DeclContentKind::Generic(generic) = declarations
        .content(interface.content())
        .expect("Printable should resolve")
        .kind()
    else {
        panic!("Printable should expose generic content");
    };
    let protocol = protocol_content_by_id(declarations, generic.inner_content());

    let implementation_kinds = declarations
        .implementation_bindings()
        .iter()
        .map(|binding| implementation_content(declarations, *binding).kind())
        .collect::<Vec<_>>();
    let implementation_members = declarations
        .implementation_bindings()
        .iter()
        .map(|binding| {
            declaration_names(
                declarations,
                implementation_content(declarations, *binding).direct_members(),
            )
        })
        .collect::<Vec<_>>();

    ProtocolImplementationSnapshot {
        interface_parameters: declaration_names(declarations, generic.parameters()),
        requirements: declaration_names(declarations, protocol.requirements()),
        implementation_kinds,
        implementation_members,
        conformance_count: declarations
            .conformance_implementation_bindings_in_scope(declarations.module_scope())
            .len(),
    }
}

fn assert_stable_routes_within_program(checker: &SemanticChecker<'_>) {
    let declarations = &checker.declarations;
    let module_scope = declarations.module_scope();
    let first_lookup = unique_declaration(declarations, module_scope, "Printable");
    let second_lookup = unique_declaration(declarations, module_scope, "Printable");
    assert_eq!(first_lookup, second_lookup);

    let generic_content = declarations.content(first_lookup.content()).unwrap();
    let DeclContentKind::Generic(generic) = generic_content.kind() else {
        panic!("Printable should expose generic content");
    };
    let protocol_content = declarations.content(generic.inner_content()).unwrap();
    assert_eq!(protocol_content.binding(), generic_content.binding());
    let protocol = protocol_content_by_id(declarations, generic.inner_content());
    let constructor_id = checker
        .protocols
        .constructor_for_declaration(first_lookup)
        .expect("Printable should have a constructor");
    let constructor = checker.protocols.constructor(constructor_id).unwrap();
    assert_eq!(constructor.declaration(), first_lookup);
    assert_eq!(
        constructor.requirements(),
        protocol
            .requirements()
            .iter()
            .map(|binding| declarations.binding(*binding).unwrap().outermost_content())
            .collect::<Vec<_>>()
    );

    let [implementation_binding] = declarations.implementation_bindings() else {
        panic!("the snapshot fixture should have one implementation");
    };
    let implementation = implementation_content(declarations, *implementation_binding);
    let [member_binding] = implementation.direct_members() else {
        panic!("the implementation should have one direct member");
    };
    assert_unique_binding(
        declarations,
        implementation.member_scope(),
        "render",
        *member_binding,
    );
    assert_eq!(
        declarations.conformance_implementation_bindings_in_scope(module_scope),
        &[*implementation_binding]
    );
}

fn implementation_content(
    declarations: &DeclarationIndex,
    binding_id: DeclBindingID,
) -> &ImplementationDeclContent {
    let binding = declarations
        .binding(binding_id)
        .expect("an inventoried implementation binding should resolve");
    let exposed_content = declarations
        .content(binding.outermost_content())
        .expect("an inventoried implementation's content should resolve");
    assert_eq!(
        exposed_content.binding(),
        binding_id,
        "inventory, binding, and exposed content should converge on one stable identity"
    );
    let implementation_content_id = match exposed_content.kind() {
        DeclContentKind::Generic(generic) => generic.inner_content(),
        DeclContentKind::Implementation(_) => binding.outermost_content(),
        _ => panic!("the implementation inventory should contain only implementations"),
    };

    let concrete_content = declarations
        .content(implementation_content_id)
        .expect("the concrete implementation content should resolve");
    assert_eq!(concrete_content.binding(), binding_id);
    assert_eq!(
        concrete_content.outer_content(),
        matches!(exposed_content.kind(), DeclContentKind::Generic(_))
            .then_some(binding.outermost_content())
    );

    implementation_content_by_id(declarations, implementation_content_id)
}

fn implementation_content_by_id(
    declarations: &DeclarationIndex,
    content_id: DeclContentID,
) -> &ImplementationDeclContent {
    let content = declarations
        .content(content_id)
        .expect("implementation content should resolve");
    let DeclContentKind::Implementation(implementation) = content.kind() else {
        panic!("the selected content should be an implementation");
    };

    implementation
}

fn protocol_content_by_id(
    declarations: &DeclarationIndex,
    content_id: DeclContentID,
) -> &ProtocolDeclContent {
    let content = declarations
        .content(content_id)
        .expect("protocol content should resolve");
    let DeclContentKind::Protocol(protocol) = content.kind() else {
        panic!("the selected content should be a protocol");
    };

    protocol
}

fn generic_parameter(
    declarations: &DeclarationIndex,
    binding_id: DeclBindingID,
) -> GenericParameterDeclContent {
    let binding = declarations
        .binding(binding_id)
        .expect("a generic parameter binding should resolve");
    let content = declarations
        .content(binding.outermost_content())
        .expect("generic parameter content should resolve");
    let DeclContentKind::GenericParameter(parameter) = content.kind() else {
        panic!("the selected binding should be a generic parameter");
    };

    *parameter
}

fn declaration_names(declarations: &DeclarationIndex, bindings: &[DeclBindingID]) -> Vec<String> {
    bindings
        .iter()
        .map(|binding| {
            declarations
                .binding(*binding)
                .expect("an inventoried binding should resolve")
                .name()
                .text()
                .expect("the requested declarations should be named")
                .to_owned()
        })
        .collect()
}

fn assert_unique_binding(
    declarations: &DeclarationIndex,
    scope: ScopeID,
    name: &str,
    expected_binding: DeclBindingID,
) {
    let declaration = unique_declaration(declarations, scope, name);
    assert_eq!(
        declarations
            .content(declaration.content())
            .expect("lookup content should resolve")
            .binding(),
        expected_binding
    );
}

fn assert_direct_unique_binding(
    declarations: &DeclarationIndex,
    scope: ScopeID,
    name: &str,
    expected_binding: DeclBindingID,
) {
    let NameLookup::Unique(candidate) = declarations.lookup_direct(scope, name) else {
        panic!("`{name}` should resolve directly in the selected scope");
    };
    assert_eq!(candidate.contributing_scope(), scope);
    assert_eq!(
        declarations
            .content(candidate.declaration().content())
            .expect("direct lookup content should resolve")
            .binding(),
        expected_binding
    );
}

fn unique_declaration(declarations: &DeclarationIndex, scope: ScopeID, name: &str) -> DeclRef {
    let NameLookup::Unique(candidate) = declarations.lookup(scope, name) else {
        panic!("`{name}` should resolve to one declaration");
    };

    candidate.declaration()
}

fn index_module<'syntax>(module: &'syntax StandardKernelModule) -> SemanticChecker<'syntax> {
    let mut checker = SemanticChecker::new(module.kernel_input(), &[], &[]);
    checker.index_declarations(0, 0, module.declarations());
    checker
}

struct StandardKernelModule {
    _sources: SourceManager,
    kernel: lace_frontend_test_support::ParsedPlainModule,
    module: lace_frontend_test_support::ParsedPlainModule,
}

impl StandardKernelModule {
    fn kernel_input(&self) -> KernelSyntaxInput<'_> {
        KernelSyntaxInput::new(self.kernel.module())
    }
}

impl std::ops::Deref for StandardKernelModule {
    type Target = ModuleSyntax;

    fn deref(&self) -> &Self::Target {
        self.module.module()
    }
}

fn parse_module(text: &str) -> StandardKernelModule {
    let mut sources = SourceManager::new();
    let kernel = lace_frontend_test_support::parse_plain_module(
        &mut sources,
        EMBEDDED_KERNEL_SOURCE_NAME,
        EMBEDDED_KERNEL_SOURCE,
    )
    .expect("the standard kernel should parse before the declaration fixture");
    let module = lace_frontend_test_support::parse_plain_module(
        &mut sources,
        "protocol-declaration-contract.lace",
        text,
    )
    .expect("the declaration fixture should parse in the kernel source manager");

    StandardKernelModule {
        _sources: sources,
        kernel,
        module,
    }
}
