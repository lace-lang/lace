//! Black-box contracts for provider-sensitive semantics across logical modules.
//!
//! Environment and primary modules are sibling declaration scopes. They share
//! the prelude, but they do not see one another until imports introduce an
//! explicit visibility edge. Operator callables, conformance implementations,
//! and implicit-conversion providers must all honor that same ownership rule.
//! These contracts inspect the semantic identities retained in HIR so that a
//! coincidentally successful check cannot conceal selection from the wrong
//! logical module.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_sema::{
    check_semantic_program, CheckedProgram, ConformanceEvidence, EnvironmentModuleRole,
    EnvironmentModuleSyntaxInput, HIRCallExpression, HIRCoercionExpression, HIRDeclaration,
    HIRExpression, HIRFunction, HIRModule, HIRStatement, KernelSyntaxInput, KnownEnvironmentModule,
    LogicalModuleSyntaxInput, ModuleID, ModuleSyntaxInput, OperatorMetadataLookupError,
    ParsedScrapSyntaxInput, PrecedenceComparison, PreludeSyntaxInput, SemanticError,
    SemanticProgramCheckError, SemanticProgramInput, TypeConvertibilityWitness,
    EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::SourceManager;
use lace_syntax::OperatorFixity;

const ENVIRONMENT_NAME: &str = "Core";
const CORE_TYPE_CLAIMS: &str = "core(array_type) type Array<N: Int, T>;\n\
     core(byte_type) type Byte;\n\
     core(string_type) type String;\n\
     core(utf8_code_unit_count) func utf8_code_unit_count(of text: String) -> Int;\n\
     core(utf8_code_unit) func utf8_code_unit(of text: String, at index: Int) -> Byte;\n";

#[test]
fn inherited_prelude_operator_selects_the_sibling_local_callable() {
    let environment_source = "infix func +(left: Bool, right: Bool) -> Bool { return left }\n\
         func environment_operator(left: Bool, right: Bool) -> Bool { return left + right }\n";
    let primary_source = "infix func +(left: Bool, right: Bool) -> Bool { return right }\n\
         func primary_operator(left: Bool, right: Bool) -> Bool { return left + right }\n";
    let checked = check_siblings("", environment_source, primary_source)
        .expect("each inherited operator occurrence should select its owner-local overload");
    let environment = checked
        .environment_module(EnvironmentModuleRole::Core)
        .expect("the core environment module should be checked");
    let primary = checked.primary_module();
    let environment_hir = environment
        .hir()
        .expect("an ordinary environment module should retain HIR");
    let primary_hir = primary.hir().expect("the primary module should retain HIR");
    let environment_call = returned_call(function_named(environment_hir, "environment_operator"));
    let primary_call = returned_call(function_named(primary_hir, "primary_operator"));

    assert_eq!(
        environment_call.callee(),
        function_named(environment_hir, "+").declaration(),
    );
    assert_eq!(
        primary_call.callee(),
        function_named(primary_hir, "+").declaration(),
    );
    assert_eq!(
        declaration_owner(&checked, environment_call.callee()),
        environment.id(),
    );
    assert_eq!(
        declaration_owner(&checked, primary_call.callee()),
        primary.id(),
    );
    let environment_operator = environment_call
        .call_site()
        .operator_declaration()
        .expect("operator notation should retain its metadata identity");
    let primary_operator = primary_call
        .call_site()
        .operator_declaration()
        .expect("operator notation should retain its metadata identity");
    assert_eq!(
        environment_operator, primary_operator,
        "both calls should retain the one inherited prelude operator identity",
    );
}

#[test]
fn an_environment_only_precedence_bridge_does_not_order_primary_operators() {
    let checked = check_siblings(
        "precedence BridgeHigh {}\n\
         precedence BridgeLow {}\n",
        "precedence EnvironmentBridge {\n\
             lower_than: BridgeHigh;\n\
             higher_than: BridgeLow\n\
         }\n\
         infix operator %%% : EnvironmentBridge\n",
        "",
    )
    .expect("an environment-only relation path should not affect its sibling");
    let environment = checked
        .environment_module(EnvironmentModuleRole::Core)
        .expect("the core environment module should be checked");
    let environment_closure = module_closure(&checked, environment.id());
    let primary_closure = module_closure(&checked, checked.primary_module().id());
    let metadata = checked.operator_metadata();
    let high = metadata
        .precedence_group_named(environment_closure, "BridgeHigh")
        .expect("the environment closure should resolve")
        .expect("the prelude should provide BridgeHigh");
    let low = metadata
        .precedence_group_named(environment_closure, "BridgeLow")
        .expect("the environment closure should resolve")
        .expect("the prelude should provide BridgeLow");
    let bridge = metadata
        .precedence_group_named(environment_closure, "EnvironmentBridge")
        .expect("the environment closure should resolve")
        .expect("the environment should provide its local bridge");
    let environment_operator = metadata
        .operator_declared(environment_closure, OperatorFixity::Infix, "%%%")
        .expect("the environment closure should resolve")
        .expect("the environment should provide its local operator");

    assert_eq!(
        metadata.compare_precedence(environment_closure, high, low),
        Ok(PrecedenceComparison::Higher),
    );
    assert_eq!(
        metadata.compare_precedence(primary_closure, high, low),
        Ok(PrecedenceComparison::Incomparable),
    );
    assert_eq!(
        metadata.compare_precedence(primary_closure, bridge, bridge),
        Err(OperatorMetadataLookupError::PrecedenceGroupNotVisible {
            closure: primary_closure,
            group: bridge,
        }),
    );
    assert_eq!(
        metadata.callables(primary_closure, environment_operator),
        Err(OperatorMetadataLookupError::OperatorNotVisible {
            closure: primary_closure,
            operator: environment_operator,
        }),
    );
}

#[test]
fn opposing_sibling_precedence_paths_do_not_form_a_program_wide_cycle() {
    let checked = check_siblings(
        "precedence SharedLeft {}\n\
         precedence SharedRight {}\n",
        "precedence EnvironmentBridge {\n\
             lower_than: SharedLeft;\n\
             higher_than: SharedRight\n\
         }\n",
        "precedence PrimaryBridge {\n\
             lower_than: SharedRight;\n\
             higher_than: SharedLeft\n\
         }\n",
    )
    .expect("opposing paths in sibling closures should remain independently acyclic");
    let environment = checked
        .environment_module(EnvironmentModuleRole::Core)
        .expect("the core environment module should be checked");
    let environment_closure = module_closure(&checked, environment.id());
    let primary_closure = module_closure(&checked, checked.primary_module().id());
    let metadata = checked.operator_metadata();
    let left = metadata
        .precedence_group_named(environment_closure, "SharedLeft")
        .expect("the environment closure should resolve")
        .expect("the prelude should provide SharedLeft");
    let right = metadata
        .precedence_group_named(environment_closure, "SharedRight")
        .expect("the environment closure should resolve")
        .expect("the prelude should provide SharedRight");

    assert_eq!(
        metadata.compare_precedence(environment_closure, left, right),
        Ok(PrecedenceComparison::Higher),
    );
    assert_eq!(
        metadata.compare_precedence(primary_closure, right, left),
        Ok(PrecedenceComparison::Higher),
    );
}

#[test]
fn an_inherited_within_closure_cycle_is_diagnosed_once() {
    let error = check_siblings(
        "precedence CycleLeft { higher_than: CycleRight }\n\
         precedence CycleRight { higher_than: CycleLeft }\n",
        "",
        "",
    )
    .expect_err("a real prelude cycle should invalidate every inheriting closure");
    let semantic = semantic_error(error);
    let cycle_diagnostics = semantic
        .diagnostics()
        .iter()
        .filter(|diagnostic| diagnostic.message() == "precedence relationships form a cycle")
        .count();

    assert_eq!(
        cycle_diagnostics, 1,
        "one inherited cyclic component should retain one deterministic root diagnostic",
    );
}

#[test]
fn identical_sibling_conformances_supply_owner_local_evidence() {
    let prelude_suffix = "interface ModuleMarker {}\n";
    let environment_source = "implement ModuleMarker for Bool {}\n\
         func environment_retain<T: ModuleMarker>(value: T) -> T { return value }\n\
         func environment_conformance(value: Bool) -> Bool { return environment_retain(value) }\n";
    let primary_source = "implement ModuleMarker for Bool {}\n\
         func primary_retain<T: ModuleMarker>(value: T) -> T { return value }\n\
         func primary_conformance(value: Bool) -> Bool { return primary_retain(value) }\n";
    let checked = check_siblings(prelude_suffix, environment_source, primary_source)
        .expect("same-shaped conformances in sibling modules should not be ambiguous");
    let environment = checked
        .environment_module(EnvironmentModuleRole::Core)
        .expect("the core environment module should be checked");
    let primary = checked.primary_module();
    let environment_call = returned_call(function_named(
        environment
            .hir()
            .expect("the environment should retain HIR"),
        "environment_conformance",
    ));
    let primary_call = returned_call(function_named(
        primary.hir().expect("the primary should retain HIR"),
        "primary_conformance",
    ));

    assert_eq!(
        concrete_conformance_owner(&checked, environment_call),
        environment.id(),
    );
    assert_eq!(
        concrete_conformance_owner(&checked, primary_call),
        primary.id(),
    );
}

#[test]
fn an_environment_conformance_is_not_visible_in_the_primary_module() {
    let error = check_siblings(
        "interface ModuleMarker {}\n",
        "implement ModuleMarker for Bool {}\n",
        "func primary_retain<T: ModuleMarker>(value: T) -> T { return value }\n\
         func primary_conformance(value: Bool) -> Bool { return primary_retain(value) }\n",
    )
    .expect_err("a sibling conformance must require an import before primary can use it");
    let semantic = semantic_error(error);
    let diagnostic = semantic
        .diagnostics()
        .iter()
        .find(|diagnostic| {
            diagnostic.message() == "no overload of `primary_retain` accepts these arguments"
        })
        .expect("the local constrained call should report its missing evidence");

    assert!(diagnostic
        .secondary_labels()
        .iter()
        .any(|label| { label.message() == "candidate is missing conformance to `ModuleMarker`" }));
}

#[test]
fn identical_sibling_conversion_providers_retain_owner_local_evidence() {
    let environment_source = "implement ImplicitlyConvertibleTo<Unit> for Bool {\n\
             func convert_implicitly(this) -> Unit {}\n\
         }\n\
         func environment_conversion(value: Bool) -> Unit { return value }\n";
    let primary_source = "implement ImplicitlyConvertibleTo<Unit> for Bool {\n\
             func convert_implicitly(this) -> Unit {}\n\
         }\n\
         func primary_conversion(value: Bool) -> Unit { return value }\n";
    let checked = check_siblings("", environment_source, primary_source)
        .expect("same-shaped sibling conversions should remain independent");
    let environment = checked
        .environment_module(EnvironmentModuleRole::Core)
        .expect("the core environment module should be checked");
    let primary = checked.primary_module();
    let environment_conversion = returned_user_defined_conversion(function_named(
        environment
            .hir()
            .expect("the environment should retain HIR"),
        "environment_conversion",
    ));
    let primary_conversion = returned_user_defined_conversion(function_named(
        primary.hir().expect("the primary should retain HIR"),
        "primary_conversion",
    ));

    assert_conversion_owner(&checked, environment_conversion, environment.id());
    assert_conversion_owner(&checked, primary_conversion, primary.id());
}

#[test]
fn an_environment_conversion_is_not_visible_in_the_primary_module() {
    let error = check_siblings(
        "",
        "implement ImplicitlyConvertibleTo<Unit> for Bool {\n\
             func convert_implicitly(this) -> Unit {}\n\
         }\n",
        "func primary_conversion(value: Bool) -> Unit { return value }\n",
    )
    .expect_err("a sibling conversion must require an import before primary can use it");
    let semantic = semantic_error(error);

    assert!(semantic
        .diagnostics()
        .iter()
        .any(|diagnostic| diagnostic.message() == "expected `Unit`, found `Bool`"));
}

#[test]
fn opposite_conversion_edges_in_sibling_modules_do_not_form_a_cycle() {
    let environment_source = "implement ImplicitlyConvertibleTo<Unit> for Bool {\n\
             func convert_implicitly(this) -> Unit {}\n\
         }\n\
         func environment_conversion(value: Bool) -> Unit { return value }\n";
    let primary_source = "implement ImplicitlyConvertibleTo<Bool> for Unit {\n\
             func convert_implicitly(this) -> Bool { return true }\n\
         }\n\
         func primary_conversion(value: Unit) -> Bool { return value }\n";
    let checked = check_siblings("", environment_source, primary_source)
        .expect("conversion-cycle analysis should not combine sibling provider inventories");
    let environment = checked
        .environment_module(EnvironmentModuleRole::Core)
        .expect("the core environment module should be checked");
    let primary = checked.primary_module();

    assert_conversion_owner(
        &checked,
        returned_user_defined_conversion(function_named(
            environment
                .hir()
                .expect("the environment should retain HIR"),
            "environment_conversion",
        )),
        environment.id(),
    );
    assert_conversion_owner(
        &checked,
        returned_user_defined_conversion(function_named(
            primary.hir().expect("the primary should retain HIR"),
            "primary_conversion",
        )),
        primary.id(),
    );
}

#[test]
fn a_prelude_only_conversion_cycle_inherited_by_every_module_is_diagnosed_once() {
    let reverse_edge = "implement ImplicitlyConvertibleTo<Int32> for Int {\n\
             func convert_implicitly(this) -> Int32 { return 0 }\n\
         }\n";
    let error = check_siblings(reverse_edge, "", "")
        .expect_err("one prelude component should remain cyclic in every inheriting closure");
    let semantic = semantic_error(error);
    let cycle_diagnostics = implicit_conversion_cycle_diagnostics(&semantic);

    let [diagnostic] = cycle_diagnostics.as_slice() else {
        panic!("the inherited prelude component should produce exactly one diagnostic");
    };
    assert_eq!(
        semantic.diagnostics().len(),
        1,
        "deduplicating inherited contexts must not leave extra cycle diagnostics",
    );
    let labels = std::iter::once(diagnostic.primary())
        .chain(diagnostic.secondary_labels().iter())
        .collect::<Vec<_>>();
    assert_eq!(labels.len(), 2);
    assert!(labels.iter().all(|label| label.message().contains("cycle")));
    assert!(labels
        .iter()
        .all(|label| label.span().source_id() == labels[0].span().source_id()));

    let mut provider_starts = labels
        .iter()
        .map(|label| label.span().start().offset())
        .collect::<Vec<_>>();
    provider_starts.sort_unstable();
    let mut expected_starts = vec![
        EMBEDDED_PRELUDE_SOURCE
            .find("implement ImplicitlyConvertibleTo<Int> for Int32")
            .expect("the embedded prelude should retain its widening provider"),
        EMBEDDED_PRELUDE_SOURCE.len()
            + 1
            + reverse_edge
                .find("implement ImplicitlyConvertibleTo<Int32> for Int")
                .expect("the extension should contain its reverse provider"),
    ];
    expected_starts.sort_unstable();
    assert_eq!(provider_starts, expected_starts);
}

#[test]
fn distinct_owner_cycles_against_one_prelude_edge_are_not_over_deduplicated() {
    let reverse_edge = "implement ImplicitlyConvertibleTo<Int32> for Int {\n\
             func convert_implicitly(this) -> Int32 { return 0 }\n\
         }\n";
    let error = check_siblings("", reverse_edge, reverse_edge)
        .expect_err("each owner-local reverse edge should cycle in its own module closure");
    let semantic = semantic_error(error);
    let cycle_diagnostics = implicit_conversion_cycle_diagnostics(&semantic);

    assert_eq!(
        cycle_diagnostics.len(),
        2,
        "different owner providers must retain distinct cycle identities",
    );
    assert_eq!(semantic.diagnostics().len(), 2);
    let primary_source_ids = cycle_diagnostics
        .iter()
        .map(|diagnostic| diagnostic.primary().span().source_id())
        .collect::<Vec<_>>();
    assert_ne!(
        primary_source_ids[0], primary_source_ids[1],
        "environment and primary providers should own separate diagnostics",
    );

    let mut shared_prelude_source = None;
    for diagnostic in cycle_diagnostics {
        assert_eq!(
            diagnostic.primary().span().start().offset(),
            reverse_edge.find("implement ").unwrap(),
        );
        assert!(diagnostic.primary().message().contains("cycle"));
        let [prelude_provider] = diagnostic.secondary_labels() else {
            panic!("each owner cycle should label the shared prelude provider exactly once");
        };
        assert!(prelude_provider.message().contains("cycle"));
        assert_eq!(
            prelude_provider.span().start().offset(),
            EMBEDDED_PRELUDE_SOURCE
                .find("implement ImplicitlyConvertibleTo<Int> for Int32")
                .expect("the embedded prelude should retain its widening provider"),
        );
        assert_ne!(
            prelude_provider.span().source_id(),
            diagnostic.primary().span().source_id(),
        );
        match shared_prelude_source {
            Some(source) => assert_eq!(prelude_provider.span().source_id(), source),
            None => shared_prelude_source = Some(prelude_provider.span().source_id()),
        }
    }
}

#[test]
fn prelude_operator_conformance_and_conversion_providers_reach_both_siblings() {
    let prelude_suffix = "interface PreludeMarker {}\n\
         implement PreludeMarker for Bool {}\n";
    let environment_source = prelude_consumer_source("environment");
    let primary_source = prelude_consumer_source("primary");
    let checked = check_siblings(prelude_suffix, &environment_source, &primary_source)
        .expect("the prelude should remain inherited by every ordinary module");
    let prelude = checked
        .prelude_module()
        .expect("the structured fixture supplies a checked prelude");
    let environment = checked
        .environment_module(EnvironmentModuleRole::Core)
        .expect("the core environment module should be checked");
    let primary = checked.primary_module();

    for (module, prefix) in [(environment, "environment"), (primary, "primary")] {
        let hir = module
            .hir()
            .expect("each ordinary module should retain checked HIR");
        let operator_call = returned_call(function_named(hir, &format!("{prefix}_add")));
        let conformance_call = returned_call(function_named(hir, &format!("{prefix}_marked")));
        let conversion =
            returned_user_defined_conversion(function_named(hir, &format!("{prefix}_widen")));

        assert_eq!(
            declaration_owner(&checked, operator_call.callee()),
            prelude.id(),
            "the standard Int32 operator should come from the prelude",
        );
        assert_eq!(
            concrete_conformance_owner(&checked, conformance_call),
            prelude.id(),
            "the marker evidence should come from the prelude",
        );
        assert_conversion_owner(&checked, conversion, prelude.id());
    }
}

fn prelude_consumer_source(prefix: &str) -> String {
    format!(
        "func {prefix}_add(left: Int32, right: Int32) -> Int32 {{ return left + right }}\n\
         func {prefix}_retain<T: PreludeMarker>(value: T) -> T {{ return value }}\n\
         func {prefix}_marked(value: Bool) -> Bool {{ return {prefix}_retain(value) }}\n\
         func {prefix}_widen(value: Int32) -> Int {{ return value }}\n"
    )
}

fn check_siblings(
    prelude_suffix: &str,
    environment_text: &str,
    primary_text: &str,
) -> Result<CheckedProgram, SemanticProgramCheckError> {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude_text = format!("{EMBEDDED_PRELUDE_SOURCE}\n{prelude_suffix}");
    let prelude = parse_plain_module(&mut sources, EMBEDDED_PRELUDE_SOURCE_NAME, prelude_text)
        .expect("the embedded prelude extension should parse");
    let environment_text = format!("{environment_text}\n{CORE_TYPE_CLAIMS}");
    let environment =
        parse_plain_module(&mut sources, "provider-environment.lace", environment_text)
            .expect("the environment fixture should parse");
    let primary = parse_plain_module(&mut sources, "provider-primary.lace", primary_text)
        .expect("the primary fixture should parse");
    let environment_chunks = [ModuleSyntaxInput::new(0, environment.module())];
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let environment_modules = [EnvironmentModuleSyntaxInput::new(
        EnvironmentModuleRole::Core,
        LogicalModuleSyntaxInput::new(ENVIRONMENT_NAME, &environment_chunks),
    )];
    let catalog = [KnownEnvironmentModule::new(
        EnvironmentModuleRole::Core,
        ENVIRONMENT_NAME,
    )];
    let available = [EnvironmentModuleRole::Core];

    check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            Some(PreludeSyntaxInput::new(prelude.module())),
            &environment_modules,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&catalog)
        .with_available_environment_modules(&available),
    )
}

fn semantic_error(error: SemanticProgramCheckError) -> SemanticError {
    match error {
        SemanticProgramCheckError::Semantic(error) => error,
        SemanticProgramCheckError::InvalidInput(error) => {
            panic!("the fixture constructed an invalid component inventory: {error}")
        }
    }
}

fn implicit_conversion_cycle_diagnostics(
    error: &SemanticError,
) -> Vec<&lace_diagnostics::Diagnostic> {
    error
        .diagnostics()
        .iter()
        .filter(|diagnostic| {
            diagnostic.message() == "implicit conversion declarations form a cycle"
        })
        .collect()
}

fn module_closure(
    checked: &CheckedProgram,
    module: ModuleID,
) -> lace_sema::ModuleProviderClosureID {
    checked
        .module_inventory()
        .provider_closures()
        .closure_for_module(module)
        .expect("an ordinary checked module owns one provider closure")
        .id()
}

fn function_named<'module>(module: &'module HIRModule, name: &str) -> &'module HIRFunction {
    module
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == name => Some(function),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("expected an ordinary function named `{name}`"))
}

fn returned_expression(function: &HIRFunction) -> &HIRExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the fixture function should contain one return statement");
    };
    statement.expression()
}

fn returned_call(function: &HIRFunction) -> &HIRCallExpression {
    let expression = strip_identity_coercions(returned_expression(function));
    let HIRExpression::Call(call) = expression else {
        panic!("the fixture function should return a checked call");
    };
    call
}

fn strip_identity_coercions(mut expression: &HIRExpression) -> &HIRExpression {
    while let HIRExpression::Coercion(coercion) = expression {
        if !matches!(coercion.witness(), TypeConvertibilityWitness::Identity(_)) {
            break;
        }
        expression = coercion.operand();
    }
    expression
}

fn returned_user_defined_conversion(function: &HIRFunction) -> &HIRCoercionExpression {
    user_defined_conversion(returned_expression(function))
        .expect("the contextual return should retain user-defined conversion evidence")
}

fn user_defined_conversion(expression: &HIRExpression) -> Option<&HIRCoercionExpression> {
    let HIRExpression::Coercion(coercion) = expression else {
        return None;
    };
    match coercion.witness() {
        TypeConvertibilityWitness::UserDefined(_) => Some(coercion),
        TypeConvertibilityWitness::Identity(_) | TypeConvertibilityWitness::TrueSubtype(_) => {
            user_defined_conversion(coercion.operand())
        }
    }
}

fn declaration_owner(program: &CheckedProgram, declaration: lace_sema::DeclRef) -> ModuleID {
    program
        .declarations()
        .binding_for_reference(declaration)
        .expect("selected HIR declarations should remain indexed")
        .module()
}

fn concrete_conformance_owner(program: &CheckedProgram, call: &HIRCallExpression) -> ModuleID {
    let [ConformanceEvidence::Concrete(witness)] = call.evidence_arguments() else {
        panic!("the constrained call should retain one concrete conformance witness");
    };
    let implementation = program
        .protocols()
        .witness(*witness)
        .expect("the concrete evidence should resolve in the protocol store")
        .implementation();

    declaration_owner(program, implementation)
}

fn assert_conversion_owner(
    program: &CheckedProgram,
    coercion: &HIRCoercionExpression,
    expected_owner: ModuleID,
) {
    let TypeConvertibilityWitness::UserDefined(conversion) = coercion.witness() else {
        panic!("the coercion should retain user-defined conversion evidence");
    };
    let conformance = program
        .protocols()
        .witness(conversion.conformance_witness())
        .expect("the conversion should retain a committed conformance witness");

    assert_eq!(
        declaration_owner(program, conformance.implementation()),
        expected_owner,
        "the conversion conformance came from the wrong logical module",
    );
    assert_eq!(
        declaration_owner(
            program,
            conversion.requirement_implementation().implementation(),
        ),
        expected_owner,
        "the executable conversion member came from the wrong logical module",
    );
}
