//! End-to-end provider contracts across checked import edges.
//!
//! A transitive import affects every provider-sensitive subsystem through the
//! one module closure sealed before semantic roots. The proof checks exact HIR
//! and witness owners so no whole-program fallback can mimic success.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_sema::{
    check_semantic_program, CheckedProgram, ConformanceEvidence, EnvironmentModuleRole,
    EnvironmentModuleSyntaxInput, HIRCallExpression, HIRCoercionExpression, HIRDeclaration,
    HIRExpression, HIRFunction, HIRStatement, KernelSyntaxInput, KnownEnvironmentModule,
    LogicalModuleSyntaxInput, ModuleID, ModuleSyntaxInput, ParsedScrapSyntaxInput,
    PreludeSyntaxInput, SemanticError, SemanticProgramCheckError, SemanticProgramInput,
    TypeConvertibilityWitness, EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::SourceManager;

const C_CARRIERS: &str = "target(c_int) type Int;\n\
                          target(c_size) type Size;\n\
                          target(c_raw_pointer) type RawPtr;\n\
                          target(c_pointer) type Ptr<T>;\n\
                          target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Bool;\n";
const POSIX_CARRIERS: &str = "target(posix_ssize) type SSize;\n";

#[test]
fn transitive_imports_expand_all_provider_sensitive_semantics_together() {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude_source = format!("{EMBEDDED_PRELUDE_SOURCE}\ninterface ImportedMarker {{}}\n");
    let prelude = parse_plain_module(&mut sources, EMBEDDED_PRELUDE_SOURCE_NAME, prelude_source)
        .expect("the extended prelude should parse");
    let c = parse_plain_module(
        &mut sources,
        "transitive-c.lace",
        format!("{C_CARRIERS}import POSIX\n"),
    )
    .expect("the intermediate module should parse");
    let posix = parse_plain_module(
        &mut sources,
        "transitive-posix.lace",
        [
            POSIX_CARRIERS,
            "precedence ImportedPrecedence {}\n\
         infix operator %%% : ImportedPrecedence\n\
         infix func %%%(left: Bool, right: Bool) -> Bool { return left }\n\
         implement ImportedMarker for Bool {}\n\
         implement ImplicitlyConvertibleTo<Unit> for Bool {\n\
             func convert_implicitly(this) -> Unit {}\n\
         }\n",
        ]
        .concat(),
    )
    .expect("the deepest provider module should parse");
    let primary = parse_plain_module(
        &mut sources,
        "transitive-primary.lace",
        "import C\n\
         func use_operator(left: Bool, right: Bool) -> Bool { return left %%% right }\n\
         func retain<T: ImportedMarker>(value: T) -> T { return value }\n\
         func use_conformance(value: Bool) -> Bool { return retain(value) }\n\
         func use_conversion(value: Bool) -> Unit { return value }\n",
    )
    .expect("the primary consumer should parse");
    let c_chunks = [ModuleSyntaxInput::new(2, c.module())];
    let posix_chunks = [ModuleSyntaxInput::new(3, posix.module())];
    let primary_chunks = [ModuleSyntaxInput::new(5, primary.module())];
    let environments = [
        EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::C,
            LogicalModuleSyntaxInput::new("C", &c_chunks),
        ),
        EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::POSIX,
            LogicalModuleSyntaxInput::new("POSIX", &posix_chunks),
        ),
    ];
    let catalog = [
        KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C"),
        KnownEnvironmentModule::new(EnvironmentModuleRole::POSIX, "POSIX"),
    ];
    let available = [EnvironmentModuleRole::C, EnvironmentModuleRole::POSIX];
    let checked = check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            Some(PreludeSyntaxInput::new(prelude.module())),
            &environments,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&catalog)
        .with_available_environment_modules(&available),
    )
    .expect("one transitive closure should serve operators, conformances, and conversions");

    let posix = checked
        .environment_module(EnvironmentModuleRole::POSIX)
        .expect("the deepest provider should be active");
    let primary = checked
        .primary_module()
        .hir()
        .expect("the primary should retain checked HIR");
    let operator = returned_call(function_named(primary, "use_operator"));
    let conformance = returned_call(function_named(primary, "use_conformance"));
    let conversion = returned_user_defined_conversion(function_named(primary, "use_conversion"));

    assert_eq!(declaration_owner(&checked, operator.callee()), posix.id());
    assert_eq!(
        concrete_conformance_owner(&checked, conformance),
        posix.id(),
    );
    assert_conversion_owner(&checked, conversion, posix.id());

    let closure = checked
        .module_inventory()
        .provider_closures()
        .closure_for_module(checked.primary_module().id())
        .expect("the primary should own one expanded closure");
    assert!(closure.provider_modules().contains(&posix.id()));
}

#[test]
fn imported_provider_conflicts_do_not_depend_on_import_order() {
    let forward = imported_operator_conflict("import C\nimport POSIX\n");
    let reverse = imported_operator_conflict("import POSIX\nimport C\n");

    assert_eq!(forward, reverse);
    assert_eq!(
        forward,
        vec![(
            "duplicate infix operator metadata `%%%`".to_owned(),
            vec![
                POSIX_CARRIERS.len() + "infix operator ".len(),
                C_CARRIERS.len() + "infix operator ".len(),
            ],
        )],
    );
}

fn imported_operator_conflict(primary_source: &str) -> Vec<(String, Vec<usize>)> {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude_source = format!("{EMBEDDED_PRELUDE_SOURCE}\nprecedence ImportedPrecedence {{}}\n");
    let prelude = parse_plain_module(&mut sources, EMBEDDED_PRELUDE_SOURCE_NAME, prelude_source)
        .expect("the conflict prelude should parse");
    let c = parse_plain_module(
        &mut sources,
        "conflict-c.lace",
        format!("{C_CARRIERS}infix operator %%% : ImportedPrecedence\n"),
    )
    .expect("the C metadata should parse");
    let posix = parse_plain_module(
        &mut sources,
        "conflict-posix.lace",
        format!("{POSIX_CARRIERS}infix operator %%% : ImportedPrecedence\n"),
    )
    .expect("the POSIX metadata should parse");
    let primary = parse_plain_module(&mut sources, "conflict-primary.lace", primary_source)
        .expect("the importing primary should parse");
    let c_chunks = [ModuleSyntaxInput::new(0, c.module())];
    let posix_chunks = [ModuleSyntaxInput::new(0, posix.module())];
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let environments = [
        EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::C,
            LogicalModuleSyntaxInput::new("C", &c_chunks),
        ),
        EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::POSIX,
            LogicalModuleSyntaxInput::new("POSIX", &posix_chunks),
        ),
    ];
    let catalog = [
        KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C"),
        KnownEnvironmentModule::new(EnvironmentModuleRole::POSIX, "POSIX"),
    ];
    let available = [EnvironmentModuleRole::C, EnvironmentModuleRole::POSIX];
    let error = check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            Some(PreludeSyntaxInput::new(prelude.module())),
            &environments,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&catalog)
        .with_available_environment_modules(&available),
    )
    .expect_err("both imported providers expose the same exact metadata key");
    let SemanticProgramCheckError::Semantic(error) = error else {
        panic!("the fixture should produce source diagnostics");
    };
    metadata_diagnostic_snapshot(&error)
}

fn metadata_diagnostic_snapshot(error: &SemanticError) -> Vec<(String, Vec<usize>)> {
    error
        .diagnostics()
        .iter()
        .filter(|diagnostic| diagnostic.message().contains("operator metadata"))
        .map(|diagnostic| {
            (
                diagnostic.message().to_owned(),
                std::iter::once(diagnostic.primary())
                    .chain(diagnostic.secondary_labels())
                    .map(|label| label.span().start().offset())
                    .collect(),
            )
        })
        .collect()
}

fn function_named<'module>(
    module: &'module lace_sema::HIRModule,
    name: &str,
) -> &'module HIRFunction {
    module
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == name => Some(function),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("expected a function named `{name}`"))
}

fn returned_expression(function: &HIRFunction) -> &HIRExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the fixture function should contain one return statement");
    };
    statement.expression()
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

fn returned_call(function: &HIRFunction) -> &HIRCallExpression {
    let HIRExpression::Call(call) = strip_identity_coercions(returned_expression(function)) else {
        panic!("the fixture function should return a checked call");
    };
    call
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
        .expect("the concrete evidence should resolve")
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
        .expect("the conversion should retain conformance evidence");
    assert_eq!(
        declaration_owner(program, conformance.implementation()),
        expected_owner,
    );
    assert_eq!(
        declaration_owner(
            program,
            conversion.requirement_implementation().implementation(),
        ),
        expected_owner,
    );
}
