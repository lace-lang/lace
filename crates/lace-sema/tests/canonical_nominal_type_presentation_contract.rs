//! Black-box contracts for canonical nominal-type presentation.
//!
//! Semantic identity is declaration- and substitution-owned. Its diagnostic
//! spelling must consequently be independent of whether an annotation,
//! constructor, or inferred generic call happens to demand an application
//! first. Imported nominal constructors use their provider's canonical module
//! name, including when they appear recursively as generic arguments.
//!
//! Source provenance is a separate contract. Struct-construction HIR retains
//! the exact written constructor head (`Box` versus `C.Box`) while its checked
//! type uses the canonical semantic presentation. These assertions prevent a
//! future cleanup from solving demand-order instability by erasing the source
//! distinction that diagnostics and source-aware tooling need.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_sema::{
    check_semantic_program, CheckedProgram, EnvironmentModuleRole, EnvironmentModuleSyntaxInput,
    HIRDeclaration, HIRExpression, HIRFunction, HIRGenericDeclaration, HIRModule, HIRStatement,
    KernelSyntaxInput, KnownEnvironmentModule, LogicalModuleSyntaxInput, ModuleSyntaxInput,
    ParsedScrapSyntaxInput, PreludeSyntaxInput, SemanticProgramCheckError, SemanticProgramInput,
    TypeConvertibilityWitness, EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::SourceManager;

const C_CARRIERS: &str = "target(c_int) type Int;\n\
                          target(c_size) type Size;\n\
                          target(c_raw_pointer) type RawPtr;\n\
                          target(c_pointer) type Ptr<T>;\n\
                          target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Bool;\n";
const POSIX_CARRIERS: &str = "target(posix_ssize) type SSize;\n";

const C_SOURCE: &str = "struct Box<T> { let value: T }\n\
    enum Result<Value, Error> { case Success(Value); case Failure(Error) }\n\
    func make_box<T>(value: T) -> Box<T> { return Box<T>(value: value) }\n\
    func local_construct<T>(value: T) -> Box<T> {\n\
        return Box<T>(value: value)\n\
    }\n";
const POSIX_SOURCE: &str = "struct Box<T> { let value: T }\n\
    func make_box<T>(value: T) -> Box<T> { return Box<T>(value: value) }\n";

const INFERRED_THEN_EXPLICIT: &str = "import C\n\
    import POSIX\n\
    func infer_first() -> Unit {\n\
        let inferred = C.make_box(true)\n\
        return\n\
    }\n\
    func explicit_after(value: C.Box<Bool>) -> C.Box<Bool> { return value }\n\
    func posix_box(value: POSIX.Box<Bool>) -> POSIX.Box<Bool> { return value }\n\
    func nested() -> Unit {\n\
        let inner = POSIX.make_box(true)\n\
        let outer = C.make_box(inner)\n\
        return\n\
    }\n\
    func qualified_construct(value: Bool) -> C.Box<Bool> {\n\
        return C.Box<Bool>(value: value)\n\
    }\n\
    func qualified_enum_construct(value: Bool) -> C.Result<Bool, Int32> {\n\
        return C.Result<Bool, Int32>.Success(value)\n\
    }\n";

const EXPLICIT_THEN_INFERRED: &str = "import C\n\
    import POSIX\n\
    func explicit_first(value: C.Box<Bool>) -> C.Box<Bool> { return value }\n\
    func infer_after() -> Unit {\n\
        let inferred = C.make_box(true)\n\
        return\n\
    }\n";

#[test]
fn nominal_display_is_canonical_across_demand_order_modules_and_nesting() {
    let inferred_first = check_fixture(INFERRED_THEN_EXPLICIT)
        .expect("inferred and explicit imported applications should check");
    let explicit_first = check_fixture(EXPLICIT_THEN_INFERRED)
        .expect("reversing the application demand order should check");

    let first_primary = primary_hir(&inferred_first);
    let second_primary = primary_hir(&explicit_first);
    let inferred_before = binding_initializer(function_named(first_primary, "infer_first"), 0);
    let inferred_after = binding_initializer(function_named(second_primary, "infer_after"), 0);
    let explicit_after = function_named(first_primary, "explicit_after");
    let explicit_before = function_named(second_primary, "explicit_first");

    assert_eq!(
        display_type(&inferred_first, inferred_before),
        "C.Box<Bool>"
    );
    assert_eq!(display_type(&explicit_first, inferred_after), "C.Box<Bool>");
    assert_eq!(
        inferred_before.checked_type(),
        explicit_after.parameters()[0].checked_type(),
        "inference and annotation must converge on one nominal application",
    );
    assert_eq!(
        inferred_after.checked_type(),
        explicit_before.parameters()[0].checked_type(),
        "reversing demand order must preserve exact semantic identity",
    );

    let c_type = explicit_after.parameters()[0].checked_type();
    let posix_type = function_named(first_primary, "posix_box").parameters()[0].checked_type();
    assert_ne!(
        c_type, posix_type,
        "same-spelled constructors from distinct modules remain distinct types",
    );
    assert_eq!(
        inferred_first.types().display(c_type).to_string(),
        "C.Box<Bool>"
    );
    assert_eq!(
        inferred_first.types().display(posix_type).to_string(),
        "POSIX.Box<Bool>"
    );

    let nested = binding_initializer(function_named(first_primary, "nested"), 1);
    assert_eq!(
        display_type(&inferred_first, nested),
        "C.Box<POSIX.Box<Bool>>",
        "nested materialization recursively uses canonical constructor identities",
    );
}

#[test]
fn construction_hir_separates_written_heads_from_canonical_type_display() {
    let checked =
        check_fixture(INFERRED_THEN_EXPLICIT).expect("both constructor spellings should check");
    let c = checked
        .environment_module(EnvironmentModuleRole::C)
        .and_then(|module| module.hir())
        .expect("C should retain checked HIR");
    let primary = primary_hir(&checked);
    let local = returned_construction(inner_function(generic_named(c, "local_construct")));
    let qualified = returned_construction(function_named(primary, "qualified_construct"));
    let qualified_enum =
        returned_enum_construction(function_named(primary, "qualified_enum_construct"));

    assert_eq!(local.callee_spelling(), "Box");
    assert_eq!(qualified.callee_spelling(), "C.Box");
    assert_eq!(
        checked.types().display(local.checked_type()).to_string(),
        "C.Box<T>",
    );
    assert_eq!(
        checked
            .types()
            .display(qualified.checked_type())
            .to_string(),
        "C.Box<Bool>",
    );
    assert_eq!(
        checked
            .types()
            .display(qualified_enum.checked_type())
            .to_string(),
        "C.Result<Bool, Int32>",
        "qualified generic enum construction uses provider-canonical presentation",
    );
}

#[test]
fn qualified_case_construction_requires_the_complete_explicit_application() {
    let failure = check_fixture(
        "import C\n\
         func bad() -> C.Result<Bool, Int32> {\n\
             return C.Result.Success(true)\n\
         }\n",
    )
    .expect_err("a qualified generic enum owner without arguments should be rejected");
    let SemanticProgramCheckError::Semantic(error) = failure else {
        panic!("the fixture is valid program input and should fail during semantic checking");
    };
    let [diagnostic] = error.diagnostics() else {
        panic!(
            "one omitted generic application should produce one focused diagnostic: {:#?}",
            error.diagnostics(),
        );
    };

    assert_eq!(
        diagnostic.message(),
        "generic enum `C.Result` requires type arguments for case construction",
    );
}

fn check_fixture(primary_source: &str) -> Result<CheckedProgram, SemanticProgramCheckError> {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude = parse_plain_module(
        &mut sources,
        EMBEDDED_PRELUDE_SOURCE_NAME,
        EMBEDDED_PRELUDE_SOURCE,
    )
    .expect("the embedded prelude fixture should parse");
    let c = parse_plain_module(
        &mut sources,
        "canonical-presentation-c.lace",
        format!("{C_CARRIERS}{C_SOURCE}"),
    )
    .expect("the C fixture should parse");
    let posix = parse_plain_module(
        &mut sources,
        "canonical-presentation-posix.lace",
        format!("{POSIX_CARRIERS}{POSIX_SOURCE}"),
    )
    .expect("the POSIX fixture should parse");
    let primary = parse_plain_module(
        &mut sources,
        "canonical-presentation-primary.lace",
        primary_source,
    )
    .expect("the primary fixture should parse");
    let c_chunks = [ModuleSyntaxInput::new(3, c.module())];
    let posix_chunks = [ModuleSyntaxInput::new(4, posix.module())];
    let primary_chunks = [ModuleSyntaxInput::new(7, primary.module())];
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

    check_semantic_program(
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
}

fn primary_hir(checked: &CheckedProgram) -> &HIRModule {
    checked
        .primary_module()
        .hir()
        .expect("primary HIR should exist")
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

fn generic_named<'module>(
    module: &'module HIRModule,
    name: &str,
) -> &'module HIRGenericDeclaration {
    module
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Generic(generic) if generic.name() == name => Some(generic),
            HIRDeclaration::Generic(_) | HIRDeclaration::Function(_) => None,
        })
        .unwrap_or_else(|| panic!("expected a generic declaration named `{name}`"))
}

fn inner_function(generic: &HIRGenericDeclaration) -> &HIRFunction {
    let HIRDeclaration::Function(function) = generic.inner_declaration() else {
        panic!("the generic fixture should wrap a function");
    };
    function
}

fn binding_initializer(function: &HIRFunction, index: usize) -> &HIRExpression {
    let Some(HIRStatement::Binding(binding)) = function.body().statements().get(index) else {
        panic!("statement {index} should be a checked local binding");
    };
    strip_identity_coercions(binding.initializer())
}

fn returned_construction(function: &HIRFunction) -> &lace_sema::HIRStructConstructionExpression {
    let Some(HIRStatement::Return(returned)) = function.body().statements().last() else {
        panic!("the fixture function should end in a return statement");
    };
    let HIRExpression::StructConstruction(construction) =
        strip_identity_coercions(returned.expression())
    else {
        panic!("the fixture function should return a struct construction");
    };
    construction
}

fn returned_enum_construction(
    function: &HIRFunction,
) -> &lace_sema::HIREnumCaseConstructionExpression {
    let Some(HIRStatement::Return(returned)) = function.body().statements().last() else {
        panic!("the fixture function should end in a return statement");
    };
    let HIRExpression::EnumCaseConstruction(construction) =
        strip_identity_coercions(returned.expression())
    else {
        panic!("the fixture function should return an enum construction");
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

fn display_type(checked: &CheckedProgram, expression: &HIRExpression) -> String {
    checked
        .types()
        .display(expression.checked_type())
        .to_string()
}
