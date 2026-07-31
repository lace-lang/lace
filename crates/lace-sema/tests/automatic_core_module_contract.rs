//! Black-box semantic contracts for the automatically imported Core module.
//!
//! `Core` is compiler-distributed source, but it enters semantic checking
//! through the same logical-module and checked-import machinery as every other
//! module. Automatic policy makes the namespace visible and deliberately
//! projects the authenticated `Core.Array` and `Core.Byte` types as bare
//! bindings. Qualified `Core.Result` uses therefore retain the environment
//! module's exact enum, case, and payload identities, while bare `Result`
//! remains absent from the primary lexical scope.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_sema::{
    check_semantic_program, CheckedModuleImportProvenance, CheckedProgram, CompileTimeNormalForm,
    DeclContentKind, DeclOrigin, EnvironmentModuleRole, EnvironmentModuleSourcePartRole,
    EnvironmentModuleSyntaxInput, HIRCallExpression, HIRDeclaration,
    HIREnumCaseConstructionExpression, HIRExpression, HIRFunction, HIRGenericDeclaration,
    HIRMatchPattern, HIRStatement, KernelSyntaxInput, KnownEnvironmentModule,
    LogicalModuleSyntaxInput, ModuleSyntaxInput, NameLookup, NeutralCompileTimeTerm,
    ParsedScrapSyntaxInput, PreludeSyntaxInput, SemanticProgramCheckError, SemanticProgramInput,
    StructCopyableClosureMembership, StructID, TypeConvertibilityWitness, TypeData,
    EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::SourceManager;

const CORE_SOURCE: &str = include_str!("../../../stdlib/core.lace");

const QUALIFIED_RESULT_SOURCE: &str = "func success() -> Core.Result<Int32, Bool> {\n\
                                          return Core.Result<Int32, Bool>.Success(7)\n\
                                      }\n\
                                      func failure() -> Core.Result<Int32, Bool> {\n\
                                          return Core.Result<Int32, Bool>.Failure(false)\n\
                                      }\n\
                                      func inspect(value: Core.Result<Int32, Bool>) -> Int32 {\n\
                                          return match value {\n\
                                          case .Success(let result): result\n\
                                          case .Failure(_): 0\n\
                                          }\n\
                                      }\n";

#[test]
fn remaining_region_bounds_is_an_ordinary_qualified_core_function() {
    let checked = check_with_automatic_core(
        "func advance(start: Int, count: Int, completed: Int) -> (Int, Int) {\n\
             return Core.remaining_byte_region_bounds(\n\
                 starting_at: start,\n\
                 count: count,\n\
                 after: completed)\n\
         }\n",
    )
    .expect("the public Core bounds helper should be callable with its exact labels");
    let core = checked
        .environment_module(EnvironmentModuleRole::Core)
        .expect("automatic policy should retain the exact Core module");
    let helper = function_named_in_module(
        core.hir().expect("ordinary Core source should retain HIR"),
        "remaining_byte_region_bounds",
    );
    let binding = checked
        .declarations()
        .content(helper.declaration_content())
        .expect("the Core helper declaration should resolve")
        .binding();

    assert!(matches!(
        checked
            .declarations()
            .binding(binding)
            .expect("the Core helper binding should resolve")
            .origin(),
        DeclOrigin::Source(_)
    ));
    assert_eq!(
        checked.declarations().environment_source_part_role(binding),
        Some(EnvironmentModuleSourcePartRole::PublicInterface),
    );
    assert!(matches!(
        checked
            .declarations()
            .content(helper.declaration_content())
            .expect("the Core helper declaration should resolve")
            .kind(),
        DeclContentKind::Function(_)
    ));
    assert_eq!(
        helper
            .parameters()
            .iter()
            .map(|parameter| {
                (
                    parameter.external_label().map(|label| label.spelling()),
                    parameter.internal_name(),
                )
            })
            .collect::<Vec<_>>(),
        [
            (Some("starting_at"), "start"),
            (Some("count"), "selected_count"),
            (Some("after"), "completed_count"),
        ],
    );
    assert!(helper
        .parameters()
        .iter()
        .all(|parameter| parameter.checked_type() == checked.types().int()));
    assert_eq!(
        checked.types().display(helper.return_type()).to_string(),
        "Tuple<Int, Int>",
    );
    assert_eq!(
        checked
            .declarations()
            .lookup(checked.module_scope(), "remaining_byte_region_bounds"),
        NameLookup::NotFound,
        "automatic Core import must not flatten the ordinary helper",
    );

    let caller = function_named(&checked, "advance");
    let call = returned_call(caller);
    assert_eq!(call.callee(), helper.declaration());
    assert_eq!(call.arguments().len(), 3);
    assert_eq!(call.checked_type(), helper.return_type());
}

#[test]
fn automatic_core_exposes_qualified_result_without_flattening_its_vocabulary() {
    let checked = check_with_automatic_core(QUALIFIED_RESULT_SOURCE)
        .expect("qualified Result construction and matching should check");
    let core = checked
        .environment_module(EnvironmentModuleRole::Core)
        .expect("the exact automatic target should remain in the inventory");
    let primary = checked.primary_module();
    let edge = checked
        .module_inventory()
        .module_imports()
        .edge(primary.id(), core.id())
        .expect("automatic policy should create an ordinary direct edge");

    assert_eq!(edge.module_name().as_str(), "Core");
    assert_eq!(
        edge.provenances(),
        &[CheckedModuleImportProvenance::Automatic {
            role: EnvironmentModuleRole::Core,
        }]
    );
    assert_eq!(
        checked
            .module_inventory()
            .module_imports()
            .visible_module(primary.id(), "Core"),
        Some(core.id()),
    );
    assert_eq!(
        checked
            .declarations()
            .lookup(primary.declaration_scope(), "Result"),
        NameLookup::NotFound,
        "automatic namespace import must not flatten Core declarations",
    );

    let core_hir = core.hir().expect("ordinary Core source should retain HIR");
    let result = core_hir
        .nominal_enums()
        .iter()
        .copied()
        .find(|enumeration| {
            checked
                .enums()
                .definition(*enumeration)
                .is_ok_and(|definition| definition.name() == "Result")
        })
        .expect("Core should publish its Result enum");
    let result_definition = checked
        .enums()
        .definition(result)
        .expect("the Core-owned enum identity should resolve");
    let [success_case, failure_case] = result_definition.cases() else {
        panic!("Result should retain Success and Failure in source order");
    };

    let success = returned_construction(function_named(&checked, "success"));
    let failure = returned_construction(function_named(&checked, "failure"));
    assert_eq!(success.case(), success_case.id());
    assert_eq!(failure.case(), failure_case.id());
    assert_eq!(success.case().owner(), result);
    assert_eq!(failure.case().owner(), result);
    assert_eq!(
        checked.types().display(success.checked_type()).to_string(),
        "Core.Result<Int32, Bool>",
    );
    assert_eq!(success.initializers()[0].slot().case(), success_case.id());
    assert_eq!(success.initializers()[0].slot().ordinal(), 0);
    assert_eq!(failure.initializers()[0].slot().case(), failure_case.id());
    assert_eq!(failure.initializers()[0].slot().ordinal(), 0);

    let matched = returned_match_expression(function_named(&checked, "inspect"));
    assert_eq!(
        checked
            .types()
            .display(matched.scrutinee().checked_type())
            .to_string(),
        "Core.Result<Int32, Bool>",
    );
    assert_eq!(
        matched
            .arms()
            .iter()
            .map(|arm| {
                let HIRMatchPattern::EnumCase { case, payload, .. } = arm.pattern() else {
                    panic!("each Result arm should retain an exact enum-case pattern");
                };
                let [payload] = payload.as_ref() else {
                    panic!("each Result arm should retain one payload position");
                };
                assert_eq!(payload.slot().case(), *case);
                *case
            })
            .collect::<Vec<_>>(),
        [success_case.id(), failure_case.id()],
    );
}

#[test]
fn unqualified_result_is_rejected_even_though_core_is_automatic() {
    let failure = check_with_automatic_core(
        "func bad() -> Unit {\n\
             let value = Result\n\
             return\n\
         }\n",
    )
    .expect_err("automatic import should not make bare Result visible");
    let SemanticProgramCheckError::Semantic(error) = failure else {
        panic!("the valid program input should fail during semantic checking");
    };

    assert!(
        error
            .diagnostics()
            .iter()
            .any(|diagnostic| diagnostic.message().contains("Result")),
        "the source diagnostic should identify the unavailable bare name: {:#?}",
        error.diagnostics(),
    );
}

#[test]
fn automatic_core_projects_the_exact_array_family_without_an_alias() {
    let checked = check_with_automatic_core(
        "func bare(value: Array<3, Int32>) -> Core.Array<3, Int32> { return value }\n\
         func qualified(value: Core.Array<3, Int32>) -> Array<3, Int32> { return value }\n",
    )
    .expect("bare and qualified fixed-array spellings should check");
    let bare = function_named(&checked, "bare");
    let qualified = function_named(&checked, "qualified");
    let bare_parameter = bare.parameters()[0].checked_type();

    assert_eq!(bare_parameter, bare.return_type());
    assert_eq!(bare_parameter, qualified.parameters()[0].checked_type());
    assert_eq!(bare_parameter, qualified.return_type());
    assert_eq!(
        checked.types().display(bare_parameter).to_string(),
        "Core.Array<3, Int32>",
    );
    assert!(matches!(
        checked.types().data(bare_parameter.type_id()),
        Some(TypeData::Array(_))
    ));
    assert!(
        !matches!(
            checked
                .declarations()
                .lookup(checked.module_scope(), "Array"),
            NameLookup::NotFound
        ),
        "automatic policy should expose one deliberate bare Array binding",
    );
    assert_eq!(
        checked
            .declarations()
            .lookup(checked.module_scope(), "Result"),
        NameLookup::NotFound,
        "the Array exception must not flatten adjacent Core declarations",
    );
}

#[test]
fn fixed_array_identity_is_structural_and_forwards_rigid_arguments() {
    let checked = check_with_automatic_core(
        "func forward<N: Int, T: Type>(value: Array<N, T>) -> Core.Array<N, T> {\n\
             return value\n\
         }\n",
    )
    .expect("rigid array count and element arguments should forward");
    let generic = generic_named(&checked, "forward");
    let function = inner_function(generic);
    let parameter_type = function.parameters()[0].checked_type();
    let TypeData::Array(array) = checked
        .types()
        .data(parameter_type.type_id())
        .expect("the rigid application should resolve")
    else {
        panic!("the authenticated family must not become a nominal struct");
    };
    let data = checked
        .types()
        .array_type(array)
        .expect("the structural descriptor should belong to this program");

    assert_eq!(parameter_type, function.return_type());
    assert!(matches!(
        data.count(),
        CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(_))
    ));
    assert!(matches!(
        checked.types().data(data.element().type_id()),
        Some(TypeData::RigidParameterType(_))
    ));
    assert_eq!(
        checked.types().display(parameter_type).to_string(),
        "Core.Array<N, T>",
    );
}

#[test]
fn fixed_arrays_retain_structural_presentation_inside_nominal_arguments() {
    let checked = check_with_automatic_core(
        "struct Box<T: Type> { let value: T }\n\
         func preserve(value: Box<Array<2, Int32>>) -> Box<Array<2, Int32>> {\n\
             return value\n\
         }\n",
    )
    .expect("a structural Array argument should receive canonical nominal presentation");
    let preserve = function_named(&checked, "preserve");

    assert_eq!(
        checked
            .types()
            .display(preserve.parameters()[0].checked_type())
            .to_string(),
        "Box<Core.Array<2, Int32>>",
    );
    assert_eq!(
        preserve.parameters()[0].checked_type(),
        preserve.return_type(),
    );
}

#[test]
fn fixed_array_rejects_negative_counts_and_non_data_elements() {
    let negative =
        check_with_automatic_core("func bad(value: Array<-1, Int32>) -> Unit { return }\n")
            .expect_err("a concrete fixed-array count must be nonnegative");
    let SemanticProgramCheckError::Semantic(negative) = negative else {
        panic!("valid syntax should fail during semantic checking");
    };
    assert!(negative
        .diagnostics()
        .iter()
        .any(|diagnostic| diagnostic.message().contains("non-negative")));

    let element = check_with_automatic_core("func bad(value: Array<3, Type>) -> Unit { return }\n")
        .expect_err("an array element must be a runtime data type");
    let SemanticProgramCheckError::Semantic(element) = element else {
        panic!("valid syntax should fail during semantic checking");
    };
    assert!(element
        .diagnostics()
        .iter()
        .any(|diagnostic| diagnostic.message().contains("data type")));
}

#[test]
fn callable_substitution_materializes_new_arrays_and_rechecks_their_counts() {
    let source_prefix = "enum Never {}\n\
                         func make<N: Int, T: Type>(never: Never) -> Array<N, T> {\n\
                             return match never {}\n\
                         }\n";
    let positive = format!(
        "{source_prefix}\
         func use(never: Never) -> Unit {{\n\
             let _ = make<3, Int32>(never)\n\
         }}\n",
    );
    check_with_automatic_core(&positive)
        .expect("selected callable substitution should publish a new closed array type");

    let negative = format!(
        "{source_prefix}\
         func use(never: Never) -> Unit {{\n\
             let _ = make<-1, Int32>(never)\n\
         }}\n",
    );
    let error = check_with_automatic_core(&negative)
        .expect_err("callable substitution must recheck a newly concrete array count");
    let SemanticProgramCheckError::Semantic(error) = error else {
        panic!("valid syntax should fail during semantic checking");
    };
    let [diagnostic] = error.diagnostics() else {
        panic!("a negative substituted count should receive one focused diagnostic");
    };
    assert!(diagnostic.message().contains("non-negative"));
    assert_eq!(
        &negative[diagnostic.primary().span().start().offset()
            ..diagnostic.primary().span().end().offset()],
        "-1",
        "the invalid generic argument should be the primary source location",
    );

    let non_data = format!(
        "{source_prefix}\
         func use(never: Never) -> Unit {{\n\
             let _ = make<3, Func () -> Unit>(never)\n\
         }}\n",
    );
    let error = check_with_automatic_core(&non_data)
        .expect_err("callable substitution must recheck a newly concrete array element");
    let SemanticProgramCheckError::Semantic(error) = error else {
        panic!("valid syntax should fail during semantic checking");
    };
    let [diagnostic] = error.diagnostics() else {
        panic!("a non-data substituted element should receive one focused diagnostic");
    };
    assert!(diagnostic.message().contains("data type"));
    assert_eq!(
        &non_data[diagnostic.primary().span().start().offset()
            ..diagnostic.primary().span().end().offset()],
        "Func () -> Unit",
        "the invalid generic argument should be the primary source location",
    );

    let nested_non_data = "enum Never {}\n\
                           func make<A: Type, B: Type>(never: Never) -> Array<1, Tuple<A, B>> {\n\
                               return match never {}\n\
                           }\n\
                           func use(never: Never) -> Unit {\n\
                               let _ = make<Int32, Func (Int32) -> Int32>(never)\n\
                           }\n";
    let error = check_with_automatic_core(nested_non_data)
        .expect_err("nested element structure must retain the causal generic slot");
    let SemanticProgramCheckError::Semantic(error) = error else {
        panic!("valid syntax should fail during semantic checking");
    };
    let [diagnostic] = error.diagnostics() else {
        panic!("a nested non-data element should receive one focused diagnostic");
    };
    assert!(diagnostic.message().contains("data type"));
    assert_eq!(
        &nested_non_data[diagnostic.primary().span().start().offset()
            ..diagnostic.primary().span().end().offset()],
        "Func (Int32) -> Int32",
        "the invalid second argument, not the first rigid child, owns the error",
    );
}

#[test]
fn a_body_local_cannot_fall_through_to_a_rigid_array_count() {
    let source = "func bad<N: Int>(input: Array<N, Int32>) -> Unit {\n\
                      let N = 1\n\
                      let copy: Array<N, Int32> = input\n\
                      return\n\
                  }\n";
    let error = check_with_automatic_core(source)
        .expect_err("the active local must shadow the outer rigid count parameter");
    let SemanticProgramCheckError::Semantic(error) = error else {
        panic!("valid syntax should fail during semantic checking");
    };
    let [diagnostic] = error.diagnostics() else {
        panic!("the local category error should own annotation recovery");
    };

    assert_eq!(
        diagnostic.message(),
        "local binding `N` is not a compile-time Core.Array count",
    );
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        source.rfind("N, Int32").unwrap(),
        "the shadowed count argument should own the primary label",
    );
    let [introduction] = diagnostic.secondary_labels() else {
        panic!("the diagnostic should identify the active runtime binding");
    };
    assert_eq!(
        introduction.span().start().offset(),
        source.find("N = 1").unwrap(),
    );
}

#[test]
fn arrays_are_transparent_to_conservative_struct_containment() {
    for (source, closing_annotation, expected_note) in [
        (
            "struct Direct { let next: Array<1, Direct> }\n",
            "Array<1, Direct>",
            "containment cycle: Direct -> Direct",
        ),
        (
            "struct Left { let right: Array<1, Right> }\n\
             struct Right { let left: Array<1, Left> }\n",
            "Array<1, Left>",
            "containment cycle: Left -> Right -> Left",
        ),
        (
            "struct Zero { let next: Array<0, Zero> }\n",
            "Array<0, Zero>",
            "containment cycle: Zero -> Zero",
        ),
    ] {
        let error = check_with_automatic_core(source)
            .expect_err("an Array wrapper must not hide recursive by-value containment");
        let SemanticProgramCheckError::Semantic(error) = error else {
            panic!("valid syntax should fail during semantic checking");
        };
        let [diagnostic] = error.diagnostics() else {
            panic!("one cyclic component should produce one focused diagnostic");
        };

        assert_eq!(
            diagnostic.message(),
            "recursive by-value struct containment"
        );
        assert_eq!(
            diagnostic.primary().span().start().offset(),
            source.rfind(closing_annotation).unwrap(),
        );
        assert!(diagnostic
            .notes()
            .iter()
            .any(|note| note.message() == expected_note));
    }
}

#[test]
fn array_copyability_recurses_only_when_an_element_is_logically_present() {
    let checked = check_with_automatic_core(
        "struct GenericBox<T: Type> { let value: T }\n\
         struct CopyableElements { let values: Array<2, Int32> }\n\
         struct DeferredElements { let values: Array<1, GenericBox<Int32>> }\n\
         struct EmptyDeferredElements { let values: Array<0, GenericBox<Int32>> }\n",
    )
    .expect("array copyability should remain independent of runtime representation");

    assert_eq!(
        checked
            .struct_copyable_closure_membership(direct_struct_named(&checked, "CopyableElements",)),
        Some(&StructCopyableClosureMembership::Member),
    );
    assert!(matches!(
        checked
            .struct_copyable_closure_membership(direct_struct_named(&checked, "DeferredElements",)),
        Some(StructCopyableClosureMembership::Outside(_)),
    ));
    assert_eq!(
        checked.struct_copyable_closure_membership(direct_struct_named(
            &checked,
            "EmptyDeferredElements",
        )),
        Some(&StructCopyableClosureMembership::Member),
        "an empty product requires no copyability evidence for its element",
    );
}

#[test]
fn a_zero_count_array_accepts_an_uninhabited_data_element() {
    let checked = check_with_automatic_core(
        // The prototype has not bound the reference's canonical `Never` yet;
        // this empty enum supplies the same uninhabited data-type property.
        "enum Never {}\n\
         func accept_zero(value: Array<0, Never>) -> Unit { return }\n\
         func accept_one(value: Array<1, Never>) -> Unit { return }\n",
    )
    .expect("zero elements require no inhabitant of the element data type");
    let zero = function_named(&checked, "accept_zero").parameters()[0].checked_type();
    let one = function_named(&checked, "accept_one").parameters()[0].checked_type();

    assert!(
        !checked.type_is_statically_uninhabited(zero),
        "an empty product is inhabited even when its element type is not",
    );
    assert!(
        checked.type_is_statically_uninhabited(one),
        "a nonempty array needs an inhabitant for its element type",
    );
}

#[test]
fn a_primary_array_declaration_cannot_impersonate_or_hide_core_array() {
    let error = check_with_automatic_core(
        "struct Array<N: Int, T: Type> {}\n\
         func bad(value: Array<3, Int32>) -> Unit { return }\n",
    )
    .expect_err("the automatic structural family must not be silently shadowed");
    let SemanticProgramCheckError::Semantic(error) = error else {
        panic!("valid syntax should fail during semantic checking");
    };
    assert!(error.diagnostics().iter().any(|diagnostic| {
        diagnostic.message().contains("Array") && diagnostic.message().contains("Core")
    }));
}

#[test]
fn a_core_claim_outside_the_core_component_has_no_authority() {
    let error = check_with_automatic_core(
        "core(array_type) type Forged<N: Int, T>;\n\
         func use() -> Unit { return }\n",
    )
    .expect_err("a user component cannot make a privileged Core claim");
    let SemanticProgramCheckError::Semantic(error) = error else {
        panic!("valid claim syntax should fail during semantic checking");
    };
    assert!(error.diagnostics().iter().any(|diagnostic| {
        diagnostic.message().contains("core")
            && diagnostic.message().contains("Core")
            && diagnostic.message().contains("component")
    }));
}

#[test]
fn equal_core_source_receives_distinct_enum_and_case_identities_per_program_owner() {
    let first = check_with_automatic_core(QUALIFIED_RESULT_SOURCE)
        .expect("the first semantic owner should check");
    let second = check_with_automatic_core(QUALIFIED_RESULT_SOURCE)
        .expect("the second semantic owner should check");
    let first_result = core_result(&first);
    let second_result = core_result(&second);
    let first_success = returned_construction(function_named(&first, "success"));
    let second_success = returned_construction(function_named(&second, "success"));

    assert_ne!(
        first_result, second_result,
        "equal source declarations in different checked programs must not share nominal identity",
    );
    assert_ne!(
        first_success.case(),
        second_success.case(),
        "case identity includes the exact semantic-program owner",
    );
    assert_eq!(first_success.case().owner(), first_result);
    assert_eq!(second_success.case().owner(), second_result);
}

fn check_with_automatic_core(
    primary_source: &str,
) -> Result<CheckedProgram, SemanticProgramCheckError> {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude = parse_plain_module(
        &mut sources,
        EMBEDDED_PRELUDE_SOURCE_NAME,
        EMBEDDED_PRELUDE_SOURCE,
    )
    .expect("the embedded prelude should parse");
    let core = parse_plain_module(&mut sources, "<lace-core>", CORE_SOURCE)
        .expect("the ordinary Core source should parse");
    let primary = parse_plain_module(&mut sources, "automatic-core-primary.lace", primary_source)
        .expect("the primary source should parse");
    let core_chunks = [ModuleSyntaxInput::new(0, core.module())];
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let environment_modules = [EnvironmentModuleSyntaxInput::new(
        EnvironmentModuleRole::Core,
        LogicalModuleSyntaxInput::new("Core", &core_chunks),
    )];
    let catalog = [KnownEnvironmentModule::new(
        EnvironmentModuleRole::Core,
        "Core",
    )];
    let roles = [EnvironmentModuleRole::Core];

    check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            Some(PreludeSyntaxInput::new(prelude.module())),
            &environment_modules,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&catalog)
        .with_available_environment_modules(&roles)
        .with_automatic_environment_imports(&roles),
    )
}

fn direct_struct_named(program: &CheckedProgram, name: &str) -> StructID {
    let NameLookup::Unique(candidate) = program.declarations().lookup(program.module_scope(), name)
    else {
        panic!("`{name}` should resolve to one primary declaration");
    };
    let content = program
        .declarations()
        .content(candidate.declaration().content())
        .expect("the named primary declaration should resolve");
    let DeclContentKind::Struct(structure) = content.kind() else {
        panic!("`{name}` should denote a direct struct declaration");
    };
    structure.struct_id()
}

fn core_result(program: &CheckedProgram) -> lace_sema::EnumID {
    let core = program
        .environment_module(EnvironmentModuleRole::Core)
        .and_then(|module| module.hir())
        .expect("Core should retain ordinary HIR");
    core.nominal_enums()
        .iter()
        .copied()
        .find(|enumeration| {
            program
                .enums()
                .definition(*enumeration)
                .is_ok_and(|definition| definition.name() == "Result")
        })
        .expect("Core should publish Result")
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

fn function_named_in_module<'module>(
    module: &'module lace_sema::HIRModule,
    expected_name: &str,
) -> &'module HIRFunction {
    module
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

fn generic_named<'program>(
    program: &'program CheckedProgram,
    expected_name: &str,
) -> &'program HIRGenericDeclaration {
    program
        .primary_hir_module()
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Generic(generic) if generic.name() == expected_name => Some(generic),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("checked HIR should contain generic `{expected_name}`"))
}

fn inner_function(generic: &HIRGenericDeclaration) -> &HIRFunction {
    let HIRDeclaration::Function(function) = generic.inner_declaration() else {
        panic!("the generic wrapper should contain function content");
    };
    function
}

fn returned_construction(function: &HIRFunction) -> &HIREnumCaseConstructionExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the fixture function should contain one return statement");
    };
    let HIRExpression::EnumCaseConstruction(construction) =
        strip_identity_coercions(statement.expression())
    else {
        panic!("the fixture function should return one enum construction");
    };
    construction
}

fn returned_match_expression(function: &HIRFunction) -> &lace_sema::HIRMatchExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the fixture function should contain one return statement");
    };
    let HIRExpression::Match(matched) = strip_identity_coercions(statement.expression()) else {
        panic!("the fixture function should return one match expression");
    };
    matched
}

fn returned_call(function: &HIRFunction) -> &HIRCallExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the fixture function should contain one return statement");
    };
    let HIRExpression::Call(call) = strip_identity_coercions(statement.expression()) else {
        panic!("the fixture function should return one direct call");
    };
    call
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
