//! Public semantic contracts for authenticated C and POSIX target carriers.
//!
//! Carrier authentication publishes exact declaration and type identities in
//! their owning environment modules. Qualified source lookup consumes those
//! ordinary module identities, while type relations treat each carrier as a
//! distinct data type with no implicit bridge to Lace scalars or user structs.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_sema::{
    check_semantic_program, CheckedProgram, DeclContentKind, DeclOrigin, EnvironmentModuleRole,
    EnvironmentModuleSyntaxInput, IndexedSyntaxKind, KernelSyntaxInput, KnownEnvironmentModule,
    LogicalModuleSyntaxInput, ModuleSyntaxInput, NameLookup, ParsedScrapSyntaxInput, SemanticFact,
    SemanticProgramInput, SemanticQuery, TargetCarrier, TrueSubtypeRelation,
    TypeConvertibilityClassification, TypeData,
};
use lace_source::SourceManager;

const POSIX_SOURCE: &str = "target(posix_ssize) type SSize;\n";

#[test]
fn complete_target_modules_publish_exact_carrier_declarations_and_types() {
    let checked = check_target_program(
        "import C\n\
         import POSIX\n\
         alias ImportedInt = C.Int\n\
         alias ImportedSSize = POSIX.SSize\n\
         struct Int {}\n",
    );
    let expected = [
        TargetCarrier::CInt,
        TargetCarrier::CSize,
        TargetCarrier::CRawPointer,
        TargetCarrier::POSIXSSize,
    ];
    assert_eq!(
        checked
            .target_facilities()
            .carriers()
            .map(|entry| entry.carrier())
            .collect::<Vec<_>>(),
        expected,
    );

    for carrier in expected {
        let entry = checked
            .target_facilities()
            .carrier(carrier)
            .expect("each activated carrier role should resolve");
        let module = checked
            .environment_module(carrier.environment_module_role())
            .expect("the carrier's exact environment module should be active");
        assert_eq!(entry.module(), module.id());
        assert_eq!(
            checked.types().data(entry.checked_type().type_id()),
            Some(TypeData::TargetCarrier(carrier)),
        );
        assert_eq!(
            checked
                .types()
                .most_specific_type_of(entry.checked_type())
                .expect("a carrier should have a semantic classifier"),
            checked.types().type_classifier(),
        );
        assert!(checked.types().is_data_type(entry.checked_type()));

        let content = checked
            .declarations()
            .content(entry.declaration().content())
            .expect("the carrier declaration should resolve");
        let DeclContentKind::TargetCarrier(declaration) = content.kind() else {
            panic!("a target carrier must not impersonate an ordinary or kernel type");
        };
        assert_eq!(declaration.carrier(), carrier);
        assert_eq!(declaration.checked_type(), entry.checked_type());
        let binding = checked
            .declarations()
            .binding(content.binding())
            .expect("the carrier declaration should retain one binding");
        assert_eq!(binding.module(), module.id());
        let DeclOrigin::TargetFacility(syntax) = binding.origin() else {
            panic!("the carrier must retain authenticated target-facility provenance");
        };
        assert_eq!(
            checked
                .declarations()
                .syntax(syntax)
                .expect("the carrier syntax identity should resolve")
                .kind(),
            IndexedSyntaxKind::TargetCarrierDeclaration,
        );
        let expected_code_block = match carrier {
            TargetCarrier::CInt => 11,
            TargetCarrier::CSize => 12,
            TargetCarrier::CRawPointer => 13,
            TargetCarrier::POSIXSSize => 17,
        };
        assert_eq!(
            checked
                .declarations()
                .syntax(syntax)
                .expect("the carrier syntax identity should resolve")
                .origin()
                .code_block_index(),
            expected_code_block,
        );
        assert!(module
            .hir()
            .expect("an environment module should retain HIR membership")
            .target_carriers()
            .contains(&entry.declaration()));
    }

    assert_alias_type(&checked, "ImportedInt", TargetCarrier::CInt);
    assert_alias_type(&checked, "ImportedSSize", TargetCarrier::POSIXSSize);
}

#[test]
fn target_carriers_have_identity_only_relations_to_other_data_types() {
    let checked = check_target_program(
        "import C\n\
         import POSIX\n\
         struct SameShape {}\n",
    );
    let struct_type = struct_type_named(&checked, "SameShape");
    let carriers = [
        TargetCarrier::CInt,
        TargetCarrier::CSize,
        TargetCarrier::CRawPointer,
        TargetCarrier::POSIXSSize,
    ];

    for carrier in carriers {
        let carrier_type = checked
            .target_facilities()
            .carrier(carrier)
            .expect("the carrier should be authenticated")
            .checked_type();
        assert!(matches!(
            checked
                .types()
                .classify_true_subtyping(carrier_type, carrier_type)
                .expect("the carrier belongs to this type store"),
            TrueSubtypeRelation::Identity(_),
        ));
        assert!(matches!(
            checked
                .types()
                .classify_type_convertibility(carrier_type, carrier_type)
                .expect("the carrier belongs to this type store"),
            TypeConvertibilityClassification::Convertible(_),
        ));

        for unrelated in [
            checked.types().int32(),
            checked.types().int(),
            checked.types().bool_type(),
            struct_type,
        ] {
            assert_eq!(
                checked
                    .types()
                    .classify_true_subtyping(carrier_type, unrelated)
                    .expect("both types belong to this type store"),
                TrueSubtypeRelation::Unrelated,
            );
            assert_eq!(
                checked
                    .types()
                    .classify_true_subtyping(unrelated, carrier_type)
                    .expect("both types belong to this type store"),
                TrueSubtypeRelation::Unrelated,
            );
            assert_eq!(
                checked
                    .types()
                    .classify_type_convertibility(carrier_type, unrelated)
                    .expect("both types belong to this type store"),
                TypeConvertibilityClassification::Unrelated,
            );
            assert_eq!(
                checked
                    .types()
                    .classify_type_convertibility(unrelated, carrier_type)
                    .expect("both types belong to this type store"),
                TypeConvertibilityClassification::Unrelated,
            );
        }
    }

    for (left_index, left) in carriers.into_iter().enumerate() {
        let left_type = checked
            .target_facilities()
            .carrier(left)
            .expect("the carrier should be authenticated")
            .checked_type();
        for right in carriers.into_iter().skip(left_index + 1) {
            let right_type = checked
                .target_facilities()
                .carrier(right)
                .expect("the carrier should be authenticated")
                .checked_type();
            assert_eq!(
                checked
                    .types()
                    .classify_type_convertibility(left_type, right_type)
                    .expect("both carriers belong to this type store"),
                TypeConvertibilityClassification::Unrelated,
            );
            assert_eq!(
                checked
                    .types()
                    .classify_type_convertibility(right_type, left_type)
                    .expect("both carriers belong to this type store"),
                TypeConvertibilityClassification::Unrelated,
            );
        }
    }

    let c_int = checked
        .target_facilities()
        .carrier(TargetCarrier::CInt)
        .expect("C.Int should resolve")
        .checked_type();
    let c_size = checked
        .target_facilities()
        .carrier(TargetCarrier::CSize)
        .expect("C.Size should resolve")
        .checked_type();
    assert_eq!(
        checked
            .types()
            .classify_type_convertibility(c_int, c_size)
            .expect("both carriers belong to this type store"),
        TypeConvertibilityClassification::Unrelated,
    );
}

#[test]
fn carrier_lookup_requires_the_exact_module_import_edge() {
    let failure = check_target_program_result("alias Hidden = C.Int\n")
        .expect_err("an activated but unimported module is not a visible namespace");
    let lace_sema::SemanticProgramCheckError::Semantic(error) = failure else {
        panic!("the fixture should have valid compiler integration structure");
    };
    let [diagnostic] = error.diagnostics() else {
        panic!("one unavailable namespace use should produce one diagnostic");
    };
    assert_eq!(
        diagnostic.message(),
        "qualified type base `C` is not a visible module namespace",
    );
}

fn assert_alias_type(program: &CheckedProgram, alias_name: &str, carrier: TargetCarrier) {
    let declaration = unique_primary_declaration(program, alias_name);
    let record = program
        .semantic_database()
        .record(SemanticQuery::AliasValue(declaration))
        .expect("the qualified alias should retain its value fact");
    let SemanticFact::AliasValue(value) = record.fact() else {
        panic!("the alias query should retain a compile-time value");
    };
    let expected = program
        .target_facilities()
        .carrier(carrier)
        .expect("the requested carrier should be authenticated")
        .checked_type();
    assert_eq!(value.as_type_value(), Some(expected.type_id()));
}

fn unique_primary_declaration(program: &CheckedProgram, name: &str) -> lace_sema::DeclRef {
    let NameLookup::Unique(candidate) = program
        .declarations()
        .lookup_direct(program.module_scope(), name)
    else {
        panic!("`{name}` should resolve exactly in the primary module");
    };
    candidate.declaration()
}

fn struct_type_named(program: &CheckedProgram, name: &str) -> lace_sema::CheckedTypeTerm {
    let declaration = unique_primary_declaration(program, name);
    let DeclContentKind::Struct(structure) = program
        .declarations()
        .content(declaration.content())
        .expect("the struct declaration should resolve")
        .kind()
    else {
        panic!("`{name}` should denote a struct");
    };
    program
        .types()
        .struct_type_for_declaration(structure.struct_id(), declaration)
        .expect("the direct struct should retain its canonical empty-environment type")
}

fn check_target_program(primary_source: &str) -> CheckedProgram {
    check_target_program_result(primary_source)
        .expect("complete target-carrier components should authenticate")
}

fn check_target_program_result(
    primary_source: &str,
) -> Result<CheckedProgram, lace_sema::SemanticProgramCheckError> {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let c_int = parse_plain_module(
        &mut sources,
        "compiler-c-int-source.lace",
        "target(c_int) type Int;\n",
    )
    .expect("the C.Int carrier chunk should parse");
    let c_size = parse_plain_module(
        &mut sources,
        "compiler-c-size-source.lace",
        "target(c_size) type Size;\n",
    )
    .expect("the C.Size carrier chunk should parse");
    let c_raw_pointer = parse_plain_module(
        &mut sources,
        "compiler-c-raw-pointer-source.lace",
        "target(c_raw_pointer) type RawPtr;\n",
    )
    .expect("the C.RawPtr carrier chunk should parse");
    let c_pointer = parse_plain_module(
        &mut sources,
        "compiler-c-pointer-source.lace",
        "target(c_pointer) type Ptr<T>;\n",
    )
    .expect("the C.Ptr constructor chunk should parse");
    let c_equal = parse_plain_module(
        &mut sources,
        "compiler-c-equal-source.lace",
        "target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Bool;\n",
    )
    .expect("the C.equal operation chunk should parse");
    let posix = parse_plain_module(&mut sources, "compiler-posix-source.lace", POSIX_SOURCE)
        .expect("the complete POSIX carrier component should parse");
    let primary = parse_plain_module(&mut sources, "primary.lace", primary_source)
        .expect("the carrier semantic fixture should parse");
    let c_chunks = [
        // Operation authentication must not depend on the physical chunk or
        // declaration order of the carrier types named by its signature.
        ModuleSyntaxInput::new(15, c_equal.module()),
        ModuleSyntaxInput::new(11, c_int.module()),
        ModuleSyntaxInput::new(12, c_size.module()),
        ModuleSyntaxInput::new(13, c_raw_pointer.module()),
        ModuleSyntaxInput::new(14, c_pointer.module()),
    ];
    let posix_chunks = [ModuleSyntaxInput::new(17, posix.module())];
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let environment_modules = [
        EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::C,
            LogicalModuleSyntaxInput::new("C", &c_chunks),
        ),
        EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::POSIX,
            LogicalModuleSyntaxInput::new("POSIX", &posix_chunks),
        ),
    ];
    let known_modules = [
        KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C"),
        KnownEnvironmentModule::new(EnvironmentModuleRole::POSIX, "POSIX"),
    ];
    let available_modules = [EnvironmentModuleRole::C, EnvironmentModuleRole::POSIX];

    check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            None,
            &environment_modules,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&known_modules)
        .with_available_environment_modules(&available_modules),
    )
}
