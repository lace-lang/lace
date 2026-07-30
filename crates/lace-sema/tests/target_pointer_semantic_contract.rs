//! Black-box contracts for the authenticated `C.Ptr<T>` semantic boundary.
//!
//! Pointer application is intentionally much narrower than general generic
//! type application. Exact qualified lookup must select the one authenticated
//! constructor, and only an evidence-bearing foreign-object proof may admit a
//! pointee before the canonical pointer type is interned.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_sema::{
    check_semantic_program, CheckedProgram, DeclContentKind, EnvironmentModuleRole,
    EnvironmentModuleSyntaxInput, ForeignObjectRepresentation, ForeignObjectTypeClassification,
    HIRBindingPattern, HIRDeclaration, HIRFunction, HIRStatement, KernelSyntaxInput,
    KnownEnvironmentModule, LogicalModuleSyntaxInput, ModuleSyntaxInput, NameLookup,
    ParsedScrapSyntaxInput, SemanticFact, SemanticProgramCheckError, SemanticProgramInput,
    SemanticQuery, StructCopyableClosureMembership, StructRuntimeReadiness, TargetCarrier,
    TypeData, TypeStoreError,
};
use lace_source::SourceManager;

const C_SOURCE: &str = "target(c_int) type Int;\n\
                       target(c_size) type Size;\n\
                       target(c_raw_pointer) type RawPtr;\n\
                       target(c_pointer) type Ptr<Element: Type>;\n\
                       target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Bool;\n";
const POSIX_SOURCE: &str = "target(posix_ssize) type SSize;\n";

#[test]
fn complete_c_component_publishes_one_exact_pointer_constructor() {
    let checked = check_target_program("import C\n");
    let constructor = checked
        .target_facilities()
        .pointer_constructor()
        .expect("the activated C component should publish its constructor");
    let c_module = checked
        .environment_module(EnvironmentModuleRole::C)
        .expect("C should be active");

    assert_eq!(constructor.module(), c_module.id());
    assert_eq!(constructor.id().declaration(), constructor.declaration());
    assert_eq!(constructor.parameter_name(), "Element");
    assert_eq!(
        constructor.parameter_type(),
        checked.types().type_classifier()
    );
    assert_eq!(constructor.name_span().len(), "Ptr".len());
    assert_eq!(constructor.parameter_span().len(), "Element".len());
    assert!(constructor.annotation_span().is_some());

    let content = checked
        .declarations()
        .content(constructor.declaration().content())
        .expect("the constructor declaration should resolve");
    let DeclContentKind::TargetPointerConstructor(declaration) = content.kind() else {
        panic!("C.Ptr must have dedicated target-constructor declaration content");
    };
    assert_eq!(declaration.constructor(), constructor.id());
    assert_eq!(
        c_module
            .hir()
            .expect("C should retain HIR membership")
            .target_pointer_constructors(),
        &[constructor.id()],
    );
}

#[test]
fn pointer_applications_preserve_canonical_constructor_and_pointee_identity() {
    let checked = check_target_program(
        "import C\n\
         import POSIX\n\
         alias ImportedInt = C.Int\n\
         alias IntPointer = C.Ptr<ImportedInt>\n\
         func keep(value: C.Ptr<C.Int>) -> IntPointer { return value }\n\
         func size(value: C.Ptr<C.Size>) -> C.Ptr<C.Size> { return value }\n\
         func raw(value: C.Ptr<C.RawPtr>) -> C.Ptr<C.RawPtr> { return value }\n\
         func posix(value: C.Ptr<POSIX.SSize>) -> C.Ptr<POSIX.SSize> { return value }\n\
         func nested(value: C.Ptr<C.Ptr<C.Int>>) -> C.Ptr<C.Ptr<C.Int>> { return value }\n\
         func nested_posix(value: C.Ptr<C.Ptr<POSIX.SSize>>) -> C.Ptr<C.Ptr<POSIX.SSize>> { return value }\n\
         struct PointerBox {\n\
             let integer: C.Int\n\
             let size: C.Size\n\
             let raw: C.RawPtr\n\
             let value: C.Ptr<C.Int>\n\
             let nested: C.Ptr<C.Ptr<C.Int>>\n\
             let posix: POSIX.SSize\n\
         }\n\
         struct NestedPointerBox { let inner: PointerBox }\n\
         func preserve(value: C.Ptr<C.Int>) -> Unit {\n\
             let local: C.Ptr<C.Int> = value\n\
             return\n\
         }\n",
    );
    let constructor = checked
        .target_facilities()
        .pointer_constructor()
        .expect("C.Ptr should authenticate")
        .id();
    let c_int = carrier_type(&checked, TargetCarrier::CInt);
    let c_size = carrier_type(&checked, TargetCarrier::CSize);
    let raw = carrier_type(&checked, TargetCarrier::CRawPointer);

    let int_pointer = function_named(&checked, "keep").parameters()[0].checked_type();
    let size_pointer = function_named(&checked, "size").parameters()[0].checked_type();
    let raw_pointer = function_named(&checked, "raw").parameters()[0].checked_type();
    let nested_pointer = function_named(&checked, "nested").parameters()[0].checked_type();
    let nested_posix_pointer =
        function_named(&checked, "nested_posix").parameters()[0].checked_type();

    assert_pointer_data(&checked, int_pointer, constructor, c_int.type_id());
    assert_pointer_data(&checked, size_pointer, constructor, c_size.type_id());
    assert_pointer_data(&checked, raw_pointer, constructor, raw.type_id());
    assert_pointer_data(&checked, nested_pointer, constructor, int_pointer.type_id());
    let Some(TypeData::TargetPointer(nested_posix_data)) =
        checked.types().data(nested_posix_pointer.type_id())
    else {
        panic!("the nested POSIX pointer should retain target-pointer data");
    };
    let Some(TypeData::TargetPointer(posix_pointer_data)) =
        checked.types().data(nested_posix_data.pointee())
    else {
        panic!("the inner POSIX pointer should retain target-pointer data");
    };
    assert_eq!(posix_pointer_data.constructor(), constructor);
    assert_eq!(
        checked.types().data(posix_pointer_data.pointee()),
        Some(TypeData::TargetCarrier(TargetCarrier::POSIXSSize)),
    );
    assert_eq!(function_named(&checked, "keep").return_type(), int_pointer);
    assert_eq!(alias_type(&checked, "IntPointer"), int_pointer.type_id());
    assert_ne!(int_pointer, size_pointer);
    assert_ne!(int_pointer, raw);
    assert_eq!(
        checked.types().display(int_pointer).to_string(),
        "C.Ptr<C.Int>"
    );
    assert_eq!(
        checked.types().display(nested_pointer).to_string(),
        "C.Ptr<C.Ptr<C.Int>>",
    );

    let pointer_box = struct_type(&checked, "PointerBox");
    let Some(TypeData::Struct(pointer_box)) = checked.types().data(pointer_box.type_id()) else {
        panic!("PointerBox should retain nominal struct identity");
    };
    let fields = checked
        .struct_signature(pointer_box.structure())
        .expect("PointerBox should retain its checked signature")
        .fields();
    assert_eq!(fields.len(), 6);
    assert_eq!(fields[0].checked_type(), c_int);
    assert_eq!(fields[1].checked_type(), c_size);
    assert_eq!(fields[2].checked_type(), raw);
    assert_eq!(fields[3].checked_type(), int_pointer);
    assert_eq!(fields[4].checked_type(), nested_pointer);
    assert_eq!(
        checked.types().data(fields[5].checked_type().type_id()),
        Some(TypeData::TargetCarrier(TargetCarrier::POSIXSSize)),
    );
    assert_eq!(
        checked.struct_runtime_readiness(pointer_box.structure()),
        Some(&StructRuntimeReadiness::Ready),
        "all authenticated target carriers have executable value transport",
    );
    assert_eq!(
        checked.struct_copyable_closure_membership(pointer_box.structure()),
        Some(&StructCopyableClosureMembership::Member),
        "copying opaque pointer fields duplicates carriers, not pointees",
    );
    let nested_pointer_box = struct_type(&checked, "NestedPointerBox");
    let Some(TypeData::Struct(nested_pointer_box)) =
        checked.types().data(nested_pointer_box.type_id())
    else {
        panic!("NestedPointerBox should retain nominal struct identity");
    };
    assert_eq!(
        checked.struct_runtime_readiness(nested_pointer_box.structure()),
        Some(&StructRuntimeReadiness::Ready),
        "target-carrier readiness closes transitively through nominal fields",
    );
    assert_eq!(
        checked.struct_copyable_closure_membership(nested_pointer_box.structure()),
        Some(&StructCopyableClosureMembership::Member),
        "target-carrier copyability closes transitively through nominal fields",
    );

    let preserve = function_named(&checked, "preserve");
    let HIRStatement::Binding(binding) = &preserve.body().statements()[0] else {
        panic!("preserve should begin with its checked local binding");
    };
    let HIRBindingPattern::Named(local) = binding.pattern() else {
        panic!("the pointer local should retain a named storage place");
    };
    assert_eq!(local.stored_type(), int_pointer);
    assert_eq!(binding.initializer().checked_type(), int_pointer);

    let ForeignObjectTypeClassification::Proven(carrier_witness) = checked
        .types()
        .classify_foreign_object_type(c_int)
        .expect("C.Int belongs to this type store")
    else {
        panic!("authenticated C.Int should carry foreign-object evidence");
    };
    assert_eq!(
        carrier_witness.representation(),
        ForeignObjectRepresentation::TargetCarrier(TargetCarrier::CInt),
    );
    let ForeignObjectTypeClassification::Proven(pointer_witness) = checked
        .types()
        .classify_foreign_object_type(nested_pointer)
        .expect("the pointer belongs to this type store")
    else {
        panic!("validated nested pointers should carry inductive evidence");
    };
    assert!(matches!(
        pointer_witness.representation(),
        ForeignObjectRepresentation::TargetPointer(_),
    ));
}

#[test]
fn target_carriers_do_not_mask_a_later_struct_closure_gap() {
    let checked = check_target_program(
        "import C\n\
         struct MixedClosure {\n\
             let admitted: C.RawPtr\n\
             let unsupported: Int\n\
         }\n",
    );
    let mixed = struct_type(&checked, "MixedClosure");
    let Some(TypeData::Struct(mixed)) = checked.types().data(mixed.type_id()) else {
        panic!("MixedClosure should retain nominal struct identity");
    };
    let unsupported_field = checked
        .struct_signature(mixed.structure())
        .expect("MixedClosure should retain its checked signature")
        .fields()[1]
        .field();

    let Some(StructRuntimeReadiness::Unsupported(runtime_gap)) =
        checked.struct_runtime_readiness(mixed.structure())
    else {
        panic!("the later Int field should remain outside runtime readiness");
    };
    assert_eq!(runtime_gap.field_path(), &[unsupported_field]);
    assert_eq!(runtime_gap.unsupported_type(), checked.types().int());

    let Some(StructCopyableClosureMembership::Outside(copyable_gap)) =
        checked.struct_copyable_closure_membership(mixed.structure())
    else {
        panic!("the later Int field should remain outside copyability");
    };
    assert_eq!(copyable_gap.field_path(), &[unsupported_field]);
    assert_eq!(copyable_gap.outside_type(), checked.types().int());
}

#[test]
fn pointer_pointees_require_foreign_object_representation_evidence() {
    let cases = [
        ("Unit", "does not have a foreign object representation"),
        ("Bool", "does not have a foreign object representation"),
        ("Int", "does not have a foreign object representation"),
        ("Int32", "does not have a foreign object representation"),
        ("Plain", "does not have a foreign object representation"),
        (
            "Func () -> Unit",
            "does not have a foreign object representation",
        ),
        ("Type", "does not have a foreign object representation"),
    ];

    for (pointee, expected_message_fragment) in cases {
        let primary = format!(
            "import C\nstruct Plain {{}}\nfunc bad(value: C.Ptr<{pointee}>) -> Unit {{ return }}\n"
        );
        let error = semantic_error(
            check_target_program_result(&primary)
                .expect_err("ordinary Lace types must not acquire C object representation"),
        );
        let [diagnostic] = error.diagnostics() else {
            panic!("one inadmissible pointee should produce one focused diagnostic");
        };
        assert!(diagnostic.message().contains(expected_message_fragment));
    }

    let generic = semantic_error(
        check_target_program_result("import C\nfunc bad<T>(value: C.Ptr<T>) -> Unit { return }\n")
            .expect_err("an unconstrained rigid type has no foreign-object proof"),
    );
    let [diagnostic] = generic.diagnostics() else {
        panic!("one unproven rigid pointee should produce one focused diagnostic");
    };
    assert_eq!(
        diagnostic.message(),
        "foreign object representation for rigid type parameter `T` is unproven",
    );

    let alias_error = semantic_error(
        check_target_program_result(
            "import C\nstruct Plain {}\nalias PlainAlias = Plain\n\
             func bad(value: C.Ptr<PlainAlias>) -> Unit { return }\n",
        )
        .expect_err("aliases must not manufacture foreign-object evidence"),
    );
    let [diagnostic] = alias_error.diagnostics() else {
        panic!("one alias-normalized inadmissible pointee should produce one diagnostic");
    };
    assert_eq!(
        diagnostic.message(),
        "type `Plain` does not have a foreign object representation",
    );
}

#[test]
fn poisoned_pointees_do_not_add_an_admissibility_cascade() {
    let error = semantic_error(
        check_target_program_result(
            "import C\nfunc bad(value: C.Ptr<Missing>) -> Unit { return }\n",
        )
        .expect_err("the unknown pointee should fail type resolution"),
    );
    let [diagnostic] = error.diagnostics() else {
        panic!("the unknown pointee should own the only diagnostic");
    };
    assert_eq!(diagnostic.message(), "unknown type `Missing`");
}

#[test]
fn qualified_pointer_application_owns_constructor_and_arity_diagnostics() {
    let cases = [
        (
            "func bad(value: C.Ptr) -> Unit { return }",
            "type constructor `C.Ptr` requires one type argument",
        ),
        (
            "func bad(value: C.Ptr<>) -> Unit { return }",
            "type constructor `C.Ptr` requires exactly one type argument",
        ),
        (
            "func bad(value: C.Ptr<Missing, AlsoMissing>) -> Unit { return }",
            "type constructor `C.Ptr` requires exactly one type argument",
        ),
        (
            "func bad(value: C.Int<C.Size>) -> Unit { return }",
            "module member `C.Int` is not a type constructor",
        ),
        (
            "func bad(value: C.RawPtr<C.Int>) -> Unit { return }",
            "module member `C.RawPtr` is not a type constructor",
        ),
    ];

    for (declaration, expected_message) in cases {
        let source = format!("import C\n{declaration}\n");
        let error = semantic_error(
            check_target_program_result(&source)
                .expect_err("an invalid constructor use should be diagnosed"),
        );
        let [diagnostic] = error.diagnostics() else {
            panic!("one invalid application should produce one focused diagnostic");
        };
        assert_eq!(diagnostic.message(), expected_message);
    }
}

#[test]
fn qualified_pointer_lookup_preserves_import_and_shadow_precedence() {
    let cases = [
        (
            "func bad(value: C.Ptr<C.Int>) -> Unit { return }\n",
            "qualified type base `C` is not a visible module namespace",
        ),
        (
            "import C\nfunc bad<T: Type>(value: C.Missing<T>) -> Unit { return }\n",
            "module `C` has no direct member `Missing`",
        ),
        (
            "import C\nfunc bad<C: Type>(value: C.Ptr<C>) -> Unit { return }\n",
            "generic parameter `C` does not provide type members",
        ),
        (
            "import C\nstruct Holder {}\n\
             func bad(C: Holder) -> Unit {\n\
                 let value: C.Ptr<C.Int> = C\n\
                 return\n\
             }\n",
            "function parameter `C` does not provide type members",
        ),
        (
            "import C\nstruct Holder {}\n\
             func bad(input: Holder) -> Unit {\n\
                 let C = input\n\
                 let value: C.Ptr<C.Int> = input\n\
                 return\n\
             }\n",
            "local binding `C` does not denote a type",
        ),
        (
            "import C\nalias Bad = C.Int<C.Size>\n",
            "module member `C.Int` is not a type constructor",
        ),
    ];

    for (source, expected_message) in cases {
        let error = semantic_error(
            check_target_program_result(source)
                .expect_err("a missing, shadowed, or non-constructor path must fail"),
        );
        assert!(
            error
                .diagnostics()
                .iter()
                .any(|diagnostic| diagnostic.message() == expected_message),
            "expected `{expected_message}`, got {:?}",
            error.diagnostics(),
        );
    }
}

#[test]
fn public_foreign_object_proof_rejects_non_foreign_types_structurally() {
    let checked = check_target_program("import C\nstruct Plain {}\n");
    assert_eq!(
        checked
            .types()
            .classify_foreign_object_type(checked.types().unit()),
        Ok(ForeignObjectTypeClassification::NotRepresentable),
    );
    assert_eq!(
        checked
            .types()
            .classify_foreign_object_type(struct_type(&checked, "Plain")),
        Ok(ForeignObjectTypeClassification::NotRepresentable),
    );
    assert_eq!(
        checked
            .types()
            .classify_foreign_object_type(checked.types().error()),
        Ok(ForeignObjectTypeClassification::Poisoned),
    );

    let foreign_program = check_target_program(
        "import C\nfunc keep(value: C.Ptr<C.Int>) -> C.Ptr<C.Int> { return value }\n",
    );
    let foreign_pointer = function_named(&foreign_program, "keep").parameters()[0].checked_type();
    assert!(matches!(
        checked
            .types()
            .classify_foreign_object_type(foreign_pointer),
        Err(TypeStoreError::ForeignTypeID(_)),
    ));
}

fn assert_pointer_data(
    program: &CheckedProgram,
    pointer: lace_sema::CheckedTypeTerm,
    constructor: lace_sema::TargetPointerConstructorID,
    pointee: lace_sema::TypeID,
) {
    let Some(TypeData::TargetPointer(data)) = program.types().data(pointer.type_id()) else {
        panic!("the checked type should retain target-pointer data");
    };
    assert_eq!(data.constructor(), constructor);
    assert_eq!(data.pointee(), pointee);
    assert!(program.types().is_data_type(pointer));
}

#[test]
fn a_target_carrier_field_does_not_grant_its_generic_struct_a_foreign_abi() {
    let source = "import C\n\
                  struct Cell<Value> { let value: Value }\n\
                  foreign(\"C\", symbol: \"consume_cell\") unsafe func consumeCell(\
                      value: Cell<C.Int>\
                  ) -> Unit;\n";
    let failure = check_target_program_result(source)
        .expect_err("an ordinary generic struct remains outside the foreign-signature closure");
    let error = semantic_error(failure);
    let [diagnostic] = error.diagnostics() else {
        panic!("one inadmissible generic aggregate should produce one focused diagnostic")
    };

    assert_eq!(
        diagnostic.message(),
        "type `Cell<C.Int>` is not admissible in a foreign function signature",
    );
    assert_eq!(
        diagnostic.primary().message(),
        "use exact Unit or an authenticated C/POSIX object carrier",
    );
    let span = diagnostic.primary().span();
    assert_eq!(
        &source[span.start().offset()..span.end().offset()],
        "Cell<C.Int>",
    );
}

fn carrier_type(program: &CheckedProgram, carrier: TargetCarrier) -> lace_sema::CheckedTypeTerm {
    program
        .target_facilities()
        .carrier(carrier)
        .expect("the carrier should authenticate")
        .checked_type()
}

fn function_named<'program>(
    program: &'program CheckedProgram,
    name: &str,
) -> &'program HIRFunction {
    program
        .primary_module()
        .hir()
        .expect("the primary module should retain HIR")
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == name => Some(function),
            _ => None,
        })
        .unwrap_or_else(|| panic!("function `{name}` should exist"))
}

fn alias_type(program: &CheckedProgram, name: &str) -> lace_sema::TypeID {
    let declaration = unique_primary_declaration(program, name);
    let SemanticFact::AliasValue(value) = program
        .semantic_database()
        .record(SemanticQuery::AliasValue(declaration))
        .expect("the alias should retain its checked value")
        .fact()
    else {
        panic!("the alias query should retain an alias-value fact");
    };
    value
        .as_type_value()
        .expect("the alias should denote a type")
}

fn struct_type(program: &CheckedProgram, name: &str) -> lace_sema::CheckedTypeTerm {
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

fn unique_primary_declaration(program: &CheckedProgram, name: &str) -> lace_sema::DeclRef {
    let NameLookup::Unique(candidate) = program
        .declarations()
        .lookup_direct(program.module_scope(), name)
    else {
        panic!("`{name}` should resolve exactly in the primary module");
    };
    candidate.declaration()
}

fn check_target_program(primary_source: &str) -> CheckedProgram {
    check_target_program_result(primary_source)
        .expect("the complete C and POSIX target components should authenticate")
}

fn check_target_program_result(
    primary_source: &str,
) -> Result<CheckedProgram, SemanticProgramCheckError> {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let c = parse_plain_module(&mut sources, "compiler-c-source.lace", C_SOURCE)
        .expect("the complete C component should parse");
    let posix = parse_plain_module(&mut sources, "compiler-posix-source.lace", POSIX_SOURCE)
        .expect("the complete POSIX component should parse");
    let primary = parse_plain_module(&mut sources, "primary.lace", primary_source)
        .expect("the primary contract source should parse");
    let c_chunks = [ModuleSyntaxInput::new(11, c.module())];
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

fn semantic_error(failure: SemanticProgramCheckError) -> lace_sema::SemanticError {
    let SemanticProgramCheckError::Semantic(error) = failure else {
        panic!("the test fixture should have valid compiler integration structure");
    };
    error
}
