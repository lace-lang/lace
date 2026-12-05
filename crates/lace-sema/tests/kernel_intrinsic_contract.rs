//! Compatibility contracts for the semantic kernel-callable inventory.
//!
//! Exact intrinsic identity owns each hidden spelling and static role contract.
//! Trusted kernel source supplies the checked signature evidence and declaration
//! identity retained by each semantic program.
//!

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;
use lace_sema::{
    check_module, CheckedProgram, DeclContentKind, DeclOrigin, KernelIntrinsic,
    KernelIntrinsicDeclContent, KernelPrimitiveTypeRole, NameLookup,
};

#[test]
fn the_intrinsic_identity_owns_its_hidden_name_and_primitive_role_signature() {
    assert_eq!(
        KernelIntrinsic::ALL,
        &[
            KernelIntrinsic::WidenInt32ToInt,
            KernelIntrinsic::CheckedAddInt32,
            KernelIntrinsic::CheckedSubtractInt32,
            KernelIntrinsic::CheckedMultiplyInt32,
            KernelIntrinsic::CheckedDivideInt32,
            KernelIntrinsic::CheckedRemainderInt32,
            KernelIntrinsic::SignedLessThanInt32,
            KernelIntrinsic::CheckedAddInt,
            KernelIntrinsic::CheckedSubtractInt,
            KernelIntrinsic::SignedLessThanInt,
            KernelIntrinsic::Trap,
            KernelIntrinsic::CheckedMultiplyInt,
        ]
    );

    use KernelPrimitiveTypeRole::{Bool, Int, Int32, Unit};

    for (intrinsic, name, parameter_roles, result_role) in [
        (
            KernelIntrinsic::WidenInt32ToInt,
            "__lace_widen_int32_to_int",
            &[Int32][..],
            Int,
        ),
        (
            KernelIntrinsic::CheckedAddInt32,
            "__lace_checked_add_int32",
            &[Int32, Int32][..],
            Int32,
        ),
        (
            KernelIntrinsic::CheckedSubtractInt32,
            "__lace_checked_subtract_int32",
            &[Int32, Int32][..],
            Int32,
        ),
        (
            KernelIntrinsic::CheckedMultiplyInt32,
            "__lace_checked_multiply_int32",
            &[Int32, Int32][..],
            Int32,
        ),
        (
            KernelIntrinsic::CheckedDivideInt32,
            "__lace_checked_divide_int32",
            &[Int32, Int32][..],
            Int32,
        ),
        (
            KernelIntrinsic::CheckedRemainderInt32,
            "__lace_checked_remainder_int32",
            &[Int32, Int32][..],
            Int32,
        ),
        (
            KernelIntrinsic::SignedLessThanInt32,
            "__lace_signed_less_than_int32",
            &[Int32, Int32][..],
            Bool,
        ),
        (
            KernelIntrinsic::CheckedAddInt,
            "__lace_checked_add_int",
            &[Int, Int][..],
            Int,
        ),
        (
            KernelIntrinsic::CheckedSubtractInt,
            "__lace_checked_subtract_int",
            &[Int, Int][..],
            Int,
        ),
        (
            KernelIntrinsic::SignedLessThanInt,
            "__lace_signed_less_than_int",
            &[Int, Int][..],
            Bool,
        ),
        (KernelIntrinsic::Trap, "__lace_trap", &[][..], Unit),
        (
            KernelIntrinsic::CheckedMultiplyInt,
            "__lace_checked_multiply_int",
            &[Int, Int][..],
            Int,
        ),
    ] {
        let signature = intrinsic.signature();
        assert_eq!(intrinsic.declaration_name(), name);
        assert_eq!(signature.parameters().len(), parameter_roles.len());
        for (parameter, expected_role) in signature
            .parameters()
            .iter()
            .zip(parameter_roles.iter().copied())
        {
            assert_eq!(parameter.external_label(), None);
            assert_eq!(parameter.type_role(), expected_role);
        }
        assert_eq!(signature.return_type_role(), result_role);
    }
}

#[test]
fn checked_intrinsic_signatures_are_source_backed_under_each_program_owner() {
    let first = check("func first() -> Unit {}\n");
    let second = check("func second() -> Unit {}\n");
    for intrinsic in KernelIntrinsic::ALL {
        let first_signature = intrinsic_content(&first, *intrinsic).checked_signature();
        let second_signature = intrinsic_content(&second, *intrinsic).checked_signature();

        assert_eq!(
            first_signature.parameters().len(),
            intrinsic.signature().parameters().len()
        );
        assert_eq!(
            second_signature.parameters().len(),
            intrinsic.signature().parameters().len()
        );
        for (first_parameter, second_parameter) in first_signature
            .parameters()
            .iter()
            .zip(second_signature.parameters())
        {
            assert_eq!(
                first_parameter.external_label(),
                second_parameter.external_label()
            );
            assert_ne!(
                first_parameter.checked_type(),
                second_parameter.checked_type(),
                "source-derived parameter types must retain their semantic-program owner",
            );
        }
        assert_ne!(
            first_signature.return_type(),
            second_signature.return_type(),
            "source-derived result types must retain their semantic-program owner",
        );
    }
}

#[test]
fn checked_kernel_registries_publish_one_distinct_declaration_per_role() {
    let checked = check("func user() -> Unit {}\n");
    let declarations = checked.declarations();
    let mut registered_declarations = Vec::new();

    for role in KernelPrimitiveTypeRole::ALL {
        let registered = checked
            .kernel()
            .primitive_type_declarations()
            .declaration(*role);
        assert!(
            !registered_declarations.contains(&registered),
            "each primitive role must publish one distinct declaration"
        );
        registered_declarations.push(registered);
        let content = declarations
            .content(registered.content())
            .expect("the primitive registry should retain declaration content");
        let DeclContentKind::BuiltinType(primitive) = content.kind() else {
            panic!("a primitive registry entry must select built-in type content");
        };
        assert_eq!(primitive.role(), *role);
        assert!(matches!(
            declarations
                .binding(content.binding())
                .expect("the primitive content should retain its binding")
                .origin(),
            DeclOrigin::Kernel(_)
        ));
    }

    for intrinsic in KernelIntrinsic::ALL {
        let registered = checked
            .kernel()
            .intrinsic_declarations()
            .declaration(*intrinsic);
        let NameLookup::Unique(candidate) =
            declarations.lookup(declarations.prelude_scope(), intrinsic.declaration_name())
        else {
            panic!("the embedded-prelude scope should inherit `{intrinsic:?}`");
        };
        assert_eq!(candidate.declaration(), registered);
        assert!(
            !registered_declarations.contains(&registered),
            "each intrinsic role must publish one distinct declaration"
        );
        registered_declarations.push(registered);

        let content = declarations
            .content(registered.content())
            .expect("the kernel candidate should resolve its declaration content");
        let binding = declarations
            .binding(content.binding())
            .expect("the kernel declaration content should resolve its binding");
        let DeclContentKind::KernelIntrinsic(declaration) = content.kind() else {
            panic!("the hidden callable should retain kernel-intrinsic content");
        };

        assert!(matches!(binding.origin(), DeclOrigin::Kernel(_)));
        assert_eq!(binding.name().text(), Some(intrinsic.declaration_name()));
        assert_eq!(declaration.intrinsic(), *intrinsic);
        assert_eq!(
            declaration.checked_signature().parameters().len(),
            intrinsic.signature().parameters().len()
        );
        assert_eq!(
            declarations.lookup(declarations.module_scope(), intrinsic.declaration_name()),
            NameLookup::NotFound,
            "ordinary user source must not look up `{intrinsic:?}`",
        );
    }
    assert_eq!(
        registered_declarations.len(),
        KernelPrimitiveTypeRole::ALL.len() + KernelIntrinsic::ALL.len(),
        "the published kernel inventory should contain every authenticated primitive and callable role",
    );
}

#[test]
fn ordinary_user_source_cannot_name_any_kernel_intrinsic() {
    for intrinsic in KernelIntrinsic::ALL {
        let source = format!(
            "func escape(left: Int32, right: Int32) -> Int32 {{ return {}(left, right) }}\n",
            intrinsic.declaration_name()
        );
        let module = parse_module(&source);
        let error = check_module(module.kernel_input(), module.module())
            .expect_err("kernel declarations must not enter ordinary user lookup");
        assert_eq!(error.diagnostics().len(), 1, "{intrinsic:?}");
        assert_eq!(
            error.diagnostics()[0].message(),
            format!("unknown name `{}`", intrinsic.declaration_name()),
            "{intrinsic:?}",
        );
    }
}

fn check(text: &str) -> CheckedProgram {
    let module = parse_module(text);
    check_module(module.kernel_input(), module.module())
        .expect("the kernel contract fixture should check")
}

fn parse_module(text: &str) -> StandardKernelModule {
    StandardKernelModule::parse(file!(), text)
}

fn intrinsic_content(
    checked: &CheckedProgram,
    intrinsic: KernelIntrinsic,
) -> &KernelIntrinsicDeclContent {
    let declaration = checked
        .kernel()
        .intrinsic_declarations()
        .declaration(intrinsic);
    let content = checked
        .declarations()
        .content(declaration.content())
        .expect("the checked kernel registry must retain its declaration content");
    let DeclContentKind::KernelIntrinsic(intrinsic) = content.kind() else {
        panic!("the checked kernel registry must select intrinsic content");
    };

    intrinsic
}
