//! Public contracts for source-backed compiler-kernel callable declarations.
//!
//! A kernel callable is an ordinary declaration-graph identity whose authority
//! comes from the trusted kernel input and an exact [`KernelIntrinsic`] role.
//! Its written signature is checked through the source-backed primitive names
//! before the complete callable registry is published. The intrinsic identity,
//! rather than a source spelling, remains the lowering authority.

use lace_frontend_test_support::parse_plain_module;
use lace_sema::{
    check_module, BuiltinType, CheckedProgram, DeclContentKind, DeclOrigin, IndexedSyntaxKind,
    KernelIntrinsic, KernelPrimitiveTypeRole, KernelSyntaxInput, NameLookup,
};
use lace_source::SourceManager;

const COMPLETE_KERNEL: &str = concat!(
    "kernel(type_type) type Type;\n",
    "kernel(unit_type) type Unit;\n",
    "kernel(bool_type) type Bool;\n",
    "kernel(int_type) type Int;\n",
    "kernel(int32_type) type Int32;\n",
    "kernel(tuple_type) type Tuple;\n",
    "kernel(widen_int32_to_int) func __lace_widen_int32_to_int(value: Int32) -> Int;\n",
    "kernel(checked_add_int32) func __lace_checked_add_int32(left: Int32, right: Int32) -> Int32;\n",
    "kernel(checked_subtract_int32) func __lace_checked_subtract_int32(left: Int32, right: Int32) -> Int32;\n",
    "kernel(checked_multiply_int32) func __lace_checked_multiply_int32(left: Int32, right: Int32) -> Int32;\n",
    "kernel(checked_divide_int32) func __lace_checked_divide_int32(left: Int32, right: Int32) -> Int32;\n",
    "kernel(checked_remainder_int32) func __lace_checked_remainder_int32(left: Int32, right: Int32) -> Int32;\n",
    "kernel(signed_less_than_int32) func __lace_signed_less_than_int32(left: Int32, right: Int32) -> Bool;\n",
    "kernel(checked_add_int) func __lace_checked_add_int(left: Int, right: Int) -> Int;\n",
    "kernel(checked_subtract_int) func __lace_checked_subtract_int(left: Int, right: Int) -> Int;\n",
    "kernel(signed_less_than_int) func __lace_signed_less_than_int(left: Int, right: Int) -> Bool;\n",
    "kernel(trap) func __lace_trap() -> Unit;\n",
    "kernel(checked_multiply_int) func __lace_checked_multiply_int(left: Int, right: Int) -> Int;\n",
);

#[test]
fn checked_kernel_publishes_complete_source_backed_intrinsic_declarations() {
    let (checked, kernel_source_id) = check(COMPLETE_KERNEL, "func user() -> Unit {}\n");
    let declarations = checked.declarations();

    for contract in intrinsic_contracts() {
        let declaration = checked
            .kernel()
            .intrinsic_declarations()
            .declaration(contract.intrinsic);
        let NameLookup::Unique(looked_up) =
            declarations.lookup_direct(declarations.kernel_scope(), contract.declaration_name)
        else {
            panic!(
                "kernel intrinsic {:?} should have one direct declaration",
                contract.intrinsic
            );
        };
        assert_eq!(declaration, looked_up.declaration());

        let content = declarations
            .content(declaration.content())
            .expect("the intrinsic registry must retain same-program content");
        let binding = declarations
            .binding(content.binding())
            .expect("intrinsic content must retain its logical binding");
        let DeclOrigin::Kernel(syntax_id) = binding.origin() else {
            panic!("a source-backed intrinsic must retain exact kernel syntax provenance");
        };
        let syntax = declarations
            .syntax(syntax_id)
            .expect("kernel provenance must resolve to indexed syntax");
        assert_eq!(syntax.kind(), IndexedSyntaxKind::KernelFunctionDeclaration);

        let declaration_start = COMPLETE_KERNEL
            .find(contract.written_declaration)
            .expect("the complete fixture should contain every exact declaration");
        let declaration_span = syntax.origin().span();
        assert_eq!(declaration_span.source_id(), kernel_source_id);
        assert_eq!(declaration_span.start().offset(), declaration_start);
        assert_eq!(
            declaration_span.end().offset(),
            declaration_start + contract.written_declaration.len()
        );
        assert_eq!(
            declarations.declaration_span_for_binding(content.binding()),
            Some(declaration_span)
        );

        let name_span = binding
            .name()
            .written_span()
            .expect("a source-backed callable must retain its written name");
        let name_start = declaration_start
            + contract
                .written_declaration
                .find(contract.declaration_name)
                .expect("the declaration text should contain its exact name");
        assert_eq!(name_span.source_id(), kernel_source_id);
        assert_eq!(name_span.start().offset(), name_start);
        assert_eq!(
            name_span.end().offset(),
            name_start + contract.declaration_name.len()
        );

        let DeclContentKind::KernelIntrinsic(intrinsic) = content.kind() else {
            panic!("a callable role must retain kernel-intrinsic content");
        };
        assert_eq!(intrinsic.intrinsic(), contract.intrinsic);
        assert_checked_signature(&checked, intrinsic, &contract);
    }
}

#[test]
fn intrinsic_identity_owns_labels_and_primitive_roles_in_declaration_order() {
    for contract in intrinsic_contracts() {
        assert_eq!(
            contract.intrinsic.declaration_name(),
            contract.declaration_name
        );
        let signature = contract.intrinsic.signature();
        assert_eq!(signature.parameters().len(), contract.parameter_roles.len());
        for (actual, expected_role) in signature
            .parameters()
            .iter()
            .zip(contract.parameter_roles.iter().copied())
        {
            assert_eq!(actual.external_label(), None);
            assert_eq!(actual.type_role(), expected_role);
        }
        assert_eq!(signature.return_type_role(), contract.return_role);
    }
}

#[test]
fn intrinsic_callables_are_inherited_by_prelude_but_hidden_from_user_lookup() {
    let (checked, _) = check(COMPLETE_KERNEL, "func user() -> Unit {}\n");
    let declarations = checked.declarations();

    for contract in intrinsic_contracts() {
        let expected = checked
            .kernel()
            .intrinsic_declarations()
            .declaration(contract.intrinsic);
        let NameLookup::Unique(prelude_candidate) =
            declarations.lookup(declarations.prelude_scope(), contract.declaration_name)
        else {
            panic!("prelude lookup should inherit {:?}", contract.intrinsic);
        };
        assert_eq!(prelude_candidate.declaration(), expected);
        assert_eq!(
            declarations.lookup(declarations.module_scope(), contract.declaration_name),
            NameLookup::NotFound,
            "ordinary user lookup must hide {:?}",
            contract.intrinsic,
        );
    }
}

#[test]
fn a_same_spelled_user_function_remains_an_ordinary_declaration() {
    let user_source =
        "func __lace_checked_add_int32(left: Int32, right: Int32) -> Int32 { return left }\n";
    let (checked, _) = check(COMPLETE_KERNEL, user_source);
    let declarations = checked.declarations();
    let NameLookup::Unique(candidate) =
        declarations.lookup_direct(declarations.module_scope(), "__lace_checked_add_int32")
    else {
        panic!("the ordinary user declaration should have one module-local identity");
    };
    let ordinary = candidate.declaration();
    let content = declarations
        .content(ordinary.content())
        .expect("the user declaration should retain same-program content");
    assert!(matches!(content.kind(), DeclContentKind::Function(_)));
    let binding = declarations
        .binding_for_reference(ordinary)
        .expect("the user declaration should retain its source binding");
    let DeclOrigin::Source(syntax_id) = binding.origin() else {
        panic!("a same-spelled user function must retain ordinary source provenance");
    };
    assert_eq!(
        declarations
            .syntax(syntax_id)
            .expect("ordinary provenance should resolve")
            .origin()
            .span()
            .source_id(),
        checked.primary_module().source_chunks()[0]
            .span()
            .source_id()
    );
    assert_ne!(
        ordinary,
        checked
            .kernel()
            .intrinsic_declarations()
            .declaration(KernelIntrinsic::CheckedAddInt32),
        "a matching spelling must not grant intrinsic authority",
    );
}

#[test]
fn internal_parameter_names_are_alpha_renamable_without_changing_the_contract() {
    let renamed = COMPLETE_KERNEL
        .replace("value: Int32", "source: (Int32)")
        .replace("left: Int32, right: Int32", "x: (Int32), y: (Int32)");
    let (checked, _) = check(&renamed, "");

    for contract in intrinsic_contracts() {
        let declaration = checked
            .kernel()
            .intrinsic_declarations()
            .declaration(contract.intrinsic);
        let content = checked
            .declarations()
            .content(declaration.content())
            .expect("the renamed declaration should remain indexed");
        let DeclContentKind::KernelIntrinsic(intrinsic) = content.kind() else {
            panic!("alpha-renaming must not change intrinsic content");
        };
        assert_checked_signature(&checked, intrinsic, &contract);
    }
}

fn assert_checked_signature(
    checked: &CheckedProgram,
    intrinsic: &lace_sema::KernelIntrinsicDeclContent,
    contract: &IntrinsicContract,
) {
    let signature = intrinsic.checked_signature();
    assert_eq!(signature.parameters().len(), contract.parameter_roles.len());
    for (actual, expected_role) in signature
        .parameters()
        .iter()
        .zip(contract.parameter_roles.iter().copied())
    {
        assert_eq!(actual.external_label(), None);
        assert_eq!(
            actual.checked_type(),
            checked_type(checked, expected_role.builtin_type())
        );
    }
    assert_eq!(
        signature.return_type(),
        checked_type(checked, contract.return_role.builtin_type())
    );
}

fn check(kernel_source: &str, user_source: &str) -> (CheckedProgram, lace_source::SourceID) {
    let mut sources = SourceManager::new();
    let kernel = parse_plain_module(&mut sources, "<test-kernel>", kernel_source)
        .expect("the callable kernel fixture should parse");
    let kernel_source_id = kernel.source_id();
    let user = parse_plain_module(&mut sources, "kernel-callable-user.lace", user_source)
        .expect("the user fixture should parse in the kernel source manager");
    let checked = check_module(KernelSyntaxInput::new(kernel.module()), user.module())
        .expect("the complete source-backed callable kernel should check");

    (checked, kernel_source_id)
}

fn checked_type(checked: &CheckedProgram, builtin: BuiltinType) -> lace_sema::CheckedTypeTerm {
    match builtin {
        BuiltinType::Type => checked.types().type_classifier(),
        BuiltinType::Protocol => checked.types().protocol_classifier(),
        BuiltinType::Unit => checked.types().unit(),
        BuiltinType::Bool => checked.types().bool_type(),
        BuiltinType::Int => checked.types().int(),
        BuiltinType::Int32 => checked.types().int32(),
    }
}

struct IntrinsicContract {
    intrinsic: KernelIntrinsic,
    declaration_name: &'static str,
    parameter_roles: &'static [KernelPrimitiveTypeRole],
    return_role: KernelPrimitiveTypeRole,
    written_declaration: &'static str,
}

fn intrinsic_contracts() -> [IntrinsicContract; 12] {
    use KernelPrimitiveTypeRole::{Bool, Int, Int32, Unit};

    [
        IntrinsicContract {
            intrinsic: KernelIntrinsic::WidenInt32ToInt,
            declaration_name: "__lace_widen_int32_to_int",
            parameter_roles: &[Int32],
            return_role: Int,
            written_declaration: "kernel(widen_int32_to_int) func __lace_widen_int32_to_int(value: Int32) -> Int;",
        },
        IntrinsicContract {
            intrinsic: KernelIntrinsic::CheckedAddInt32,
            declaration_name: "__lace_checked_add_int32",
            parameter_roles: &[Int32, Int32],
            return_role: Int32,
            written_declaration: "kernel(checked_add_int32) func __lace_checked_add_int32(left: Int32, right: Int32) -> Int32;",
        },
        IntrinsicContract {
            intrinsic: KernelIntrinsic::CheckedSubtractInt32,
            declaration_name: "__lace_checked_subtract_int32",
            parameter_roles: &[Int32, Int32],
            return_role: Int32,
            written_declaration: "kernel(checked_subtract_int32) func __lace_checked_subtract_int32(left: Int32, right: Int32) -> Int32;",
        },
        IntrinsicContract {
            intrinsic: KernelIntrinsic::CheckedMultiplyInt32,
            declaration_name: "__lace_checked_multiply_int32",
            parameter_roles: &[Int32, Int32],
            return_role: Int32,
            written_declaration: "kernel(checked_multiply_int32) func __lace_checked_multiply_int32(left: Int32, right: Int32) -> Int32;",
        },
        IntrinsicContract {
            intrinsic: KernelIntrinsic::CheckedDivideInt32,
            declaration_name: "__lace_checked_divide_int32",
            parameter_roles: &[Int32, Int32],
            return_role: Int32,
            written_declaration: "kernel(checked_divide_int32) func __lace_checked_divide_int32(left: Int32, right: Int32) -> Int32;",
        },
        IntrinsicContract {
            intrinsic: KernelIntrinsic::CheckedRemainderInt32,
            declaration_name: "__lace_checked_remainder_int32",
            parameter_roles: &[Int32, Int32],
            return_role: Int32,
            written_declaration: "kernel(checked_remainder_int32) func __lace_checked_remainder_int32(left: Int32, right: Int32) -> Int32;",
        },
        IntrinsicContract {
            intrinsic: KernelIntrinsic::SignedLessThanInt32,
            declaration_name: "__lace_signed_less_than_int32",
            parameter_roles: &[Int32, Int32],
            return_role: Bool,
            written_declaration: "kernel(signed_less_than_int32) func __lace_signed_less_than_int32(left: Int32, right: Int32) -> Bool;",
        },
        IntrinsicContract {
            intrinsic: KernelIntrinsic::CheckedAddInt,
            declaration_name: "__lace_checked_add_int",
            parameter_roles: &[Int, Int],
            return_role: Int,
            written_declaration: "kernel(checked_add_int) func __lace_checked_add_int(left: Int, right: Int) -> Int;",
        },
        IntrinsicContract {
            intrinsic: KernelIntrinsic::CheckedSubtractInt,
            declaration_name: "__lace_checked_subtract_int",
            parameter_roles: &[Int, Int],
            return_role: Int,
            written_declaration: "kernel(checked_subtract_int) func __lace_checked_subtract_int(left: Int, right: Int) -> Int;",
        },
        IntrinsicContract {
            intrinsic: KernelIntrinsic::SignedLessThanInt,
            declaration_name: "__lace_signed_less_than_int",
            parameter_roles: &[Int, Int],
            return_role: Bool,
            written_declaration: "kernel(signed_less_than_int) func __lace_signed_less_than_int(left: Int, right: Int) -> Bool;",
        },
        IntrinsicContract {
            intrinsic: KernelIntrinsic::Trap,
            declaration_name: "__lace_trap",
            parameter_roles: &[],
            return_role: Unit,
            written_declaration: "kernel(trap) func __lace_trap() -> Unit;",
        },
        IntrinsicContract {
            intrinsic: KernelIntrinsic::CheckedMultiplyInt,
            declaration_name: "__lace_checked_multiply_int",
            parameter_roles: &[Int, Int],
            return_role: Int,
            written_declaration: "kernel(checked_multiply_int) func __lace_checked_multiply_int(left: Int, right: Int) -> Int;",
        },
    ]
}
