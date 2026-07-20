//! Public contracts for the provisional semantic kernel-callable inventory.
//!
//! Exact intrinsic identity, rather than declaration-construction arguments,
//! owns each hidden spelling and callable signature. The signature descriptor
//! is program-independent, while checked terms are instantiated inside each
//! checked program so semantic owners never leak across compilation requests.
//!

use lace_literate::TokenRange;
use lace_sema::{
    check_module, BuiltinType, CheckedProgram, DeclContentKind, DeclOrigin, KernelIntrinsic,
    NameLookup,
};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn the_intrinsic_identity_owns_its_hidden_name_and_builtin_signature() {
    assert_eq!(
        KernelIntrinsic::ALL,
        &[
            KernelIntrinsic::WidenInt32ToInt,
            KernelIntrinsic::CheckedAddInt32,
            KernelIntrinsic::CheckedSubtractInt32,
            KernelIntrinsic::CheckedMultiplyInt32,
            KernelIntrinsic::SignedLessThanInt32,
        ]
    );

    for (intrinsic, name, parameters, result) in [
        (
            KernelIntrinsic::WidenInt32ToInt,
            "__lace_widen_int32_to_int",
            &[BuiltinType::Int32][..],
            BuiltinType::Int,
        ),
        (
            KernelIntrinsic::CheckedAddInt32,
            "__lace_checked_add_int32",
            &[BuiltinType::Int32, BuiltinType::Int32][..],
            BuiltinType::Int32,
        ),
        (
            KernelIntrinsic::CheckedSubtractInt32,
            "__lace_checked_subtract_int32",
            &[BuiltinType::Int32, BuiltinType::Int32][..],
            BuiltinType::Int32,
        ),
        (
            KernelIntrinsic::CheckedMultiplyInt32,
            "__lace_checked_multiply_int32",
            &[BuiltinType::Int32, BuiltinType::Int32][..],
            BuiltinType::Int32,
        ),
        (
            KernelIntrinsic::SignedLessThanInt32,
            "__lace_signed_less_than_int32",
            &[BuiltinType::Int32, BuiltinType::Int32][..],
            BuiltinType::Bool,
        ),
    ] {
        let signature = intrinsic.signature();
        assert_eq!(intrinsic.declaration_name(), name);
        assert_eq!(signature.parameter_types(), parameters);
        assert_eq!(signature.return_type(), result);
    }
}

#[test]
fn checked_intrinsic_signatures_are_instantiated_under_each_program_owner() {
    let first = check("func first() -> Unit {}\n");
    let second = check("func second() -> Unit {}\n");
    for intrinsic in KernelIntrinsic::ALL {
        let first_signature = first
            .types()
            .instantiate_kernel_intrinsic_signature(intrinsic.signature());
        let second_signature = second
            .types()
            .instantiate_kernel_intrinsic_signature(intrinsic.signature());

        assert_eq!(
            first_signature.parameter_types().len(),
            intrinsic.signature().parameter_types().len()
        );
        assert_eq!(
            second_signature.parameter_types().len(),
            intrinsic.signature().parameter_types().len()
        );
        assert_ne!(
            first_signature.parameter_types(),
            second_signature.parameter_types(),
            "equal built-in descriptors must still produce owner-qualified checked terms",
        );
        assert_ne!(
            first_signature.return_type(),
            second_signature.return_type(),
            "equal result descriptors must still produce owner-qualified checked terms",
        );
    }
}

#[test]
fn kernel_declarations_derive_the_same_contract_and_remain_prelude_only() {
    let checked = check("func user() -> Unit {}\n");
    let declarations = checked.declarations();
    for intrinsic in KernelIntrinsic::ALL {
        let NameLookup::Unique(candidate) =
            declarations.lookup(declarations.prelude_scope(), intrinsic.declaration_name())
        else {
            panic!("the embedded-prelude scope should inherit `{intrinsic:?}`");
        };
        let content = declarations
            .content(candidate.declaration().content())
            .expect("the kernel candidate should resolve its declaration content");
        let binding = declarations
            .binding(content.binding())
            .expect("the kernel declaration content should resolve its binding");
        let DeclContentKind::KernelIntrinsic(declaration) = content.kind() else {
            panic!("the hidden callable should retain kernel-intrinsic content");
        };
        let checked_signature = declaration.checked_signature(checked.types());
        let expected = checked
            .types()
            .instantiate_kernel_intrinsic_signature(intrinsic.signature());

        assert_eq!(binding.origin(), DeclOrigin::Kernel);
        assert_eq!(binding.name().text(), Some(intrinsic.declaration_name()));
        assert_eq!(declaration.intrinsic(), *intrinsic);
        assert_eq!(checked_signature, expected);
        assert_eq!(
            declarations.lookup(declarations.module_scope(), intrinsic.declaration_name()),
            NameLookup::NotFound,
            "ordinary user source must not look up `{intrinsic:?}`",
        );
    }
}

#[test]
fn ordinary_user_source_cannot_name_any_kernel_intrinsic() {
    for intrinsic in KernelIntrinsic::ALL {
        let source = format!(
            "func escape(left: Int32, right: Int32) -> Int32 {{ return {}(left, right) }}\n",
            intrinsic.declaration_name()
        );
        let error = check_module(&parse_module(&source))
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
    check_module(&parse_module(text)).expect("the kernel contract fixture should check")
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("kernel-intrinsic-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("test source should parse")
}
