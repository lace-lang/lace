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
    assert_eq!(KernelIntrinsic::ALL, &[KernelIntrinsic::WidenInt32ToInt]);

    let intrinsic = KernelIntrinsic::WidenInt32ToInt;
    let signature = intrinsic.signature();
    assert_eq!(intrinsic.declaration_name(), "__lace_widen_int32_to_int");
    assert_eq!(signature.parameter_types(), &[BuiltinType::Int32]);
    assert_eq!(signature.return_type(), BuiltinType::Int);
}

#[test]
fn checked_intrinsic_signatures_are_instantiated_under_each_program_owner() {
    let first = check("func first() -> Unit {}\n");
    let second = check("func second() -> Unit {}\n");
    let descriptor = KernelIntrinsic::WidenInt32ToInt.signature();
    let first_signature = first
        .types()
        .instantiate_kernel_intrinsic_signature(descriptor);
    let second_signature = second
        .types()
        .instantiate_kernel_intrinsic_signature(descriptor);

    assert_eq!(first_signature.parameter_types(), &[first.types().int32()]);
    assert_eq!(first_signature.return_type(), first.types().int());
    assert_eq!(
        second_signature.parameter_types(),
        &[second.types().int32()]
    );
    assert_eq!(second_signature.return_type(), second.types().int());
    assert_ne!(
        first_signature.parameter_types(),
        second_signature.parameter_types(),
        "equal built-in descriptors must still produce owner-qualified checked terms",
    );
}

#[test]
fn kernel_declarations_derive_the_same_contract_and_remain_prelude_only() {
    let checked = check("func user() -> Unit {}\n");
    let declarations = checked.declarations();
    let intrinsic = KernelIntrinsic::WidenInt32ToInt;
    let NameLookup::Unique(candidate) =
        declarations.lookup(declarations.prelude_scope(), intrinsic.declaration_name())
    else {
        panic!("the embedded-prelude scope should inherit the hidden intrinsic");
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

    assert_eq!(binding.origin(), DeclOrigin::Kernel);
    assert_eq!(binding.name().text(), Some(intrinsic.declaration_name()));
    assert_eq!(declaration.intrinsic(), intrinsic);
    assert_eq!(
        checked_signature.parameter_types(),
        &[checked.types().int32()]
    );
    assert_eq!(checked_signature.return_type(), checked.types().int());
    assert_eq!(
        declarations.lookup(declarations.module_scope(), intrinsic.declaration_name()),
        NameLookup::NotFound,
        "ordinary user source must not look up hidden kernel callables",
    );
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
