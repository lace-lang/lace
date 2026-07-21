//! Public contracts for classifying implicit type convertibility without inference.
//!
//! Convertibility preserves the evidence that established it. Identity and true
//! subtyping therefore remain distinguishable even though both satisfy the
//! relation, while unrelated and poisoned terms produce no fabricated witness.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_sema::KernelSyntaxInput;

use lace_literate::TokenRange;
use lace_sema::{
    check_module, CheckedProgram, TypeConvertibilityClassification, TypeConvertibilityWitness,
    TypeStoreError, UniverseLevel,
};
use lace_source::{BytePosition, SourceManager};

#[test]
fn identity_convertibility_preserves_identical_endpoints() {
    let checked = check("func main() -> Int32 { return 0 }\n");
    let int32 = checked.types().int32();

    let TypeConvertibilityClassification::Convertible(witness) = checked
        .types()
        .classify_type_convertibility(int32, int32)
        .expect("both endpoints belong to this checked program")
    else {
        panic!("a non-poisoned type should be convertible to itself");
    };
    let TypeConvertibilityWitness::Identity(identity) = &witness else {
        panic!("self-convertibility should preserve identity evidence");
    };

    assert_eq!(identity.type_term(), int32);
    assert_eq!(witness.source_type(), int32);
    assert_eq!(witness.destination_type(), int32);
}

#[test]
fn true_subtyping_satisfies_convertibility_in_only_its_valid_direction() {
    let checked = check("func main() -> Int32 { return 0 }\n");
    let type_classifier = checked.types().type_classifier();
    let universe_one = checked.types().universe(UniverseLevel::new(1));

    let TypeConvertibilityClassification::Convertible(witness) = checked
        .types()
        .classify_type_convertibility(type_classifier, universe_one)
        .expect("both endpoints belong to this checked program")
    else {
        panic!("Type should be implicitly convertible to Universe(1)");
    };
    let TypeConvertibilityWitness::TrueSubtype(true_subtype) = &witness else {
        panic!("Type-to-Universe(1) convertibility should retain true-subtype evidence");
    };

    assert_eq!(true_subtype.subtype(), type_classifier);
    assert_eq!(true_subtype.supertype(), universe_one);
    assert_eq!(witness.source_type(), type_classifier);
    assert_eq!(witness.destination_type(), universe_one);
    assert_eq!(
        checked
            .types()
            .classify_type_convertibility(universe_one, type_classifier)
            .expect("both endpoints belong to this checked program"),
        TypeConvertibilityClassification::Unrelated,
        "convertibility should not invent the reverse of a true-subtype relation"
    );
}

#[test]
fn poison_on_either_side_suppresses_convertibility_evidence() {
    let checked = check("func main() -> Int32 { return 0 }\n");
    let poison = checked.types().error();
    let int32 = checked.types().int32();

    for (source_type, destination_type) in [(poison, int32), (int32, poison)] {
        assert_eq!(
            checked
                .types()
                .classify_type_convertibility(source_type, destination_type)
                .expect("both endpoints belong to this checked program"),
            TypeConvertibilityClassification::Poisoned
        );
    }
}

#[test]
fn convertibility_rejects_type_terms_owned_by_another_checked_program() {
    let first = check("func first() -> Int32 { return 0 }\n");
    let second = check("func second() -> Int32 { return 0 }\n");
    let first_int32 = first.types().int32();
    let second_int32 = second.types().int32();

    for (source_type, destination_type) in
        [(second_int32, first_int32), (first_int32, second_int32)]
    {
        let error = first
            .types()
            .classify_type_convertibility(source_type, destination_type)
            .expect_err("both convertibility endpoints must belong to the classifying store");
        let TypeStoreError::ForeignTypeID(foreign) = error else {
            panic!("a foreign convertibility endpoint should remain an ownership error");
        };

        assert_eq!(foreign.type_id(), second_int32.type_id());
    }
}

fn check(text: &str) -> CheckedProgram {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let source_id = sources.add_source("type-convertibility-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed_code_block =
        lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed_code_block);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed_code_block.tokens().len()));
    let module = lace_syntax::parse_module_chunk(&lexed_code_block, module_chunk)
        .expect("test source should parse as a module");

    check_module(KernelSyntaxInput::new(kernel.module()), &module)
        .expect("the contract fixture should check")
}
