//! Adversarial contracts for Generic-LIR String publication.
//!
//! The CFG builder intentionally accepts typed draft instructions before the
//! whole-program seal. These tests exploit only that narrow construction seam,
//! then prove the Generic-LIR validator reauthenticates static payloads and
//! known bounds evidence before publishing them.

use super::*;
use crate::generic_cfg_builder::GenericLIRFunctionBuilder;
use crate::{LIRStaticUTF8Value, LIRStringBoundsEvidence};

const SOURCE: &str = "func known() -> Byte {\n\
                          return Core.utf8_code_unit(of: \"abc\", at: 2)\n\
                      }\n\
                      func dynamic(value: String, index: Int) -> Byte {\n\
                          return Core.utf8_code_unit(of: value, at: index)\n\
                      }\n";

#[test]
#[should_panic(expected = "a String literal retains an exact explicit byte count")]
fn generic_static_payload_and_explicit_count_cannot_disagree() {
    replace_known_body(
        &mut fixture(),
        LIRStaticUTF8Value {
            utf8_code_units: b"abc".to_vec().into_boxed_slice(),
            utf8_code_unit_count: 4,
        },
        2,
        LIRStringBoundsEvidence::KnownInBounds { index: 2 },
    );
}

#[test]
#[should_panic(expected = "known String evidence matches the evaluated index constant")]
fn generic_known_evidence_cannot_claim_a_different_index() {
    replace_known_body(
        &mut fixture(),
        LIRStaticUTF8Value::new(b"abc".to_vec().into_boxed_slice(), 3),
        2,
        LIRStringBoundsEvidence::KnownInBounds { index: 1 },
    );
}

#[test]
#[should_panic(expected = "known String evidence proves the exact index is in range")]
fn generic_matching_constant_and_evidence_must_still_be_in_range() {
    replace_known_body(
        &mut fixture(),
        LIRStaticUTF8Value::new(b"abc".to_vec().into_boxed_slice(), 3),
        3,
        LIRStringBoundsEvidence::KnownInBounds { index: 3 },
    );
}

#[test]
#[should_panic(expected = "known String bounds require a direct static String operand")]
fn generic_dynamic_operands_cannot_be_forged_into_known_evidence() {
    let mut program = fixture();
    let replacement = {
        let source = function_named(&program, "dynamic");
        let mut builder = GenericLIRFunctionBuilder::replacing_body(source);
        let entry = builder.create_block(Some("entry".to_owned()), source.source_span());
        builder.select_entry_block(entry).unwrap();
        let result = builder
            .append_instruction(
                entry,
                source.return_type(),
                None,
                GenericLIRInstructionKind::StringCodeUnit {
                    operand: source.parameters()[0].value(),
                    index: source.parameters()[1].value(),
                    bounds_evidence: LIRStringBoundsEvidence::KnownInBounds { index: 0 },
                },
            )
            .unwrap();
        builder
            .terminate_block(entry, None, GenericLIRTerminatorKind::Return(result))
            .unwrap();
        builder.seal_function().unwrap()
    };
    program.replace_test_function(replacement);
}

fn replace_known_body(
    program: &mut GenericLIRProgram,
    payload: LIRStaticUTF8Value,
    index_value: i128,
    bounds_evidence: LIRStringBoundsEvidence,
) {
    let replacement = {
        let source = function_named(program, "known");
        let (string_type, int_type) = source
            .blocks()
            .iter()
            .flat_map(GenericLIRBlock::instructions)
            .fold(
                (None, None),
                |(string_type, int_type), instruction| match instruction.kind() {
                    GenericLIRInstructionKind::StringLiteral(_) => {
                        (Some(instruction.result_type()), int_type)
                    }
                    GenericLIRInstructionKind::IntegerConstant(_) => {
                        (string_type, Some(instruction.result_type()))
                    }
                    _ => (string_type, int_type),
                },
            );
        let mut builder = GenericLIRFunctionBuilder::replacing_body(source);
        let entry = builder.create_block(Some("entry".to_owned()), source.source_span());
        builder.select_entry_block(entry).unwrap();
        let literal = builder
            .append_instruction(
                entry,
                string_type.expect("the honest function contains a String literal"),
                None,
                GenericLIRInstructionKind::StringLiteral(payload),
            )
            .unwrap();
        let index = builder
            .append_instruction(
                entry,
                int_type.expect("the honest function contains an Int index"),
                None,
                GenericLIRInstructionKind::IntegerConstant(index_value),
            )
            .unwrap();
        let result = builder
            .append_instruction(
                entry,
                source.return_type(),
                None,
                GenericLIRInstructionKind::StringCodeUnit {
                    operand: literal,
                    index,
                    bounds_evidence,
                },
            )
            .unwrap();
        builder
            .terminate_block(entry, None, GenericLIRTerminatorKind::Return(result))
            .unwrap();
        builder.seal_function().unwrap()
    };
    program.replace_test_function(replacement);
}

fn fixture() -> GenericLIRProgram {
    let source =
        crate::semantic_test_support::StandardCoreModule::parse("generic-string.lace", SOURCE);
    let checked = source
        .check()
        .expect("the source-derived String fixture should pass semantic checking");
    crate::lower_checked_program(&checked)
        .expect("the source-derived String fixture should lower to Generic LIR")
}

fn function_named<'program>(
    program: &'program GenericLIRProgram,
    name: &str,
) -> &'program GenericLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| {
            program
                .declaration(function.declaration())
                .and_then(|declaration| program.binding(declaration.binding()))
                .and_then(|binding| binding.name().text())
                == Some(name)
        })
        .unwrap_or_else(|| panic!("the fixture should contain `{name}`"))
}
