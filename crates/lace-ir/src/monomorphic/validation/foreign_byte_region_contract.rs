//! Adversarial contracts for sealed foreign-byte-region evidence.
//!
//! The backend accepts only a structurally sealed monomorphic program. These
//! tests mutate source-derived programs after sealing and require the final
//! validator to rediscover region provenance, linear bounds authorization, and
//! dedicated-call shape without trusting generic or specialization stages.

use super::super::*;

const SOURCE: &str = "import C\n\
foreign(\"C\", symbol: \"lace_inspect\")\n\
unsafe func inspect(from bytes: C.ReadOnlyByteRegion) -> C.Int;\n\
func twice(bytes: Array<4, Byte>, start: Int, count: Int) -> C.Int {\n\
    let _ = unsafe inspect(from: C.read_only_byte_region(\n\
        from: bytes, starting_at: start, count: count))\n\
    return unsafe inspect(from: C.read_only_byte_region(\n\
        from: bytes, starting_at: start, count: count))\n\
}\n\
func choose(first: Array<4, Byte>, second: Array<4, Byte>, start: Int, count: Int) -> C.Int {\n\
    return unsafe inspect(from: C.read_only_byte_region(\n\
        from: first, starting_at: start, count: count))\n\
}\n";

#[test]
#[should_panic(expected = "a region operand consumes its exact dominating bounds proof")]
fn a_sealed_check_cannot_be_retargeted_to_an_equal_typed_array() {
    let mut program = fixture();
    let choose = function_named_mut(&mut program, "choose");
    let second = choose.parameters[1].value;
    let check = choose
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.instructions)
        .find(|instruction| {
            matches!(
                instruction.kind,
                MonomorphicLIRInstructionKind::CheckForeignByteRegionBounds { .. }
            )
        })
        .expect("the region call retains one bounds check");
    let MonomorphicLIRInstructionKind::CheckForeignByteRegionBounds { source, .. } =
        &mut check.kind
    else {
        unreachable!("the search selected a region check")
    };
    *source = second;

    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "one region bounds check authorizes exactly one direct region operand")]
fn one_sealed_check_cannot_authorize_two_region_operands() {
    let mut program = fixture();
    let twice = function_named_mut(&mut program, "twice");
    let checks = twice
        .blocks
        .iter()
        .flat_map(|block| &block.instructions)
        .filter_map(|instruction| {
            matches!(
                instruction.kind,
                MonomorphicLIRInstructionKind::CheckForeignByteRegionBounds { .. }
            )
            .then_some(instruction.result)
        })
        .collect::<Vec<_>>();
    let [first_check, _second_check] = checks.as_slice() else {
        panic!("the two calls should retain two independent checks")
    };
    let second_call = twice
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.instructions)
        .filter_map(|instruction| match &mut instruction.kind {
            MonomorphicLIRInstructionKind::ForeignCall { arguments, .. } => Some(arguments),
            _ => None,
        })
        .nth(1)
        .expect("the fixture should retain two region-bearing calls");
    let [MonomorphicLIRForeignCallArgument::ByteRegion(second_region)] = second_call.as_mut_slice()
    else {
        panic!("the second call should contain one region")
    };
    second_region.bounds_check = *first_check;

    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "the dedicated ForeignCall form contains at least one region")]
fn sealed_dedicated_call_cannot_shed_its_only_region() {
    let mut program = fixture();
    let choose = function_named_mut(&mut program, "choose");
    let arguments = choose
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.instructions)
        .find_map(|instruction| match &mut instruction.kind {
            MonomorphicLIRInstructionKind::ForeignCall { arguments, .. } => Some(arguments),
            _ => None,
        })
        .expect("the fixture should retain one region-bearing call");
    arguments.clear();

    program.assert_structural_invariants();
}

fn function_named_mut<'program>(
    program: &'program mut MonomorphicLIRProgram,
    name: &str,
) -> &'program mut MonomorphicLIRFunction {
    program
        .functions
        .iter_mut()
        .find(|function| function.display_name == name)
        .unwrap_or_else(|| panic!("the fixture should contain `{name}`"))
}

fn fixture() -> MonomorphicLIRProgram {
    let fixture = crate::semantic_test_support::StandardCoreAndCModule::parse(
        "monomorphic-foreign-byte-region-validation.lace",
        SOURCE,
    );
    let checked = fixture
        .check()
        .expect("the authentic region fixture should pass semantic checking");
    let generic =
        crate::lower_checked_program(&checked).expect("the fixture should lower to generic LIR");
    crate::monomorphize_lir(&generic)
        .expect("the authentic region fixture should seal as monomorphic LIR")
}
