//! Adversarial contracts for generic foreign-byte-region evidence.
//!
//! Each fixture first crosses authentic Core/C semantic checking and ordinary
//! lowering. A test then corrupts exactly one fact in the resulting function.
//! The generic publication validator must reject that graph before
//! specialization can turn an invalid capability relationship into native
//! address arithmetic.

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
}\n\
func retain_literal_start<N: Int>(bytes: Array<N, Byte>, count: Int) -> C.Int {\n\
    return unsafe inspect(from: C.read_only_byte_region(\n\
        from: bytes, starting_at: 5, count: count))\n\
}\n\
func retain_dynamic_start<N: Int>(bytes: Array<N, Byte>, start: Int) -> C.Int {\n\
    return unsafe inspect(from: C.read_only_byte_region(\n\
        from: bytes, starting_at: start, count: 0))\n\
}\n\
func runtime_literal_start(bytes: Array<4, Byte>, count: Int) -> C.Int {\n\
    return unsafe inspect(from: C.read_only_byte_region(\n\
        from: bytes, starting_at: 0, count: count))\n\
}\n\
func runtime_literal_count(bytes: Array<4, Byte>, start: Int) -> C.Int {\n\
    return unsafe inspect(from: C.read_only_byte_region(\n\
        from: bytes, starting_at: start, count: 0))\n\
}\n\
func string_runtime(text: String, count: Int) -> C.Int {\n\
    return unsafe inspect(from: C.read_only_byte_region(\n\
        from: text, starting_at: 0, count: count))\n\
}\n";

#[test]
#[should_panic(expected = "a region operand consumes its exact dominating bounds proof")]
fn a_region_check_cannot_be_retargeted_to_an_equal_typed_array() {
    let mut program = fixture();
    let mut choose = function_named(&program, "choose").clone();
    let second = choose.parameters()[1].value();
    let check = choose
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.instructions)
        .find(|instruction| {
            matches!(
                instruction.kind,
                GenericLIRInstructionKind::CheckForeignByteRegionBounds { .. }
            )
        })
        .expect("the region call retains one bounds check");
    let GenericLIRInstructionKind::CheckForeignByteRegionBounds { source, .. } = &mut check.kind
    else {
        unreachable!("the search selected a region check")
    };
    let GenericLIRForeignByteRegionSource::ReadOnlyArray { value, .. } = source else {
        panic!("the fixture uses a read-only Array source")
    };
    *value = second;

    program.replace_test_function(choose);
}

#[test]
#[should_panic(expected = "a String region source retains authenticated Core.String")]
fn an_array_source_cannot_be_reclassified_as_a_string_region() {
    let mut program = fixture();
    let mut choose = function_named(&program, "choose").clone();
    let check = choose
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.instructions)
        .find(|instruction| {
            matches!(
                instruction.kind,
                GenericLIRInstructionKind::CheckForeignByteRegionBounds { .. }
            )
        })
        .expect("the region call retains one bounds check");
    let GenericLIRInstructionKind::CheckForeignByteRegionBounds { source, .. } = &mut check.kind
    else {
        unreachable!("the search selected a region check")
    };
    *source = GenericLIRForeignByteRegionSource::ReadOnlyString {
        string_type: source.source_type(),
        value: source.value(),
    };

    program.replace_test_function(choose);
}

#[test]
#[should_panic(expected = "one region bounds check authorizes exactly one direct region operand")]
fn one_bounds_check_cannot_authorize_two_region_operands() {
    let mut program = fixture();
    let mut twice = function_named(&program, "twice").clone();
    let checks = twice
        .blocks
        .iter()
        .flat_map(|block| &block.instructions)
        .filter_map(|instruction| {
            matches!(
                instruction.kind,
                GenericLIRInstructionKind::CheckForeignByteRegionBounds { .. }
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
            GenericLIRInstructionKind::ForeignCall { arguments, .. } => Some(arguments),
            _ => None,
        })
        .nth(1)
        .expect("the fixture should retain two region-bearing calls");
    let [GenericLIRForeignCallArgument::ByteRegion(second_region)] = second_call.as_mut_slice()
    else {
        panic!("the second call should contain one region")
    };
    second_region.bounds_check = *first_check;

    program.replace_test_function(twice);
}

#[test]
#[should_panic(expected = "the dedicated ForeignCall form contains at least one byte region")]
fn dedicated_foreign_call_cannot_shed_its_only_region() {
    let mut program = fixture();
    let mut choose = function_named(&program, "choose").clone();
    let arguments = choose
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.instructions)
        .find_map(|instruction| match &mut instruction.kind {
            GenericLIRInstructionKind::ForeignCall { arguments, .. } => Some(arguments),
            _ => None,
        })
        .expect("the fixture should retain one region-bearing call");
    arguments.clear();

    program.replace_test_function(choose);
}

#[test]
#[should_panic(expected = "deferred region evidence exactly retains each literal operand")]
fn deferred_evidence_cannot_drop_a_known_literal_bound() {
    let mut program = fixture();
    let mut function = function_named(&program, "retain_literal_start").clone();
    let evidence = deferred_evidence(&mut function);
    let GenericLIRForeignByteRegionBoundsEvidence::DeferredToSpecialization { start, count } =
        evidence
    else {
        panic!("the generic Array count should retain deferred evidence")
    };
    assert_eq!((*start, *count), (Some(5), None));
    *start = None;

    program.replace_test_function(function);
}

#[test]
#[should_panic(expected = "deferred region evidence exactly retains each literal operand")]
fn deferred_evidence_cannot_invent_a_literal_for_a_dynamic_bound() {
    let mut program = fixture();
    let mut function = function_named(&program, "retain_dynamic_start").clone();
    let evidence = deferred_evidence(&mut function);
    let GenericLIRForeignByteRegionBoundsEvidence::DeferredToSpecialization { start, count } =
        evidence
    else {
        panic!("the generic Array count should retain deferred evidence")
    };
    assert_eq!((*start, *count), (None, Some(0)));
    *start = Some(0);

    program.replace_test_function(function);
}

#[test]
#[should_panic(expected = "deferred region evidence retains only nonnegative literal bounds")]
fn deferred_evidence_cannot_retain_a_forged_negative_literal() {
    let mut program = fixture();
    let mut function = function_named(&program, "retain_literal_start").clone();
    let start_value = function
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.instructions)
        .find_map(|instruction| match &mut instruction.kind {
            GenericLIRInstructionKind::CheckForeignByteRegionBounds {
                start,
                bounds_evidence:
                    GenericLIRForeignByteRegionBoundsEvidence::DeferredToSpecialization {
                        start: retained_start,
                        ..
                    },
                ..
            } => {
                *retained_start = Some(-1);
                Some(*start)
            }
            _ => None,
        })
        .expect("the generic fixture should retain one deferred region check");
    let defining_literal = function
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.instructions)
        .find(|instruction| instruction.result == start_value)
        .expect("the retained literal operand should have one defining instruction");
    let GenericLIRInstructionKind::IntegerConstant(value) = &mut defining_literal.kind else {
        panic!("the retained source literal should lower as an integer constant")
    };
    *value = -1;

    program.replace_test_function(function);
}

#[test]
#[should_panic(expected = "a literal region start is independently within the concrete source")]
fn runtime_evidence_cannot_hide_an_impossible_literal_start() {
    let mut program = fixture();
    let mut function = function_named(&program, "runtime_literal_start").clone();
    forge_runtime_bound_literal(&mut function, RegionBound::Start);

    program.replace_test_function(function);
}

#[test]
#[should_panic(expected = "a literal region count is independently within the concrete source")]
fn runtime_evidence_cannot_hide_an_impossible_literal_count() {
    let mut program = fixture();
    let mut function = function_named(&program, "runtime_literal_count").clone();
    forge_runtime_bound_literal(&mut function, RegionBound::Count);

    program.replace_test_function(function);
}

#[test]
#[should_panic(expected = "a runtime-guarded literal region start is nonnegative")]
fn runtime_string_evidence_cannot_hide_a_negative_literal_start() {
    let mut program = fixture();
    let mut function = function_named(&program, "string_runtime").clone();
    let start = function
        .blocks
        .iter()
        .flat_map(|block| &block.instructions)
        .find_map(|instruction| match instruction.kind() {
            GenericLIRInstructionKind::CheckForeignByteRegionBounds {
                start,
                bounds_evidence: GenericLIRForeignByteRegionBoundsEvidence::RuntimeGuardRequired,
                ..
            } => Some(*start),
            _ => None,
        })
        .expect("the transported String should retain one runtime start operand");
    let defining_start = function
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.instructions)
        .find(|instruction| instruction.result() == start)
        .expect("the runtime start should retain one defining instruction");
    let GenericLIRInstructionKind::IntegerConstant(value) = &mut defining_start.kind else {
        panic!("the runtime start should be defined by an integer constant")
    };
    *value = -1;

    program.replace_test_function(function);
}

#[derive(Clone, Copy)]
enum RegionBound {
    Start,
    Count,
}

/// Makes one independently static bound impossible without changing evidence.
///
/// `RuntimeGuardRequired` intentionally records no literal payload. Validation
/// must therefore rediscover a literal through its SSA definition rather than
/// trusting a malicious producer to classify every runtime-guarded operand as
/// wholly dynamic.
fn forge_runtime_bound_literal(function: &mut GenericLIRFunction, bound: RegionBound) {
    let bound_value = function
        .blocks
        .iter()
        .flat_map(|block| &block.instructions)
        .find_map(|instruction| match &instruction.kind {
            GenericLIRInstructionKind::CheckForeignByteRegionBounds {
                start,
                count,
                bounds_evidence: GenericLIRForeignByteRegionBoundsEvidence::RuntimeGuardRequired,
                ..
            } => Some(match bound {
                RegionBound::Start => *start,
                RegionBound::Count => *count,
            }),
            _ => None,
        })
        .expect("the concrete fixture should retain one runtime-guarded region check");
    let defining_literal = function
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.instructions)
        .find(|instruction| instruction.result == bound_value)
        .expect("the selected bound should have one defining instruction");
    let GenericLIRInstructionKind::IntegerConstant(value) = &mut defining_literal.kind else {
        panic!("the selected fixture bound should lower as an integer constant")
    };
    assert_eq!(*value, 0);
    *value = 5;
}

fn deferred_evidence(
    function: &mut GenericLIRFunction,
) -> &mut GenericLIRForeignByteRegionBoundsEvidence {
    function
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.instructions)
        .find_map(|instruction| match &mut instruction.kind {
            GenericLIRInstructionKind::CheckForeignByteRegionBounds {
                bounds_evidence, ..
            } => Some(bounds_evidence),
            _ => None,
        })
        .expect("the fixture function should retain one region bounds check")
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

fn fixture() -> GenericLIRProgram {
    let fixture = crate::semantic_test_support::StandardCoreAndCModule::parse(
        "generic-foreign-byte-region-validation.lace",
        SOURCE,
    );
    let checked = fixture
        .check()
        .expect("the authentic region fixture should pass semantic checking");
    crate::lower_checked_program(&checked)
        .expect("the authentic region fixture should lower to generic LIR")
}
