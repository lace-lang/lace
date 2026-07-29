//! Public contracts for structural tuple values at the sealed runtime boundary.
//!
//! Monomorphization must preserve a tuple's ordered structural type without
//! converting it into a nominal product or erasing a nonempty all-Unit shape.
//! Parenthesized and named source spellings therefore converge on one closed
//! type, singleton tuples remain distinct from their element, and tuple types
//! can participate in an ordinary generic specialization key.

use lace_ir::{
    dump_monomorphic_lir, lower_checked_program, monomorphize_lir, MonomorphicLIRFunction,
    MonomorphicLIRInstructionKind, MonomorphicLIRProgram, MonomorphicLIRType,
};

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;

#[test]
fn structural_tuple_shapes_and_operations_survive_monomorphization() {
    const SOURCE: &str = "func make(first: Int32, marker: Unit, last: Int32) \
                             -> Tuple<Int32, Unit, Int32> {\n\
             return (first, marker, last)\n\
         }\n\
         func relay(value: (Int32, Unit, Int32)) -> Tuple<Int32, Unit, Int32> {\n\
             return value\n\
         }\n\
         func read_last(value: Tuple<Int32, Unit, Int32>) -> Int32 {\n\
             return value.2\n\
         }\n\
         func singleton(value: Int32) -> Tuple<Int32> {\n\
             return Tuple(value)\n\
         }\n\
         func markers(first: Unit, second: Unit) -> Tuple<Unit, Unit> {\n\
             return (first, second)\n\
         }\n\
         func relay_nested(value: Tuple<Tuple<Int32>, Unit>) \
             -> Tuple<Tuple<Int32>, Unit> {\n\
             return value\n\
         }\n\
         func identity<T>(value: T) -> T { return value }\n\
         func use_identity(value: Tuple<Int32, Unit, Int32>) -> Int32 {\n\
             return identity<Tuple<Int32, Unit, Int32>>(value).2\n\
         }\n\
         func use_second_identity(value: Tuple<Unit, Int32>) -> Int32 {\n\
             return identity<Tuple<Unit, Int32>>(value).1\n\
         }\n\
         func type_only<T>() -> Unit { return () }\n\
         func use_type_only() -> Unit {\n\
             return type_only<Tuple<Bool, Bool>>()\n\
         }\n";

    let first = monomorphize(SOURCE);
    let second = monomorphize(SOURCE);
    let mixed_type = function_named(&first, "make").return_type();
    let relay = function_named(&first, "relay");
    let singleton_type = function_named(&first, "singleton").return_type();
    let markers_type = function_named(&first, "markers").return_type();
    let nested_type = function_named(&first, "relay_nested").return_type();
    let identities = first
        .functions()
        .iter()
        .filter(|function| function.display_name() == "identity")
        .collect::<Vec<_>>();

    assert_eq!(
        dump_monomorphic_lir(&first),
        dump_monomorphic_lir(&second),
        "structural tuple identities and their specialized linkage must be deterministic",
    );
    assert_eq!(relay.parameters()[0].type_(), mixed_type);
    assert_eq!(relay.return_type(), mixed_type);
    assert_eq!(identities.len(), 2);
    assert_ne!(identities[0].return_type(), identities[1].return_type());
    assert_ne!(identities[0].linkage_name(), identities[1].linkage_name());
    for identity in &identities {
        assert_eq!(identity.parameters()[0].type_(), identity.return_type());
    }
    assert_ne!(singleton_type, MonomorphicLIRType::Int32);
    assert_ne!(markers_type, MonomorphicLIRType::Unit);
    assert_ne!(singleton_type, mixed_type);

    assert_tuple_elements(
        &first,
        mixed_type,
        &[
            MonomorphicLIRType::Int32,
            MonomorphicLIRType::Unit,
            MonomorphicLIRType::Int32,
        ],
    );
    assert_tuple_elements(&first, singleton_type, &[MonomorphicLIRType::Int32]);
    assert_tuple_elements(
        &first,
        markers_type,
        &[MonomorphicLIRType::Unit, MonomorphicLIRType::Unit],
    );
    assert_tuple_elements(
        &first,
        nested_type,
        &[singleton_type, MonomorphicLIRType::Unit],
    );
    let (MonomorphicLIRType::Tuple(singleton_tuple), MonomorphicLIRType::Tuple(nested_tuple)) =
        (singleton_type, nested_type)
    else {
        unreachable!("the asserted singleton and nested shapes are structural tuples")
    };
    assert!(
        singleton_tuple.index() < nested_tuple.index(),
        "nested tuple descriptors must be published before their parents",
    );
    assert!(
        first
            .tuple_types()
            .iter()
            .all(|tuple| tuple.elements() != [MonomorphicLIRType::Bool, MonomorphicLIRType::Bool]),
        "a tuple used only as specialization data must not enter the runtime type arena",
    );

    let make = function_named(&first, "make");
    let construction = only_instruction_matching(make, |kind| {
        matches!(kind, MonomorphicLIRInstructionKind::ConstructTuple { .. })
    });
    let MonomorphicLIRInstructionKind::ConstructTuple { elements } = construction.kind() else {
        unreachable!("the selected instruction is a tuple construction")
    };
    assert_eq!(construction.result_type(), mixed_type);
    assert_eq!(
        elements,
        &make
            .parameters()
            .iter()
            .map(|parameter| parameter.value())
            .collect::<Vec<_>>()
    );

    let read_last = function_named(&first, "read_last");
    let projection = only_instruction_matching(read_last, |kind| {
        matches!(
            kind,
            MonomorphicLIRInstructionKind::ProjectTupleElement { .. }
        )
    });
    let MonomorphicLIRInstructionKind::ProjectTupleElement { base, ordinal } = projection.kind()
    else {
        unreachable!("the selected instruction is a tuple projection")
    };
    assert_eq!(*base, read_last.parameters()[0].value());
    assert_eq!(*ordinal, 2);
    assert_eq!(projection.result_type(), MonomorphicLIRType::Int32);

    let dump = dump_monomorphic_lir(&first);
    for expected in [
        "Tuple<Int32, Unit, Int32>",
        "tuple(%0, %1, %2) : Tuple<Int32, Unit, Int32>",
        "project tuple[2]",
        "Tuple<Int32>",
        "Tuple<Unit, Unit>",
    ] {
        assert!(
            dump.contains(expected),
            "sealed tuple LIR should retain `{expected}`:\n{dump}",
        );
    }
}

fn assert_tuple_elements(
    program: &MonomorphicLIRProgram,
    type_: MonomorphicLIRType,
    expected: &[MonomorphicLIRType],
) {
    let MonomorphicLIRType::Tuple(tuple) = type_ else {
        panic!("expected a sealed structural tuple type, found {type_:?}")
    };
    let descriptor = program
        .tuple_type(tuple)
        .expect("a tuple type returned by this program resolves in its tuple arena");
    assert_eq!(descriptor.type_(), type_);
    assert_eq!(descriptor.elements(), expected);
}

fn only_instruction_matching(
    function: &MonomorphicLIRFunction,
    predicate: impl Fn(&MonomorphicLIRInstructionKind) -> bool,
) -> &lace_ir::MonomorphicLIRInstruction {
    let matching = function
        .blocks()
        .iter()
        .flat_map(|block| block.instructions())
        .filter(|instruction| predicate(instruction.kind()))
        .collect::<Vec<_>>();
    let [instruction] = matching.as_slice() else {
        panic!(
            "expected one matching instruction in `{}`",
            function.display_name()
        )
    };
    instruction
}

fn function_named<'program>(
    program: &'program MonomorphicLIRProgram,
    name: &str,
) -> &'program MonomorphicLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| function.display_name() == name)
        .unwrap_or_else(|| panic!("expected one monomorphic function named `{name}`"))
}

fn monomorphize(source: &str) -> MonomorphicLIRProgram {
    let module = StandardKernelModule::parse("tuple-monomorphization-contract.lace", source);
    let checked = lace_sema::check_module(module.kernel_input(), module.module())
        .expect("the tuple monomorphization contract should pass semantic analysis");
    let generic = lower_checked_program(&checked)
        .expect("structural tuple values should lower to generic LIR");
    monomorphize_lir(&generic).unwrap_or_else(|error| {
        panic!(
            "structural tuple values should seal as monomorphic LIR: {:?}",
            error.diagnostics()
        )
    })
}
