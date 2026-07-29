//! Public contracts for canonical structural tuple-type identity.
//!
//! Tuple types are products whose identity comes from the ordered sequence of
//! element types, not from a source declaration or an eventual storage layout.
//! These tests exercise that contract through `TypeStore`'s public semantic
//! API. They deliberately avoid tuple syntax: source recognition and kernel
//! authority are later layers that must converge on the identity established
//! here rather than redefining it.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;
use lace_sema::{
    check_module, BuiltinType, ForeignObjectTypeClassification, TypeData, TypeStoreError,
};

#[test]
fn ordered_element_types_determine_one_program_owned_tuple_identity() {
    let module = parse_module();
    let checked =
        check_module(module.kernel_input(), module.module()).expect("the program should check");
    let types = checked.types();
    let int32 = types.int32();
    let unit = types.unit();

    let tuple = types
        .intern_tuple_type([int32, unit])
        .expect("both elements are data types from this program");
    let repeated = types
        .intern_tuple_type([int32, unit])
        .expect("repeating a valid shape should remain valid");
    let reversed = types
        .intern_tuple_type([unit, int32])
        .expect("the reverse shape is also a valid tuple");
    let singleton = types
        .intern_tuple_type([int32])
        .expect("one element still forms a tuple type");
    let nested = types
        .intern_tuple_type([tuple, singleton])
        .expect("tuple types are themselves data-type elements");

    assert_eq!(tuple, repeated);
    assert_ne!(tuple, reversed, "element order participates in identity");
    assert_ne!(
        singleton, int32,
        "a singleton tuple is not its element type"
    );

    let TypeData::Tuple(tuple_id) = types
        .data(tuple.type_id())
        .expect("the tuple type should resolve in its owning store")
    else {
        panic!("a nonempty structural tuple should retain tuple type data");
    };
    assert_eq!(
        types
            .tuple_type(tuple_id)
            .expect("the owner-qualified descriptor should resolve")
            .elements(),
        [int32, unit]
    );
    assert_eq!(
        types
            .tuple_type_data(tuple)
            .expect("the checked tuple term should expose its descriptor")
            .elements(),
        [int32, unit]
    );
    assert!(types.is_data_type(tuple));
    assert_eq!(
        types
            .most_specific_type_of(tuple)
            .expect("a tuple type is classified by Type"),
        types.type_classifier()
    );
    assert_eq!(format!("{}", types.display(tuple)), "Tuple<Int32, Unit>");
    assert_eq!(
        format!("{}", types.display(nested)),
        "Tuple<Tuple<Int32, Unit>, Tuple<Int32>>"
    );
    assert_eq!(
        types
            .classify_foreign_object_type(tuple)
            .expect("the tuple belongs to this semantic program"),
        ForeignObjectTypeClassification::NotRepresentable,
        "ordinary Lace tuples do not acquire a foreign aggregate ABI"
    );
}

#[test]
fn the_empty_tuple_is_exactly_unit_and_poison_does_not_create_a_shape() {
    let module = parse_module();
    let checked =
        check_module(module.kernel_input(), module.module()).expect("the program should check");
    let types = checked.types();

    let empty = types
        .intern_tuple_type([])
        .expect("the empty product is always a valid data type");
    let poisoned = types
        .intern_tuple_type([types.int32(), types.error()])
        .expect("poison should recover with the canonical error type");

    assert_eq!(empty, types.unit());
    assert_eq!(
        types.data(empty.type_id()),
        Some(TypeData::Builtin(BuiltinType::Unit))
    );
    assert!(
        types.tuple_type_data(empty).is_none(),
        "Unit must not acquire a parallel empty tuple descriptor"
    );
    assert_eq!(poisoned, types.error());
    assert!(
        types.tuple_type_data(poisoned).is_none(),
        "invalid child structure must not survive behind the error type"
    );
}

#[test]
fn tuple_elements_must_be_data_types_from_the_same_program() {
    let local_module = parse_module();
    let foreign_module = parse_module();
    let local = check_module(local_module.kernel_input(), local_module.module())
        .expect("the local program should check");
    let foreign = check_module(foreign_module.kernel_input(), foreign_module.module())
        .expect("the foreign program should check");

    let non_data_error = local
        .types()
        .intern_tuple_type([local.types().type_classifier()])
        .expect_err("the type classifier is not a storable data type");
    assert_eq!(
        non_data_error,
        TypeStoreError::TupleElementIsNotDataType {
            ordinal: 0,
            element_type: Box::new(local.types().type_classifier()),
        }
    );

    let foreign_error = local
        .types()
        .intern_tuple_type([foreign.types().int32()])
        .expect_err("a foreign type must not be reinterpreted by the local store");
    assert!(matches!(foreign_error, TypeStoreError::ForeignTypeID(_)));

    let local_tuple = local
        .types()
        .intern_tuple_type([local.types().int32()])
        .expect("the local singleton is valid");
    let foreign_tuple = foreign
        .types()
        .intern_tuple_type([foreign.types().int32()])
        .expect("the foreign singleton is valid");
    assert_ne!(
        local_tuple.type_id(),
        foreign_tuple.type_id(),
        "equal shapes in different programs retain different owners"
    );
    assert!(local.types().data(foreign_tuple.type_id()).is_none());
    let TypeData::Tuple(foreign_tuple_id) = foreign
        .types()
        .data(foreign_tuple.type_id())
        .expect("the foreign tuple should resolve in its own store")
    else {
        panic!("the nonempty foreign tuple should retain a tuple descriptor");
    };
    assert!(
        local.types().tuple_type(foreign_tuple_id).is_none(),
        "a descriptor handle must not be reinterpreted by a different program"
    );
}

fn parse_module() -> StandardKernelModule {
    StandardKernelModule::parse(file!(), "func main() -> Int32 { return 0 }\n")
}
