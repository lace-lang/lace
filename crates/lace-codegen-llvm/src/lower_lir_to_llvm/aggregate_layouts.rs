//! Reusable physical LLVM layouts for sealed values.
//!
//! Monomorphic LIR has already established the target capabilities, logical
//! leaf identities, canonical tuple and Array shapes, nominal enum and struct
//! ownership, complete ordered cases and fields, and acyclic by-value
//! containment. This module consumes those facts without rediscovering source
//! meaning. It creates the one reusable String descriptor, creates opaque
//! identified LLVM types only for definitions carrying explicit runtime-layout
//! evidence, forms tuples and Arrays in the seal's combined
//! child-before-parent order, and then fills enum and struct bodies. Metadata
//! retained solely to type an impossible payload receives no physical carrier.
//! Forward acyclic containment therefore works independently of definition
//! order, equal-shaped nominal definitions remain distinct, and equal
//! structural shapes share one physical type.
//!
//! `Core.String` uses one literal `{ptr, Lace Int}` descriptor everywhere a
//! direct or stored value appears. Specialization has already proved that the
//! selected target supplies the count carrier. The pointer names immutable
//! literal storage created by instruction lowering; this inventory neither
//! owns that storage nor exposes address identity, termination, lifetime, or a
//! foreign ABI. Centralizing the descriptor here makes calls, CFG phis, tuples,
//! Arrays, fields, and enum payloads agree on one backend-private shape.
//!
//! A **physical enum tag** is the private integer assigned to one sealed enum
//! case. Tags are packed densely over the source-ordered runtime-possible case
//! inventory; they neither equal nor replace stable source case ordinals. Each
//! inhabited enum wraps that tag and one typed product for every
//! payload-bearing runtime case in its own identified LLVM struct. Construction
//! initializes only the selected product, and an exact switch edge is the sole
//! operation that may interpret it. An empty enum instead has an empty
//! identified body: it remains a legal internal parameter, result, and stored
//! type, but there is no case operation that can construct one. The deliberately
//! simple sum-of-products carrier, tag mapping, padding, and offsets are backend
//! implementation details, not Lace semantics, stable native layout, or a C
//! ABI.
//!
//! Logical `Unit` aggregate elements need special treatment. LLVM `void` is not
//! a legal element type, even though direct Unit values erase at this backend
//! boundary. A shared literal empty struct supplies zero-sized storage for each
//! Unit element. Keeping that placeholder in every physical sequence preserves
//! exact logical ordinals, including for nonempty all-Unit tuples and Arrays.
//! Construction, projection, and update can then omit all meaningful value
//! work for the slot without erasing the surrounding aggregate shape. Target
//! pointers instead use the same opaque carrier as direct values; their pointee
//! relationships do not create by-value containment edges or alter aggregate
//! layout completion. Stored `Core.Byte` values use LLVM `i8`, matching direct
//! Byte transport while remaining a backend-private layout choice rather than
//! a C or stable ABI rule.
//!
//! A positive-count `Array<N, T>` uses LLVM's literal `[N x stored(T)]`
//! carrier. A zero-count Array instead uses an element-independent empty struct:
//! asking LLVM for `[0 x T]` would still require an LLVM type for `T`, contrary
//! to the sealed rule that `Array<0, T>` has no physical containment edge to
//! its element. Distinct zero-count logical identities may consequently share
//! this one backend-private carrier without becoming interchangeable in LIR.

use std::collections::HashMap;
use std::num::NonZeroU32;

use inkwell::context::Context;
use inkwell::types::{BasicType, BasicTypeEnum, IntType, StructType};
use inkwell::values::IntValue;
use lace_ir::{
    MonomorphicLIRArrayID, MonomorphicLIREnumCaseID, MonomorphicLIREnumID,
    MonomorphicLIREnumPayloadSlotID, MonomorphicLIRFieldID, MonomorphicLIRProgram,
    MonomorphicLIRStructID, MonomorphicLIRStructuralType, MonomorphicLIRTupleID,
    MonomorphicLIRType,
};

use crate::backend_target::LLVMBackendTarget;

/// The reusable physical value-layout inventory for one sealed LIR program.
pub(super) struct LLVMAggregateLayouts<'ctx> {
    unit_storage_type: StructType<'ctx>,
    /// Backend-private `{ ptr, Lace Int }` String descriptor.
    string_descriptor_type: StructType<'ctx>,
    enums: HashMap<MonomorphicLIREnumID, LLVMEnumLayout<'ctx>>,
    tuples: HashMap<MonomorphicLIRTupleID, LLVMTupleLayout<'ctx>>,
    arrays: HashMap<MonomorphicLIRArrayID, LLVMArrayLayout<'ctx>>,
    structs: HashMap<MonomorphicLIRStructID, LLVMNominalStructLayout<'ctx>>,
}

/// One identified enum carrier and its exact runtime-case layouts.
struct LLVMEnumLayout<'ctx> {
    llvm_type: StructType<'ctx>,
    tag_type: Option<IntType<'ctx>>,
    cases: HashMap<MonomorphicLIREnumCaseID, LLVMEnumCaseLayout<'ctx>>,
}

/// One owner-qualified runtime case and its backend-private storage row.
struct LLVMEnumCaseLayout<'ctx> {
    id: MonomorphicLIREnumCaseID,
    tag: IntValue<'ctx>,
    payload: Option<LLVMEnumCasePayloadLayout<'ctx>>,
    slots: Vec<LLVMStoredEnumPayloadSlotLayout>,
}

/// One typed case-local product stored at an enum-carrier ordinal.
#[derive(Clone, Copy)]
pub(super) struct LLVMEnumCasePayloadLayout<'ctx> {
    llvm_type: StructType<'ctx>,
    carrier_ordinal: u32,
}

impl<'ctx> LLVMEnumCasePayloadLayout<'ctx> {
    /// Returns the literal typed product for this exact runtime case.
    pub(super) const fn llvm_type(self) -> StructType<'ctx> {
        self.llvm_type
    }

    /// Returns the outer enum-carrier ordinal storing this product.
    pub(super) const fn carrier_ordinal(self) -> u32 {
        self.carrier_ordinal
    }
}

/// One logical payload slot and its exact position inside a case product.
#[derive(Clone, Copy)]
pub(super) struct LLVMStoredEnumPayloadSlotLayout {
    id: MonomorphicLIREnumPayloadSlotID,
    logical_type: MonomorphicLIRType,
    product_ordinal: u32,
}

impl LLVMStoredEnumPayloadSlotLayout {
    /// Returns the semantic slot type represented by this physical position.
    pub(super) const fn logical_type(self) -> MonomorphicLIRType {
        self.logical_type
    }

    /// Returns the case-product ordinal preserving declaration order.
    pub(super) const fn product_ordinal(self) -> u32 {
        self.product_ordinal
    }
}

/// One literal LLVM aggregate and its ordered structural element types.
struct LLVMTupleLayout<'ctx> {
    llvm_type: StructType<'ctx>,
    elements: Vec<MonomorphicLIRType>,
}

/// One literal LLVM carrier and its compact logical Array description.
struct LLVMArrayLayout<'ctx> {
    llvm_type: BasicTypeEnum<'ctx>,
    count: u32,
    element: MonomorphicLIRType,
}

/// One identified LLVM struct and its exact logical-to-physical field map.
struct LLVMNominalStructLayout<'ctx> {
    llvm_type: StructType<'ctx>,
    fields: Vec<LLVMStoredFieldLayout>,
}

/// The physical slot selected by one owner-qualified logical field.
#[derive(Clone, Copy)]
pub(super) struct LLVMStoredFieldLayout {
    id: MonomorphicLIRFieldID,
    logical_type: MonomorphicLIRType,
    physical_ordinal: u32,
}

impl LLVMStoredFieldLayout {
    /// Returns the declaration ordinal used as the LLVM aggregate index.
    pub(super) const fn ordinal(self) -> u32 {
        self.physical_ordinal
    }

    /// Returns the semantic value type represented by this physical slot.
    pub(super) const fn logical_type(self) -> MonomorphicLIRType {
        self.logical_type
    }
}

impl<'ctx> LLVMAggregateLayouts<'ctx> {
    /// Predeclares nominal identities, forms structural types, then defines bodies.
    pub(super) fn lower(
        context: &'ctx Context,
        program: &MonomorphicLIRProgram,
        backend_target: &LLVMBackendTarget<'ctx>,
    ) -> Self {
        let unit_storage_type = context.struct_type(&[], false);
        let string_descriptor_type = context.struct_type(
            &[
                context.ptr_type(inkwell::AddressSpace::default()).into(),
                backend_target.lace_int_type().into(),
            ],
            false,
        );
        let mut enums = HashMap::with_capacity(program.enum_definitions().len());
        let mut structs = HashMap::with_capacity(program.struct_definitions().len());

        // Stable program-local indices are identity, while source display names
        // are diagnostic metadata and may collide. Keeping LLVM names based on
        // indices makes same-named source definitions unambiguous.
        for definition in program
            .enum_definitions()
            .iter()
            .filter(|definition| definition.requires_runtime_layout())
        {
            let llvm_name = format!("lace.enum.{}", definition.id().index());
            let llvm_type = context.opaque_struct_type(&llvm_name);
            assert!(
                enums
                    .insert(
                        definition.id(),
                        LLVMEnumLayout {
                            llvm_type,
                            tag_type: None,
                            cases: HashMap::new(),
                        },
                    )
                    .is_none(),
                "sealed enum definitions have unique program-owned identities"
            );
        }
        for definition in program
            .struct_definitions()
            .iter()
            .filter(|definition| definition.requires_runtime_layout())
        {
            let llvm_name = format!("lace.struct.{}", definition.id().index());
            let llvm_type = context.opaque_struct_type(&llvm_name);
            assert!(
                structs
                    .insert(
                        definition.id(),
                        LLVMNominalStructLayout {
                            llvm_type,
                            fields: Vec::new(),
                        },
                    )
                    .is_none(),
                "sealed nominal definitions have unique program-owned identities"
            );
        }

        let mut layouts = Self {
            unit_storage_type,
            string_descriptor_type,
            enums,
            tuples: HashMap::with_capacity(program.tuple_types().len()),
            arrays: HashMap::with_capacity(program.array_types().len()),
            structs,
        };
        layouts.define_structural_types(context, program, backend_target);
        layouts.define_enum_bodies(context, program, backend_target);
        layouts.define_struct_bodies(context, program, backend_target);
        layouts.validate_completed_layouts(program);
        layouts
    }

    /// Returns the backend-private immutable String descriptor carrier.
    pub(super) const fn string_type(&self) -> StructType<'ctx> {
        self.string_descriptor_type
    }

    /// Returns the identified LLVM value type for one exact nominal enum.
    pub(super) fn enum_type(&self, id: MonomorphicLIREnumID) -> StructType<'ctx> {
        self.enums
            .get(&id)
            .expect("every sealed enum identity was predeclared")
            .llvm_type
    }

    /// Returns the physical packed tag selected for one exact runtime case.
    pub(super) fn enum_case_tag(&self, id: MonomorphicLIREnumCaseID) -> IntValue<'ctx> {
        self.enum_case(id).tag
    }

    /// Returns the selected case's stored product, if it has payload slots.
    pub(super) fn enum_case_payload(
        &self,
        id: MonomorphicLIREnumCaseID,
    ) -> Option<LLVMEnumCasePayloadLayout<'ctx>> {
        self.enum_case(id).payload
    }

    /// Resolves one payload position through exact owner and ordinal identity.
    pub(super) fn stored_enum_payload_slot(
        &self,
        id: MonomorphicLIREnumPayloadSlotID,
    ) -> LLVMStoredEnumPayloadSlotLayout {
        *self
            .enum_case(id.case())
            .slots
            .get(id.ordinal())
            .filter(|slot| slot.id == id)
            .expect("a runtime payload slot resolves at its exact case-local ordinal")
    }

    /// Returns the physical tag type for an inhabited enum.
    pub(super) fn enum_tag_type(&self, id: MonomorphicLIREnumID) -> IntType<'ctx> {
        self.enums
            .get(&id)
            .expect("every sealed enum identity was predeclared")
            .tag_type
            .expect("only an inhabited enum has a physical tag field")
    }

    /// Returns the literal LLVM value type for one exact structural identity.
    pub(super) fn tuple_type(&self, id: MonomorphicLIRTupleID) -> StructType<'ctx> {
        self.tuples
            .get(&id)
            .expect("every sealed runtime tuple has a physical layout")
            .llvm_type
    }

    /// Returns one tuple element's logical type and exact physical ordinal.
    pub(super) fn tuple_element(
        &self,
        tuple: MonomorphicLIRTupleID,
        ordinal: usize,
    ) -> (MonomorphicLIRType, u32) {
        let layout = self
            .tuples
            .get(&tuple)
            .expect("a sealed tuple identity has a physical layout");
        let logical_type = *layout
            .elements
            .get(ordinal)
            .expect("a sealed tuple projection selects an existing element");
        let physical_ordinal =
            u32::try_from(ordinal).expect("a sealed tuple ordinal fits LLVM's aggregate width");
        (logical_type, physical_ordinal)
    }

    /// Returns the private LLVM carrier for one exact fixed-array identity.
    pub(super) fn array_type(&self, id: MonomorphicLIRArrayID) -> BasicTypeEnum<'ctx> {
        self.array(id).llvm_type
    }

    /// Returns one Array's backend-representable count and logical element type.
    pub(super) fn array_layout_shape(
        &self,
        id: MonomorphicLIRArrayID,
    ) -> (u32, MonomorphicLIRType) {
        let layout = self.array(id);
        (layout.count, layout.element)
    }

    /// Returns the identified LLVM value type for one exact nominal identity.
    pub(super) fn struct_type(&self, id: MonomorphicLIRStructID) -> StructType<'ctx> {
        self.structs
            .get(&id)
            .expect("every sealed nominal identity was predeclared")
            .llvm_type
    }

    /// Resolves one field through its nominal owner and declaration ordinal.
    pub(super) fn stored_field(&self, id: MonomorphicLIRFieldID) -> LLVMStoredFieldLayout {
        *self
            .structs
            .get(&id.structure())
            .expect("a sealed field has a predeclared nominal owner")
            .fields
            .get(id.ordinal())
            .filter(|field| field.id == id)
            .expect("a sealed field identity resolves at its exact owner-relative ordinal")
    }

    /// Defines every required enum body and its packed runtime-case mapping.
    fn define_enum_bodies(
        &mut self,
        context: &'ctx Context,
        program: &MonomorphicLIRProgram,
        backend_target: &LLVMBackendTarget<'ctx>,
    ) {
        for definition in program
            .enum_definitions()
            .iter()
            .filter(|definition| definition.requires_runtime_layout())
        {
            let case_count = definition.runtime_possible_cases().len();
            let tag_type = (case_count != 0).then(|| {
                let greatest_ordinal = case_count - 1;
                let required_bits = usize::BITS - greatest_ordinal.leading_zeros();
                context
                    .custom_width_int_type(
                        NonZeroU32::new(required_bits.max(1))
                            .expect("the physical enum tag width is nonzero"),
                    )
                    .expect("LLVM accepts every nonzero enum tag width from a source ordinal")
            });
            let mut physical_fields = tag_type
                .map(|tag_type| vec![tag_type.into()])
                .unwrap_or_default();
            let cases = definition
                .runtime_possible_cases()
                .iter()
                .enumerate()
                .map(|(runtime_ordinal, case_id)| {
                    let case = definition
                        .case(*case_id)
                        .expect("a runtime case belongs to its complete sealed enum");
                    let tag_type =
                        tag_type.expect("every case belongs to an inhabited enum definition");
                    let ordinal = u64::try_from(runtime_ordinal)
                        .expect("a packed runtime case ordinal fits LLVM's constant carrier");
                    let slots = case
                        .payload()
                        .iter()
                        .enumerate()
                        .map(|(ordinal, slot)| LLVMStoredEnumPayloadSlotLayout {
                            id: slot.id(),
                            logical_type: slot.type_(),
                            product_ordinal: u32::try_from(ordinal)
                                .expect("a payload slot ordinal fits LLVM's aggregate width"),
                        })
                        .collect::<Vec<_>>();
                    let payload = (!slots.is_empty()).then(|| {
                        let physical_types = slots
                            .iter()
                            .map(|slot| {
                                self.stored_value_type(context, backend_target, slot.logical_type)
                            })
                            .collect::<Vec<_>>();
                        let llvm_type = context.struct_type(&physical_types, false);
                        let carrier_ordinal = u32::try_from(physical_fields.len())
                            .expect("an enum carrier ordinal fits LLVM's aggregate width");
                        physical_fields.push(llvm_type.into());
                        LLVMEnumCasePayloadLayout {
                            llvm_type,
                            carrier_ordinal,
                        }
                    });
                    let layout = LLVMEnumCaseLayout {
                        id: case.id(),
                        tag: tag_type.const_int(ordinal, false),
                        payload,
                        slots,
                    };
                    (case.id(), layout)
                })
                .collect::<HashMap<_, _>>();
            assert_eq!(
                cases.len(),
                definition.runtime_possible_cases().len(),
                "each runtime-possible case receives one private physical row",
            );

            let layout = self
                .enums
                .get_mut(&definition.id())
                .expect("every enum body has a predeclared LLVM identity");
            assert!(
                layout.llvm_type.set_body(&physical_fields, false),
                "each opaque LLVM enum type receives exactly one body"
            );
            layout.tag_type = tag_type;
            layout.cases = cases;
        }
    }

    /// Forms canonical structural aggregates in child-before-parent order.
    ///
    /// Nominal identities are already opaque LLVM types, so a structural shape
    /// may name a struct before that struct's body is complete. Tuple and
    /// positive-Array children, however, must already be concrete literal
    /// types; the combined monomorphic ledger supplies that cross-kind order.
    /// A zero Array deliberately does not ask for its element type.
    fn define_structural_types(
        &mut self,
        context: &'ctx Context,
        program: &MonomorphicLIRProgram,
        backend_target: &LLVMBackendTarget<'ctx>,
    ) {
        for structural in program.structural_types() {
            match *structural {
                MonomorphicLIRStructuralType::Tuple(id) => {
                    let tuple = program
                        .tuple_type(id)
                        .expect("a structural tuple ledger entry resolves in its program");
                    if !tuple.requires_runtime_layout() {
                        continue;
                    }
                    let physical_types = tuple
                        .elements()
                        .iter()
                        .map(|element| self.stored_value_type(context, backend_target, *element))
                        .collect::<Vec<_>>();
                    let layout = LLVMTupleLayout {
                        llvm_type: context.struct_type(&physical_types, false),
                        elements: tuple.elements().to_vec(),
                    };
                    assert!(
                        self.tuples.insert(tuple.id(), layout).is_none(),
                        "sealed tuple descriptors have unique program-owned identities"
                    );
                }
                MonomorphicLIRStructuralType::Array(id) => {
                    let array = program
                        .array_type(id)
                        .expect("a structural Array ledger entry resolves in its program");
                    if !array.requires_runtime_layout() {
                        continue;
                    }
                    let count = u32::try_from(array.count())
                        .expect("Array readiness proves every physical count fits LLVM");
                    let llvm_type = if count == 0 {
                        self.unit_storage_type.into()
                    } else {
                        self.stored_value_type(context, backend_target, array.element())
                            .array_type(count)
                            .into()
                    };
                    let layout = LLVMArrayLayout {
                        llvm_type,
                        count,
                        element: array.element(),
                    };
                    assert!(
                        self.arrays.insert(array.id(), layout).is_none(),
                        "sealed Array descriptors have unique program-owned identities"
                    );
                }
            }
        }
    }

    /// Completes predeclared types after every referenced identity is available.
    fn define_struct_bodies(
        &mut self,
        context: &'ctx Context,
        program: &MonomorphicLIRProgram,
        backend_target: &LLVMBackendTarget<'ctx>,
    ) {
        for definition in program
            .struct_definitions()
            .iter()
            .filter(|definition| definition.requires_runtime_layout())
        {
            let fields = definition
                .fields()
                .iter()
                .map(|field| LLVMStoredFieldLayout {
                    id: field.id(),
                    logical_type: field.type_(),
                    physical_ordinal: u32::try_from(field.id().ordinal())
                        .expect("a sealed field ordinal fits LLVM's aggregate-index width"),
                })
                .collect::<Vec<_>>();
            let physical_types = fields
                .iter()
                .map(|field| self.stored_value_type(context, backend_target, field.logical_type))
                .collect::<Vec<_>>();

            let layout = self
                .structs
                .get_mut(&definition.id())
                .expect("every nominal body has a predeclared LLVM identity");
            assert!(
                layout.llvm_type.set_body(&physical_types, false),
                "each opaque LLVM nominal type receives exactly one body"
            );
            layout.fields = fields;
        }
    }

    /// Confirms every requested body is concrete after forward completion.
    fn validate_completed_layouts(&self, program: &MonomorphicLIRProgram) {
        // Source checking and LIR sealing have already rejected by-value
        // containment cycles. Checking only after all bodies are complete lets
        // forward references remain temporarily opaque without weakening the
        // final physical-layout invariant.
        for layout in self.structs.values() {
            assert!(
                !layout.llvm_type.is_opaque(),
                "every predeclared nominal LLVM type received a body"
            );
            assert!(
                layout.llvm_type.is_sized(),
                "sealed acyclic by-value containment has a sized LLVM layout"
            );
        }
        for layout in self.enums.values() {
            assert!(
                !layout.llvm_type.is_opaque(),
                "every predeclared enum LLVM type received a body"
            );
            assert!(
                layout.llvm_type.is_sized(),
                "every runtime-required enum has a sized private LLVM layout"
            );
        }
        for layout in self.tuples.values() {
            assert_eq!(
                layout.llvm_type.count_fields() as usize,
                layout.elements.len(),
                "a structural LLVM aggregate preserves every logical element slot"
            );
            assert!(
                layout.llvm_type.is_sized(),
                "sealed acyclic tuple containment has a sized LLVM layout"
            );
        }
        for layout in self.arrays.values() {
            if layout.count == 0 {
                assert!(
                    layout.llvm_type.is_struct_type()
                        && layout.llvm_type.into_struct_type().count_fields() == 0,
                    "a zero-count Array uses the element-independent empty carrier",
                );
            } else {
                assert!(
                    layout.llvm_type.is_array_type()
                        && layout.llvm_type.into_array_type().len() == layout.count,
                    "a positive Array carrier preserves its exact logical count",
                );
            }
            assert!(
                layout.llvm_type.is_sized(),
                "every runtime-required Array has a sized private LLVM layout"
            );
        }
        assert_eq!(
            self.enums.len(),
            program
                .enum_definitions()
                .iter()
                .filter(|definition| definition.requires_runtime_layout())
                .count(),
            "only runtime-required enum definitions receive LLVM carriers",
        );
        assert_eq!(
            self.structs.len(),
            program
                .struct_definitions()
                .iter()
                .filter(|definition| definition.requires_runtime_layout())
                .count(),
            "only runtime-required struct definitions receive LLVM carriers",
        );
        assert_eq!(
            self.tuples.len(),
            program
                .tuple_types()
                .iter()
                .filter(|tuple| tuple.requires_runtime_layout())
                .count(),
            "only runtime-required tuple shapes receive LLVM carriers",
        );
        assert_eq!(
            self.arrays.len(),
            program
                .array_types()
                .iter()
                .filter(|array| array.requires_runtime_layout())
                .count(),
            "only runtime-required Array shapes receive LLVM carriers",
        );
    }

    /// Maps a logical stored value to a legal LLVM aggregate-element type.
    ///
    /// This differs deliberately from value-level lowering: direct Unit values
    /// have no LLVM type, whereas stored Unit retains one zero-sized slot.
    fn stored_value_type(
        &self,
        context: &'ctx Context,
        backend_target: &LLVMBackendTarget<'ctx>,
        type_: MonomorphicLIRType,
    ) -> BasicTypeEnum<'ctx> {
        match type_ {
            MonomorphicLIRType::Unit => self.unit_storage_type.into(),
            MonomorphicLIRType::Bool => context.bool_type().into(),
            MonomorphicLIRType::Byte => context.i8_type().into(),
            MonomorphicLIRType::String => self.string_descriptor_type.into(),
            MonomorphicLIRType::Int => backend_target.lace_int_type().into(),
            MonomorphicLIRType::Int32 => context.i32_type().into(),
            MonomorphicLIRType::TargetInteger(type_) => backend_target.integer_type(type_).into(),
            MonomorphicLIRType::TargetPointer(type_) => backend_target.pointer_type(type_).into(),
            MonomorphicLIRType::Tuple(tuple) => self.tuple_type(tuple).into(),
            MonomorphicLIRType::Array(array) => self.array_type(array),
            MonomorphicLIRType::Enum(enumeration) => self.enum_type(enumeration).into(),
            MonomorphicLIRType::Struct(structure) => self.struct_type(structure).into(),
        }
    }

    /// Resolves one structural Array through its exact program-owned identity.
    fn array(&self, id: MonomorphicLIRArrayID) -> &LLVMArrayLayout<'ctx> {
        self.arrays
            .get(&id)
            .expect("every sealed runtime Array has a physical layout")
    }

    /// Resolves one case through its exact owner and source ordinal.
    fn enum_case(&self, id: MonomorphicLIREnumCaseID) -> &LLVMEnumCaseLayout<'ctx> {
        self.enums
            .get(&id.enumeration())
            .expect("a sealed enum case has a predeclared nominal owner")
            .cases
            .get(&id)
            .filter(|case| case.id == id)
            .expect("a runtime case resolves through its exact owner-qualified identity")
    }
}
