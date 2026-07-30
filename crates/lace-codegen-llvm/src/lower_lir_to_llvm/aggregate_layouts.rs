//! Physical LLVM layouts for sealed structural and nominal values.
//!
//! Monomorphic LIR has already established canonical tuple shapes, nominal enum
//! and struct ownership, complete ordered cases and fields, and acyclic
//! by-value containment. This module consumes those facts without rediscovering
//! source meaning. It first creates an opaque identified LLVM type for every
//! reachable nominal definition, defines private payload-free enum tags, then
//! forms child-before-parent literal tuple types and fills nominal struct
//! bodies. Forward acyclic containment therefore works independently of
//! definition order, equal-shaped nominal definitions remain distinct, and
//! equal structural tuple shapes share one physical type.
//!
//! A **physical enum tag** is the private integer assigned to one sealed enum
//! case. Its value is the case's source-definition ordinal, while its width is
//! the smallest nonzero LLVM integer width that represents the definition's
//! complete case inventory. Each inhabited enum wraps that tag in its own
//! identified LLVM struct. An empty enum instead has an empty identified body:
//! it remains a legal internal parameter, result, and stored type, but there is
//! no case operation that can construct one. These choices are backend
//! implementation details, not Lace semantics, stable native layout, or a C
//! ABI.
//!
//! Logical `Unit` aggregate elements need special treatment. LLVM `void` is not
//! a legal element type, even though direct Unit values erase at this backend
//! boundary. A shared literal empty struct supplies zero-sized storage for each
//! Unit element. Keeping that placeholder in every physical sequence preserves
//! exact logical ordinals, including for nonempty all-Unit tuples.
//! Construction, projection, and update can then omit all meaningful value
//! work for the slot without erasing the surrounding aggregate shape. Target
//! pointers instead use the same opaque carrier as direct values; their pointee
//! relationships do not create by-value containment edges or alter aggregate
//! layout completion.

use std::collections::HashMap;
use std::num::NonZeroU32;

use inkwell::context::Context;
use inkwell::types::{BasicType, BasicTypeEnum, IntType, StructType};
use inkwell::values::{BasicValue, IntValue, StructValue};
use lace_ir::{
    MonomorphicLIREnumCaseID, MonomorphicLIREnumID, MonomorphicLIRFieldID, MonomorphicLIRProgram,
    MonomorphicLIRStructID, MonomorphicLIRTupleID, MonomorphicLIRType,
};

use crate::backend_target::LLVMBackendTarget;

/// The complete physical aggregate inventory for one sealed LIR program.
pub(super) struct LLVMAggregateLayouts<'ctx> {
    unit_storage_type: StructType<'ctx>,
    enums: HashMap<MonomorphicLIREnumID, LLVMEnumLayout<'ctx>>,
    tuples: HashMap<MonomorphicLIRTupleID, LLVMTupleLayout<'ctx>>,
    structs: HashMap<MonomorphicLIRStructID, LLVMNominalStructLayout<'ctx>>,
}

/// One identified enum carrier and its exact owner-local case tags.
struct LLVMEnumLayout<'ctx> {
    llvm_type: StructType<'ctx>,
    tag_type: Option<IntType<'ctx>>,
    cases: Vec<LLVMEnumCaseLayout<'ctx>>,
}

/// One owner-qualified logical case and its backend-private physical tag.
#[derive(Clone, Copy)]
struct LLVMEnumCaseLayout<'ctx> {
    id: MonomorphicLIREnumCaseID,
    tag: IntValue<'ctx>,
}

/// One literal LLVM aggregate and its ordered structural element types.
struct LLVMTupleLayout<'ctx> {
    llvm_type: StructType<'ctx>,
    elements: Vec<MonomorphicLIRType>,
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
    /// Predeclares nominal identities, forms tuples, then defines nominal bodies.
    pub(super) fn lower(
        context: &'ctx Context,
        program: &MonomorphicLIRProgram,
        backend_target: &LLVMBackendTarget<'ctx>,
    ) -> Self {
        let unit_storage_type = context.struct_type(&[], false);
        let mut enums = HashMap::with_capacity(program.enum_definitions().len());
        let mut structs = HashMap::with_capacity(program.struct_definitions().len());

        // Stable program-local indices are identity, while source display names
        // are diagnostic metadata and may collide. Keeping LLVM names based on
        // indices makes same-named source definitions unambiguous.
        for definition in program.enum_definitions() {
            let llvm_name = format!("lace.enum.{}", definition.id().index());
            let llvm_type = context.opaque_struct_type(&llvm_name);
            assert!(
                enums
                    .insert(
                        definition.id(),
                        LLVMEnumLayout {
                            llvm_type,
                            tag_type: None,
                            cases: Vec::new(),
                        },
                    )
                    .is_none(),
                "sealed enum definitions have unique program-owned identities"
            );
        }
        for definition in program.struct_definitions() {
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
            enums,
            tuples: HashMap::with_capacity(program.tuple_types().len()),
            structs,
        };
        layouts.define_enum_bodies(context, program);
        layouts.define_tuples(context, program, backend_target);
        layouts.define_struct_bodies(context, program, backend_target);
        layouts
    }

    /// Returns the identified LLVM value type for one exact nominal enum.
    pub(super) fn enum_type(&self, id: MonomorphicLIREnumID) -> StructType<'ctx> {
        self.enums
            .get(&id)
            .expect("every sealed enum identity was predeclared")
            .llvm_type
    }

    /// Returns the constant identified value for one exact payload-free case.
    pub(super) fn enum_case_value(&self, id: MonomorphicLIREnumCaseID) -> StructValue<'ctx> {
        let layout = self.enum_case(id);
        self.enum_type(id.enumeration())
            .const_named_struct(&[layout.tag.as_basic_value_enum()])
    }

    /// Returns the physical tag selected for one exact payload-free case.
    pub(super) fn enum_case_tag(&self, id: MonomorphicLIREnumCaseID) -> IntValue<'ctx> {
        self.enum_case(id).tag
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

    /// Defines every private enum body and its exact source-ordinal tags.
    fn define_enum_bodies(&mut self, context: &'ctx Context, program: &MonomorphicLIRProgram) {
        for definition in program.enum_definitions() {
            let case_count = definition.cases().len();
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
            let cases = definition
                .cases()
                .iter()
                .map(|case| {
                    let tag_type =
                        tag_type.expect("every case belongs to an inhabited enum definition");
                    let ordinal = u64::try_from(case.id().ordinal())
                        .expect("a source enum case ordinal fits LLVM's constant carrier");
                    LLVMEnumCaseLayout {
                        id: case.id(),
                        tag: tag_type.const_int(ordinal, false),
                    }
                })
                .collect::<Vec<_>>();
            let physical_fields = tag_type
                .map(|tag_type| vec![tag_type.into()])
                .unwrap_or_default();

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
    /// Nominal identities are already opaque LLVM types, so a tuple may name a
    /// struct before that struct's body is complete. Tuple children, however,
    /// must already be concrete literal types; monomorphic sealing supplies the
    /// required topological order.
    fn define_tuples(
        &mut self,
        context: &'ctx Context,
        program: &MonomorphicLIRProgram,
        backend_target: &LLVMBackendTarget<'ctx>,
    ) {
        for tuple in program.tuple_types() {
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
    }

    /// Completes predeclared types after every referenced identity is available.
    fn define_struct_bodies(
        &mut self,
        context: &'ctx Context,
        program: &MonomorphicLIRProgram,
        backend_target: &LLVMBackendTarget<'ctx>,
    ) {
        for definition in program.struct_definitions() {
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
                "every payload-free enum has a sized private LLVM layout"
            );
            assert_eq!(
                layout.llvm_type.count_fields(),
                u32::from(layout.tag_type.is_some()),
                "an inhabited enum has exactly one private tag field"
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
            MonomorphicLIRType::Int32 => context.i32_type().into(),
            MonomorphicLIRType::TargetInteger(type_) => backend_target.integer_type(type_).into(),
            MonomorphicLIRType::TargetPointer(type_) => backend_target.pointer_type(type_).into(),
            MonomorphicLIRType::Tuple(tuple) => self.tuple_type(tuple).into(),
            MonomorphicLIRType::Enum(enumeration) => self.enum_type(enumeration).into(),
            MonomorphicLIRType::Struct(structure) => self.struct_type(structure).into(),
        }
    }

    /// Resolves one case through its exact owner and source ordinal.
    fn enum_case(&self, id: MonomorphicLIREnumCaseID) -> LLVMEnumCaseLayout<'ctx> {
        *self
            .enums
            .get(&id.enumeration())
            .expect("a sealed enum case has a predeclared nominal owner")
            .cases
            .get(id.ordinal())
            .filter(|case| case.id == id)
            .expect("a sealed enum case resolves at its exact owner-relative ordinal")
    }
}
