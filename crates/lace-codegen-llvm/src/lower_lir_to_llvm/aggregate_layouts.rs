//! Physical LLVM layouts for sealed structural and nominal aggregates.
//!
//! Monomorphic LIR has already established canonical tuple shapes, nominal
//! ownership, complete ordered fields, and acyclic by-value containment. This
//! module consumes those facts without rediscovering source meaning. It first
//! creates an opaque identified LLVM type for every reachable nominal
//! definition, then forms child-before-parent literal tuple types, and finally
//! fills all nominal bodies. Forward acyclic containment therefore works
//! independently of definition order, equal-shaped nominal structs remain
//! distinct, and equal structural tuple shapes share one physical type.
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

use inkwell::context::Context;
use inkwell::types::{BasicType, BasicTypeEnum, StructType};
use lace_ir::{
    MonomorphicLIRFieldID, MonomorphicLIRProgram, MonomorphicLIRStructID, MonomorphicLIRTupleID,
    MonomorphicLIRType,
};

use crate::backend_target::LLVMBackendTarget;

/// The complete physical aggregate inventory for one sealed LIR program.
pub(super) struct LLVMAggregateLayouts<'ctx> {
    unit_storage_type: StructType<'ctx>,
    tuples: HashMap<MonomorphicLIRTupleID, LLVMTupleLayout<'ctx>>,
    structs: HashMap<MonomorphicLIRStructID, LLVMNominalStructLayout<'ctx>>,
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
        let mut structs = HashMap::with_capacity(program.struct_definitions().len());

        // Stable program-local indices are identity, while source display names
        // are diagnostic metadata and may collide. Keeping LLVM names based on
        // indices makes same-named source definitions unambiguous.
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
            tuples: HashMap::with_capacity(program.tuple_types().len()),
            structs,
        };
        layouts.define_tuples(context, program, backend_target);
        layouts.define_bodies(context, program, backend_target);
        layouts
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
    fn define_bodies(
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
            MonomorphicLIRType::Enum(_) => {
                unreachable!("LLVM enum readiness rejects enum storage")
            }
            MonomorphicLIRType::Struct(structure) => self.struct_type(structure).into(),
        }
    }
}
