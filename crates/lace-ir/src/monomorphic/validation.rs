//! Backend-facing validation for sealed monomorphic control-flow graphs.
//!
//! Type specialization is a private construction phase, not evidence a backend
//! can trust. Sealing therefore repeats every runtime structural proof over the
//! records it actually publishes: exact ownership, unique definitions, entry
//! and edge resolution, reachability, edge typing, dominance, and operation
//! contracts. Block presentation never participates in those proofs.
//!
//! Validation proceeds in dependency order. It inventories blocks and values
//! before resolving any relationship, builds the predecessor graph before
//! checking entry facts, proves typed edges and reachability before calculating
//! dominance, and only then checks SSA uses. This ordering makes malformed
//! identity inventories fail before they can overwrite evidence used by a later
//! graph phase.

use std::collections::{HashMap, HashSet};

use crate::cfg_validation::Dominance;

use super::{
    MonomorphicLIRArrayBoundsEvidence, MonomorphicLIRArrayID, MonomorphicLIRBlock,
    MonomorphicLIRBlockID, MonomorphicLIRBranchDestination, MonomorphicLIRCallable,
    MonomorphicLIRCompilerOperationKind, MonomorphicLIREnumID, MonomorphicLIRExternalCallable,
    MonomorphicLIRForeignFunctionID, MonomorphicLIRForeignSymbolContractID, MonomorphicLIRFunction,
    MonomorphicLIRFunctionID, MonomorphicLIRIncomingOperand, MonomorphicLIRInstruction,
    MonomorphicLIRInstructionKind, MonomorphicLIRKernelIntrinsic, MonomorphicLIRProgram,
    MonomorphicLIRStructID, MonomorphicLIRStructuralType, MonomorphicLIRTargetIntegerType,
    MonomorphicLIRTerminatorKind, MonomorphicLIRType, MonomorphicLIRValueID,
};
use crate::LIRParameterPassingMode;
use crate::{LIRForeignABIResult, LIRForeignABIValueType};

fn assert_contains_span(outer: lace_source::Span, inner: lace_source::Span, message: &str) {
    assert!(
        outer.source_id() == inner.source_id()
            && outer.start() <= inner.start()
            && inner.end() <= outer.end(),
        "{message}",
    );
}

/// Common logical-type view used to validate both bodyless callable kinds.
trait ExternalParameter {
    fn value_type(&self) -> Option<MonomorphicLIRType>;
}

impl ExternalParameter for super::MonomorphicLIRForeignFunctionSignatureParameter {
    fn value_type(&self) -> Option<MonomorphicLIRType> {
        self.type_.value_type()
    }
}

impl ExternalParameter for super::MonomorphicLIRCompilerOperationParameter {
    fn value_type(&self) -> Option<MonomorphicLIRType> {
        Some(self.type_)
    }
}

/// The logical signature shared by both monomorphic bodyless callable kinds.
struct ExternalCallSignature<'a, P> {
    parameters: &'a [P],
    effects: crate::LIRCallableEffects,
    result_type: MonomorphicLIRType,
}

/// The typed use supplied by one monomorphic external-call instruction.
struct ExternalCallSite<'a> {
    arguments: &'a [MonomorphicLIRValueID],
    authorization: crate::LIRCallAuthorization,
    result_type: MonomorphicLIRType,
    use_location: ValueUseLocation,
}

impl MonomorphicLIRProgram {
    /// Proves every invariant promised to native backend clients.
    pub(super) fn assert_structural_invariants(&self) {
        self.assert_external_callable_invariants();

        // Kind-local arenas prove canonical shape identity. The combined
        // structural ledger below, rather than either arena's local ordinal,
        // proves child-first ordering across mixed tuple/Array nesting.
        let mut tuple_shapes = HashMap::new();
        for (index, tuple) in self.tuple_types.iter().enumerate() {
            assert_eq!(
                tuple.id,
                super::MonomorphicLIRTupleID::new(self.id, index),
                "a sealed tuple occupies its program-owned arena position"
            );
            assert!(
                !tuple.elements.is_empty(),
                "the empty structural product is represented by Unit"
            );
            assert!(
                tuple_shapes
                    .insert(tuple.elements.as_slice(), tuple.id)
                    .is_none(),
                "equal structural tuple shapes share one canonical identity"
            );
            for element in &tuple.elements {
                self.assert_logical_type_belongs(*element);
            }
        }
        let mut array_shapes = HashMap::new();
        for (index, array) in self.array_types.iter().enumerate() {
            assert_eq!(
                array.id,
                super::MonomorphicLIRArrayID::new(self.id, index),
                "a sealed Array occupies its program-owned arena position"
            );
            assert!(array.count >= 0, "a sealed Array count is nonnegative");
            self.assert_logical_type_belongs(array.element);
            assert!(
                array_shapes
                    .insert((array.count, array.element), array.id)
                    .is_none(),
                "equal fixed-array shapes share one canonical identity"
            );
        }

        let mut structural_positions = HashMap::new();
        for (position, structural) in self.structural_types.iter().enumerate() {
            assert!(
                structural_positions.insert(*structural, position).is_none(),
                "each structural identity appears once in dependency order"
            );
            let children: &[MonomorphicLIRType] = match structural {
                MonomorphicLIRStructuralType::Tuple(tuple) => self
                    .tuple_type(*tuple)
                    .expect("a structural tuple ledger entry belongs to this program")
                    .elements(),
                MonomorphicLIRStructuralType::Array(array) => std::slice::from_ref(
                    &self
                        .array_type(*array)
                        .expect("a structural Array ledger entry belongs to this program")
                        .element,
                ),
            };
            for child in children {
                let child = match child {
                    MonomorphicLIRType::Tuple(tuple) => {
                        Some(MonomorphicLIRStructuralType::Tuple(*tuple))
                    }
                    MonomorphicLIRType::Array(array) => {
                        Some(MonomorphicLIRStructuralType::Array(*array))
                    }
                    _ => None,
                };
                if let Some(child) = child {
                    assert!(
                        structural_positions
                            .get(&child)
                            .is_some_and(|child_position| *child_position < position),
                        "a structural child descriptor precedes its parent"
                    );
                }
            }
        }
        assert_eq!(
            structural_positions.len(),
            self.tuple_types.len() + self.array_types.len(),
            "the combined ledger contains every retained tuple and Array exactly once",
        );

        for (index, definition) in self.enum_definitions.iter().enumerate() {
            assert_eq!(
                definition.id,
                MonomorphicLIREnumID::new(self.id, index),
                "a sealed enum occupies its program-owned arena position",
            );
            assert!(
                !definition.display_name.is_empty(),
                "a sealed enum has nonempty diagnostic spelling",
            );
            assert_eq!(
                definition.cases.len(),
                definition.indexed_case_count,
                "a sealed enum retains every indexed case",
            );
            let mut names = HashSet::new();
            for (ordinal, case) in definition.cases.iter().enumerate() {
                assert_eq!(
                    case.id.enumeration(),
                    definition.id,
                    "a sealed enum case retains its exact nominal owner",
                );
                assert_eq!(
                    case.id.ordinal(),
                    ordinal,
                    "sealed enum cases preserve flattened declaration order",
                );
                assert!(!case.name.is_empty(), "a sealed enum case has a name");
                assert!(
                    names.insert(case.name.as_str()),
                    "sealed enum case names are unique within one owner",
                );
                assert_contains_span(
                    case.source_span,
                    case.name_span,
                    "a sealed enum case span contains its written name",
                );
                for (slot_ordinal, slot) in case.payload.iter().enumerate() {
                    assert_eq!(
                        slot.id.case(),
                        case.id,
                        "a sealed payload slot retains its exact case owner",
                    );
                    assert_eq!(
                        slot.id.ordinal(),
                        slot_ordinal,
                        "sealed payload slots preserve declaration order",
                    );
                    if let Some(label) = &slot.external_label {
                        assert!(!label.is_empty(), "a sealed payload label is nonempty");
                    }
                    assert_contains_span(
                        case.source_span,
                        slot.declaration_evidence_span,
                        "a sealed case span contains each payload position",
                    );
                    assert_contains_span(
                        case.source_span,
                        slot.type_expression_span,
                        "a sealed case span contains each written payload type",
                    );
                    self.assert_logical_type_belongs(slot.declared_type);
                    assert_eq!(
                        self.enum_payload_slot(slot.id).map(|stored| stored.id),
                        Some(slot.id),
                        "a sealed payload identity resolves exactly",
                    );
                }
            }
            let mut previous_ordinal = None;
            let mut runtime_cases = HashSet::new();
            for case in &definition.runtime_possible_cases {
                definition
                    .case(*case)
                    .expect("a runtime-possible case belongs to its complete sealed enum");
                assert!(
                    runtime_cases.insert(*case),
                    "a runtime-possible sealed case appears once",
                );
                assert!(
                    previous_ordinal.is_none_or(|previous| previous < case.ordinal()),
                    "runtime-possible sealed cases preserve source declaration order",
                );
                previous_ordinal = Some(case.ordinal());
            }
        }

        // The complete nominal arena must be authoritative before a field or
        // function type resolves through it. Validation therefore inventories
        // definitions by their program-owned positions first, then checks the
        // complete transitive field graph independently of declaration order.
        for (index, definition) in self.struct_definitions.iter().enumerate() {
            assert_eq!(
                definition.id,
                MonomorphicLIRStructID::new(self.id, index),
                "a sealed struct occupies its program-owned arena position"
            );
        }
        for definition in &self.struct_definitions {
            assert!(
                !definition.display_name.is_empty(),
                "a sealed struct has nonempty diagnostic spelling"
            );
            assert_eq!(
                self.struct_definition_for_constructor(definition.constructor())
                    .map(|resolved| resolved.id),
                Some(definition.id),
                "a sealed constructor resolves one-to-one to its nominal definition"
            );
            assert_eq!(
                definition.fields.len(),
                definition.indexed_field_count,
                "a sealed nominal definition retains every indexed stored field"
            );
            let mut names = HashSet::new();
            for (ordinal, field) in definition.fields.iter().enumerate() {
                assert_eq!(
                    field.id.structure(),
                    definition.id,
                    "a sealed stored field belongs to its enclosing nominal definition"
                );
                assert_eq!(
                    field.id.ordinal(),
                    ordinal,
                    "a sealed stored field identity preserves declaration order"
                );
                assert!(
                    names.insert(field.name.as_str()),
                    "a sealed nominal definition has unique field names"
                );
                self.assert_logical_type_belongs(field.type_);
            }
        }
        for (index, function) in self.functions.iter().enumerate() {
            assert_eq!(
                function.id,
                MonomorphicLIRFunctionID::new(self.id, index),
                "a sealed function occupies its program-owned arena position"
            );
            for parameter in &function.parameters {
                self.assert_type_belongs(parameter.type_);
            }
            self.assert_type_belongs(function.logical_result_type);
            self.assert_type_belongs(function.return_type);
            for block in &function.blocks {
                for parameter in &block.parameters {
                    self.assert_type_belongs(parameter.type_);
                }
                for instruction in &block.instructions {
                    self.assert_type_belongs(instruction.result_type);
                }
            }
        }
        self.assert_acyclic_nominal_containment();
        for function in &self.functions {
            FunctionValidator::new(self, function).validate();
        }

        for root in &self.roots {
            self.function(*root)
                .expect("a monomorphic root belongs to its sealed program");
        }
    }

    /// Proves the complete bodyless-callable publication contract.
    ///
    /// These records are backend authority in their own right: validation
    /// therefore re-derives ABI normalization and authenticated target
    /// signatures instead of trusting the private specialization draft.
    fn assert_external_callable_invariants(&self) {
        let mut symbol_names = HashSet::new();
        for (index, contract) in self.foreign_symbol_contracts.iter().enumerate() {
            assert_eq!(
                contract.id,
                MonomorphicLIRForeignSymbolContractID::new(self.id, index),
                "a reachable foreign symbol contract occupies its program-owned arena position"
            );
            assert_eq!(
                contract.target_description, self.target_description,
                "a reachable foreign symbol contract retains the sealed program target"
            );
            assert!(
                symbol_names.insert(contract.symbol.as_bytes()),
                "reachable foreign symbol contracts have unique exact byte names"
            );
        }

        let mut referenced_symbols = HashSet::new();
        for (index, foreign) in self.foreign_functions.iter().enumerate() {
            assert_eq!(
                foreign.id,
                MonomorphicLIRForeignFunctionID::new(self.id, index),
                "a sealed foreign function occupies its program-owned arena position"
            );
            assert!(
                !foreign.display_name.is_empty(),
                "a sealed foreign function has nonempty diagnostic spelling"
            );
            let contract = self
                .foreign_symbol_contract(foreign.linkage.symbol_contract)
                .expect(
                    "a foreign linkage names a canonical symbol contract in its sealed program",
                );
            referenced_symbols.insert(contract.id);
            assert_eq!(
                foreign.parameters.len(),
                foreign.signature.parameters.len(),
                "foreign source metadata and its logical signature have equal arity"
            );
            for (ordinal, (parameter, signature)) in foreign
                .parameters
                .iter()
                .zip(&foreign.signature.parameters)
                .enumerate()
            {
                assert_eq!(parameter.logical_ordinal, ordinal);
                assert_eq!(parameter.external_label, signature.external_label);
                assert_eq!(parameter.type_, signature.type_);
                if let Some(type_) = parameter.type_.value_type() {
                    self.assert_type_belongs(type_);
                }
            }
            self.assert_type_belongs(foreign.signature.result_type);
            self.assert_foreign_abi_lowering(foreign);
            assert_eq!(
                foreign
                    .abi_lowering_signature
                    .parameters()
                    .iter()
                    .map(|slot| slot.abi_type())
                    .collect::<Vec<_>>(),
                contract.compatibility_signature.parameter_types(),
                "a canonical symbol compatibility view erases only logical ordinals"
            );
            assert_eq!(
                foreign.abi_lowering_signature.result(),
                contract.compatibility_signature.result(),
                "a canonical symbol contract retains the declaration's ABI result"
            );
        }
        assert_eq!(
            referenced_symbols.len(),
            self.foreign_symbol_contracts.len(),
            "every reachable foreign symbol contract has a reachable declaration"
        );

        for (index, operation) in self.compiler_operations.iter().enumerate() {
            assert_eq!(
                operation.id,
                super::MonomorphicLIRCompilerOperationID::new(self.id, index),
                "a sealed compiler operation occupies its program-owned arena position"
            );
            let authenticated = match operation.kind {
                MonomorphicLIRCompilerOperationKind::Target(
                    crate::MonomorphicLIRTargetOperationKind::CEqual,
                ) => {
                    let c_int =
                        MonomorphicLIRType::TargetInteger(MonomorphicLIRTargetIntegerType::CInt);
                    operation.environment_module_role == lace_sema::EnvironmentModuleRole::C
                        && operation.parameters.len() == 2
                        && operation.parameters[0].external_label.as_deref() == Some("left")
                        && operation.parameters[0].type_ == c_int
                        && operation.parameters[1].external_label.as_deref() == Some("right")
                        && operation.parameters[1].type_ == c_int
                        && operation.effects == crate::LIRCallableEffects::SAFE
                        && operation.result_type == MonomorphicLIRType::Bool
                        && operation.scalar_outcome.is_none()
                        && operation.scalar_range.is_none()
                }
                MonomorphicLIRCompilerOperationKind::ScalarBoundary(kind) => {
                    self.scalar_boundary_contract_is_exact(operation, kind)
                }
            };
            assert!(
                authenticated,
                "a sealed compiler operation retains its authenticated callable contract"
            );
            for parameter in &operation.parameters {
                self.assert_type_belongs(parameter.type_);
            }
            self.assert_type_belongs(operation.result_type);
        }

        let mut foreign_seen = HashSet::new();
        let mut compiler_operations_seen = HashSet::new();
        for external in &self.reachable_external_callables {
            match external {
                MonomorphicLIRExternalCallable::ForeignFunction(id) => {
                    self.foreign_function(*id)
                        .expect("reachable external order names a sealed foreign function");
                    assert!(foreign_seen.insert(*id));
                }
                MonomorphicLIRExternalCallable::CompilerOperation(id) => {
                    self.compiler_operation(*id)
                        .expect("reachable external order names a sealed compiler operation");
                    assert!(compiler_operations_seen.insert(*id));
                }
            }
        }
        assert_eq!(foreign_seen.len(), self.foreign_functions.len());
        assert_eq!(
            compiler_operations_seen.len(),
            self.compiler_operations.len()
        );
        assert_eq!(
            self.reachable_external_callables.len(),
            self.foreign_functions.len() + self.compiler_operations.len(),
            "reachable external order contains every bodyless callable exactly once"
        );
    }

    /// Re-derives one scalar boundary's complete backend-facing contract.
    ///
    /// This check intentionally compares logical identities and target-layout
    /// evidence, not just bit widths. In particular, equal-width signed and
    /// unsigned endpoints cannot exchange predicates merely because LLVM uses
    /// the same signless integer carrier for both.
    fn scalar_boundary_contract_is_exact(
        &self,
        operation: &super::MonomorphicLIRCompilerOperation,
        kind: super::MonomorphicLIRScalarBoundaryOperation,
    ) -> bool {
        let [parameter] = operation.parameters.as_slice() else {
            return false;
        };
        let Some(range) = operation.scalar_range else {
            return false;
        };
        if operation.environment_module_role != kind.environment_module_role()
            || parameter.external_label.is_some()
            || operation.effects != crate::LIRCallableEffects::SAFE
            || range != kind.expected_range(self.target_description)
            || !Self::scalar_domain_matches_type(range.source(), parameter.type_)
        {
            return false;
        }

        if kind == super::MonomorphicLIRScalarBoundaryOperation::CoreInt32FromByte {
            return operation.scalar_outcome.is_none()
                && Self::scalar_domain_matches_type(range.destination(), operation.result_type);
        }

        let Some(evidence) = operation.scalar_outcome else {
            return false;
        };
        if operation.result_type != MonomorphicLIRType::Enum(evidence.result_enum()) {
            return false;
        }
        let Some(result) = self.enum_definition(evidence.result_enum()) else {
            return false;
        };
        let Some(error) = self.enum_definition(evidence.integer_conversion_error_enum()) else {
            return false;
        };
        let Some(success) = result.case(evidence.success_case()) else {
            return false;
        };
        let Some(failure) = result.case(evidence.failure_case()) else {
            return false;
        };
        let [success_payload] = success.payload() else {
            return false;
        };
        let [failure_payload] = failure.payload() else {
            return false;
        };
        let Some(below) = error.case(evidence.below_minimum_case()) else {
            return false;
        };
        let Some(above) = error.case(evidence.above_maximum_case()) else {
            return false;
        };

        result.cases().len() == 2
            && error.cases().len() == 2
            && success.id() != failure.id()
            && below.id() != above.id()
            && success.name() == "Success"
            && failure.name() == "Failure"
            && below.name() == "BelowMinimum"
            && above.name() == "AboveMaximum"
            && success_payload.id() == evidence.success_payload()
            && failure_payload.id() == evidence.failure_payload()
            && success_payload.external_label().is_none()
            && failure_payload.external_label().is_none()
            && Self::scalar_domain_matches_type(range.destination(), success_payload.type_())
            && failure_payload.type_()
                == MonomorphicLIRType::Enum(evidence.integer_conversion_error_enum())
            && below.payload().is_empty()
            && above.payload().is_empty()
    }

    fn scalar_domain_matches_type(
        domain: super::MonomorphicLIRScalarIntegerDomain,
        type_: MonomorphicLIRType,
    ) -> bool {
        match domain {
            super::MonomorphicLIRScalarIntegerDomain::Byte => type_ == MonomorphicLIRType::Byte,
            super::MonomorphicLIRScalarIntegerDomain::Int32 => type_ == MonomorphicLIRType::Int32,
            super::MonomorphicLIRScalarIntegerDomain::LaceInt(_) => {
                type_ == MonomorphicLIRType::Int
            }
            super::MonomorphicLIRScalarIntegerDomain::Target { carrier, .. } => {
                type_ == MonomorphicLIRType::TargetInteger(carrier)
            }
        }
    }

    fn assert_foreign_abi_lowering(&self, foreign: &super::MonomorphicLIRForeignFunction) {
        let mut expected_parameters = Vec::new();
        for (ordinal, parameter) in foreign.signature.parameters.iter().enumerate() {
            match parameter.type_ {
                super::MonomorphicLIRForeignParameterType::Value(type_) => {
                    if let Some(abi_type) = self.foreign_abi_value_type(type_) {
                        expected_parameters.push((
                            ordinal,
                            crate::LIRForeignABIParameterProjection::Direct,
                            abi_type,
                        ));
                    }
                }
                super::MonomorphicLIRForeignParameterType::ByteRegion(_) => {
                    let c_abi = self
                        .target_description
                        .c_abi()
                        .expect("a sealed region-bearing signature retains C ABI evidence");
                    assert!(
                        c_abi.byte_regions().is_some(),
                        "a sealed region-bearing signature retains byte-region evidence",
                    );
                    expected_parameters.push((
                        ordinal,
                        crate::LIRForeignABIParameterProjection::ByteRegionAddress,
                        LIRForeignABIValueType::Pointer(c_abi.pointer()),
                    ));
                    expected_parameters.push((
                        ordinal,
                        crate::LIRForeignABIParameterProjection::ByteRegionCount,
                        LIRForeignABIValueType::Integer(c_abi.size()),
                    ));
                }
            }
        }
        assert_eq!(
            foreign.abi_lowering_signature.parameters().len(),
            expected_parameters.len()
        );
        for (slot, (ordinal, projection, abi_type)) in foreign
            .abi_lowering_signature
            .parameters()
            .iter()
            .zip(expected_parameters)
        {
            assert_eq!(
                (
                    slot.logical_parameter_ordinal(),
                    slot.projection(),
                    slot.abi_type(),
                ),
                (ordinal, projection, abi_type),
                "a foreign ABI slot maps to the exact materialized logical parameter ordinal"
            );
        }
        let expected_result = self
            .foreign_abi_value_type(foreign.signature.result_type)
            .map_or(LIRForeignABIResult::Void, LIRForeignABIResult::Direct);
        assert_eq!(foreign.abi_lowering_signature.result(), expected_result);
    }

    fn foreign_abi_value_type(&self, type_: MonomorphicLIRType) -> Option<LIRForeignABIValueType> {
        match type_ {
            MonomorphicLIRType::Unit => None,
            MonomorphicLIRType::TargetInteger(type_) => Some(LIRForeignABIValueType::Integer(
                self.target_integer_layout(type_)
                    .expect("a foreign target integer has selected ABI facts"),
            )),
            MonomorphicLIRType::TargetPointer(type_) => Some(LIRForeignABIValueType::Pointer(
                self.target_pointer_layout(type_)
                    .expect("a foreign target pointer has selected C ABI facts"),
            )),
            MonomorphicLIRType::Bool
            | MonomorphicLIRType::Byte
            | MonomorphicLIRType::String
            | MonomorphicLIRType::Int
            | MonomorphicLIRType::Int32
            | MonomorphicLIRType::Tuple(_)
            | MonomorphicLIRType::Array(_)
            | MonomorphicLIRType::Enum(_)
            | MonomorphicLIRType::Struct(_) => {
                panic!("a sealed foreign signature contains only admitted ABI carriers and Unit")
            }
        }
    }

    /// Proves ownership and any physical capability promised by a runtime type.
    fn assert_type_belongs(&self, type_: MonomorphicLIRType) {
        self.assert_logical_type_belongs(type_);
        self.assert_runtime_leaf_capability(type_);
    }

    /// Proves that one logical type resolves in this exact sealed program.
    ///
    /// Complete nominal payloads and structural descriptors may retain a child
    /// that no executable path stores. Ownership remains mandatory there, but
    /// optional target-layout capabilities do not. Runtime roots separately
    /// traverse their reachable children and re-establish those capabilities.
    fn assert_logical_type_belongs(&self, type_: MonomorphicLIRType) {
        match type_ {
            MonomorphicLIRType::TargetInteger(_)
            | MonomorphicLIRType::TargetPointer(_)
            | MonomorphicLIRType::Int
            | MonomorphicLIRType::Bool
            | MonomorphicLIRType::Byte
            | MonomorphicLIRType::String
            | MonomorphicLIRType::Unit
            | MonomorphicLIRType::Int32 => {}
            MonomorphicLIRType::Struct(structure) => {
                self.struct_definition(structure)
                    .expect("a sealed nominal type belongs to its monomorphic program");
            }
            MonomorphicLIRType::Enum(enumeration) => {
                self.enum_definition(enumeration)
                    .expect("a sealed enum type belongs to its monomorphic program");
            }
            MonomorphicLIRType::Tuple(tuple) => {
                self.tuple_type(tuple)
                    .expect("a sealed structural tuple belongs to its monomorphic program");
            }
            MonomorphicLIRType::Array(array) => {
                self.array_type(array)
                    .expect("a sealed structural Array belongs to its monomorphic program");
            }
        }
    }

    /// Proves target evidence for a scalar or pointer used at runtime.
    fn assert_runtime_leaf_capability(&self, type_: MonomorphicLIRType) {
        match type_ {
            MonomorphicLIRType::TargetInteger(type_) => {
                self.target_integer_layout(type_)
                    .expect("a sealed target integer has ABI facts in its selected target");
            }
            MonomorphicLIRType::TargetPointer(type_) => {
                self.target_pointer_layout(type_)
                    .expect("a sealed target pointer has ABI facts in its selected target");
            }
            MonomorphicLIRType::Int => {
                self.target_description
                    .lace_data_layout()
                    .expect("a sealed Lace Int has selected-target data layout");
            }
            MonomorphicLIRType::String => {
                self.target_description
                    .lace_data_layout()
                    .expect("a sealed String count has selected-target Lace Int layout");
            }
            MonomorphicLIRType::Bool
            | MonomorphicLIRType::Byte
            | MonomorphicLIRType::Unit
            | MonomorphicLIRType::Int32
            | MonomorphicLIRType::Struct(_)
            | MonomorphicLIRType::Enum(_)
            | MonomorphicLIRType::Tuple(_)
            | MonomorphicLIRType::Array(_) => {}
        }
    }

    /// Recomputes runtime by-value containment at the publication boundary.
    ///
    /// Complete payload metadata may retain a nominal definition that is
    /// reachable only through an impossible case. Such a definition need not
    /// have a runtime layout. Roots therefore come from actual callable and SSA
    /// types; traversal then follows every struct field and only the
    /// runtime-possible payloads of an enum. Repeating that proof here ensures
    /// every runtime-used definition admits a finite physical layout without
    /// mistaking source-complete metadata for storage.
    fn assert_acyclic_nominal_containment(&self) {
        let mut enum_states = vec![NominalTraversalState::Unvisited; self.enum_definitions.len()];
        let mut struct_states =
            vec![NominalTraversalState::Unvisited; self.struct_definitions.len()];

        for foreign in &self.foreign_functions {
            for parameter in &foreign.signature.parameters {
                if let Some(type_) = parameter.type_.value_type() {
                    visit_contained_type(self, type_, &mut enum_states, &mut struct_states);
                }
            }
            visit_contained_type(
                self,
                foreign.signature.result_type,
                &mut enum_states,
                &mut struct_states,
            );
        }
        for operation in &self.compiler_operations {
            for parameter in &operation.parameters {
                visit_contained_type(self, parameter.type_, &mut enum_states, &mut struct_states);
            }
            visit_contained_type(
                self,
                operation.result_type,
                &mut enum_states,
                &mut struct_states,
            );
        }
        for function in &self.functions {
            for parameter in &function.parameters {
                visit_contained_type(self, parameter.type_, &mut enum_states, &mut struct_states);
            }
            visit_contained_type(
                self,
                function.logical_result_type,
                &mut enum_states,
                &mut struct_states,
            );
            visit_contained_type(
                self,
                function.return_type,
                &mut enum_states,
                &mut struct_states,
            );
            for block in &function.blocks {
                for parameter in &block.parameters {
                    visit_contained_type(
                        self,
                        parameter.type_,
                        &mut enum_states,
                        &mut struct_states,
                    );
                }
                for instruction in &block.instructions {
                    visit_contained_type(
                        self,
                        instruction.result_type,
                        &mut enum_states,
                        &mut struct_states,
                    );
                }
            }
        }
    }
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum NominalTraversalState {
    Unvisited,
    Visiting,
    Visited,
}

fn visit_struct_definition(
    program: &MonomorphicLIRProgram,
    structure: MonomorphicLIRStructID,
    enum_states: &mut [NominalTraversalState],
    struct_states: &mut [NominalTraversalState],
) {
    let definition = program
        .struct_definition(structure)
        .expect("nominal containment visits only program-owned definitions");
    assert!(
        definition.requires_runtime_layout,
        "every struct reached from a runtime-layout root carries physical-layout evidence",
    );
    match struct_states[structure.index()] {
        NominalTraversalState::Visited => return,
        NominalTraversalState::Visiting => {
            panic!("sealed nominal by-value containment is acyclic")
        }
        NominalTraversalState::Unvisited => {}
    }
    struct_states[structure.index()] = NominalTraversalState::Visiting;
    for field in &definition.fields {
        visit_contained_type(program, field.type_, enum_states, struct_states);
    }
    struct_states[structure.index()] = NominalTraversalState::Visited;
}

/// Follows only enum cases that can contribute a runtime payload.
fn visit_enum_definition(
    program: &MonomorphicLIRProgram,
    enumeration: MonomorphicLIREnumID,
    enum_states: &mut [NominalTraversalState],
    struct_states: &mut [NominalTraversalState],
) {
    let definition = program
        .enum_definition(enumeration)
        .expect("enum containment visits only program-owned definitions");
    assert!(
        definition.requires_runtime_layout,
        "every enum reached from a runtime-layout root carries physical-layout evidence",
    );
    match enum_states[enumeration.index()] {
        NominalTraversalState::Visited => return,
        NominalTraversalState::Visiting => {
            panic!("sealed nominal by-value containment is acyclic")
        }
        NominalTraversalState::Unvisited => {}
    }
    enum_states[enumeration.index()] = NominalTraversalState::Visiting;
    for case in &definition.runtime_possible_cases {
        let case = definition
            .case(*case)
            .expect("runtime containment uses one complete sealed case");
        for slot in &case.payload {
            visit_contained_type(program, slot.declared_type, enum_states, struct_states);
        }
    }
    enum_states[enumeration.index()] = NominalTraversalState::Visited;
}

/// Follows nominal containment through transparent structural tuple shapes.
fn visit_contained_type(
    program: &MonomorphicLIRProgram,
    type_: MonomorphicLIRType,
    enum_states: &mut [NominalTraversalState],
    struct_states: &mut [NominalTraversalState],
) {
    program.assert_runtime_leaf_capability(type_);
    match type_ {
        MonomorphicLIRType::Struct(contained) => {
            visit_struct_definition(program, contained, enum_states, struct_states);
        }
        MonomorphicLIRType::Enum(contained) => {
            visit_enum_definition(program, contained, enum_states, struct_states);
        }
        MonomorphicLIRType::Tuple(tuple) => {
            let tuple = program
                .tuple_type(tuple)
                .expect("nominal containment traverses program-owned tuple shapes");
            assert!(
                tuple.requires_runtime_layout,
                "every tuple reached from a runtime-layout root carries physical-layout evidence",
            );
            for element in tuple.elements() {
                visit_contained_type(program, *element, enum_states, struct_states);
            }
        }
        MonomorphicLIRType::Array(array) => {
            let array = program
                .array_type(array)
                .expect("nominal containment traverses program-owned Array shapes");
            assert!(
                array.requires_runtime_layout,
                "every Array reached from a runtime-layout root carries physical-layout evidence",
            );
            if array.requires_element_runtime_layout() {
                visit_contained_type(program, array.element(), enum_states, struct_states);
            }
        }
        MonomorphicLIRType::Bool
        | MonomorphicLIRType::Byte
        | MonomorphicLIRType::String
        | MonomorphicLIRType::Unit
        | MonomorphicLIRType::Int
        | MonomorphicLIRType::Int32
        | MonomorphicLIRType::TargetInteger(_)
        | MonomorphicLIRType::TargetPointer(_) => {}
    }
}

/// Accumulates the graph and definition facts for one sealed function.
///
/// Fields become authoritative only after their corresponding validation
/// phase. Later phases consume these inventories rather than rediscovering
/// control flow from presentation order.
struct FunctionValidator<'program> {
    program: &'program MonomorphicLIRProgram,
    function: &'program MonomorphicLIRFunction,
    blocks: HashMap<MonomorphicLIRBlockID, &'program MonomorphicLIRBlock>,
    definitions: HashMap<MonomorphicLIRValueID, ValueDefinition>,
    predecessors: HashMap<MonomorphicLIRBlockID, Vec<MonomorphicLIRBlockID>>,
    dominance: Option<Dominance<MonomorphicLIRBlockID>>,
}

impl<'program> FunctionValidator<'program> {
    fn new(
        program: &'program MonomorphicLIRProgram,
        function: &'program MonomorphicLIRFunction,
    ) -> Self {
        Self {
            program,
            function,
            blocks: HashMap::new(),
            definitions: HashMap::new(),
            predecessors: HashMap::new(),
            dominance: None,
        }
    }

    fn validate(mut self) {
        self.validate_evidence_targets();
        self.inventory_blocks_and_definitions();
        self.resolve_control_flow();
        self.validate_entry_and_conditional_destinations();
        self.validate_edge_types_and_conditions();
        self.validate_reachability();
        self.calculate_dominance();
        self.validate_operations_and_uses();
        self.validate_foreign_byte_region_evidence_consumption();
        self.validate_outcome_contract();
    }

    /// Rechecks the internal state-threading convention over sealed types.
    ///
    /// This proof follows instruction and terminator validation so malformed
    /// executable relationships retain their most local invariant failure.
    fn validate_outcome_contract(&self) {
        let threaded_parameters = self
            .function
            .parameters
            .iter()
            .filter(|parameter| parameter.passing_mode == LIRParameterPassingMode::Inout)
            .map(|parameter| parameter.type_)
            .collect::<Vec<_>>();
        if threaded_parameters.is_empty() {
            assert_eq!(
                self.function.return_type, self.function.logical_result_type,
                "a sealed value-only function returns its logical result directly"
            );
            return;
        }

        let MonomorphicLIRType::Tuple(outcome) = self.function.return_type else {
            panic!("a sealed inout function has a structural tuple outcome")
        };
        let outcome = self
            .program
            .tuple_type(outcome)
            .expect("an inout outcome tuple belongs to its sealed program");
        let mut expected_elements = Vec::with_capacity(threaded_parameters.len() + 1);
        expected_elements.push(self.function.logical_result_type);
        expected_elements.extend(threaded_parameters);
        assert_eq!(
            outcome.elements(),
            expected_elements,
            "a sealed inout outcome retains logical result and writebacks in source order"
        );
    }

    /// Resolves descriptive dispatch targets before executable body proof.
    fn validate_evidence_targets(&self) {
        for evidence in &self.function.evidence {
            for target in &evidence.requirement_targets {
                match target {
                    MonomorphicLIRCallable::Function(target) => {
                        self.program
                            .function(*target)
                            .expect("monomorphic evidence targets its sealed program");
                    }
                    MonomorphicLIRCallable::ForeignFunction(target) => {
                        self.program
                            .foreign_function(*target)
                            .expect("monomorphic evidence targets its sealed external inventory");
                    }
                    MonomorphicLIRCallable::CompilerOperation(target) => {
                        self.program
                            .compiler_operation(*target)
                            .expect("monomorphic evidence targets its sealed external inventory");
                    }
                    MonomorphicLIRCallable::KernelIntrinsic(_) => {}
                }
            }
        }
    }

    /// Inventories every identity and type before graph relationships use them.
    fn inventory_blocks_and_definitions(&mut self) {
        for parameter in &self.function.parameters {
            self.record_definition(
                parameter.value,
                parameter.type_,
                ValueDefinitionLocation::FunctionParameter,
            );
        }

        for block in &self.function.blocks {
            assert_eq!(
                block.id.function(),
                self.function.id,
                "a sealed block belongs to its enclosing function"
            );
            assert!(
                self.blocks.insert(block.id, block).is_none(),
                "a sealed function presents each block exactly once"
            );
            assert!(
                self.predecessors.insert(block.id, Vec::new()).is_none(),
                "a sealed block receives one predecessor ledger"
            );

            for parameter in &block.parameters {
                self.record_definition(
                    parameter.value,
                    parameter.type_,
                    ValueDefinitionLocation::BlockParameter(block.id),
                );
            }
            for (ordinal, instruction) in block.instructions.iter().enumerate() {
                self.record_definition(
                    instruction.result,
                    instruction.result_type,
                    ValueDefinitionLocation::Instruction {
                        block: block.id,
                        ordinal,
                    },
                );
            }
        }
    }

    /// Resolves entry and destination identities and records all predecessors.
    fn resolve_control_flow(&mut self) {
        let entry = self.function.entry_block_id;
        assert_eq!(
            entry.function(),
            self.function.id,
            "a sealed entry block belongs to its enclosing function"
        );
        assert!(
            self.blocks.contains_key(&entry),
            "a sealed entry block resolves in its enclosing function"
        );

        for block in &self.function.blocks {
            visit_branch_destinations(&block.terminator.kind, |destination| {
                let target = destination.target;
                assert_eq!(
                    target.function(),
                    self.function.id,
                    "a sealed branch target belongs to its enclosing function"
                );
                let predecessors = self
                    .predecessors
                    .get_mut(&target)
                    .expect("a sealed branch target resolves in its enclosing function");
                if !predecessors.contains(&block.id) {
                    predecessors.push(block.id);
                }
            });
        }
    }

    /// Checks entry-only facts and the initial unambiguous conditional subset.
    fn validate_entry_and_conditional_destinations(&self) {
        let entry = self
            .blocks
            .get(&self.function.entry_block_id)
            .expect("the resolved entry remains in the block inventory");
        assert!(
            entry.parameters.is_empty(),
            "a sealed entry block has no block parameters"
        );
        assert!(
            self.predecessors
                .get(&entry.id)
                .expect("the entry block has a predecessor ledger")
                .is_empty(),
            "a sealed entry block has no predecessors"
        );

        for block in &self.function.blocks {
            if let MonomorphicLIRTerminatorKind::ConditionalBranch {
                true_destination,
                false_destination,
                ..
            } = &block.terminator.kind
            {
                assert_ne!(
                    true_destination.target, false_destination.target,
                    "a sealed conditional branch has distinct true and false destinations"
                );
            }
            if let MonomorphicLIRTerminatorKind::SwitchEnum { case_groups, .. } =
                &block.terminator.kind
            {
                assert!(
                    !case_groups.is_empty(),
                    "a sealed enum switch contains at least one case group"
                );
            }
        }
    }

    /// Checks every edge's typed interface and each conditional's Bool input.
    fn validate_edge_types_and_conditions(&self) {
        for block in &self.function.blocks {
            match &block.terminator.kind {
                MonomorphicLIRTerminatorKind::Return(_) => {}
                MonomorphicLIRTerminatorKind::Branch(destination) => {
                    self.validate_branch_destination(destination)
                }
                MonomorphicLIRTerminatorKind::ConditionalBranch {
                    condition,
                    true_destination,
                    false_destination,
                } => {
                    assert_eq!(
                        self.get_definition(*condition).type_,
                        MonomorphicLIRType::Bool,
                        "a sealed conditional branch condition has the Bool type"
                    );
                    self.validate_branch_destination(true_destination);
                    self.validate_branch_destination(false_destination);
                }
                MonomorphicLIRTerminatorKind::SwitchEnum {
                    scrutinee,
                    case_groups,
                } => {
                    let MonomorphicLIRType::Enum(enumeration) =
                        self.get_definition(*scrutinee).type_
                    else {
                        panic!("a sealed enum switch scrutinee has a nominal enum type")
                    };
                    let definition = self
                        .program
                        .enum_definition(enumeration)
                        .expect("a sealed switch scrutinee names one local enum definition");
                    let mut seen_cases = HashSet::new();
                    let mut seen_targets = HashSet::new();
                    let mut previous_group_ordinal = None;
                    for group in case_groups {
                        assert!(
                            !group.cases.is_empty(),
                            "a sealed enum switch case group is nonempty"
                        );
                        let first_ordinal = group.cases[0].ordinal();
                        assert!(
                            previous_group_ordinal.is_none_or(|ordinal| ordinal < first_ordinal),
                            "sealed enum switch groups retain canonical first-case order"
                        );
                        previous_group_ordinal = Some(first_ordinal);
                        assert!(
                            seen_targets.insert(group.destination.target),
                            "each sealed enum switch group selects a distinct CFG edge"
                        );
                        let mut previous_ordinal = None;
                        for case in &group.cases {
                            assert_eq!(
                                case.enumeration(),
                                enumeration,
                                "every sealed switch case belongs to the scrutinee's exact enum"
                            );
                            self.program
                                .enum_case(*case)
                                .expect("every sealed switch case resolves exactly");
                            assert!(
                                definition.runtime_possible_cases.contains(case),
                                "every sealed enum switch case is runtime-possible",
                            );
                            assert!(
                                previous_ordinal.is_none_or(|ordinal| ordinal < case.ordinal()),
                                "cases inside one sealed switch group retain canonical order"
                            );
                            assert!(
                                seen_cases.insert(*case),
                                "sealed enum switch groups are pairwise disjoint"
                            );
                            previous_ordinal = Some(case.ordinal());
                        }
                        self.validate_enum_switch_destination(group);
                    }
                    assert_eq!(
                        seen_cases.len(),
                        definition.runtime_possible_cases().len(),
                        "a sealed enum switch covers every runtime-possible case exactly once"
                    );
                    for case in definition.runtime_possible_cases() {
                        assert!(
                            seen_cases.contains(case),
                            "a sealed enum switch exhausts its runtime-possible case inventory"
                        );
                    }
                }
                MonomorphicLIRTerminatorKind::Unreachable { source } => {
                    let MonomorphicLIRType::Enum(enumeration) = self.get_definition(*source).type_
                    else {
                        panic!("a sealed unreachable source has a nominal enum type")
                    };
                    let definition = self
                        .program
                        .enum_definition(enumeration)
                        .expect("a sealed unreachable source names one local enum definition");
                    assert!(
                        definition.runtime_possible_cases().is_empty(),
                        "a sealed unreachable terminator consumes an uninhabited enum value"
                    );
                }
                MonomorphicLIRTerminatorKind::Trap => {
                    self.validate_trap_terminator(block);
                }
            }
        }
    }

    /// Confirms that sealed abrupt termination retains its exact kernel call.
    fn validate_trap_terminator(&self, block: &MonomorphicLIRBlock) {
        let instruction = block
            .instructions
            .last()
            .expect("a sealed trap terminator follows one call instruction");
        assert!(
            matches!(
                instruction.kind,
                MonomorphicLIRInstructionKind::Call {
                    callable: MonomorphicLIRCallable::KernelIntrinsic(
                        MonomorphicLIRKernelIntrinsic::Trap
                    ),
                    ref arguments,
                    ..
                } if arguments.is_empty()
            ),
            "a sealed trap terminator immediately follows the exact argument-free kernel trap call"
        );
    }

    fn validate_branch_destination(&self, destination: &MonomorphicLIRBranchDestination) {
        let target = self
            .blocks
            .get(&destination.target)
            .expect("resolved branch destinations remain in the block inventory");
        assert_eq!(
            destination.incoming.len(),
            target.parameters.len(),
            "a sealed branch supplies exactly one operand per target parameter"
        );
        for (incoming, parameter) in destination.incoming.iter().zip(&target.parameters) {
            let MonomorphicLIRIncomingOperand::Value(argument) = incoming else {
                panic!("an ordinary sealed edge carries only existing SSA values")
            };
            assert_eq!(
                self.get_definition(*argument).type_,
                parameter.type_,
                "a sealed branch argument has its target parameter's type"
            );
        }
    }

    /// Checks an exact enum edge that may produce selected payload slots.
    fn validate_enum_switch_destination(&self, group: &super::MonomorphicLIREnumSwitchCaseGroup) {
        let destination = &group.destination;
        let target = self
            .blocks
            .get(&destination.target)
            .expect("resolved enum-switch destinations remain in the block inventory");
        assert_eq!(
            destination.incoming.len(),
            target.parameters.len(),
            "a sealed enum-switch edge supplies one operand per target parameter",
        );
        let exact_case = (group.cases.len() == 1).then(|| group.cases[0]);
        let mut previous_payload_ordinal = None;
        for (incoming, parameter) in destination.incoming.iter().zip(&target.parameters) {
            let incoming_type = match incoming {
                MonomorphicLIRIncomingOperand::Value(value) => self.get_definition(*value).type_,
                MonomorphicLIRIncomingOperand::Payload(slot_id) => {
                    let case = exact_case.expect(
                        "only a singleton exact-case sealed edge may produce payload values",
                    );
                    assert_eq!(
                        slot_id.case(),
                        case,
                        "a sealed switch payload belongs to its selected exact case",
                    );
                    assert!(
                        previous_payload_ordinal.is_none_or(|ordinal| ordinal < slot_id.ordinal()),
                        "sealed switch payload operands retain declaration-slot order",
                    );
                    previous_payload_ordinal = Some(slot_id.ordinal());
                    self.program
                        .enum_payload_slot(*slot_id)
                        .expect("a sealed switch payload names one exact local slot")
                        .declared_type
                }
            };
            assert_eq!(
                incoming_type, parameter.type_,
                "a sealed switch incoming operand has its target parameter's exact type",
            );
        }
    }

    /// Proves every presented block participates in executable control flow.
    fn validate_reachability(&self) {
        let mut reachable = HashSet::new();
        let mut pending = vec![self.function.entry_block_id];
        while let Some(block_id) = pending.pop() {
            if !reachable.insert(block_id) {
                continue;
            }
            let block = self
                .blocks
                .get(&block_id)
                .expect("reachable block IDs were resolved before traversal");
            visit_branch_destinations(&block.terminator.kind, |destination| {
                pending.push(destination.target())
            });
        }
        assert_eq!(
            reachable.len(),
            self.blocks.len(),
            "every sealed block is reachable from the function entry"
        );
    }

    fn calculate_dominance(&mut self) {
        self.dominance = Some(Dominance::calculate(
            self.function.entry_block_id,
            self.blocks.keys().copied(),
            &self.predecessors,
            MonomorphicLIRBlockID::index,
        ));
    }

    /// Validates executable operations and proves availability at every use.
    fn validate_operations_and_uses(&self) {
        for block in &self.function.blocks {
            for (ordinal, instruction) in block.instructions.iter().enumerate() {
                self.validate_instruction(
                    instruction,
                    ValueUseLocation::Instruction {
                        block: block.id,
                        ordinal,
                    },
                );
            }
            self.validate_terminator(block);
        }
    }

    fn validate_instruction(
        &self,
        instruction: &MonomorphicLIRInstruction,
        use_location: ValueUseLocation,
    ) {
        match &instruction.kind {
            MonomorphicLIRInstructionKind::UnitConstant => assert_eq!(
                instruction.result_type,
                MonomorphicLIRType::Unit,
                "a sealed Unit constant has the Unit result type"
            ),
            MonomorphicLIRInstructionKind::BooleanConstant(_) => assert_eq!(
                instruction.result_type,
                MonomorphicLIRType::Bool,
                "a sealed Boolean constant has the Bool result type"
            ),
            MonomorphicLIRInstructionKind::IntegerConstant(value) => {
                match instruction.result_type {
                    MonomorphicLIRType::Byte => assert!(
                        (0..=255).contains(value),
                        "a sealed Core.Byte constant fits the exact unsigned octet range"
                    ),
                    MonomorphicLIRType::Int => assert!(
                        self.program
                            .target_description()
                            .lace_data_layout()
                            .expect("a sealed Lace Int has selected-target data layout")
                            .int()
                            .contains_i128(*value),
                        "a sealed Int constant fits the selected target's Lace data layout"
                    ),
                    MonomorphicLIRType::Int32 => assert!(
                        i32::try_from(*value).is_ok(),
                        "a sealed Int32 constant fits the signed Int32 range"
                    ),
                    MonomorphicLIRType::TargetInteger(type_) => assert!(
                        self.program
                            .target_integer_layout(type_)
                            .expect("a sealed target integer has selected ABI facts")
                            .contains_i128(*value),
                        "a sealed target integer constant fits its selected ABI layout"
                    ),
                    MonomorphicLIRType::Bool
                    | MonomorphicLIRType::String
                    | MonomorphicLIRType::Unit
                    | MonomorphicLIRType::TargetPointer(_)
                    | MonomorphicLIRType::Tuple(_)
                    | MonomorphicLIRType::Array(_)
                    | MonomorphicLIRType::Enum(_)
                    | MonomorphicLIRType::Struct(_) => {
                        panic!("a sealed integer constant has an integer result type")
                    }
                }
            }
            MonomorphicLIRInstructionKind::StringLiteral(value) => {
                assert_eq!(
                    instruction.result_type,
                    MonomorphicLIRType::String,
                    "a sealed String literal has the Core.String result type",
                );
                assert_eq!(
                    value.utf8_code_units().len(),
                    value.utf8_code_unit_count(),
                    "a sealed String literal retains its exact explicit count",
                );
                let count = i128::try_from(value.utf8_code_unit_count())
                    .expect("a host-representable static String count fits i128");
                assert!(
                    self.program
                        .target_description()
                        .lace_data_layout()
                        .expect("sealed String values require the Lace data layout")
                        .int()
                        .contains_i128(count),
                    "a static String count fits the selected Lace Int representation",
                );
            }
            MonomorphicLIRInstructionKind::StringCodeUnitCount { operand } => {
                assert_eq!(
                    self.require_available_value(*operand, use_location),
                    MonomorphicLIRType::String,
                    "a sealed String count consumes Core.String",
                );
                assert_eq!(
                    instruction.result_type,
                    MonomorphicLIRType::Int,
                    "a sealed String count produces Lace Int",
                );
            }
            MonomorphicLIRInstructionKind::StringCodeUnit {
                operand,
                index,
                bounds_evidence,
            } => {
                assert_eq!(
                    self.require_available_value(*operand, use_location),
                    MonomorphicLIRType::String,
                    "a sealed String observation consumes Core.String",
                );
                assert_eq!(
                    self.require_available_value(*index, use_location),
                    MonomorphicLIRType::Int,
                    "a sealed String index is Lace Int",
                );
                assert_eq!(
                    instruction.result_type,
                    MonomorphicLIRType::Byte,
                    "a sealed String observation produces Core.Byte",
                );
                if let crate::LIRStringBoundsEvidence::KnownInBounds { index: known_index } =
                    bounds_evidence
                {
                    let Some(MonomorphicLIRInstructionKind::StringLiteral(value)) = self
                        .defining_instruction(*operand)
                        .map(MonomorphicLIRInstruction::kind)
                    else {
                        panic!("known sealed String bounds require a direct static operand")
                    };
                    let Some(MonomorphicLIRInstructionKind::IntegerConstant(value_index)) = self
                        .defining_instruction(*index)
                        .map(MonomorphicLIRInstruction::kind)
                    else {
                        panic!("known sealed String bounds require a direct constant index")
                    };
                    assert_eq!(
                        usize::try_from(*value_index).ok(),
                        Some(*known_index),
                        "known sealed String evidence matches its integer operand",
                    );
                    assert!(
                        *known_index < value.utf8_code_unit_count(),
                        "known sealed String evidence proves its exact index in range",
                    );
                }
            }
            MonomorphicLIRInstructionKind::ConstructTuple { elements } => {
                let MonomorphicLIRType::Tuple(tuple) = instruction.result_type else {
                    panic!("a sealed tuple construction has a structural tuple result type")
                };
                let tuple = self
                    .program
                    .tuple_type(tuple)
                    .expect("a tuple construction result belongs to its sealed program");
                assert_eq!(
                    elements.len(),
                    tuple.elements().len(),
                    "a tuple construction supplies every logical element"
                );
                for (element, expected_type) in elements.iter().zip(tuple.elements()) {
                    assert_eq!(
                        self.require_available_value(*element, use_location),
                        *expected_type,
                        "a tuple construction operand has its structural element type"
                    );
                }
            }
            MonomorphicLIRInstructionKind::ConstructArray { elements } => {
                let MonomorphicLIRType::Array(array) = instruction.result_type else {
                    panic!("a sealed Array construction has a structural Array result type")
                };
                let array = self
                    .program
                    .array_type(array)
                    .expect("an Array construction result belongs to its sealed program");
                assert_eq!(
                    usize::try_from(array.count).ok(),
                    Some(elements.len()),
                    "an Array construction supplies exactly its closed cardinality",
                );
                for element in elements {
                    assert_eq!(
                        self.require_available_value(*element, use_location),
                        array.element,
                        "an Array construction operand has its structural element type",
                    );
                }
            }
            MonomorphicLIRInstructionKind::RepeatArray { element, count } => {
                let MonomorphicLIRType::Array(array) = instruction.result_type else {
                    panic!("a repeated Array has a structural Array result type")
                };
                let array = self
                    .program
                    .array_type(array)
                    .expect("a repeated Array result belongs to its sealed program");
                assert_eq!(
                    *count,
                    usize::try_from(array.count)
                        .expect("a sealed Array count is host-representable"),
                    "a repeated Array operation retains its structural count",
                );
                assert_eq!(
                    self.require_available_value(*element, use_location),
                    array.element,
                    "a repeated Array operand has its structural element type",
                );
            }
            MonomorphicLIRInstructionKind::ArrayCount {
                array,
                evaluated_base,
            } => {
                assert_eq!(
                    instruction.result_type,
                    MonomorphicLIRType::Int,
                    "a sealed Array count has the canonical Lace Int result type",
                );
                self.program
                    .array_type(*array)
                    .expect("an Array count type belongs to its sealed program");
                if let Some(base) = evaluated_base {
                    assert_eq!(
                        self.require_available_value(*base, use_location),
                        MonomorphicLIRType::Array(*array),
                        "an evaluated Array count base has its retained structural type",
                    );
                }
            }
            MonomorphicLIRInstructionKind::CheckArrayIndex {
                array,
                index,
                bounds_evidence,
            } => {
                let array_type = self
                    .program
                    .array_type(*array)
                    .expect("an Array index check type belongs to its sealed program");
                assert!(
                    array_type.count() > 0,
                    "a sealed Array index check has at least one logical element",
                );
                assert_eq!(
                    self.require_available_value(*index, use_location),
                    MonomorphicLIRType::Int,
                    "an Array index check operand has the canonical Lace Int type",
                );
                assert_eq!(
                    instruction.result_type,
                    MonomorphicLIRType::Int,
                    "an Array index check result has the canonical Lace Int type",
                );
                match bounds_evidence {
                    MonomorphicLIRArrayBoundsEvidence::KnownInBounds { index } => assert!(
                        (0..array_type.count()).contains(index),
                        "a sealed known Array index lies within its closed count",
                    ),
                    MonomorphicLIRArrayBoundsEvidence::RuntimeGuardRequired => {}
                }
            }
            MonomorphicLIRInstructionKind::CheckForeignByteRegionBounds {
                source,
                start,
                count,
                bounds_evidence,
            } => {
                let available = self.validate_foreign_byte_region_source(*source, use_location);
                for operand in [*start, *count] {
                    assert_eq!(
                        self.require_available_value(operand, use_location),
                        MonomorphicLIRType::Int,
                        "foreign region bounds use canonical Lace Int",
                    );
                }
                assert_eq!(instruction.result_type, MonomorphicLIRType::Unit);
                let literal_value = |operand| {
                    self.defining_instruction(operand).and_then(|instruction| {
                        match instruction.kind() {
                            MonomorphicLIRInstructionKind::IntegerConstant(value) => Some(*value),
                            _ => None,
                        }
                    })
                };
                let literal_start = literal_value(*start);
                let literal_count = literal_value(*count);
                match bounds_evidence {
                    super::MonomorphicLIRForeignByteRegionBoundsEvidence::KnownInBounds {
                        start,
                        count,
                    } => {
                        let available = available.expect(
                            "known foreign region bounds retain an exact static source extent",
                        );
                        assert_eq!(
                            (Some(*start), Some(*count)),
                            (literal_start, literal_count),
                            "known foreign region evidence matches its literal operands",
                        );
                        assert!(
                            *start >= 0
                                && *count >= 0
                                && *start <= available
                                && *count <= available - *start,
                            "known foreign region bounds lie within their exact source extent",
                        );
                    }
                    super::MonomorphicLIRForeignByteRegionBoundsEvidence::RuntimeGuardRequired => {
                        assert!(
                            literal_start.is_none_or(|start| start >= 0),
                            "a runtime-guarded literal region start is nonnegative",
                        );
                        assert!(
                            literal_count.is_none_or(|count| count >= 0),
                            "a runtime-guarded literal region count is nonnegative",
                        );
                        if let Some(available) = available {
                            assert!(
                                literal_start.is_none() || literal_count.is_none(),
                                "two literal region bounds under a static source extent have a static judgment",
                            );
                            assert!(
                                literal_start.is_none_or(|start| start <= available),
                                "a literal region start is independently within the static source extent",
                            );
                            assert!(
                                literal_count.is_none_or(|count| count <= available),
                                "a literal region count is independently within the static source extent",
                            );
                        }
                    }
                }
            }
            MonomorphicLIRInstructionKind::SelectArrayElement {
                array,
                base,
                checked_index,
            } => {
                let array_type = self
                    .program
                    .array_type(*array)
                    .expect("an Array selection type belongs to its sealed program");
                assert_eq!(
                    self.require_available_value(*base, use_location),
                    MonomorphicLIRType::Array(*array),
                    "an Array selection base has its retained structural type",
                );
                self.require_same_array_checked_index(*checked_index, *array, use_location);
                assert_eq!(
                    instruction.result_type,
                    array_type.element(),
                    "an Array selection result has its structural element type",
                );
            }
            MonomorphicLIRInstructionKind::UpdateArrayElements {
                array,
                base,
                updates,
            } => {
                let array_type = self
                    .program
                    .array_type(*array)
                    .expect("an Array update type belongs to its sealed program");
                assert!(
                    !updates.is_empty(),
                    "a sealed Array update contains at least one replacement",
                );
                assert_eq!(
                    self.require_available_value(*base, use_location),
                    MonomorphicLIRType::Array(*array),
                    "an Array update base has its retained structural type",
                );
                assert_eq!(
                    instruction.result_type,
                    MonomorphicLIRType::Array(*array),
                    "an Array update result preserves its base's structural type",
                );
                let mut known_indices = HashSet::new();
                for update in updates {
                    let evidence = self.require_same_array_checked_index(
                        update.checked_index(),
                        *array,
                        use_location,
                    );
                    assert_eq!(
                        self.require_available_value(update.value(), use_location),
                        array_type.element(),
                        "an Array update replacement has the structural element type",
                    );
                    if updates.len() > 1 {
                        let MonomorphicLIRArrayBoundsEvidence::KnownInBounds { index } = evidence
                        else {
                            panic!(
                                "a batched sealed Array update uses only statically known indices"
                            )
                        };
                        assert!(
                            known_indices.insert(index),
                            "a batched sealed Array update contains pairwise-distinct indices",
                        );
                    }
                }
            }
            MonomorphicLIRInstructionKind::ProjectTupleElement { base, ordinal } => {
                let MonomorphicLIRType::Tuple(tuple) =
                    self.require_available_value(*base, use_location)
                else {
                    panic!("a sealed tuple projection base has structural tuple type")
                };
                let tuple = self
                    .program
                    .tuple_type(tuple)
                    .expect("a tuple projection base belongs to its sealed program");
                let element_type = tuple
                    .elements()
                    .get(*ordinal)
                    .copied()
                    .expect("a sealed tuple projection ordinal is in range");
                assert_eq!(
                    instruction.result_type, element_type,
                    "a tuple projection result has its selected element type"
                );
            }
            MonomorphicLIRInstructionKind::UpdateTupleElement {
                base,
                ordinal,
                value,
            } => {
                let base_type = self.require_available_value(*base, use_location);
                let MonomorphicLIRType::Tuple(tuple) = base_type else {
                    panic!("a sealed tuple update base has structural tuple type")
                };
                let tuple = self
                    .program
                    .tuple_type(tuple)
                    .expect("a tuple update base belongs to its sealed program");
                let element_type = tuple
                    .elements()
                    .get(*ordinal)
                    .copied()
                    .expect("a sealed tuple update ordinal is in range");
                assert_eq!(
                    self.require_available_value(*value, use_location),
                    element_type,
                    "a tuple update replacement has its selected element type"
                );
                assert_eq!(
                    instruction.result_type, base_type,
                    "a tuple update result preserves its base's structural type"
                );
            }
            MonomorphicLIRInstructionKind::ConstructStruct {
                constructor,
                initializers,
            } => {
                let definition = self
                    .program
                    .struct_definition_for_constructor(*constructor)
                    .expect("a sealed construction names a constructor in its program");
                assert_eq!(
                    instruction.result_type,
                    MonomorphicLIRType::Struct(definition.id),
                    "a sealed construction result has its constructor's exact nominal type"
                );
                assert_eq!(
                    initializers.len(),
                    definition.fields.len(),
                    "a sealed construction supplies every logical stored field exactly once"
                );
                for (initializer, field) in initializers.iter().zip(&definition.fields) {
                    assert_eq!(
                        initializer.field, field.id,
                        "a sealed construction initializes fields in exact declaration order"
                    );
                    assert_eq!(
                        self.require_available_value(initializer.value, use_location),
                        field.type_,
                        "a sealed construction operand has its exact field type"
                    );
                }
            }
            MonomorphicLIRInstructionKind::ConstructEnumCase { case, initializers } => {
                let definition = self
                    .program
                    .enum_definition(case.enumeration())
                    .expect("a sealed enum construction names a local nominal definition");
                let stored_case = definition
                    .case(*case)
                    .expect("a sealed enum construction retains exact case identity");
                assert!(
                    definition.runtime_possible_cases.contains(case),
                    "a sealed enum construction selects a runtime-possible case",
                );
                assert_eq!(
                    instruction.result_type,
                    MonomorphicLIRType::Enum(definition.id),
                    "a sealed enum construction has its case owner's exact nominal type",
                );
                assert_eq!(
                    initializers.len(),
                    stored_case.payload.len(),
                    "a sealed enum construction supplies every payload position exactly once",
                );
                for (initializer, slot) in initializers.iter().zip(&stored_case.payload) {
                    assert_eq!(
                        initializer.slot, slot.id,
                        "a sealed enum construction initializes payload positions in declaration order",
                    );
                    assert_eq!(
                        self.require_available_value(initializer.value, use_location),
                        slot.declared_type,
                        "a sealed enum construction operand has its exact payload type",
                    );
                }
            }
            MonomorphicLIRInstructionKind::ProjectField { base, field } => {
                let stored = self
                    .program
                    .stored_field(*field)
                    .expect("a sealed projection names an exact field in its program");
                assert_eq!(
                    self.require_available_value(*base, use_location),
                    MonomorphicLIRType::Struct(field.structure()),
                    "a sealed projection base has its field owner's exact nominal type"
                );
                assert_eq!(
                    instruction.result_type, stored.type_,
                    "a sealed projection result has its exact field type"
                );
            }
            MonomorphicLIRInstructionKind::UpdateField { base, field, value } => {
                let stored = self
                    .program
                    .stored_field(*field)
                    .expect("a sealed update names an exact field in its program");
                assert!(
                    stored.mutability.permits_replacement(),
                    "a sealed update replaces only a mutable stored field"
                );
                let owner_type = MonomorphicLIRType::Struct(field.structure());
                assert_eq!(
                    self.require_available_value(*base, use_location),
                    owner_type,
                    "a sealed update base has its field owner's exact nominal type"
                );
                assert_eq!(
                    self.require_available_value(*value, use_location),
                    stored.type_,
                    "a sealed update replacement has its exact field type"
                );
                assert_eq!(
                    instruction.result_type, owner_type,
                    "a sealed update result preserves its base's exact nominal type"
                );
            }
            MonomorphicLIRInstructionKind::ForeignCall {
                callable,
                arguments,
                authorization,
            } => {
                assert!(
                    arguments.iter().any(|argument| matches!(
                        argument,
                        super::MonomorphicLIRForeignCallArgument::ByteRegion(_)
                    )),
                    "the dedicated ForeignCall form contains at least one region",
                );
                let MonomorphicLIRCallable::ForeignFunction(target) = callable else {
                    panic!("ForeignCall targets one exact foreign declaration")
                };
                let target = self
                    .program
                    .foreign_function(*target)
                    .expect("a ForeignCall target belongs to its sealed program");
                assert_eq!(arguments.len(), target.signature.parameters.len());
                assert_eq!(
                    authorization.is_explicit(),
                    target.signature.effects.requires_unsafe_authorization(),
                );
                let mut mutable_arrays = Vec::new();
                for (argument, parameter) in arguments.iter().zip(&target.signature.parameters) {
                    match (argument, parameter.type_) {
                        (
                            super::MonomorphicLIRForeignCallArgument::Value(value),
                            super::MonomorphicLIRForeignParameterType::Value(expected),
                        ) => {
                            assert_eq!(self.require_available_value(*value, use_location), expected,)
                        }
                        (
                            super::MonomorphicLIRForeignCallArgument::ByteRegion(region),
                            super::MonomorphicLIRForeignParameterType::ByteRegion(kind),
                        ) => {
                            assert_eq!(region.kind(), kind);
                            self.validate_foreign_byte_region_source(region.source(), use_location);
                            for bound in [region.start(), region.count()] {
                                assert_eq!(
                                    self.require_available_value(bound, use_location),
                                    MonomorphicLIRType::Int,
                                );
                            }
                            assert_eq!(
                                self.require_available_value(region.bounds_check(), use_location,),
                                MonomorphicLIRType::Unit,
                            );
                            let check = self
                                .defining_instruction(region.bounds_check())
                                .expect("a region operand retains one defining bounds check");
                            let MonomorphicLIRInstructionKind::CheckForeignByteRegionBounds {
                                source,
                                start,
                                count,
                                ..
                            } = check.kind()
                            else {
                                panic!("a region evidence value is defined by its bounds check")
                            };
                            assert_eq!(
                                (*source, *start, *count),
                                (region.source(), region.start(), region.count()),
                                "a region operand consumes its exact dominating bounds proof",
                            );
                            if kind.is_mutable() {
                                mutable_arrays.push(
                                    region
                                        .source()
                                        .array()
                                        .expect("a mutable byte region is backed by an Array"),
                                );
                            }
                        }
                        _ => panic!("ForeignCall operands match logical parameter categories"),
                    }
                }
                let MonomorphicLIRType::Tuple(outcome) = instruction.result_type else {
                    panic!("ForeignCall produces one hidden outcome tuple")
                };
                let outcome = self
                    .program
                    .tuple_type(outcome)
                    .expect("ForeignCall outcome belongs to its sealed program");
                assert_eq!(outcome.elements().len(), mutable_arrays.len() + 1);
                assert_eq!(outcome.elements()[0], target.signature.result_type);
                for (element, array) in outcome.elements().iter().skip(1).zip(mutable_arrays) {
                    assert_eq!(*element, MonomorphicLIRType::Array(array));
                }
            }
            MonomorphicLIRInstructionKind::Call {
                callable: MonomorphicLIRCallable::Function(target),
                arguments,
                authorization,
            } => {
                let target = self
                    .program
                    .function(*target)
                    .expect("a monomorphic call targets its sealed program");
                assert_eq!(
                    authorization.is_explicit(),
                    target.effects.requires_unsafe_authorization(),
                    "a sealed direct-call authorization matches its target function effects"
                );
                assert_eq!(
                    arguments.len(),
                    target.parameters.len(),
                    "a sealed direct call supplies exactly one operand per target parameter"
                );
                for (argument, parameter) in arguments.iter().zip(&target.parameters) {
                    assert_eq!(
                        self.require_available_value(*argument, use_location),
                        parameter.type_,
                        "a sealed direct-call operand has its target parameter's type"
                    );
                }
                assert_eq!(
                    instruction.result_type, target.return_type,
                    "a sealed direct-call result has its target function's result type"
                );
            }
            MonomorphicLIRInstructionKind::Call {
                callable: MonomorphicLIRCallable::ForeignFunction(target),
                arguments,
                authorization,
            } => {
                let target = self
                    .program
                    .foreign_function(*target)
                    .expect("a sealed external call targets its own monomorphic program");
                self.validate_external_call(
                    ExternalCallSignature {
                        parameters: &target.signature.parameters,
                        effects: target.signature.effects,
                        result_type: target.signature.result_type,
                    },
                    ExternalCallSite {
                        arguments,
                        authorization: *authorization,
                        result_type: instruction.result_type,
                        use_location,
                    },
                );
            }
            MonomorphicLIRInstructionKind::Call {
                callable: MonomorphicLIRCallable::CompilerOperation(target),
                arguments,
                authorization,
            } => {
                let target = self
                    .program
                    .compiler_operation(*target)
                    .expect("a sealed external call targets its own monomorphic program");
                self.validate_external_call(
                    ExternalCallSignature {
                        parameters: &target.parameters,
                        effects: target.effects,
                        result_type: target.result_type,
                    },
                    ExternalCallSite {
                        arguments,
                        authorization: *authorization,
                        result_type: instruction.result_type,
                        use_location,
                    },
                );
            }
            MonomorphicLIRInstructionKind::Call {
                callable: MonomorphicLIRCallable::KernelIntrinsic(intrinsic),
                arguments,
                authorization,
            } => {
                assert_eq!(
                    *authorization,
                    crate::LIRCallAuthorization::Unmarked,
                    "a safe sealed kernel call has no redundant unsafe authorization"
                );
                let contract = intrinsic.call_contract();
                assert_eq!(
                    intrinsic.runtime_readiness(),
                    crate::LIRKernelRuntimeReadiness::Executable,
                    "a sealed kernel call has an executable native-runtime contract"
                );
                assert_eq!(
                    arguments.len(),
                    contract.parameter_types().len(),
                    "a sealed kernel call supplies exactly one operand per intrinsic parameter"
                );
                for (argument, parameter_type) in arguments.iter().zip(contract.parameter_types()) {
                    assert_eq!(
                        self.require_available_value(*argument, use_location),
                        parameter_type
                            .monomorphic_lir_type()
                            .expect("runtime readiness admits every kernel parameter type"),
                        "a sealed kernel-call operand has its intrinsic parameter type"
                    );
                }
                assert_eq!(
                    instruction.result_type,
                    contract
                        .result_type()
                        .monomorphic_lir_type()
                        .expect("runtime readiness admits the kernel result type"),
                    "a sealed kernel-call result has its intrinsic result type"
                );
            }
        }
    }

    /// Proves that region-check results are linear authorization evidence.
    ///
    /// A bounds check is deliberately not a reusable Unit computation. Each
    /// result authorizes exactly one direct foreign-region operand, and every
    /// such operand must consume a distinct result. This graph-wide check
    /// complements the per-call same-source check above: together they prevent
    /// a malformed sealed program from duplicating, dropping, or retargeting
    /// the evidence which stands between a native call and unchecked memory.
    fn validate_foreign_byte_region_evidence_consumption(&self) {
        let checks = self
            .function
            .blocks()
            .iter()
            .flat_map(MonomorphicLIRBlock::instructions)
            .filter_map(|instruction| {
                matches!(
                    instruction.kind(),
                    MonomorphicLIRInstructionKind::CheckForeignByteRegionBounds { .. }
                )
                .then_some(instruction.result())
            })
            .collect::<Vec<_>>();
        let consumers = self
            .function
            .blocks()
            .iter()
            .flat_map(MonomorphicLIRBlock::instructions)
            .flat_map(|instruction| match instruction.kind() {
                MonomorphicLIRInstructionKind::ForeignCall { arguments, .. } => arguments
                    .iter()
                    .filter_map(|argument| match argument {
                        super::MonomorphicLIRForeignCallArgument::Value(_) => None,
                        super::MonomorphicLIRForeignCallArgument::ByteRegion(region) => {
                            Some(region.bounds_check())
                        }
                    })
                    .collect::<Vec<_>>(),
                _ => Vec::new(),
            })
            .collect::<Vec<_>>();
        for check in &checks {
            assert_eq!(
                consumers
                    .iter()
                    .filter(|consumer| *consumer == check)
                    .count(),
                1,
                "one region bounds check authorizes exactly one direct region operand",
            );
        }
        assert_eq!(
            checks.len(),
            consumers.len(),
            "every direct region operand consumes one unique bounds check",
        );
    }

    fn validate_external_call<P: ExternalParameter>(
        &self,
        signature: ExternalCallSignature<'_, P>,
        call: ExternalCallSite<'_>,
    ) {
        assert_eq!(
            call.authorization.is_explicit(),
            signature.effects.requires_unsafe_authorization(),
            "a sealed external-call authorization matches its callable effects"
        );
        assert_eq!(
            call.arguments.len(),
            signature.parameters.len(),
            "a sealed external call supplies every logical parameter, including Unit"
        );
        for (argument, parameter) in call.arguments.iter().zip(signature.parameters) {
            assert_eq!(
                self.require_available_value(*argument, call.use_location),
                parameter.value_type().expect(
                    "ordinary external Call cannot target a region-bearing foreign signature",
                ),
                "a sealed external-call operand has its logical parameter type"
            );
        }
        assert_eq!(
            call.result_type, signature.result_type,
            "a sealed external-call result has its logical result type"
        );
    }

    fn validate_terminator(&self, block: &MonomorphicLIRBlock) {
        let use_location = ValueUseLocation::Terminator(block.id);
        match &block.terminator.kind {
            MonomorphicLIRTerminatorKind::Return(value) => assert_eq!(
                self.require_available_value(*value, use_location),
                self.function.return_type,
                "a sealed return operand has its function's declared result type"
            ),
            MonomorphicLIRTerminatorKind::Branch(destination) => {
                self.validate_branch_argument_uses(destination, use_location)
            }
            MonomorphicLIRTerminatorKind::ConditionalBranch {
                condition,
                true_destination,
                false_destination,
            } => {
                self.require_available_value(*condition, use_location);
                self.validate_branch_argument_uses(true_destination, use_location);
                self.validate_branch_argument_uses(false_destination, use_location);
            }
            MonomorphicLIRTerminatorKind::SwitchEnum {
                scrutinee,
                case_groups,
            } => {
                self.require_available_value(*scrutinee, use_location);
                for group in case_groups {
                    self.validate_enum_switch_incoming_uses(group, use_location);
                }
            }
            MonomorphicLIRTerminatorKind::Unreachable { source } => {
                self.require_available_value(*source, use_location);
            }
            MonomorphicLIRTerminatorKind::Trap => {}
        }
    }

    fn validate_branch_argument_uses(
        &self,
        destination: &MonomorphicLIRBranchDestination,
        use_location: ValueUseLocation,
    ) {
        for incoming in &destination.incoming {
            let MonomorphicLIRIncomingOperand::Value(value) = incoming else {
                panic!("an ordinary sealed edge carries only existing SSA values")
            };
            self.require_available_value(*value, use_location);
        }
    }

    /// Checks predecessor availability only for preexisting switch values.
    fn validate_enum_switch_incoming_uses(
        &self,
        group: &super::MonomorphicLIREnumSwitchCaseGroup,
        use_location: ValueUseLocation,
    ) {
        for incoming in &group.destination.incoming {
            match incoming {
                MonomorphicLIRIncomingOperand::Value(value) => {
                    self.require_available_value(*value, use_location);
                }
                MonomorphicLIRIncomingOperand::Payload(_) => assert_eq!(
                    group.cases.len(),
                    1,
                    "only a singleton exact-case sealed edge may produce payload values",
                ),
            }
        }
    }

    fn record_definition(
        &mut self,
        value: MonomorphicLIRValueID,
        type_: MonomorphicLIRType,
        location: ValueDefinitionLocation,
    ) {
        self.program.assert_type_belongs(type_);
        assert_eq!(
            value.function(),
            self.function.id,
            "a sealed SSA definition belongs to its containing function"
        );
        assert!(
            self.definitions
                .insert(value, ValueDefinition { type_, location })
                .is_none(),
            "a sealed function defines each SSA value exactly once"
        );
    }

    fn get_definition(&self, value: MonomorphicLIRValueID) -> ValueDefinition {
        assert_eq!(
            value.function(),
            self.function.id,
            "a sealed SSA operand belongs to its containing function"
        );
        *self
            .definitions
            .get(&value)
            .expect("every sealed SSA operand resolves to one exact definition")
    }

    /// Returns the instruction that defines an SSA value, when it has one.
    fn defining_instruction(
        &self,
        value: MonomorphicLIRValueID,
    ) -> Option<&MonomorphicLIRInstruction> {
        let definition = self.get_definition(value);
        let ValueDefinitionLocation::Instruction { block, ordinal } = definition.location else {
            return None;
        };
        Some(
            self.blocks
                .get(&block)
                .expect("an instruction definition names a resolved sealed block")
                .instructions
                .get(ordinal)
                .expect("an instruction definition names its exact sealed block ordinal"),
        )
    }

    /// Validates one sealed region source and returns its static extent, when
    /// the source itself carries compile-time extent authority.
    fn validate_foreign_byte_region_source(
        &self,
        source: super::MonomorphicLIRForeignByteRegionSource,
        use_location: ValueUseLocation,
    ) -> Option<i128> {
        match source {
            super::MonomorphicLIRForeignByteRegionSource::ReadOnlyArray { array, value }
            | super::MonomorphicLIRForeignByteRegionSource::MutableArray { array, value } => {
                let array_type = self
                    .program
                    .array_type(array)
                    .expect("a foreign region Array belongs to its sealed program");
                assert_eq!(
                    array_type.element(),
                    MonomorphicLIRType::Byte,
                    "foreign byte regions contain exactly Core.Byte",
                );
                assert_eq!(
                    self.require_available_value(value, use_location),
                    MonomorphicLIRType::Array(array),
                    "a foreign region consumes its exact source Array",
                );
                Some(array_type.count())
            }
            super::MonomorphicLIRForeignByteRegionSource::ReadOnlyString { value } => {
                assert_eq!(
                    self.require_available_value(value, use_location),
                    MonomorphicLIRType::String,
                    "a String foreign region consumes its exact Core.String descriptor",
                );
                self.defining_instruction(value)
                    .and_then(|instruction| match instruction.kind() {
                        MonomorphicLIRInstructionKind::StringLiteral(value) => Some(
                            i128::try_from(value.utf8_code_unit_count())
                                .expect("a static String extent fits i128"),
                        ),
                        _ => None,
                    })
            }
        }
    }

    /// Proves that an element operation reuses a dominating same-Array check.
    fn require_same_array_checked_index(
        &self,
        checked_index: MonomorphicLIRValueID,
        array: MonomorphicLIRArrayID,
        use_location: ValueUseLocation,
    ) -> MonomorphicLIRArrayBoundsEvidence {
        assert_eq!(
            self.require_available_value(checked_index, use_location),
            MonomorphicLIRType::Int,
            "a checked Array index has the canonical Lace Int type",
        );
        let instruction = self
            .defining_instruction(checked_index)
            .expect("an Array element operation index is produced by an instruction");
        let MonomorphicLIRInstructionKind::CheckArrayIndex {
            array: checked_array,
            bounds_evidence,
            ..
        } = instruction.kind()
        else {
            panic!("an Array element operation index is produced by CheckArrayIndex")
        };
        assert_eq!(
            *checked_array, array,
            "an Array element operation uses a same-Array checked index",
        );
        *bounds_evidence
    }

    fn require_available_value(
        &self,
        value: MonomorphicLIRValueID,
        use_location: ValueUseLocation,
    ) -> MonomorphicLIRType {
        let definition = self.get_definition(value);
        let use_block = use_location.block();
        match definition.location {
            ValueDefinitionLocation::FunctionParameter => {}
            ValueDefinitionLocation::BlockParameter(definition_block) => assert!(
                self.block_dominates(definition_block, use_block),
                "a sealed block parameter is used only where its block dominates"
            ),
            ValueDefinitionLocation::Instruction {
                block: definition_block,
                ordinal: definition_ordinal,
            } if definition_block == use_block => assert!(
                definition_ordinal < use_location.instruction_ordinal(),
                "a sealed instruction result precedes every use in its block"
            ),
            ValueDefinitionLocation::Instruction {
                block: definition_block,
                ..
            } => assert!(
                self.block_dominates(definition_block, use_block),
                "a sealed cross-block value is defined in a block that dominates its use"
            ),
        }
        definition.type_
    }

    fn block_dominates(
        &self,
        definition_block: MonomorphicLIRBlockID,
        use_block: MonomorphicLIRBlockID,
    ) -> bool {
        self.dominance
            .as_ref()
            .expect("dominance is available before validating uses")
            .block_dominates(definition_block, use_block)
    }
}

/// The type and program point at which one SSA identity becomes available.
#[derive(Clone, Copy)]
struct ValueDefinition {
    type_: MonomorphicLIRType,
    location: ValueDefinitionLocation,
}

#[derive(Clone, Copy)]
enum ValueDefinitionLocation {
    FunctionParameter,
    BlockParameter(MonomorphicLIRBlockID),
    Instruction {
        block: MonomorphicLIRBlockID,
        ordinal: usize,
    },
}

/// The program point at which one operand is consumed.
#[derive(Clone, Copy)]
enum ValueUseLocation {
    Instruction {
        block: MonomorphicLIRBlockID,
        ordinal: usize,
    },
    Terminator(MonomorphicLIRBlockID),
}

impl ValueUseLocation {
    fn block(self) -> MonomorphicLIRBlockID {
        match self {
            Self::Instruction { block, .. } | Self::Terminator(block) => block,
        }
    }

    fn instruction_ordinal(self) -> usize {
        match self {
            Self::Instruction { ordinal, .. } => ordinal,
            Self::Terminator(_) => usize::MAX,
        }
    }
}

/// Visits every outgoing edge without allocating a temporary vector.
fn visit_branch_destinations(
    terminator: &MonomorphicLIRTerminatorKind,
    mut visit: impl FnMut(&MonomorphicLIRBranchDestination),
) {
    match terminator {
        MonomorphicLIRTerminatorKind::Return(_)
        | MonomorphicLIRTerminatorKind::Unreachable { .. }
        | MonomorphicLIRTerminatorKind::Trap => {}
        MonomorphicLIRTerminatorKind::Branch(destination) => visit(destination),
        MonomorphicLIRTerminatorKind::ConditionalBranch {
            true_destination,
            false_destination,
            ..
        } => {
            visit(true_destination);
            visit(false_destination);
        }
        MonomorphicLIRTerminatorKind::SwitchEnum { case_groups, .. } => {
            for group in case_groups {
                visit(&group.destination);
            }
        }
    }
}

#[cfg(test)]
mod array_contract;
#[cfg(test)]
mod byte_contract;
#[cfg(test)]
mod cfg_contract;
#[cfg(test)]
mod enum_contract;
#[cfg(test)]
mod external_callable_contract;
#[cfg(test)]
mod foreign_byte_region_contract;
#[cfg(test)]
mod string_contract;
#[cfg(test)]
mod struct_contract;
#[cfg(test)]
mod target_integer_contract;
#[cfg(test)]
mod trap_contract;
#[cfg(test)]
mod tuple_contract;
