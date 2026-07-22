//! Private runtime-graph materialization after specialization planning.
//!
//! Planning answers which template instances exist and closes every type under
//! each instance's substitutions. Materialization performs the deliberately
//! mechanical next step: it gives every planned nominal definition, function,
//! basic block, and runtime value a fresh output-owned identity, retains the
//! concrete evidence supplied by closed frames, copies source bodies once, and
//! replaces each source identity with the exact edge chosen by the plan.
//!
//! This representation remains private until the monomorphic boundary is
//! sealed. Reachability planning has already proven runtime materializations
//! representable, so this phase emits ordinary constants and never carries a
//! symbolic compile-time operation into the executable instruction vocabulary.
//!
//! Nominal translation cannot define identities as it encounters fields: a
//! field type can name a definition that appears later. Materialization first
//! predeclares every planned struct identity, then fills their ordered fields.
//! The same rule applies recursively inside functions. Control-flow
//! translation cannot define identities as it encounters blocks:
//! a forward edge names a block that appears later, while a backedge may carry
//! a value defined in a later-presented block. Materialization therefore
//! predeclares the complete block and value identity map for each function
//! before translating any body. Every subsequent operand and destination is an
//! exact lookup, so presentation order never contributes semantic meaning.

use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicU64, Ordering};

use lace_source::Span;
use lace_target::TargetDescription;

use crate::{
    CanonicalRequirementImplementationReference, CanonicalSpecializationEnvironmentID,
    CanonicalSpecializationEnvironmentKind, CanonicalSpecializationTermID,
    CanonicalSpecializationTermKind, CanonicalSpecializationTermType, CanonicalSpecializationValue,
    CanonicalSpecializationWitnessID, GenericLIRBlock, GenericLIRBlockID,
    GenericLIRBranchDestination, GenericLIRCallableReference, GenericLIRCompileTimeIntrinsic,
    GenericLIRDeclarationID, GenericLIRFieldID, GenericLIRFunction, GenericLIRFunctionID,
    GenericLIRInstruction, GenericLIRInstructionKind, GenericLIRKernelIntrinsic, GenericLIRProgram,
    GenericLIRStoredFieldMutability, GenericLIRStructID, GenericLIRTerminatorKind,
    GenericLIRValueID, LIRCallAuthorization, LIRCallableEffects, MonomorphizationPlan,
    PlannedAggregateOperation, PlannedBlockClosure, PlannedCallable, PlannedFunctionInstance,
    PlannedFunctionInstanceID, PlannedFunctionOrigin, PlannedInstructionClosure,
    PlannedRuntimeMaterialization, PlannedStructInstanceID,
};

mod kernel_call_validation;

static NEXT_TYPE_SPECIALIZATION_DRAFT_ID: AtomicU64 = AtomicU64::new(1);

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct TypeSpecializationDraftID(u64);

/// Identifies one reachable function instance in a specialization draft.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct TypeSpecializedFunctionID {
    owner: TypeSpecializationDraftID,
    index: usize,
}

impl TypeSpecializedFunctionID {
    const fn new(owner: TypeSpecializationDraftID, index: usize) -> Self {
        Self { owner, index }
    }
}

/// Identifies one closed nominal definition in a specialization draft.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct TypeSpecializedStructID {
    owner: TypeSpecializationDraftID,
    index: usize,
}

impl TypeSpecializedStructID {
    const fn new(owner: TypeSpecializationDraftID, index: usize) -> Self {
        Self { owner, index }
    }
}

/// The canonical memberwise constructor derived from one nominal definition.
///
/// The current language subset has exactly one such constructor per struct, so
/// a typed wrapper preserves constructor meaning without a redundant arena.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct TypeSpecializedStructConstructorID(TypeSpecializedStructID);

impl TypeSpecializedStructConstructorID {
    const fn new(structure: TypeSpecializedStructID) -> Self {
        Self(structure)
    }

    pub(crate) const fn structure(self) -> TypeSpecializedStructID {
        self.0
    }
}

/// An owner-qualified stored-field identity in the specialization draft.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct TypeSpecializedFieldID {
    structure: TypeSpecializedStructID,
    ordinal: usize,
}

impl TypeSpecializedFieldID {
    const fn new(structure: TypeSpecializedStructID, ordinal: usize) -> Self {
        Self { structure, ordinal }
    }

    pub(crate) const fn structure(self) -> TypeSpecializedStructID {
        self.structure
    }

    pub(crate) const fn ordinal(self) -> usize {
        self.ordinal
    }
}

/// A basic-block identity scoped to one exact specialized function instance.
///
/// Its index is copied from the corresponding generic block's stable index; it
/// never denotes a position in a block presentation vector.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct TypeSpecializedBlockID {
    function: TypeSpecializedFunctionID,
    index: usize,
}

impl TypeSpecializedBlockID {
    const fn new(function: TypeSpecializedFunctionID, index: usize) -> Self {
        Self { function, index }
    }

    /// Returns the exact specialized function that owns this block.
    pub(crate) const fn function(self) -> TypeSpecializedFunctionID {
        self.function
    }

    /// Returns the source block's stable index within the owning function.
    pub(crate) const fn index(self) -> usize {
        self.index
    }
}

/// A runtime SSA value scoped to one exact specialized function instance.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct TypeSpecializedValueID {
    function: TypeSpecializedFunctionID,
    index: usize,
}

impl TypeSpecializedValueID {
    const fn new(function: TypeSpecializedFunctionID, index: usize) -> Self {
        Self { function, index }
    }

    /// Returns the source value's stable index within the owning function.
    pub(crate) const fn index(self) -> usize {
        self.index
    }

    /// Returns the exact specialized function that owns this SSA value.
    pub(crate) const fn function(self) -> TypeSpecializedFunctionID {
        self.function
    }
}

/// A runtime type already closed under one function instance's substitutions.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct TypeSpecializedType(CanonicalSpecializationTermID);

impl TypeSpecializedType {
    /// Returns the plan-owned canonical term that denotes this runtime type.
    pub(crate) const fn term(self) -> CanonicalSpecializationTermID {
        self.0
    }
}

/// The private, still-plan-backed graph from which monomorphic LIR is sealed.
pub(crate) struct TypeSpecializationDraft<'input> {
    id: TypeSpecializationDraftID,
    pub(crate) target_description: TargetDescription,
    pub(crate) source: &'input GenericLIRProgram,
    pub(crate) plan: &'input MonomorphizationPlan,
    pub(crate) roots: Vec<TypeSpecializedFunctionID>,
    pub(crate) structs: Vec<TypeSpecializedStructDefinition>,
    pub(crate) functions: Vec<TypeSpecializedFunction>,
}

impl TypeSpecializationDraft<'_> {
    /// Resolves a function ID only when it belongs to this exact draft.
    pub(crate) fn function(
        &self,
        id: TypeSpecializedFunctionID,
    ) -> Option<&TypeSpecializedFunction> {
        (id.owner == self.id)
            .then(|| self.functions.get(id.index))
            .flatten()
    }

    /// Resolves a nominal identity only within this exact draft.
    pub(crate) fn struct_definition(
        &self,
        id: TypeSpecializedStructID,
    ) -> Option<&TypeSpecializedStructDefinition> {
        (id.owner == self.id)
            .then(|| self.structs.get(id.index))
            .flatten()
    }

    /// Resolves the materialized nominal definition for one closed type.
    pub(crate) fn struct_definition_for_type(
        &self,
        type_: TypeSpecializedType,
    ) -> Option<&TypeSpecializedStructDefinition> {
        let planned = self.plan.struct_instance_for_type(type_.term())?;
        self.structs.get(planned.id().index())
    }

    /// Resolves an owner-qualified field through its exact nominal definition.
    pub(crate) fn stored_field(
        &self,
        id: TypeSpecializedFieldID,
    ) -> Option<&TypeSpecializedStoredField> {
        self.struct_definition(id.structure())?.field(id)
    }
}

/// One reachable, closed nominal product definition.
pub(crate) struct TypeSpecializedStructDefinition {
    pub(crate) id: TypeSpecializedStructID,
    pub(crate) planned_instance: PlannedStructInstanceID,
    pub(crate) source: GenericLIRStructID,
    pub(crate) type_: TypeSpecializedType,
    pub(crate) fields: Vec<TypeSpecializedStoredField>,
}

impl TypeSpecializedStructDefinition {
    fn field(&self, id: TypeSpecializedFieldID) -> Option<&TypeSpecializedStoredField> {
        (id.structure() == self.id)
            .then(|| self.fields.get(id.ordinal()))
            .flatten()
            .filter(|field| field.id == id)
    }
}

/// One logical stored field closed under its owning nominal instance.
pub(crate) struct TypeSpecializedStoredField {
    pub(crate) id: TypeSpecializedFieldID,
    pub(crate) source: GenericLIRFieldID,
    pub(crate) name: String,
    pub(crate) declared_type: TypeSpecializedType,
    pub(crate) mutability: GenericLIRStoredFieldMutability,
}

/// One reachable function whose types, calls, values, and CFG are concrete.
///
/// Blocks remain in generic presentation order, but entry and edges use stable
/// function-owned block IDs. Every type refers to this draft's immutable plan.
pub(crate) struct TypeSpecializedFunction {
    pub(crate) id: TypeSpecializedFunctionID,
    pub(crate) planned_instance: PlannedFunctionInstanceID,
    pub(crate) template: GenericLIRFunctionID,
    pub(crate) origin: PlannedFunctionOrigin,
    pub(crate) source_span: Option<Span>,
    pub(crate) linkage_name: String,
    pub(crate) effects: LIRCallableEffects,
    /// Closed conformance facts supplied by the instance's generic frames.
    pub(crate) evidence: Vec<CanonicalSpecializationWitnessID>,
    pub(crate) parameters: Vec<TypeSpecializedParameter>,
    pub(crate) return_type: TypeSpecializedType,
    pub(crate) entry_block_id: TypeSpecializedBlockID,
    pub(crate) blocks: Vec<TypeSpecializedBlock>,
}

impl TypeSpecializedFunction {
    /// Finds one exact block without interpreting its ID as presentation order.
    pub(crate) fn find_block(&self, id: TypeSpecializedBlockID) -> Option<&TypeSpecializedBlock> {
        self.blocks.iter().find(|block| block.id == id)
    }
}

/// One function-entry SSA definition with its closed runtime type.
pub(crate) struct TypeSpecializedParameter {
    pub(crate) value: TypeSpecializedValueID,
    pub(crate) source_declaration: GenericLIRDeclarationID,
    pub(crate) type_: TypeSpecializedType,
}

/// One basic block copied from an exact generic block identity.
#[derive(Debug, Eq, PartialEq)]
pub(crate) struct TypeSpecializedBlock {
    pub(crate) id: TypeSpecializedBlockID,
    pub(crate) display_name: Option<String>,
    pub(crate) source_span: Option<Span>,
    pub(crate) parameters: Vec<TypeSpecializedBlockParameter>,
    pub(crate) instructions: Vec<TypeSpecializedInstruction>,
    pub(crate) terminator: TypeSpecializedTerminator,
}

/// One block-entry SSA definition with its closed runtime type.
#[derive(Debug, Eq, PartialEq)]
pub(crate) struct TypeSpecializedBlockParameter {
    pub(crate) value: TypeSpecializedValueID,
    pub(crate) type_: TypeSpecializedType,
    pub(crate) source_span: Option<Span>,
}

/// One typed runtime operation and the SSA value it defines.
#[derive(Debug, Eq, PartialEq)]
pub(crate) struct TypeSpecializedInstruction {
    pub(crate) result: TypeSpecializedValueID,
    pub(crate) result_type: TypeSpecializedType,
    pub(crate) source_span: Option<Span>,
    pub(crate) kind: TypeSpecializedInstructionKind,
}

/// One runtime operation with all compile-time types and values resolved.
#[derive(Debug, Eq, PartialEq)]
pub(crate) enum TypeSpecializedInstructionKind {
    /// Materializes the payload-free singleton Unit value.
    UnitConstant,
    /// Materializes one of the two closed Bool values.
    BooleanConstant(bool),
    /// Materializes a mathematical integer under its exact logical result type.
    IntegerConstant(i128),
    /// Creates a value with one operand for every logical stored field.
    ConstructStruct {
        constructor: TypeSpecializedStructConstructorID,
        initializers: Vec<TypeSpecializedStructFieldInitializer>,
    },
    /// Reads one exact owner-qualified field from an aggregate value.
    ProjectField {
        base: TypeSpecializedValueID,
        field: TypeSpecializedFieldID,
    },
    /// Functionally replaces one exact stored field in an aggregate value.
    UpdateField {
        base: TypeSpecializedValueID,
        field: TypeSpecializedFieldID,
        value: TypeSpecializedValueID,
    },
    /// Invokes the exact target selected by specialization planning.
    Call {
        callable: TypeSpecializedCallable,
        arguments: Vec<TypeSpecializedValueID>,
        authorization: LIRCallAuthorization,
    },
}

/// One exact field/value pair supplied to a memberwise constructor.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct TypeSpecializedStructFieldInitializer {
    pub(crate) field: TypeSpecializedFieldID,
    pub(crate) value: TypeSpecializedValueID,
}

/// An exact concrete function or hidden kernel operation selected for a call.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TypeSpecializedCallable {
    Function(TypeSpecializedFunctionID),
    KernelIntrinsic(GenericLIRKernelIntrinsic),
}

/// The sole source-anchored control-flow operation ending a specialized block.
#[derive(Debug, Eq, PartialEq)]
pub(crate) struct TypeSpecializedTerminator {
    pub(crate) source_span: Option<Span>,
    pub(crate) kind: TypeSpecializedTerminatorKind,
}

/// A concrete control-flow transfer between specialized basic blocks.
#[derive(Debug, Eq, PartialEq)]
pub(crate) enum TypeSpecializedTerminatorKind {
    /// Transfers one value to the enclosing function's exit.
    Return(TypeSpecializedValueID),
    /// Transfers control and ordered arguments to one exact block.
    Branch(TypeSpecializedBranchDestination),
    /// Selects one of two destinations from a canonical Bool value.
    ConditionalBranch {
        condition: TypeSpecializedValueID,
        true_destination: TypeSpecializedBranchDestination,
        false_destination: TypeSpecializedBranchDestination,
    },
}

/// One specialized control-flow edge and its ordered SSA arguments.
#[derive(Debug, Eq, PartialEq)]
pub(crate) struct TypeSpecializedBranchDestination {
    pub(crate) target: TypeSpecializedBlockID,
    pub(crate) arguments: Vec<TypeSpecializedValueID>,
}

/// Copies all planned nominal definitions and function templates under closed types.
pub(crate) fn materialize_type_specializations<'input>(
    source: &'input GenericLIRProgram,
    plan: &'input MonomorphizationPlan,
) -> TypeSpecializationDraft<'input> {
    let raw = NEXT_TYPE_SPECIALIZATION_DRAFT_ID
        .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |next| {
            next.checked_add(1)
        })
        .expect("type-specialization draft identity space exhausted");
    let id = TypeSpecializationDraftID(raw);
    let struct_ids = plan
        .struct_instances()
        .iter()
        .enumerate()
        .map(|(index, _)| TypeSpecializedStructID::new(id, index))
        .collect::<Vec<_>>();
    let structs = plan
        .struct_instances()
        .iter()
        .map(|instance| materialize_struct_definition(source, instance, &struct_ids))
        .collect();
    let function_ids = plan
        .instances()
        .iter()
        .enumerate()
        .map(|(index, _)| TypeSpecializedFunctionID::new(id, index))
        .collect::<Vec<_>>();
    let roots = plan
        .roots()
        .iter()
        .map(|root| function_ids[root.index()])
        .collect();
    let mut linkage_names = HashSet::new();
    let functions = plan
        .instances()
        .iter()
        .map(|instance| {
            materialize_function_instance(
                source,
                plan,
                instance,
                &struct_ids,
                &function_ids,
                &mut linkage_names,
            )
        })
        .collect();
    let draft = TypeSpecializationDraft {
        id,
        target_description: plan.target_description(),
        source,
        plan,
        roots,
        structs,
        functions,
    };
    draft.assert_structural_invariants();
    draft.assert_kernel_call_contracts();
    draft
}

/// Fills one definition after the complete draft-owned nominal ID set exists.
fn materialize_struct_definition(
    source: &GenericLIRProgram,
    instance: &crate::PlannedStructInstance,
    struct_ids: &[TypeSpecializedStructID],
) -> TypeSpecializedStructDefinition {
    let id = struct_ids[instance.id().index()];
    let source_definition = source
        .struct_definition(instance.key().source())
        .expect("a planned nominal instance retains its generic-LIR definition");
    assert_eq!(source_definition.fields().len(), instance.fields().len());
    let fields = source_definition
        .fields()
        .iter()
        .zip(instance.fields())
        .map(|(field, closed)| {
            assert_eq!(closed.source(), field.id());
            TypeSpecializedStoredField {
                id: TypeSpecializedFieldID::new(id, field.id().ordinal()),
                source: field.id(),
                name: field.name().to_owned(),
                declared_type: TypeSpecializedType(closed.type_()),
                mutability: field.mutability(),
            }
        })
        .collect();
    TypeSpecializedStructDefinition {
        id,
        planned_instance: instance.id(),
        source: source_definition.id(),
        type_: TypeSpecializedType(instance.key().type_()),
        fields,
    }
}

/// Materializes one planned function without deriving meaning from body order.
///
/// The plan and generic-LIR publication seals have already established type and
/// CFG validity. This operation first declares the complete identity relation,
/// then copies the signature and body through exact lookups in that relation.
fn materialize_function_instance(
    source: &GenericLIRProgram,
    plan: &MonomorphizationPlan,
    instance: &PlannedFunctionInstance,
    struct_ids: &[TypeSpecializedStructID],
    function_ids: &[TypeSpecializedFunctionID],
    linkage_names: &mut HashSet<String>,
) -> TypeSpecializedFunction {
    let function_id = function_ids[instance.id().index()];
    let function = source
        .function(instance.key().template())
        .expect("planned templates belong to the materialized generic LIR program");
    let closure = instance.closure();
    assert_eq!(closure.parameter_types.len(), function.parameters().len());
    assert_eq!(closure.blocks.len(), function.blocks().len());

    let identities = InstanceIdentityMap::predeclare(function_id, function);
    let planned_calls = get_planned_calls_by_instruction(instance, function);
    let parameters = function
        .parameters()
        .iter()
        .zip(&closure.parameter_types)
        .map(|(parameter, type_)| TypeSpecializedParameter {
            value: identities.get_value(parameter.value()),
            source_declaration: parameter.declaration(),
            type_: TypeSpecializedType(*type_),
        })
        .collect();
    let blocks = function
        .blocks()
        .iter()
        .zip(&closure.blocks)
        .map(|(block, closed_block)| {
            materialize_block(
                block,
                closed_block,
                &identities,
                struct_ids,
                function_ids,
                &planned_calls,
            )
        })
        .collect();

    let linkage_name = specialization_linkage_name(source, plan, instance.id());
    assert!(
        linkage_names.insert(linkage_name.clone()),
        "type-specialized function linkage names are globally unique"
    );
    TypeSpecializedFunction {
        id: function_id,
        planned_instance: instance.id(),
        template: function.id(),
        origin: instance.origin(),
        source_span: function.source_span(),
        linkage_name,
        effects: function.effects(),
        evidence: environment_evidence(plan, instance.key().environment()),
        parameters,
        return_type: TypeSpecializedType(closure.return_type),
        entry_block_id: identities.get_block(function.entry_block_id()),
        blocks,
    }
}

/// Copies one basic block under the function's complete identity relation.
fn materialize_block(
    block: &GenericLIRBlock,
    closed_block: &PlannedBlockClosure,
    identities: &InstanceIdentityMap,
    struct_ids: &[TypeSpecializedStructID],
    function_ids: &[TypeSpecializedFunctionID],
    planned_calls: &HashMap<GenericLIRValueID, PlannedCallable>,
) -> TypeSpecializedBlock {
    assert_eq!(closed_block.source_block, block.id());
    assert_eq!(closed_block.parameters.len(), block.parameters().len());
    assert_eq!(closed_block.instructions.len(), block.instructions().len());

    let parameters = block
        .parameters()
        .iter()
        .zip(&closed_block.parameters)
        .map(|(parameter, closed)| {
            assert_eq!(closed.source_value, parameter.value());
            TypeSpecializedBlockParameter {
                value: identities.get_value(parameter.value()),
                type_: TypeSpecializedType(closed.type_),
                source_span: parameter.source_span(),
            }
        })
        .collect();
    let instructions = block
        .instructions()
        .iter()
        .zip(&closed_block.instructions)
        .map(|(instruction, closed)| {
            materialize_instruction(
                instruction,
                closed,
                identities,
                struct_ids,
                function_ids,
                planned_calls,
            )
        })
        .collect();
    let terminator = TypeSpecializedTerminator {
        source_span: block.terminator().source_span(),
        kind: materialize_terminator(block.terminator().kind(), identities),
    };

    TypeSpecializedBlock {
        id: identities.get_block(block.id()),
        display_name: block.display_name().map(str::to_owned),
        source_span: block.source_span(),
        parameters,
        instructions,
        terminator,
    }
}

// Instruction translation resolves two facts that are intentionally planned or
// predeclared elsewhere: calls obtain their exact selected target from the call
// map, and every operand/result obtains its output identity from the function
// identity map. The instruction's presentation position decides neither fact.
//
fn materialize_instruction(
    instruction: &GenericLIRInstruction,
    closed: &PlannedInstructionClosure,
    identities: &InstanceIdentityMap,
    struct_ids: &[TypeSpecializedStructID],
    function_ids: &[TypeSpecializedFunctionID],
    planned_calls: &HashMap<GenericLIRValueID, PlannedCallable>,
) -> TypeSpecializedInstruction {
    assert_eq!(closed.source_result, instruction.result());
    let kind = match instruction.kind() {
        GenericLIRInstructionKind::UnitConstant => {
            assert!(closed.materialization.is_none());
            assert!(closed.aggregate.is_none());
            TypeSpecializedInstructionKind::UnitConstant
        }
        GenericLIRInstructionKind::BooleanConstant(value) => {
            assert!(closed.materialization.is_none());
            assert!(closed.aggregate.is_none());
            TypeSpecializedInstructionKind::BooleanConstant(*value)
        }
        GenericLIRInstructionKind::IntegerConstant(value) => {
            assert!(closed.materialization.is_none());
            assert!(closed.aggregate.is_none());
            TypeSpecializedInstructionKind::IntegerConstant(*value)
        }
        GenericLIRInstructionKind::ConstructStruct { initializers, .. } => {
            assert!(closed.materialization.is_none());
            let Some(PlannedAggregateOperation::Construct { structure, fields }) =
                &closed.aggregate
            else {
                panic!("planned construction retains its exact nominal closure")
            };
            assert_eq!(fields.len(), initializers.len());
            let structure = struct_ids[structure.index()];
            TypeSpecializedInstructionKind::ConstructStruct {
                constructor: TypeSpecializedStructConstructorID::new(structure),
                initializers: initializers
                    .iter()
                    .zip(fields)
                    .map(|(initializer, planned_field)| {
                        assert_eq!(initializer.field(), *planned_field);
                        TypeSpecializedStructFieldInitializer {
                            field: TypeSpecializedFieldID::new(structure, planned_field.ordinal()),
                            value: identities.get_value(initializer.value()),
                        }
                    })
                    .collect(),
            }
        }
        GenericLIRInstructionKind::ProjectField { base, field } => {
            assert!(closed.materialization.is_none());
            let Some(PlannedAggregateOperation::Project {
                structure,
                field: planned_field,
            }) = closed.aggregate
            else {
                panic!("planned projection retains its exact nominal closure")
            };
            assert_eq!(*field, planned_field);
            TypeSpecializedInstructionKind::ProjectField {
                base: identities.get_value(*base),
                field: TypeSpecializedFieldID::new(
                    struct_ids[structure.index()],
                    planned_field.ordinal(),
                ),
            }
        }
        GenericLIRInstructionKind::UpdateField { base, field, value } => {
            assert!(closed.materialization.is_none());
            let Some(PlannedAggregateOperation::Update {
                structure,
                field: planned_field,
            }) = closed.aggregate
            else {
                panic!("planned update retains its exact nominal closure")
            };
            assert_eq!(*field, planned_field);
            TypeSpecializedInstructionKind::UpdateField {
                base: identities.get_value(*base),
                field: TypeSpecializedFieldID::new(
                    struct_ids[structure.index()],
                    planned_field.ordinal(),
                ),
                value: identities.get_value(*value),
            }
        }
        GenericLIRInstructionKind::MaterializeCompileTimeTerm { .. } => {
            assert!(closed.aggregate.is_none());
            let Some(PlannedRuntimeMaterialization::Int32 { value, .. }) = closed.materialization
            else {
                panic!("readiness proves every materialization representable")
            };
            TypeSpecializedInstructionKind::IntegerConstant(i128::from(value))
        }
        GenericLIRInstructionKind::Call {
            callable,
            arguments,
            authorization,
        } => {
            assert!(closed.materialization.is_none());
            assert!(closed.aggregate.is_none());
            let planned = *planned_calls
                .get(&instruction.result())
                .expect("every source call has one exact planned edge");
            let callable = match (callable, planned) {
                (GenericLIRCallableReference::Function(_), PlannedCallable::Function(target)) => {
                    TypeSpecializedCallable::Function(function_ids[target.index()])
                }
                (
                    GenericLIRCallableReference::KernelIntrinsic(source),
                    PlannedCallable::KernelIntrinsic(planned),
                ) => {
                    assert_eq!(*source, planned);
                    TypeSpecializedCallable::KernelIntrinsic(planned)
                }
                _ => panic!("planned callable kind matches its source instruction"),
            };
            TypeSpecializedInstructionKind::Call {
                callable,
                arguments: arguments
                    .iter()
                    .map(|argument| identities.get_value(*argument))
                    .collect(),
                authorization: *authorization,
            }
        }
    };
    TypeSpecializedInstruction {
        result: identities.get_value(instruction.result()),
        result_type: TypeSpecializedType(closed.result_type),
        source_span: instruction.source_span(),
        kind,
    }
}

// Terminators contain no type-level work after planning. Translation preserves
// their exact value operands and delegates each edge to destination translation.
//
fn materialize_terminator(
    source: &GenericLIRTerminatorKind,
    identities: &InstanceIdentityMap,
) -> TypeSpecializedTerminatorKind {
    match source {
        GenericLIRTerminatorKind::Return(value) => {
            TypeSpecializedTerminatorKind::Return(identities.get_value(*value))
        }
        GenericLIRTerminatorKind::Branch(destination) => TypeSpecializedTerminatorKind::Branch(
            materialize_branch_destination(destination, identities),
        ),
        GenericLIRTerminatorKind::ConditionalBranch {
            condition,
            true_destination,
            false_destination,
        } => TypeSpecializedTerminatorKind::ConditionalBranch {
            condition: identities.get_value(*condition),
            true_destination: materialize_branch_destination(true_destination, identities),
            false_destination: materialize_branch_destination(false_destination, identities),
        },
    }
}

// A destination maps its target and every argument through the same complete
// identity relation. This uniform rule covers forward edges and backedges.
//
fn materialize_branch_destination(
    source: &GenericLIRBranchDestination,
    identities: &InstanceIdentityMap,
) -> TypeSpecializedBranchDestination {
    TypeSpecializedBranchDestination {
        target: identities.get_block(source.target()),
        arguments: source
            .arguments()
            .iter()
            .map(|argument| identities.get_value(*argument))
            .collect(),
    }
}

/// Indexes planned calls by the source instruction identity they resolve.
///
/// A traversal cursor would make block presentation part of the plan/draft
/// contract. Exact instruction lookup instead permits blocks to be reordered
/// without changing which call target each instruction receives.
fn get_planned_calls_by_instruction(
    instance: &PlannedFunctionInstance,
    function: &GenericLIRFunction,
) -> HashMap<GenericLIRValueID, PlannedCallable> {
    let mut calls = HashMap::with_capacity(instance.calls().len());
    for call in instance.calls() {
        assert!(
            calls.insert(call.instruction(), call.target()).is_none(),
            "one source call instruction has exactly one planned target"
        );
    }
    let source_call_count = function
        .blocks()
        .iter()
        .flat_map(|block| block.instructions())
        .filter(|instruction| matches!(instruction.kind(), GenericLIRInstructionKind::Call { .. }))
        .count();
    assert_eq!(
        calls.len(),
        source_call_count,
        "the planned call map covers every source call exactly once"
    );
    calls
}

/// The complete source-to-specialized identity relation for one function.
///
/// Values share one source index space across function parameters, block
/// parameters, and instruction results. Blocks retain their separate stable
/// index space. Predeclaring both spaces before body translation makes every
/// operand and edge a total exact lookup, including forward edges and
/// backedges.
struct InstanceIdentityMap {
    output_function: TypeSpecializedFunctionID,
    source_function: GenericLIRFunctionID,
    blocks: HashMap<GenericLIRBlockID, TypeSpecializedBlockID>,
    values: HashMap<GenericLIRValueID, TypeSpecializedValueID>,
}

impl InstanceIdentityMap {
    /// Inventories every source block and SSA definition before translation.
    fn predeclare(
        output_function: TypeSpecializedFunctionID,
        source_function: &GenericLIRFunction,
    ) -> Self {
        let mut identities = Self {
            output_function,
            source_function: source_function.id(),
            blocks: HashMap::new(),
            values: HashMap::new(),
        };
        for parameter in source_function.parameters() {
            identities.predeclare_value(parameter.value());
        }
        for block in source_function.blocks() {
            identities.predeclare_block(block.id());
            for parameter in block.parameters() {
                identities.predeclare_value(parameter.value());
            }
            for instruction in block.instructions() {
                identities.predeclare_value(instruction.result());
            }
        }
        identities
    }

    /// Declares the specialized block with the source block's stable index.
    fn predeclare_block(&mut self, source: GenericLIRBlockID) {
        assert_eq!(
            source.function(),
            self.source_function,
            "materialized blocks originate in the copied template"
        );
        let output = TypeSpecializedBlockID::new(self.output_function, source.index());
        assert!(
            self.blocks.insert(source, output).is_none(),
            "a materialized basic block is declared once"
        );
    }

    /// Declares the specialized value with the source value's stable index.
    fn predeclare_value(&mut self, source: GenericLIRValueID) {
        assert_eq!(
            source.function(),
            self.source_function,
            "materialized values originate in the copied template"
        );
        let output = TypeSpecializedValueID::new(self.output_function, source.index());
        assert!(
            self.values.insert(source, output).is_none(),
            "a materialized SSA value is declared once"
        );
    }

    /// Resolves one exact source block through the complete inventory.
    fn get_block(&self, source: GenericLIRBlockID) -> TypeSpecializedBlockID {
        *self
            .blocks
            .get(&source)
            .expect("a source block was predeclared before control-flow translation")
    }

    /// Resolves one exact source value through the complete inventory.
    fn get_value(&self, source: GenericLIRValueID) -> TypeSpecializedValueID {
        *self
            .values
            .get(&source)
            .expect("a source value was predeclared before body translation")
    }
}

impl TypeSpecializationDraft<'_> {
    fn assert_structural_invariants(&self) {
        assert_eq!(
            self.target_description,
            self.source.target_description(),
            "a type-specialization draft retains its generic program's selected target"
        );
        assert_eq!(
            self.target_description,
            self.plan.target_description(),
            "a type-specialization draft retains its plan's selected target"
        );
        assert_eq!(self.plan.instances().len(), self.functions.len());
        assert_eq!(self.plan.struct_instances().len(), self.structs.len());

        // Nominal definitions are complete before any function body can name
        // them. Every field preserves both its source owner/ordinal and its
        // type closed under this exact planned nominal instance.
        for (index, structure) in self.structs.iter().enumerate() {
            assert_eq!(structure.id, TypeSpecializedStructID::new(self.id, index));
            assert_eq!(structure.planned_instance.index(), index);
            let planned = self
                .plan
                .struct_instance(structure.planned_instance)
                .expect("a draft nominal definition retains its planned instance");
            let source = self
                .source
                .struct_definition(structure.source)
                .expect("a draft nominal definition retains its generic-LIR source");
            assert_eq!(planned.key().source(), source.id());
            assert_eq!(structure.type_.term(), planned.key().type_());
            assert_eq!(
                self.struct_definition_for_type(structure.type_)
                    .map(|definition| definition.id),
                Some(structure.id)
            );
            assert_eq!(structure.fields.len(), source.fields().len());
            assert_eq!(structure.fields.len(), planned.fields().len());
            for ((field, source_field), closed_field) in structure
                .fields
                .iter()
                .zip(source.fields())
                .zip(planned.fields())
            {
                assert_eq!(field.id.structure(), structure.id);
                assert_eq!(field.id.ordinal(), source_field.id().ordinal());
                assert_eq!(field.source, source_field.id());
                assert_eq!(field.source, closed_field.source());
                assert_eq!(field.name, source_field.name());
                assert_eq!(field.declared_type.term(), closed_field.type_());
                assert_eq!(field.mutability, source_field.mutability());
                assert_eq!(
                    self.stored_field(field.id).map(|field| field.id),
                    Some(field.id)
                );
                self.plan
                    .term(field.declared_type.term())
                    .expect("a closed nominal field type belongs to the plan");
            }
        }

        // Each function must remain aligned with both sources of truth that
        // materialization consumes: its planned closed facts and its exact
        // generic template. Reconstructing the expected identity relation lets
        // this seal audit IDs without relying on the implementation's maps.
        //
        for (index, function) in self.functions.iter().enumerate() {
            assert_eq!(function.id, TypeSpecializedFunctionID::new(self.id, index));
            assert_eq!(function.planned_instance.index(), index);
            let source_function = self
                .source
                .function(function.template)
                .expect("a draft function retains a source-owned template");
            let planned = self
                .plan
                .instance(function.planned_instance)
                .expect("a draft function retains its planned instance");
            let closure = planned.closure();
            let identities = InstanceIdentityMap::predeclare(function.id, source_function);
            assert_eq!(function.origin, planned.origin());
            assert_eq!(function.source_span, source_function.source_span());
            assert_eq!(
                function.evidence,
                environment_evidence(self.plan, planned.key().environment()),
                "a draft retains the exact closed evidence supplied to its instance"
            );
            assert_eq!(
                function.evidence,
                planned
                    .evidence()
                    .iter()
                    .map(|evidence| evidence.witness())
                    .collect::<Vec<_>>(),
                "planned dispatch tables and materialized evidence stay positionally aligned"
            );
            for witness in &function.evidence {
                self.plan
                    .witness(*witness)
                    .expect("draft evidence belongs to the specialization plan");
            }
            self.plan
                .term(function.return_type.term())
                .expect("a draft return type belongs to its specialization plan");
            assert_eq!(
                function.parameters.len(),
                source_function.parameters().len()
            );
            for ((parameter, source_parameter), closed_type) in function
                .parameters
                .iter()
                .zip(source_function.parameters())
                .zip(&closure.parameter_types)
            {
                assert_eq!(
                    parameter.value,
                    identities.get_value(source_parameter.value())
                );
                assert_eq!(parameter.value.function(), function.id);
                assert_eq!(parameter.source_declaration, source_parameter.declaration());
                assert_eq!(parameter.type_.term(), *closed_type);
                self.plan
                    .term(parameter.type_.term())
                    .expect("a draft parameter type belongs to its specialization plan");
            }
            assert_eq!(
                function.entry_block_id,
                identities.get_block(source_function.entry_block_id())
            );
            assert_eq!(function.entry_block_id.function(), function.id);
            function
                .find_block(function.entry_block_id)
                .expect("a draft function resolves its exact entry block");

            // Blocks preserve presentation only for deterministic observation.
            // Every semantic reference is checked against stable source IDs,
            // including parameters, instruction results, and terminator edges.
            //
            assert_eq!(function.blocks.len(), source_function.blocks().len());
            for ((block, source_block), closed_block) in function
                .blocks
                .iter()
                .zip(source_function.blocks())
                .zip(&closure.blocks)
            {
                assert_eq!(closed_block.source_block, source_block.id());
                assert_eq!(block.id, identities.get_block(source_block.id()));
                assert_eq!(block.id.function(), function.id);
                assert_eq!(block.display_name.as_deref(), source_block.display_name());
                assert_eq!(block.source_span, source_block.source_span());
                assert_eq!(block.parameters.len(), source_block.parameters().len());
                assert_eq!(block.parameters.len(), closed_block.parameters.len());
                for ((parameter, source_parameter), closed_parameter) in block
                    .parameters
                    .iter()
                    .zip(source_block.parameters())
                    .zip(&closed_block.parameters)
                {
                    assert_eq!(closed_parameter.source_value, source_parameter.value());
                    assert_eq!(
                        parameter.value,
                        identities.get_value(source_parameter.value())
                    );
                    assert_eq!(parameter.type_.term(), closed_parameter.type_);
                    assert_eq!(parameter.source_span, source_parameter.source_span());
                    self.plan
                        .term(parameter.type_.term())
                        .expect("a draft block-parameter type belongs to its plan");
                }
                assert_eq!(block.instructions.len(), source_block.instructions().len());
                for ((instruction, source_instruction), closed_instruction) in block
                    .instructions
                    .iter()
                    .zip(source_block.instructions())
                    .zip(&closed_block.instructions)
                {
                    assert_eq!(
                        closed_instruction.source_result,
                        source_instruction.result()
                    );
                    assert_eq!(
                        instruction.result,
                        identities.get_value(source_instruction.result())
                    );
                    assert_eq!(
                        instruction.result_type.term(),
                        closed_instruction.result_type
                    );
                    assert_eq!(instruction.source_span, source_instruction.source_span());
                    self.plan
                        .term(instruction.result_type.term())
                        .expect("a draft result type belongs to its specialization plan");
                    match &instruction.kind {
                        TypeSpecializedInstructionKind::ConstructStruct {
                            constructor,
                            initializers,
                        } => {
                            let GenericLIRInstructionKind::ConstructStruct {
                                initializers: source_initializers,
                                ..
                            } = source_instruction.kind()
                            else {
                                panic!("a specialized construction retains its source operation")
                            };
                            let Some(PlannedAggregateOperation::Construct { structure, fields }) =
                                &closed_instruction.aggregate
                            else {
                                panic!("a specialized construction retains its planned closure")
                            };
                            let planned_structure = self
                                .structs
                                .get(structure.index())
                                .expect("a construction's planned structure was materialized");
                            assert_eq!(constructor.structure(), planned_structure.id);
                            assert_eq!(instruction.result_type, planned_structure.type_);
                            assert_eq!(initializers.len(), source_initializers.len());
                            assert_eq!(initializers.len(), fields.len());
                            for ((initializer, source_initializer), source_field) in
                                initializers.iter().zip(source_initializers).zip(fields)
                            {
                                assert_eq!(source_initializer.field(), *source_field);
                                assert_eq!(initializer.field.structure(), planned_structure.id);
                                assert_eq!(initializer.field.ordinal(), source_field.ordinal());
                                assert_eq!(
                                    initializer.value,
                                    identities.get_value(source_initializer.value())
                                );
                            }
                        }
                        TypeSpecializedInstructionKind::ProjectField { base, field } => {
                            let GenericLIRInstructionKind::ProjectField {
                                base: source_base,
                                field: source_field,
                            } = source_instruction.kind()
                            else {
                                panic!("a specialized projection retains its source operation")
                            };
                            let Some(PlannedAggregateOperation::Project {
                                structure,
                                field: planned_field,
                            }) = closed_instruction.aggregate
                            else {
                                panic!("a specialized projection retains its planned closure")
                            };
                            assert_eq!(*base, identities.get_value(*source_base));
                            assert_eq!(*source_field, planned_field);
                            assert_eq!(field.structure(), self.structs[structure.index()].id);
                            assert_eq!(field.ordinal(), planned_field.ordinal());
                            let stored = self
                                .stored_field(*field)
                                .expect("a specialized projection field resolves exactly");
                            assert_eq!(stored.source, planned_field);
                            assert_eq!(instruction.result_type, stored.declared_type);
                        }
                        TypeSpecializedInstructionKind::UpdateField { base, field, value } => {
                            let GenericLIRInstructionKind::UpdateField {
                                base: source_base,
                                field: source_field,
                                value: source_value,
                            } = source_instruction.kind()
                            else {
                                panic!("a specialized update retains its source operation")
                            };
                            let Some(PlannedAggregateOperation::Update {
                                structure,
                                field: planned_field,
                            }) = closed_instruction.aggregate
                            else {
                                panic!("a specialized update retains its planned closure")
                            };
                            assert_eq!(*base, identities.get_value(*source_base));
                            assert_eq!(*value, identities.get_value(*source_value));
                            assert_eq!(*source_field, planned_field);
                            assert_eq!(field.structure(), self.structs[structure.index()].id);
                            assert_eq!(field.ordinal(), planned_field.ordinal());
                            let stored = self
                                .stored_field(*field)
                                .expect("a specialized update field resolves exactly");
                            assert_eq!(stored.source, planned_field);
                            assert_eq!(
                                instruction.result_type,
                                self.structs[structure.index()].type_
                            );
                        }
                        TypeSpecializedInstructionKind::Call {
                            callable: TypeSpecializedCallable::Function(target),
                            arguments,
                            ..
                        } => {
                            self.function(*target)
                                .expect("a draft call target belongs to the same draft");
                            assert!(arguments
                                .iter()
                                .all(|argument| argument.function == function.id));
                        }
                        TypeSpecializedInstructionKind::Call { arguments, .. } => {
                            assert!(arguments
                                .iter()
                                .all(|argument| argument.function == function.id))
                        }
                        TypeSpecializedInstructionKind::UnitConstant
                        | TypeSpecializedInstructionKind::BooleanConstant(_)
                        | TypeSpecializedInstructionKind::IntegerConstant(_) => {}
                    }
                }
                assert_eq!(
                    block.terminator.source_span,
                    source_block.terminator().source_span()
                );
                assert_eq!(
                    block.terminator.kind,
                    materialize_terminator(source_block.terminator().kind(), &identities)
                );
            }
        }
        for root in &self.roots {
            self.function(*root)
                .expect("a draft root belongs to the same draft");
        }
    }
}

/// Flattens persistent frames into their outer-to-inner evidence order.
///
/// Environment interning stores frames from the current generic outward. A
/// materialized function instead records evidence in lexical telescope order,
/// matching how arguments and requirements are read in source.
fn environment_evidence(
    plan: &MonomorphizationPlan,
    environment: CanonicalSpecializationEnvironmentID,
) -> Vec<CanonicalSpecializationWitnessID> {
    let mut frames = Vec::new();
    let mut cursor = environment;
    loop {
        match plan
            .environment(cursor)
            .expect("a specialized function environment belongs to its plan")
            .kind()
        {
            CanonicalSpecializationEnvironmentKind::Empty => break,
            CanonicalSpecializationEnvironmentKind::Frame {
                parent, evidence, ..
            } => {
                frames.push(evidence.as_slice());
                cursor = *parent;
            }
        }
    }
    frames
        .into_iter()
        .rev()
        .flat_map(|evidence| evidence.iter().copied())
        .collect()
}

/// Produces a deterministic native symbol for one planned specialization.
fn specialization_linkage_name(
    source: &GenericLIRProgram,
    plan: &MonomorphizationPlan,
    instance: PlannedFunctionInstanceID,
) -> String {
    let instance = plan
        .instance(instance)
        .expect("a linkage request names a planned instance");
    let function = source
        .function(instance.key().template())
        .expect("a planned template belongs to its generic LIR program");
    if instance.key().environment() == plan.empty_environment() {
        return function.linkage_stem().to_owned();
    }
    let mut encoder = LinkageEncoder {
        source,
        plan,
        active_witnesses: HashSet::new(),
    };
    format!(
        "{}_lace_specialization_{}",
        function.linkage_stem(),
        encoder.environment(instance.key().environment())
    )
}

/// A length-delimited structural encoder; unlike a hash, it cannot silently
/// collapse distinct canonical keys and is stable across process owners.
struct LinkageEncoder<'input> {
    source: &'input GenericLIRProgram,
    plan: &'input MonomorphizationPlan,
    active_witnesses: HashSet<CanonicalSpecializationWitnessID>,
}

impl LinkageEncoder<'_> {
    fn environment(&mut self, id: CanonicalSpecializationEnvironmentID) -> String {
        let environment = self
            .plan
            .environment(id)
            .expect("a mangled environment belongs to its specialization plan");
        match environment.kind() {
            CanonicalSpecializationEnvironmentKind::Empty => "z".to_owned(),
            CanonicalSpecializationEnvironmentKind::Frame {
                parent,
                generic,
                arguments,
                evidence,
            } => fields(
                "f",
                [
                    self.environment(*parent),
                    self.generic_identity(*generic),
                    sequence(arguments.iter().map(|argument| self.term(*argument))),
                    sequence(evidence.iter().map(|witness| self.witness(*witness))),
                ],
            ),
        }
    }

    fn term(&mut self, id: CanonicalSpecializationTermID) -> String {
        let term = self
            .plan
            .term(id)
            .expect("a mangled term belongs to its specialization plan");
        let type_ = match term.type_descriptor() {
            CanonicalSpecializationTermType::Known(type_) => fields("k", [self.term(type_)]),
            CanonicalSpecializationTermType::UniverseSuccessor(level) => {
                fields("u", [level.to_string()])
            }
        };
        let kind = match term.kind() {
            CanonicalSpecializationTermKind::Concrete(value) => match value {
                CanonicalSpecializationValue::SignedInteger {
                    type_,
                    bit_width,
                    value,
                } => fields(
                    "i",
                    [
                        self.term(*type_),
                        bit_width.to_string(),
                        signed_digits(*value),
                    ],
                ),
                CanonicalSpecializationValue::BuiltinType(type_) => {
                    fields("b", [builtin_type_code(*type_).to_owned()])
                }
                CanonicalSpecializationValue::TargetCarrierType(carrier) => {
                    fields("t", [target_carrier_code(*carrier).to_owned()])
                }
                CanonicalSpecializationValue::NominalStructType(structure) => {
                    fields("n", [self.nominal_struct_identity(*structure)])
                }
                CanonicalSpecializationValue::Universe(level) => fields("v", [level.to_string()]),
                CanonicalSpecializationValue::ProtocolConstructor(constructor) => {
                    fields("c", [self.protocol_identity(*constructor)])
                }
                CanonicalSpecializationValue::ProtocolProposition(proposition) => fields(
                    "p",
                    [
                        self.protocol_identity(proposition.constructor()),
                        sequence(
                            proposition
                                .arguments()
                                .iter()
                                .map(|argument| self.term(*argument)),
                        ),
                    ],
                ),
                CanonicalSpecializationValue::ConformanceWitness(witness) => self.witness(*witness),
            },
            CanonicalSpecializationTermKind::TargetPointerType {
                constructor,
                pointee,
            } => {
                let constructor = self
                    .source
                    .target_pointer_constructor_declaration(*constructor)
                    .expect("mangled target pointers retain authenticated source metadata");
                fields(
                    "target_pointer",
                    [
                        target_pointer_constructor_code(constructor.kind()).to_owned(),
                        self.term(*pointee),
                    ],
                )
            }
            CanonicalSpecializationTermKind::IntrinsicApplication {
                intrinsic: GenericLIRCompileTimeIntrinsic::AddInteger,
                arguments,
            } => fields(
                "a",
                [sequence(
                    arguments.iter().map(|argument| self.term(*argument)),
                )],
            ),
            CanonicalSpecializationTermKind::FunctionType {
                parameters,
                effects,
                result_type,
            } => {
                let parameters = sequence(parameters.iter().map(|parameter| {
                    let label = parameter.external_label().map_or_else(
                        || "unlabeled".to_owned(),
                        |label| fields("labeled", [identifier_bytes(label)]),
                    );
                    fields("parameter", [label, self.term(parameter.type_())])
                }));
                let effects = if effects.requires_unsafe_authorization() {
                    "unsafe"
                } else {
                    "safe"
                };
                fields(
                    "function_type",
                    [effects.to_owned(), parameters, self.term(*result_type)],
                )
            }
            CanonicalSpecializationTermKind::Specialization {
                declaration,
                environment,
                arguments,
            } => fields(
                "s",
                [
                    self.declaration_identity(*declaration),
                    self.environment(*environment),
                    sequence(arguments.iter().map(|argument| self.term(*argument))),
                ],
            ),
        };
        fields("t", [type_, kind])
    }

    fn witness(&mut self, id: CanonicalSpecializationWitnessID) -> String {
        let witness = self
            .plan
            .witness(id)
            .expect("mangled evidence belongs to its specialization plan");
        if !self.active_witnesses.insert(id) {
            return fields(
                "r",
                [self.implementation_identity(witness.implementation())],
            );
        }
        let proposition = fields(
            "p",
            [
                self.protocol_identity(witness.proposition().constructor()),
                sequence(
                    witness
                        .proposition()
                        .arguments()
                        .iter()
                        .map(|argument| self.term(*argument)),
                ),
            ],
        );
        let requirements = sequence(witness.requirements().iter().map(|mapping| {
            let requirement = mapping.requirement();
            let requirement = fields(
                "q",
                [
                    self.declaration_identity(requirement.declaration()),
                    self.environment(requirement.environment()),
                ],
            );
            let implementation = match mapping.implementation() {
                CanonicalRequirementImplementationReference::Function {
                    template,
                    environment,
                } => fields(
                    "h",
                    [
                        self.function_identity(template),
                        self.environment(environment),
                    ],
                ),
                CanonicalRequirementImplementationReference::Generic {
                    generic,
                    environment,
                } => fields(
                    "g",
                    [
                        self.generic_identity(generic),
                        self.environment(environment),
                    ],
                ),
                CanonicalRequirementImplementationReference::ForeignFunction(_)
                | CanonicalRequirementImplementationReference::TargetOperation(_) => {
                    unreachable!(
                        "specialization planning rejects external witness targets before publishing a monomorphization plan"
                    )
                }
                CanonicalRequirementImplementationReference::KernelIntrinsic(intrinsic) => {
                    fields("x", [intrinsic.stable_code().to_owned()])
                }
            };
            fields("m", [requirement, implementation])
        }));
        let encoded = fields(
            "w",
            [
                proposition,
                self.implementation_identity(witness.implementation()),
                self.environment(witness.implementation_environment()),
                requirements,
            ],
        );
        assert!(self.active_witnesses.remove(&id));
        encoded
    }

    /// Names a function by its source-level linkage identity rather than by
    /// its position in the generic-LIR arena. The lowering pass already makes
    /// this stem unique among overloads, while declarations with other names
    /// cannot perturb it.
    fn function_identity(&self, id: GenericLIRFunctionID) -> String {
        let function = self
            .source
            .function(id)
            .expect("a mangled function belongs to its generic LIR program");
        fields("fn", [identifier_bytes(function.linkage_stem())])
    }

    fn generic_identity(&self, id: crate::GenericLIRGenericID) -> String {
        let generic = self
            .source
            .generic(id)
            .expect("a mangled generic belongs to its generic LIR program");
        fields(
            "ge",
            [
                self.binding_identity(generic.declaration()),
                self.declaration_identity(generic.inner_declaration()),
            ],
        )
    }

    fn protocol_identity(&self, id: crate::GenericLIRProtocolConstructorID) -> String {
        let protocol = self
            .source
            .protocol_constructor(id)
            .expect("a mangled protocol belongs to its generic LIR program");
        fields("pr", [self.binding_identity(protocol.declaration())])
    }

    fn implementation_identity(&self, id: crate::GenericLIRImplementationID) -> String {
        let implementation = self
            .source
            .implementation(id)
            .expect("mangled conformance evidence names a source implementation");
        fields(
            "im",
            [
                self.binding_identity(implementation.declaration()),
                sequence(
                    implementation
                        .direct_members()
                        .iter()
                        .map(|member| self.declaration_identity(*member)),
                ),
            ],
        )
    }

    /// Recovers the stable semantic coordinates appropriate to each content
    /// kind. Functions already own unique linkage stems; parameters and
    /// requirements are positions within stable owners; a generic wrapper is
    /// identified by the content it wraps. This avoids both raw arena order
    /// and the collisions that a bare binding name would admit for overloads.
    fn declaration_identity(&self, id: GenericLIRDeclarationID) -> String {
        let declaration = self
            .source
            .declaration(id)
            .expect("a mangled declaration belongs to its generic LIR program");
        let identity = match declaration.kind() {
            crate::GenericLIRDeclarationKind::Alias => fields("alias", [self.binding_identity(id)]),
            crate::GenericLIRDeclarationKind::Struct(structure) => {
                fields("struct", [self.nominal_struct_identity(structure)])
            }
            crate::GenericLIRDeclarationKind::Function(function) => {
                self.function_identity(function)
            }
            crate::GenericLIRDeclarationKind::ForeignFunction(_) => {
                panic!(
                    "foreign declaration identity does not enter specialization linkage before external-call planning"
                )
            }
            crate::GenericLIRDeclarationKind::FunctionParameter {
                function, ordinal, ..
            } => fields(
                "fp",
                [self.declaration_identity(function), ordinal.to_string()],
            ),
            crate::GenericLIRDeclarationKind::Generic(generic) => self.generic_identity(generic),
            crate::GenericLIRDeclarationKind::GenericParameter(binder) => {
                let binder = self
                    .source
                    .binder(binder)
                    .expect("a mangled generic parameter resolves its binder");
                let generic = self
                    .source
                    .generic(binder.generic())
                    .expect("a mangled binder resolves its generic owner");
                let ordinal = generic
                    .binders()
                    .iter()
                    .position(|candidate| *candidate == binder.id())
                    .expect("a generic owns each of its binders");
                fields(
                    "gp",
                    [self.generic_identity(generic.id()), ordinal.to_string()],
                )
            }
            crate::GenericLIRDeclarationKind::Protocol(protocol) => {
                self.protocol_identity(protocol)
            }
            crate::GenericLIRDeclarationKind::FunctionRequirement(requirement) => {
                let requirement = self
                    .source
                    .protocol_requirement(requirement)
                    .expect("a mangled requirement resolves");
                let protocol = self
                    .source
                    .protocol_constructor(requirement.protocol())
                    .expect("a mangled requirement resolves its protocol");
                let ordinal = protocol
                    .requirements()
                    .iter()
                    .position(|candidate| *candidate == requirement.id())
                    .expect("a protocol owns each of its requirements");
                fields(
                    "rq",
                    [
                        self.protocol_identity(protocol.id()),
                        ordinal.to_string(),
                        self.binding_identity(id),
                    ],
                )
            }
            crate::GenericLIRDeclarationKind::FunctionRequirementParameter {
                requirement,
                ordinal,
            } => fields(
                "rp",
                [self.declaration_identity(requirement), ordinal.to_string()],
            ),
            crate::GenericLIRDeclarationKind::Implementation(implementation) => {
                self.implementation_identity(implementation)
            }
            crate::GenericLIRDeclarationKind::BuiltinType(type_) => {
                fields("bt", [builtin_type_code(type_).to_owned()])
            }
            crate::GenericLIRDeclarationKind::KernelIntrinsic(intrinsic) => {
                fields("ki", [intrinsic.stable_code().to_owned()])
            }
        };
        fields("de", [identity])
    }

    /// Names a nominal type by its lookup domain and source binding.
    ///
    /// Primary source, the prelude, and each exact environment role may own
    /// same-spelled nominal structs. Generic-LIR publication proves each domain
    /// contains at most one struct under a given name. The domain discriminator
    /// plus binding text is therefore injective without process-owned arena IDs;
    /// an environment role's stable name keeps sibling environment domains
    /// distinct from one another as well as from primary and prelude domains.
    ///
    fn nominal_struct_identity(&self, structure: crate::GenericLIRStructID) -> String {
        let definition = self
            .source
            .struct_definition(structure)
            .expect("a mangled nominal type belongs to its generic LIR program");
        let declaration = self
            .source
            .declaration(definition.declaration())
            .expect("a mangled nominal definition resolves its declaration");
        let binding = self
            .source
            .binding(declaration.binding())
            .expect("a mangled nominal declaration resolves its binding");
        let domain = match binding.origin() {
            crate::GenericLIRBindingOrigin::PrimarySource { .. } => "primary-source",
            crate::GenericLIRBindingOrigin::Prelude { .. } => "prelude",
            crate::GenericLIRBindingOrigin::Environment { role, .. } => role.stable_name(),
            crate::GenericLIRBindingOrigin::Synthesized { .. }
            | crate::GenericLIRBindingOrigin::Kernel { .. } => {
                unreachable!(
                    "published nominal structs originate in source, prelude, or environment modules"
                )
            }
        };
        fields(
            "nominal",
            [
                domain.to_owned(),
                self.binding_identity(definition.declaration()),
            ],
        )
    }

    fn binding_identity(&self, declaration: GenericLIRDeclarationID) -> String {
        let declaration = self
            .source
            .declaration(declaration)
            .expect("a mangled declaration belongs to its generic LIR program");
        let binding = self
            .source
            .binding(declaration.binding())
            .expect("a mangled declaration's logical binding resolves");
        binding
            .name()
            .text()
            .map(identifier_bytes)
            .map(|name| fields("named", [name]))
            .unwrap_or_else(|| "anonymous".to_owned())
    }
}

/// Encodes arbitrary source identifiers into the linkage-safe ASCII alphabet.
fn identifier_bytes(identifier: &str) -> String {
    identifier
        .as_bytes()
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect()
}

fn fields<const N: usize>(tag: &str, values: [String; N]) -> String {
    let mut output = tag.to_owned();
    for value in values {
        output.push_str(&value.len().to_string());
        output.push('_');
        output.push_str(&value);
    }
    output
}

fn sequence(values: impl IntoIterator<Item = String>) -> String {
    let values = values.into_iter().collect::<Vec<_>>();
    fields(
        "l",
        [
            values.len().to_string(),
            values
                .into_iter()
                .map(|value| fields("e", [value]))
                .collect(),
        ],
    )
}

fn signed_digits(value: i128) -> String {
    let value = value.to_string();
    value
        .strip_prefix('-')
        .map_or_else(|| format!("p{value}"), |digits| format!("n{digits}"))
}

fn builtin_type_code(type_: crate::GenericLIRBuiltinType) -> &'static str {
    match type_ {
        crate::GenericLIRBuiltinType::Bool => "bool",
        crate::GenericLIRBuiltinType::Int => "int",
        crate::GenericLIRBuiltinType::Int32 => "int32",
        crate::GenericLIRBuiltinType::Protocol => "protocol",
        crate::GenericLIRBuiltinType::Type => "type",
        crate::GenericLIRBuiltinType::Unit => "unit",
    }
}

fn target_carrier_code(carrier: crate::GenericLIRTargetCarrier) -> &'static str {
    match carrier {
        crate::GenericLIRTargetCarrier::CInt => "c-int",
        crate::GenericLIRTargetCarrier::CSize => "c-size",
        crate::GenericLIRTargetCarrier::CRawPointer => "c-raw-pointer",
        crate::GenericLIRTargetCarrier::POSIXSSize => "posix-ssize",
    }
}

fn target_pointer_constructor_code(
    constructor: crate::GenericLIRTargetPointerConstructorKind,
) -> &'static str {
    match constructor {
        crate::GenericLIRTargetPointerConstructorKind::CPtr => "c_ptr",
    }
}

#[cfg(test)]
mod tests {
    use lace_literate::TokenRange;
    use lace_sema::{
        check_modules_with_prelude_and_scraps, KernelSyntaxInput, ModuleSyntaxInput,
        PreludeSyntaxInput, EMBEDDED_KERNEL_SOURCE, EMBEDDED_KERNEL_SOURCE_NAME,
        EMBEDDED_PRELUDE_SOURCE,
    };
    use lace_source::{BytePosition, SourceID, SourceManager};
    use lace_syntax::ModuleSyntax;

    use super::*;
    use crate::generic_cfg_test_support::{
        block_named, body_defined_backedge_program, function_named as generic_function_named,
        generic_diamond_program, BlockPresentation,
    };
    use crate::plan_monomorphic_specializations;

    #[test]
    fn generic_diamond_identity_and_closed_join_survive_reversed_presentation() {
        let program = generic_diamond_program(BlockPresentation::Reversed);
        let source = generic_function_named(&program, "select");
        let source_entry = block_named(source, "entry");
        let source_true = block_named(source, "when_true");
        let source_false = block_named(source, "when_false");
        let source_join = block_named(source, "join");
        let [source_condition, source_left, source_right] = source.parameters() else {
            panic!("the select template should have three parameters")
        };
        let [source_join_parameter] = source_join.parameters() else {
            panic!("the select join should have one parameter")
        };

        let plan = plan_monomorphic_specializations(&program).expect("the fixture should plan");
        let draft = materialize_type_specializations(&program, &plan);
        let specialized_instances = draft
            .functions
            .iter()
            .filter(|function| function.template == source.id())
            .collect::<Vec<_>>();
        assert_eq!(specialized_instances.len(), 3);

        for specialized in specialized_instances {
            assert_eq!(
                specialized.entry_block_id.index(),
                source_entry.id().index()
            );
            assert_eq!(
                specialized
                    .blocks
                    .iter()
                    .map(|block| block.id.index())
                    .collect::<Vec<_>>(),
                source
                    .blocks()
                    .iter()
                    .map(|block| block.id().index())
                    .collect::<Vec<_>>(),
                "presentation is preserved without being reinterpreted as identity"
            );

            let entry = specialized
                .find_block(TypeSpecializedBlockID::new(
                    specialized.id,
                    source_entry.id().index(),
                ))
                .expect("the specialized entry ID should resolve");
            let when_true = specialized
                .find_block(TypeSpecializedBlockID::new(
                    specialized.id,
                    source_true.id().index(),
                ))
                .expect("the specialized true block ID should resolve");
            let when_false = specialized
                .find_block(TypeSpecializedBlockID::new(
                    specialized.id,
                    source_false.id().index(),
                ))
                .expect("the specialized false block ID should resolve");
            let join = specialized
                .find_block(TypeSpecializedBlockID::new(
                    specialized.id,
                    source_join.id().index(),
                ))
                .expect("the specialized join ID should resolve");
            let [join_parameter] = join.parameters.as_slice() else {
                panic!("the specialized join should retain one parameter")
            };
            assert_eq!(
                join_parameter.value.index(),
                source_join_parameter.value().index()
            );
            assert_eq!(join_parameter.type_, specialized.return_type);

            let TypeSpecializedTerminatorKind::ConditionalBranch {
                condition,
                true_destination,
                false_destination,
            } = &entry.terminator.kind
            else {
                panic!("the specialized entry should retain its conditional branch")
            };
            assert_eq!(condition.index(), source_condition.value().index());
            assert_eq!(true_destination.target, when_true.id);
            assert_eq!(false_destination.target, when_false.id);

            let TypeSpecializedTerminatorKind::Branch(true_destination) =
                &when_true.terminator.kind
            else {
                panic!("the specialized true block should branch to the join")
            };
            assert_eq!(true_destination.target, join.id);
            assert_eq!(
                true_destination.arguments[0].index(),
                source_left.value().index()
            );

            let TypeSpecializedTerminatorKind::Branch(false_destination) =
                &when_false.terminator.kind
            else {
                panic!("the specialized false block should branch to the join")
            };
            assert_eq!(false_destination.target, join.id);
            assert_eq!(
                false_destination.arguments[0].index(),
                source_right.value().index()
            );

            let TypeSpecializedTerminatorKind::Return(returned) = &join.terminator.kind else {
                panic!("the specialized join should return its incoming value")
            };
            assert_eq!(*returned, join_parameter.value);
        }
    }

    #[test]
    fn body_defined_backedge_argument_uses_the_predeclared_exact_value() {
        let program = body_defined_backedge_program(BlockPresentation::Reversed);
        let source = generic_function_named(&program, "loop_shape");
        let source_body = block_named(source, "body");
        let source_header = block_named(source, "header");
        let [source_next] = source_body.instructions() else {
            panic!("the loop body should define its carried value")
        };
        let plan = plan_monomorphic_specializations(&program).expect("the fixture should plan");
        let draft = materialize_type_specializations(&program, &plan);
        let specialized = function_named(&draft, "loop_shape");
        let body = specialized
            .find_block(TypeSpecializedBlockID::new(
                specialized.id,
                source_body.id().index(),
            ))
            .expect("the specialized body ID should resolve");
        let TypeSpecializedTerminatorKind::Branch(destination) = &body.terminator.kind else {
            panic!("the specialized body should retain its backedge")
        };

        assert_eq!(destination.target.index(), source_header.id().index());
        assert_eq!(
            destination.arguments[0].index(),
            source_next.result().index()
        );
        assert_eq!(destination.arguments[0], body.instructions[0].result);
    }

    #[test]
    fn cfg_dump_separates_stable_block_identity_from_display_metadata() {
        let program = generic_diamond_program(BlockPresentation::Reversed);
        let plan = plan_monomorphic_specializations(&program).expect("the fixture should plan");
        let dump = crate::dump_type_specialized_lir(&program, &plan);

        for closed_type in ["Bool", "Int32", "Unit"] {
            assert!(dump.contains(&format!(
                "  block block<3>(%3: {closed_type}) [display: join]"
            )));
        }
        assert_eq!(
            dump.matches("    branch_if %0 then block<1>() else block<2>()")
                .count(),
            3
        );
        assert_eq!(dump.matches("    branch block<3>(%1)").count(), 3);
        assert_eq!(dump.matches("    branch block<3>(%2)").count(), 3);
    }

    #[test]
    fn values_and_calls_are_rehomed_under_their_exact_output_instances() {
        let program = lower(
            "func identity<T>(value: T) -> T { return value }\n\
             func caller(value: Int32) -> Int32 { return identity(value) }\n",
        );
        let plan = plan_monomorphic_specializations(&program).expect("the fixture should plan");
        let draft = materialize_type_specializations(&program, &plan);
        let identity = function_named(&draft, "identity");
        let caller = function_named(&draft, "caller");
        let [identity_parameter] = identity.parameters.as_slice() else {
            panic!("identity should retain one instance-owned parameter")
        };
        let [caller_parameter] = caller.parameters.as_slice() else {
            panic!("caller should retain one instance-owned parameter")
        };
        let [instruction] = caller.blocks[0].instructions.as_slice() else {
            panic!("caller should retain its one call")
        };
        let TypeSpecializedInstructionKind::Call {
            callable: TypeSpecializedCallable::Function(target),
            arguments,
            ..
        } = &instruction.kind
        else {
            panic!("caller's instruction should target a materialized function")
        };

        assert_eq!(*target, identity.id);
        assert_eq!(arguments, &[caller_parameter.value]);
        assert_ne!(
            identity_parameter.value.function,
            caller_parameter.value.function
        );
        let TypeSpecializedTerminatorKind::Return(returned) = &caller.blocks[0].terminator.kind
        else {
            panic!("the straight-line caller should retain its return terminator")
        };
        assert_eq!(*returned, instruction.result);
    }

    #[test]
    fn function_handles_from_an_independent_draft_do_not_alias() {
        let first_program = lower("func main() -> Int32 { return 0 }\n");
        let first_plan = plan_monomorphic_specializations(&first_program)
            .expect("the first fixture should plan");
        let first = materialize_type_specializations(&first_program, &first_plan);
        let second_program = lower("func main() -> Int32 { return 0 }\n");
        let second_plan = plan_monomorphic_specializations(&second_program)
            .expect("the second fixture should plan");
        let second = materialize_type_specializations(&second_program, &second_plan);

        assert!(first.function(second.functions[0].id).is_none());
        assert!(second.function(first.functions[0].id).is_none());
    }

    #[test]
    fn overloaded_generic_declarations_have_distinct_structural_identities() {
        let program = lower(
            "func pick<T>(value: T) -> T { return value }\n\
             func pick<T>(first: T, second: T) -> T { return first }\n\
             func one(value: Int32) -> Int32 { return pick(value) }\n\
             func two(first: Int32, second: Int32) -> Int32 { return pick(first, second) }\n",
        );
        let plan = plan_monomorphic_specializations(&program).expect("the fixture should plan");
        let pick_generics = program
            .declarations()
            .iter()
            .filter_map(|declaration| {
                let crate::GenericLIRDeclarationKind::Generic(generic) = declaration.kind() else {
                    return None;
                };
                program
                    .binding(declaration.binding())
                    .and_then(|binding| binding.name().text())
                    .filter(|name| *name == "pick")
                    .map(|_| generic)
            })
            .collect::<Vec<_>>();
        let [first, second] = pick_generics.as_slice() else {
            panic!("the fixture should contain two `pick` generic declarations")
        };
        let encoder = LinkageEncoder {
            source: &program,
            plan: &plan,
            active_witnesses: HashSet::new(),
        };

        assert_ne!(
            encoder.generic_identity(*first),
            encoder.generic_identity(*second),
            "overloaded generics must not collapse to their shared binding text"
        );
    }

    #[test]
    fn shadowed_structs_preserve_distinct_canonical_and_stable_linkage_identities() {
        let prelude = "struct Value { let fromPrelude: Int32 }\n\
                       alias PreludeValue = Value\n";
        let user = "struct Value { let fromUser: Bool }\n\
                    func keepPrelude(value: PreludeValue) -> PreludeValue { return value }\n\
                    func keepUser(value: Value) -> Value { return value }\n";
        let first = lower_with_custom_prelude(prelude, user);
        let repeated = lower_with_custom_prelude(prelude, user);
        let first_plan = plan_monomorphic_specializations(&first)
            .expect("the nominally typed user functions should plan");
        let repeated_plan = plan_monomorphic_specializations(&repeated)
            .expect("the independently lowered nominally typed functions should plan");
        let first_encoder = LinkageEncoder {
            source: &first,
            plan: &first_plan,
            active_witnesses: HashSet::new(),
        };
        let repeated_encoder = LinkageEncoder {
            source: &repeated,
            plan: &repeated_plan,
            active_witnesses: HashSet::new(),
        };
        let [first_prelude, first_user] = struct_ids_named_by_domain(&first, "Value");
        let [repeated_prelude, repeated_user] = struct_ids_named_by_domain(&repeated, "Value");
        let canonical_nominals = first_plan
            .instances()
            .iter()
            .flat_map(|instance| instance.closure().parameter_types.iter())
            .filter_map(
                |type_| match first_plan.term(*type_).map(|term| term.kind()) {
                    Some(CanonicalSpecializationTermKind::Concrete(
                        CanonicalSpecializationValue::NominalStructType(structure),
                    )) => Some(*structure),
                    _ => None,
                },
            )
            .collect::<HashSet<_>>();

        assert_eq!(
            canonical_nominals,
            HashSet::from([first_prelude, first_user]),
            "planning must preserve both nominal identities after alias normalization"
        );
        assert_ne!(
            first_encoder.nominal_struct_identity(first_prelude),
            first_encoder.nominal_struct_identity(first_user),
            "the lookup domain must disambiguate a shadowed nominal spelling"
        );
        assert_eq!(
            first_encoder.nominal_struct_identity(first_prelude),
            repeated_encoder.nominal_struct_identity(repeated_prelude)
        );
        assert_eq!(
            first_encoder.nominal_struct_identity(first_user),
            repeated_encoder.nominal_struct_identity(repeated_user)
        );
    }

    #[test]
    fn monomorphic_dump_disambiguates_same_named_nominal_definitions_and_references() {
        let prelude = "struct Value { let fromPrelude: Int32 }\n\
                       alias PreludeValue = Value\n";
        let user = "struct Value { let fromUser: Bool }\n\
                    func keepPrelude(value: PreludeValue) -> PreludeValue { return value }\n\
                    func keepUser(value: Value) -> Value { return value }\n";
        let first = lower_with_custom_prelude(prelude, user);
        let repeated = lower_with_custom_prelude(prelude, user);
        let first =
            crate::monomorphize_lir(&first).expect("both shadowed nominal signatures should seal");
        let repeated = crate::monomorphize_lir(&repeated)
            .expect("the repeated shadowed nominal signatures should seal");
        let dump = crate::dump_monomorphic_lir(&first);

        assert_eq!(dump, crate::dump_monomorphic_lir(&repeated));
        assert_eq!(
            dump.matches("struct Value@struct<").count(),
            2,
            "each same-named nominal definition needs one unambiguous dump heading:\n{dump}"
        );
        for (function_name, field_name) in
            [("keepPrelude", "fromPrelude"), ("keepUser", "fromUser")]
        {
            let definition = first
                .struct_definitions()
                .iter()
                .find(|definition| definition.fields()[0].name() == field_name)
                .expect("each lookup domain should retain its exact Value definition");
            let function_heading = dump
                .lines()
                .find(|line| line.starts_with(&format!("function {function_name} ")))
                .expect("each nominal passthrough should appear in the dump");
            assert!(
                function_heading.contains(&format!("Value@struct<{}>", definition.id().index())),
                "the function signature should name its exact nominal identity: {function_heading}"
            );
        }
    }

    /// Finds one same-named prelude/user pair in lookup-domain order.
    ///
    fn struct_ids_named_by_domain(
        program: &GenericLIRProgram,
        name: &str,
    ) -> [crate::GenericLIRStructID; 2] {
        let mut prelude = None;
        let mut user = None;
        for definition in program.struct_definitions() {
            let declaration = program
                .declaration(definition.declaration())
                .expect("the nominal declaration should resolve");
            let binding = program
                .binding(declaration.binding())
                .expect("the nominal binding should resolve");
            if binding.name().text() != Some(name) {
                continue;
            }
            match binding.origin() {
                crate::GenericLIRBindingOrigin::Prelude { .. } => prelude = Some(definition.id()),
                crate::GenericLIRBindingOrigin::PrimarySource { .. } => {
                    user = Some(definition.id())
                }
                crate::GenericLIRBindingOrigin::Environment { .. } => {
                    panic!("the fixture should not contain environment structs")
                }
                crate::GenericLIRBindingOrigin::Synthesized { .. }
                | crate::GenericLIRBindingOrigin::Kernel { .. } => {
                    panic!("the fixture should contain only prelude and primary-source structs")
                }
            }
        }
        [
            prelude.expect("the prelude struct should remain present"),
            user.expect("the user struct should remain present"),
        ]
    }

    fn function_named<'draft, 'input>(
        draft: &'draft TypeSpecializationDraft<'input>,
        name: &str,
    ) -> &'draft TypeSpecializedFunction {
        draft
            .functions
            .iter()
            .find(|function| {
                let template = draft
                    .source
                    .function(function.template)
                    .expect("a draft template should resolve");
                let declaration = draft
                    .source
                    .declaration(template.declaration())
                    .expect("a function declaration should resolve");
                draft
                    .source
                    .binding(declaration.binding())
                    .and_then(|binding| binding.name().text())
                    == Some(name)
            })
            .unwrap_or_else(|| panic!("draft should contain `{name}`"))
    }

    fn lower(text: &str) -> GenericLIRProgram {
        let fixture = crate::semantic_test_support::StandardKernelModule::parse(
            "type-specialization-unit.lace",
            text,
        );
        let checked = lace_sema::check_module(fixture.kernel_input(), fixture.module())
            .expect("the type-specialization fixture should pass semantic checking");
        crate::lower_checked_program(&checked)
            .expect("the struct-free specialization fixture should lower to generic LIR")
    }

    fn lower_with_custom_prelude(prelude_text: &str, user_text: &str) -> GenericLIRProgram {
        let mut sources = SourceManager::new();
        let kernel = crate::semantic_test_support::parse_plain_module(
            &mut sources,
            EMBEDDED_KERNEL_SOURCE_NAME,
            EMBEDDED_KERNEL_SOURCE,
        );
        let complete_prelude = format!("{EMBEDDED_PRELUDE_SOURCE}\n{prelude_text}");
        let prelude_id = sources.add_source("<type-specialization-prelude>", complete_prelude);
        let user_id = sources.add_source("type-specialization-user.lace", user_text);
        let prelude = parse_source(&sources, prelude_id);
        let user = parse_source(&sources, user_id);
        let checked = check_modules_with_prelude_and_scraps(
            KernelSyntaxInput::new(&kernel),
            PreludeSyntaxInput::new(&prelude),
            &[ModuleSyntaxInput::new(0, &user)],
            &[],
            &[],
        )
        .expect("same-named user and prelude structs should check in distinct lookup scopes");

        crate::lower_checked_program(&checked)
            .expect("runtime-ready user and prelude structs should lower together")
    }

    fn parse_source(sources: &SourceManager, source_id: SourceID) -> ModuleSyntax {
        let source = sources.source(source_id).expect("test source should exist");
        let whole_file_span = source
            .span(BytePosition::new(0), source.text().end_position())
            .expect("the whole source should form a valid span");
        let lexed =
            lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
        let chunks = lace_literate::chunk_code_block(&lexed);
        let module_chunk = chunks
            .module_chunk()
            .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
        lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("test source should parse")
    }
}
