//! The sealed, runtime-only control-flow graph consumed by native backends.
//!
//! Generic LIR records symbolic templates and compile-time evidence. The
//! private type-specialization draft temporarily borrows those records while
//! cloning the reachable graph. This module is the publication boundary: it
//! rehomes the executable graph and closed dispatch metadata under fresh
//! owner-qualified identities. Consequently a backend cannot observe binders,
//! substitution frames, unresolved evidence, or compile-time materialization
//! because none of those concepts occur in the public monomorphic vocabulary.
//!
//! A function's control flow is identified independently from how its blocks
//! happen to be ordered for presentation. Each block identity combines the
//! exact monomorphic function with the stable index of its specialized source
//! block. Branches name those identities directly, and block parameters pair
//! with the ordered arguments on each incoming edge. Sealing predeclares all
//! block and value identities before it translates any body, so forward edges,
//! backedges, and reordered block vectors all use the same exact mapping.

use std::collections::HashMap;
use std::sync::atomic::{AtomicU64, Ordering};

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_source::Span;

use crate::specialization_plan_dump::format_witness;
use crate::type_specialization::{
    materialize_type_specializations, TypeSpecializationDraft, TypeSpecializedBlock,
    TypeSpecializedBlockID, TypeSpecializedBranchDestination, TypeSpecializedCallable,
    TypeSpecializedFunction, TypeSpecializedFunctionID, TypeSpecializedInstruction,
    TypeSpecializedInstructionKind, TypeSpecializedTerminator, TypeSpecializedTerminatorKind,
    TypeSpecializedType, TypeSpecializedValueID,
};
use crate::{
    plan_monomorphic_specializations, CanonicalSpecializationTermKind,
    CanonicalSpecializationValue, GenericLIRBuiltinType, GenericLIRProgram, MonomorphizationError,
    PlannedCallable, PlannedFunctionOrigin,
};

mod kernel_runtime_readiness;
#[cfg(test)]
mod sealing_contract;
mod validation;

use kernel_runtime_readiness::validate_kernel_runtime_readiness;

static NEXT_MONOMORPHIC_PROGRAM_ID: AtomicU64 = AtomicU64::new(1);

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct MonomorphicLIRProgramID(u64);

/// A function identity that resolves only in its owning monomorphic program.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct MonomorphicLIRFunctionID {
    owner: MonomorphicLIRProgramID,
    index: usize,
}

impl MonomorphicLIRFunctionID {
    const fn new(owner: MonomorphicLIRProgramID, index: usize) -> Self {
        Self { owner, index }
    }
}

/// An SSA value identity scoped to one exact monomorphic function instance.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct MonomorphicLIRValueID {
    function: MonomorphicLIRFunctionID,
    index: usize,
}

impl MonomorphicLIRValueID {
    const fn new(function: MonomorphicLIRFunctionID, index: usize) -> Self {
        Self { function, index }
    }

    /// Returns the exact monomorphic function that owns this SSA value.
    pub const fn function(self) -> MonomorphicLIRFunctionID {
        self.function
    }

    /// Returns the value's stable arena index within its owning function.
    pub const fn index(self) -> usize {
        self.index
    }
}

/// A basic-block identity scoped to one exact monomorphic function instance.
///
/// The index preserves the corresponding type-specialized block's stable
/// source index. It does not describe the block's position in the function's
/// presentation vector.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct MonomorphicLIRBlockID {
    function: MonomorphicLIRFunctionID,
    index: usize,
}

impl MonomorphicLIRBlockID {
    const fn new(function: MonomorphicLIRFunctionID, index: usize) -> Self {
        Self { function, index }
    }

    /// Returns the exact monomorphic function that owns this basic block.
    pub const fn function(self) -> MonomorphicLIRFunctionID {
        self.function
    }

    /// Returns the block's stable source index within its owning function.
    pub const fn index(self) -> usize {
        self.index
    }
}

/// A complete runtime-only program produced atomically by monomorphization.
#[derive(Debug)]
pub struct MonomorphicLIRProgram {
    id: MonomorphicLIRProgramID,
    roots: Vec<MonomorphicLIRFunctionID>,
    functions: Vec<MonomorphicLIRFunction>,
}

impl MonomorphicLIRProgram {
    /// Returns the concrete entry roots selected by the generic-LIR root policy.
    pub fn roots(&self) -> &[MonomorphicLIRFunctionID] {
        &self.roots
    }

    /// Returns every reachable function in deterministic discovery order.
    pub fn functions(&self) -> &[MonomorphicLIRFunction] {
        &self.functions
    }

    /// Resolves an ID only when it belongs to this exact program owner.
    pub fn function(&self, id: MonomorphicLIRFunctionID) -> Option<&MonomorphicLIRFunction> {
        (id.owner == self.id)
            .then(|| self.functions.get(id.index))
            .flatten()
    }
}

/// Why one concrete function entered the reachable program.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MonomorphicLIRFunctionOrigin {
    /// The generic-LIR root policy selected the function directly.
    Root {
        /// Source location of the root declaration, when source-derived.
        source_span: Option<Span>,
    },
    /// A concrete direct call made the function reachable.
    Call {
        /// The already-monomorphized caller.
        caller: MonomorphicLIRFunctionID,
        /// Source location of the call instruction.
        source_span: Option<Span>,
    },
    /// A closed conformance table made a requirement implementation reachable.
    Evidence {
        /// The concrete function whose environment retained the conformance.
        consumer: MonomorphicLIRFunctionID,
        /// Best available source location for the evidence use.
        source_span: Option<Span>,
    },
}

/// One concrete function instance with no generic environment.
///
/// The entry and every edge use function-owned block identities. The block
/// vector retains deterministic presentation order but carries no control-flow
/// meaning.
#[derive(Debug)]
pub struct MonomorphicLIRFunction {
    id: MonomorphicLIRFunctionID,
    display_name: String,
    linkage_name: String,
    origin: MonomorphicLIRFunctionOrigin,
    source_span: Option<Span>,
    evidence: Vec<MonomorphicLIRConformance>,
    parameters: Vec<MonomorphicLIRParameter>,
    return_type: MonomorphicLIRType,
    entry_block_id: MonomorphicLIRBlockID,
    blocks: Vec<MonomorphicLIRBlock>,
}

impl MonomorphicLIRFunction {
    /// Returns this function's identity in the owning monomorphic program.
    pub const fn id(&self) -> MonomorphicLIRFunctionID {
        self.id
    }
    /// Returns the source-facing base name, which need not be unique.
    pub fn display_name(&self) -> &str {
        &self.display_name
    }
    /// Returns the deterministic, program-wide unique native linkage symbol.
    pub fn linkage_name(&self) -> &str {
        &self.linkage_name
    }
    /// Returns the first reachability reason recorded for this instance.
    pub const fn origin(&self) -> MonomorphicLIRFunctionOrigin {
        self.origin
    }
    /// Returns the function declaration's source location.
    pub const fn source_span(&self) -> Option<Span> {
        self.source_span
    }
    /// Returns closed conformance tables in enclosing-to-inner frame order.
    pub fn evidence(&self) -> &[MonomorphicLIRConformance] {
        &self.evidence
    }
    /// Returns runtime parameters in source signature order.
    pub fn parameters(&self) -> &[MonomorphicLIRParameter] {
        &self.parameters
    }
    /// Returns the concrete runtime result type.
    pub const fn return_type(&self) -> MonomorphicLIRType {
        self.return_type
    }

    /// Returns the exact block at which execution of this function begins.
    pub const fn entry_block_id(&self) -> MonomorphicLIRBlockID {
        self.entry_block_id
    }

    /// Returns blocks in their LIR presentation order.
    pub fn blocks(&self) -> &[MonomorphicLIRBlock] {
        &self.blocks
    }

    /// Finds one exact block without interpreting its ID as presentation order.
    pub fn find_block(&self, id: MonomorphicLIRBlockID) -> Option<&MonomorphicLIRBlock> {
        self.blocks.iter().find(|block| block.id == id)
    }
}

/// Closed conformance metadata retained for future static requirement calls.
#[derive(Debug)]
pub struct MonomorphicLIRConformance {
    description: String,
    requirement_targets: Vec<MonomorphicLIRCallable>,
}

impl MonomorphicLIRConformance {
    /// Returns a deterministic human-readable description for diagnostics and dumps.
    pub fn description(&self) -> &str {
        &self.description
    }
    /// Returns targets in protocol requirement declaration order.
    pub fn requirement_targets(&self) -> &[MonomorphicLIRCallable] {
        &self.requirement_targets
    }
}

/// One runtime function parameter and its entry SSA definition.
#[derive(Debug)]
pub struct MonomorphicLIRParameter {
    name: String,
    value: MonomorphicLIRValueID,
    type_: MonomorphicLIRType,
}

impl MonomorphicLIRParameter {
    /// Returns the source-facing parameter name or a deterministic fallback.
    pub fn name(&self) -> &str {
        &self.name
    }
    /// Returns the SSA value seeded from the matching native argument.
    pub const fn value(&self) -> MonomorphicLIRValueID {
        self.value
    }
    /// Returns the concrete runtime parameter type.
    pub const fn type_(&self) -> MonomorphicLIRType {
        self.type_
    }
}

/// Runtime types currently admitted by native monomorphization.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MonomorphicLIRType {
    /// One of the two values of the built-in Bool type.
    Bool,
    /// The singleton value of the built-in Unit type.
    Unit,
    /// A signed, two's-complement 32-bit integer.
    Int32,
}

/// One basic block with an explicit terminator.
///
/// Block parameters define ordered SSA values at block entry. Every incoming
/// edge supplies one argument for each parameter. Display names are optional
/// diagnostic metadata; the function-owned block ID alone identifies this
/// block to control-flow consumers.
#[derive(Debug)]
pub struct MonomorphicLIRBlock {
    id: MonomorphicLIRBlockID,
    display_name: Option<String>,
    source_span: Option<Span>,
    parameters: Vec<MonomorphicLIRBlockParameter>,
    instructions: Vec<MonomorphicLIRInstruction>,
    terminator: MonomorphicLIRTerminator,
}

impl MonomorphicLIRBlock {
    /// Returns this block's function-owned stable identity.
    pub const fn id(&self) -> MonomorphicLIRBlockID {
        self.id
    }

    /// Returns optional human-oriented metadata that never identifies a block.
    pub fn display_name(&self) -> Option<&str> {
        self.display_name.as_deref()
    }

    /// Returns the source location from which this block was lowered.
    pub const fn source_span(&self) -> Option<Span> {
        self.source_span
    }

    /// Returns the ordered SSA definitions supplied by every incoming edge.
    pub fn parameters(&self) -> &[MonomorphicLIRBlockParameter] {
        &self.parameters
    }

    /// Returns instructions in execution order.
    pub fn instructions(&self) -> &[MonomorphicLIRInstruction] {
        &self.instructions
    }

    /// Returns the mandatory final control-flow operation.
    pub const fn terminator(&self) -> &MonomorphicLIRTerminator {
        &self.terminator
    }
}

/// One typed SSA definition introduced at the entry of a basic block.
#[derive(Debug)]
pub struct MonomorphicLIRBlockParameter {
    value: MonomorphicLIRValueID,
    type_: MonomorphicLIRType,
    source_span: Option<Span>,
}

impl MonomorphicLIRBlockParameter {
    /// Returns the runtime value defined by this block parameter.
    pub const fn value(&self) -> MonomorphicLIRValueID {
        self.value
    }

    /// Returns the runtime type required of the corresponding edge argument.
    pub const fn type_(&self) -> MonomorphicLIRType {
        self.type_
    }

    /// Returns the source range that introduced this incoming value, when any.
    pub const fn source_span(&self) -> Option<Span> {
        self.source_span
    }
}

/// One executable instruction and its fresh SSA result.
#[derive(Debug)]
pub struct MonomorphicLIRInstruction {
    result: MonomorphicLIRValueID,
    result_type: MonomorphicLIRType,
    source_span: Option<Span>,
    kind: MonomorphicLIRInstructionKind,
}

impl MonomorphicLIRInstruction {
    /// Returns the value defined by this instruction.
    pub const fn result(&self) -> MonomorphicLIRValueID {
        self.result
    }
    /// Returns the concrete runtime type of the result.
    pub const fn result_type(&self) -> MonomorphicLIRType {
        self.result_type
    }
    /// Returns the source location of this operation, when source-derived.
    pub const fn source_span(&self) -> Option<Span> {
        self.source_span
    }
    /// Returns the executable operation.
    pub const fn kind(&self) -> &MonomorphicLIRInstructionKind {
        &self.kind
    }
}

/// Executable operations only; generic materialization has no counterpart.
#[derive(Debug)]
pub enum MonomorphicLIRInstructionKind {
    /// Materializes the singleton Unit value.
    UnitConstant,
    /// Materializes one of the two Bool values.
    BooleanConstant(bool),
    /// Materializes one signed Int32 constant.
    IntegerConstant(i32),
    /// Invokes an exact monomorphic function or representable kernel operation.
    ///
    /// Kernel identities whose complete contracts use representable runtime
    /// types are executable. Publication rejects widening to the
    /// still-unrepresented `Int` type on runtime readiness. Both cases share
    /// their generic identities' contracts rather than restating signatures at
    /// this sealed boundary.
    Call {
        /// The exact operation selected by semantic checking and specialization.
        callable: MonomorphicLIRCallable,
        /// Function-local SSA operands in parameter order.
        arguments: Vec<MonomorphicLIRValueID>,
    },
}

/// A resolved callable identity with no overload or generic selection left.
///
/// Function identities are executable call targets. Kernel identities may also
/// occur in specialization evidence, while instruction calls accept them only
/// when their operands and results have representable monomorphic LIR types.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MonomorphicLIRCallable {
    /// A function owned by the same sealed program.
    Function(MonomorphicLIRFunctionID),
    /// A compiler-known target retained for evidence and representable calls.
    KernelIntrinsic(MonomorphicLIRKernelIntrinsic),
}

/// Compiler-known callable identities retained by sealed monomorphic LIR.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MonomorphicLIRKernelIntrinsic {
    /// Converts Int32 to Int; executable use awaits a sealed Int representation.
    WidenInt32ToInt,
    /// Adds two Int32 values and traps if their mathematical sum is out of range.
    CheckedAddInt32,
    /// Subtracts two Int32 values and traps if their mathematical difference is out of range.
    CheckedSubtractInt32,
    /// Multiplies two Int32 values and traps if their mathematical product is out of range.
    CheckedMultiplyInt32,
    /// Returns true exactly when the left Int32 is less than the right one.
    ///
    /// Comparison uses signed mathematical ordering and cannot overflow.
    SignedLessThanInt32,
}

/// A block's mandatory final control-flow operation and source metadata.
#[derive(Debug)]
pub struct MonomorphicLIRTerminator {
    source_span: Option<Span>,
    kind: MonomorphicLIRTerminatorKind,
}

impl MonomorphicLIRTerminator {
    /// Returns the source location of the terminating operation.
    pub const fn source_span(&self) -> Option<Span> {
        self.source_span
    }
    /// Returns the final control-flow operation.
    pub const fn kind(&self) -> &MonomorphicLIRTerminatorKind {
        &self.kind
    }
}

/// Control-flow operations that end a monomorphic LIR block.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MonomorphicLIRTerminatorKind {
    /// Returns a function-local SSA value to the caller.
    Return(MonomorphicLIRValueID),
    /// Transfers control and ordered arguments to one exact block.
    Branch(MonomorphicLIRBranchDestination),
    /// Selects one of two distinct destinations from a canonical Bool value.
    ConditionalBranch {
        /// The function-local Bool value that selects the destination.
        condition: MonomorphicLIRValueID,
        /// The destination selected when `condition` is true.
        true_destination: MonomorphicLIRBranchDestination,
        /// The destination selected when `condition` is false.
        false_destination: MonomorphicLIRBranchDestination,
    },
}

/// One control-flow edge and the ordered SSA arguments it supplies.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MonomorphicLIRBranchDestination {
    target: MonomorphicLIRBlockID,
    arguments: Vec<MonomorphicLIRValueID>,
}

impl MonomorphicLIRBranchDestination {
    /// Returns the exact target block.
    pub const fn target(&self) -> MonomorphicLIRBlockID {
        self.target
    }

    /// Returns arguments paired positionally with the target's parameters.
    pub fn arguments(&self) -> &[MonomorphicLIRValueID] {
        &self.arguments
    }
}

/// Plans, specializes, and seals one generic-LIR program as an atomic request.
pub fn monomorphize_lir(
    source: &GenericLIRProgram,
) -> Result<MonomorphicLIRProgram, MonomorphizationError> {
    let plan = plan_monomorphic_specializations(source).map_err(MonomorphizationError::from)?;
    let draft = materialize_type_specializations(source, &plan);
    seal_monomorphic_lir(&draft)
}

fn seal_monomorphic_lir(
    draft: &TypeSpecializationDraft<'_>,
) -> Result<MonomorphicLIRProgram, MonomorphizationError> {
    // Revalidate the private draft before allocating any published identity.
    // Kernel signatures can be truthful at generic and specialization layers
    // while still requiring a runtime type the sealed native subset lacks.
    // Reject those calls explicitly and atomically at this boundary.
    //
    draft.assert_kernel_call_contracts();
    validate_kernel_runtime_readiness(draft)?;

    // Publication changes the owner of every surviving identity. Function IDs
    // are the outermost identity layer, so the complete set must exist before
    // roots, calls, evidence targets, or function bodies can be translated.
    //
    let raw = NEXT_MONOMORPHIC_PROGRAM_ID
        .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |next| {
            next.checked_add(1)
        })
        .expect("monomorphic LIR program identity space exhausted");
    let program_id = MonomorphicLIRProgramID(raw);
    let function_ids = draft
        .functions
        .iter()
        .enumerate()
        .map(|(index, _)| MonomorphicLIRFunctionID::new(program_id, index))
        .collect::<Vec<_>>();

    let roots = draft
        .roots
        .iter()
        .map(|root| {
            let function = draft
                .function(*root)
                .expect("a draft root belongs to its type-specialization draft");
            function_ids[function.planned_instance.index()]
        })
        .collect();
    let functions = draft
        .functions
        .iter()
        .map(|function| seal_function(draft, function, &function_ids))
        .collect::<Result<Vec<_>, MonomorphizationError>>()?;

    let program = MonomorphicLIRProgram {
        id: program_id,
        roots,
        functions,
    };
    program.assert_structural_invariants();
    Ok(program)
}

/// Seals one type-specialized function under a fresh monomorphic identity.
///
/// Function metadata and closed evidence do not refer to local control-flow
/// entities. The body does, so this operation first predeclares its complete
/// block/value identity map and uses that map for every body record.
fn seal_function(
    draft: &TypeSpecializationDraft<'_>,
    function: &TypeSpecializedFunction,
    function_ids: &[MonomorphicLIRFunctionID],
) -> Result<MonomorphicLIRFunction, MonomorphizationError> {
    // The planned-instance index aligns the independently predeclared function
    // identities with the draft's exact call and evidence targets.
    //
    let id = function_ids[function.planned_instance.index()];
    let planned = draft
        .plan
        .instance(function.planned_instance)
        .expect("a draft function retains its planned instance");
    let source_function = draft
        .source
        .function(function.template)
        .expect("a draft function retains its source template");
    let display_name = draft
        .source
        .declaration(source_function.declaration())
        .and_then(|declaration| draft.source.binding(declaration.binding()))
        .and_then(|binding| binding.name().text())
        .unwrap_or("<anonymous>")
        .to_owned();

    // Local identities must be complete before even the entry ID is sealed.
    // Signature types, evidence, and bodies can then be translated without
    // consulting source presentation order.
    //
    let identities = MonomorphicFunctionIdentityMap::predeclare(function, id);
    let function_span = function.source_span;

    let parameters = function
        .parameters
        .iter()
        .enumerate()
        .map(|(ordinal, parameter)| {
            Ok(MonomorphicLIRParameter {
                name: declaration_name(draft.source, parameter.source_declaration)
                    .map(str::to_owned)
                    .unwrap_or_else(|| format!("argument{ordinal}")),
                value: identities.get_value(parameter.value),
                type_: seal_type(draft, parameter.type_, function_span)?,
            })
        })
        .collect::<Result<Vec<_>, MonomorphizationError>>()?;
    let return_type = seal_type(draft, function.return_type, function_span)?;
    let evidence = planned
        .evidence()
        .iter()
        .map(|evidence| MonomorphicLIRConformance {
            description: format_witness(draft.source, draft.plan, evidence.witness()),
            requirement_targets: evidence
                .requirement_targets()
                .iter()
                .map(|target| seal_planned_callable(*target, function_ids))
                .collect(),
        })
        .collect();

    let blocks = function
        .blocks
        .iter()
        .map(|block| seal_block(draft, block, function_ids, &identities, function_span))
        .collect::<Result<Vec<_>, MonomorphizationError>>()?;

    Ok(MonomorphicLIRFunction {
        id,
        display_name,
        linkage_name: function.linkage_name.clone(),
        origin: seal_origin(planned.origin(), function_ids),
        source_span: function.source_span,
        evidence,
        parameters,
        return_type,
        entry_block_id: identities.get_block(function.entry_block_id),
        blocks,
    })
}

/// Seals one block while preserving its presentation position and stable ID.
fn seal_block(
    draft: &TypeSpecializationDraft<'_>,
    block: &TypeSpecializedBlock,
    function_ids: &[MonomorphicLIRFunctionID],
    identities: &MonomorphicFunctionIdentityMap,
    function_span: Option<Span>,
) -> Result<MonomorphicLIRBlock, MonomorphizationError> {
    // A block parameter's type is already closed under this exact function
    // instance. Sealing admits only runtime types and preserves its value ID so
    // that incoming edge arguments remain positionally meaningful.
    //
    let parameters = block
        .parameters
        .iter()
        .map(|parameter| {
            let span = parameter
                .source_span
                .or(block.source_span)
                .or(function_span);
            Ok(MonomorphicLIRBlockParameter {
                value: identities.get_value(parameter.value),
                type_: seal_type(draft, parameter.type_, span)?,
                source_span: parameter.source_span,
            })
        })
        .collect::<Result<Vec<_>, MonomorphizationError>>()?;

    let instructions = block
        .instructions
        .iter()
        .map(|instruction| {
            seal_instruction(
                draft,
                instruction,
                function_ids,
                identities,
                block.source_span.or(function_span),
            )
        })
        .collect::<Result<Vec<_>, MonomorphizationError>>()?;

    Ok(MonomorphicLIRBlock {
        id: identities.get_block(block.id),
        display_name: block.display_name.clone(),
        source_span: block.source_span,
        parameters,
        instructions,
        terminator: seal_terminator(&block.terminator, identities),
    })
}

/// Seals one executable instruction and every identity that it references.
fn seal_instruction(
    draft: &TypeSpecializationDraft<'_>,
    instruction: &TypeSpecializedInstruction,
    function_ids: &[MonomorphicLIRFunctionID],
    identities: &MonomorphicFunctionIdentityMap,
    enclosing_span: Option<Span>,
) -> Result<MonomorphicLIRInstruction, MonomorphizationError> {
    let span = instruction.source_span.or(enclosing_span);
    let kind = match &instruction.kind {
        TypeSpecializedInstructionKind::UnitConstant => MonomorphicLIRInstructionKind::UnitConstant,
        TypeSpecializedInstructionKind::BooleanConstant(value) => {
            MonomorphicLIRInstructionKind::BooleanConstant(*value)
        }
        TypeSpecializedInstructionKind::IntegerConstant(value) => {
            let value = i32::try_from(*value).map_err(|_| {
                readiness_error(
                    format!("monomorphic LIR cannot encode integer `{value}` as Int32"),
                    "this runtime constant is outside the signed Int32 range",
                    span,
                )
            })?;
            MonomorphicLIRInstructionKind::IntegerConstant(value)
        }
        TypeSpecializedInstructionKind::Call {
            callable,
            arguments,
        } => MonomorphicLIRInstructionKind::Call {
            callable: seal_specialized_callable(draft, *callable, function_ids),
            arguments: arguments
                .iter()
                .map(|argument| identities.get_value(*argument))
                .collect(),
        },
    };

    Ok(MonomorphicLIRInstruction {
        result: identities.get_value(instruction.result),
        result_type: seal_type(draft, instruction.result_type, span)?,
        source_span: instruction.source_span,
        kind,
    })
}

/// Seals one specialized callable as an exact monomorphic target.
fn seal_specialized_callable(
    draft: &TypeSpecializationDraft<'_>,
    callable: TypeSpecializedCallable,
    function_ids: &[MonomorphicLIRFunctionID],
) -> MonomorphicLIRCallable {
    match callable {
        TypeSpecializedCallable::Function(target) => {
            let target = draft
                .function(target)
                .expect("a specialized call target belongs to its draft");
            MonomorphicLIRCallable::Function(function_ids[target.planned_instance.index()])
        }
        TypeSpecializedCallable::KernelIntrinsic(intrinsic) => {
            MonomorphicLIRCallable::KernelIntrinsic(
                MonomorphicLIRKernelIntrinsic::from_generic_lir(intrinsic),
            )
        }
    }
}

/// Seals one mandatory final control-flow operation.
fn seal_terminator(
    terminator: &TypeSpecializedTerminator,
    identities: &MonomorphicFunctionIdentityMap,
) -> MonomorphicLIRTerminator {
    let kind = match &terminator.kind {
        TypeSpecializedTerminatorKind::Return(value) => {
            MonomorphicLIRTerminatorKind::Return(identities.get_value(*value))
        }
        TypeSpecializedTerminatorKind::Branch(destination) => {
            MonomorphicLIRTerminatorKind::Branch(identities.seal_destination(destination))
        }
        TypeSpecializedTerminatorKind::ConditionalBranch {
            condition,
            true_destination,
            false_destination,
        } => MonomorphicLIRTerminatorKind::ConditionalBranch {
            condition: identities.get_value(*condition),
            true_destination: identities.seal_destination(true_destination),
            false_destination: identities.seal_destination(false_destination),
        },
    };

    MonomorphicLIRTerminator {
        source_span: terminator.source_span,
        kind,
    }
}

// Sealing changes the owner of every block and value identity. Deriving an
// output identity at each use site would appear simple because stable indices
// are preserved, but it would fail to prove that the referenced source entity
// was actually declared in this function. A complete inventory makes the
// translation both order-independent and exact: definitions are inserted once
// before body traversal, and every entry, edge, operand, and result performs a
// checked lookup against that inventory.
//
struct MonomorphicFunctionIdentityMap {
    source_function: TypeSpecializedFunctionID,
    output_function: MonomorphicLIRFunctionID,
    blocks: HashMap<TypeSpecializedBlockID, MonomorphicLIRBlockID>,
    values: HashMap<TypeSpecializedValueID, MonomorphicLIRValueID>,
}

impl MonomorphicFunctionIdentityMap {
    /// Predeclares every identity that can be referenced by a function body.
    ///
    /// Function parameters, block parameters, and instruction results comprise
    /// all SSA definitions in the type-specialized representation. Inventorying
    /// all three categories before translation admits forward references at
    /// control-flow edges without weakening exact owner checking.
    fn predeclare(
        source: &TypeSpecializedFunction,
        output_function: MonomorphicLIRFunctionID,
    ) -> Self {
        let mut identities = Self {
            source_function: source.id,
            output_function,
            blocks: HashMap::new(),
            values: HashMap::new(),
        };

        // Block identity is a separate namespace from values, but both are
        // complete before either one can appear on an edge.
        //
        for block in &source.blocks {
            identities.predeclare_block(block.id);
        }

        // All SSA definition categories share one function-owned value
        // namespace. Duplicate indices therefore fail at inventory time rather
        // than aliasing silently during body translation.
        //
        for parameter in &source.parameters {
            identities.predeclare_value(parameter.value);
        }
        for block in &source.blocks {
            for parameter in &block.parameters {
                identities.predeclare_value(parameter.value);
            }
            for instruction in &block.instructions {
                identities.predeclare_value(instruction.result);
            }
        }

        identities
    }

    /// Adds one specialized block while preserving its stable source index.
    fn predeclare_block(&mut self, source: TypeSpecializedBlockID) {
        assert_eq!(
            source.function(),
            self.source_function,
            "a sealed block originates in the specialized function being copied"
        );
        let output = MonomorphicLIRBlockID::new(self.output_function, source.index());
        assert!(
            self.blocks.insert(source, output).is_none(),
            "a type-specialized block identity is declared once"
        );
    }

    /// Adds one source definition while preserving its stable value index.
    fn predeclare_value(&mut self, source: TypeSpecializedValueID) {
        assert_eq!(
            source.function(),
            self.source_function,
            "a sealed SSA definition originates in the specialized function being copied"
        );
        let output = MonomorphicLIRValueID::new(self.output_function, source.index());
        assert!(
            self.values.insert(source, output).is_none(),
            "a type-specialized SSA value is defined once"
        );
    }

    /// Returns the exact monomorphic block declared for a specialized block.
    fn get_block(&self, source: TypeSpecializedBlockID) -> MonomorphicLIRBlockID {
        *self
            .blocks
            .get(&source)
            .expect("every specialized block reference names a declared block")
    }

    /// Returns the exact monomorphic value declared for a specialized value.
    fn get_value(&self, source: TypeSpecializedValueID) -> MonomorphicLIRValueID {
        *self
            .values
            .get(&source)
            .expect("every specialized value reference names a declared SSA definition")
    }

    /// Seals one edge by resolving its target and arguments through the inventory.
    fn seal_destination(
        &self,
        source: &TypeSpecializedBranchDestination,
    ) -> MonomorphicLIRBranchDestination {
        MonomorphicLIRBranchDestination {
            target: self.get_block(source.target),
            arguments: source
                .arguments
                .iter()
                .map(|argument| self.get_value(*argument))
                .collect(),
        }
    }
}

fn seal_origin(
    origin: PlannedFunctionOrigin,
    functions: &[MonomorphicLIRFunctionID],
) -> MonomorphicLIRFunctionOrigin {
    match origin {
        PlannedFunctionOrigin::Root { source_span, .. } => {
            MonomorphicLIRFunctionOrigin::Root { source_span }
        }
        PlannedFunctionOrigin::Call {
            caller,
            source_span,
            ..
        } => MonomorphicLIRFunctionOrigin::Call {
            caller: functions[caller.index()],
            source_span,
        },
        PlannedFunctionOrigin::Evidence {
            consumer,
            source_span,
            ..
        } => MonomorphicLIRFunctionOrigin::Evidence {
            consumer: functions[consumer.index()],
            source_span,
        },
    }
}

fn seal_planned_callable(
    callable: PlannedCallable,
    functions: &[MonomorphicLIRFunctionID],
) -> MonomorphicLIRCallable {
    match callable {
        PlannedCallable::Function(function) => {
            MonomorphicLIRCallable::Function(functions[function.index()])
        }
        PlannedCallable::KernelIntrinsic(intrinsic) => MonomorphicLIRCallable::KernelIntrinsic(
            MonomorphicLIRKernelIntrinsic::from_generic_lir(intrinsic),
        ),
    }
}

fn seal_type(
    draft: &TypeSpecializationDraft<'_>,
    type_: TypeSpecializedType,
    span: Option<Span>,
) -> Result<MonomorphicLIRType, MonomorphizationError> {
    let term = draft
        .plan
        .term(type_.term())
        .expect("a specialized runtime type belongs to its plan");
    match term.kind() {
        CanonicalSpecializationTermKind::Concrete(CanonicalSpecializationValue::BuiltinType(
            GenericLIRBuiltinType::Bool,
        )) => Ok(MonomorphicLIRType::Bool),
        CanonicalSpecializationTermKind::Concrete(CanonicalSpecializationValue::BuiltinType(
            GenericLIRBuiltinType::Int32,
        )) => Ok(MonomorphicLIRType::Int32),
        CanonicalSpecializationTermKind::Concrete(CanonicalSpecializationValue::BuiltinType(
            GenericLIRBuiltinType::Unit,
        )) => Ok(MonomorphicLIRType::Unit),
        CanonicalSpecializationTermKind::FunctionType { .. } => Err(readiness_error(
            "monomorphic LIR does not support first-class function values yet",
            "this runtime use of a function type requires function-value representation and ABI lowering",
            span,
        )),
        _ => Err(readiness_error(
            "monomorphic LIR currently supports only Bool, Int32, and Unit runtime values",
            "this runtime type is outside the sealed subset of Bool, Int32, and Unit",
            span,
        )),
    }
}

fn readiness_error(
    message: impl Into<String>,
    label: impl Into<String>,
    span: Option<Span>,
) -> MonomorphizationError {
    MonomorphizationError {
        diagnostics: vec![Diagnostic::new(
            Severity::Error,
            message,
            Label::new(
                span.expect("reachable monomorphic LIR has a diagnostic anchor"),
                label,
            ),
        )],
    }
}

fn declaration_name(
    program: &GenericLIRProgram,
    id: crate::GenericLIRDeclarationID,
) -> Option<&str> {
    program
        .declaration(id)
        .and_then(|declaration| program.binding(declaration.binding()))
        .and_then(|binding| binding.name().text())
}
