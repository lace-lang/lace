//! Translation from sealed monomorphic LIR into LLVM IR.
//!
//! Every callable and SSA value arrives structurally sealed: its owner and
//! concrete runtime type have already been established. The lowerer preserves
//! those owner-qualified identities in exact lookup tables: a program-wide
//! function table supports calls regardless of declaration order, while fresh
//! block, value, and phi tables keep every function body self-contained.
//! Physical LLVM blocks are created in stable identity order with the exact
//! entry first. Body emission instead follows reverse postorder so a dominating
//! definition exists before any ordinary cross-block use. Phi operands are
//! patched from an ordered edge ledger only after all body values exist.
//! Backend-only instruction expansion may split one LIR block into multiple
//! physical LLVM blocks; each ledger edge therefore retains the physical tail
//! that actually emits its branch, while LIR targets still resolve to their
//! precreated physical entries.
//! Checked fixed-width arithmetic also uses this split-block mechanism.
//! Overflow intrinsics expose their status bit, while signed division and
//! remainder first exclude zero divisors and the minimum-value/-1 pair before
//! LLVM may execute its partial `sdiv` or `srem` operation.
//!
//! Lace Unit remains a real singleton value through monomorphic LIR, but it
//! carries no runtime information. This boundary therefore erases Unit values:
//! Unit-returning functions use LLVM `void`, Unit parameters and arguments are
//! omitted, and Unit constants and call results occupy the value ledger without
//! producing LLVM SSA values. That value-level convention does not decide how
//! future addressable Unit storage or pointers to Unit are represented.
//! The authenticated kernel trap follows that Unit-erasure convention for its
//! logical result, but emits `llvm.trap` before erasure. Its dedicated LIR
//! terminator then emits LLVM `unreachable`; no C declaration, runtime helper,
//! abort policy, or false uninhabited-Unit claim enters the native contract.
//!
//! Structural tuples cross this boundary as literal LLVM structs. Positive
//! fixed Arrays use literal LLVM arrays; zero-count Arrays use an
//! element-independent empty struct so their logical `T` does not acquire a
//! physical containment edge. Nominal structs use identified LLVM struct
//! types. Every nominal identity is predeclared before structural layouts and
//! nominal bodies are formed, and the sealed cross-kind ledger orders nested
//! tuples and Arrays child-first. Aggregate operations remain SSA value
//! operations: construction and functional update produce fresh aggregate
//! values, projection reads an exact ordinal, and Array count becomes a target
//! `Int` constant after any value base has already been evaluated. A statically
//! proven Array index uses direct aggregate extraction or insertion. A runtime
//! check expands to signed lower and upper comparisons, a trap path, and one
//! proven-valid continuation. Payload selection and functional update consume
//! that checked-index SSA value without repeating the guard. LLVM cannot
//! dynamically select or replace an aggregate element in SSA, so each runtime
//! payload operation receives one backend-private scratch slot at function
//! entry. A selection spills, addresses, and loads one element; an update
//! spills once, stores all replacements, and reloads the complete Array once.
//! Unit elements use zero-sized storage even though direct Unit values erase;
//! their runtime checks remain executable while all payload work disappears.
//! Nonempty structural values are always materialized, including all-Unit
//! shapes whose target store size is zero.
//!
//! Call-scoped foreign byte regions adapt either fixed `Byte` Arrays or
//! length-bearing Strings without making their private carriers a C ABI
//! promise. Each Array region owns one function-entry scratch allocation,
//! including a one-byte address-only carrier for a zero extent; an immutable
//! String region instead projects its descriptor only after the source-ordered
//! overflow-safe check against that descriptor's exact count. Lowering passes
//! the selected address and extent in the foreign parameter's ABI position,
//! performs the direct call, and individually rebuilds each mutable whole
//! Array after normal return. No region pointer enters the ordinary LLVM value
//! ledger or survives the call.
//!
//! Enums cross as distinct identified LLVM structs whose backend-private
//! sum-of-products layouts retain one packed tag and typed products for
//! payload-bearing runtime cases. Construction evaluates source operands before
//! assembling only the selected product. A logical enum switch extracts the
//! tag and uses one backend-only trampoline per logical case group; an exact
//! case trampoline may then extract the payload positions requested by its LIR
//! edge and supply them to downstream phis. LLVM's required physical default
//! instead ends in `unreachable` and is never a Lace wildcard/default arm.
//! Empty enums have a legal empty carrier but no construction; their grounded
//! LIR terminator emits `unreachable` without producing a value.
//!
//! Bool carries one bit of runtime information and maps to LLVM `i1` throughout
//! this generated module. That backend representation is not a promise about a
//! stable Lace ABI, C `_Bool`, argument extension attributes, or storage layout.
//!
//! Authenticated `Core.Byte` retains its distinct ordinary Lace identity while
//! mapping privately to LLVM `i8` for constants, signatures, calls, results,
//! phis, and aggregate members. That uniform transport choice supplies neither
//! C identity nor a stable foreign ABI contract.
//!
//! Static `Core.String` values use a backend-private `{ptr, Lace Int}`
//! descriptor. Each literal's pointer names an exact-size private constant byte
//! object with no appended terminator; empty and embedded-NUL payloads therefore
//! need no sentinel. Count extraction never reads storage. A dynamic code-unit
//! access checks both signed bounds and traps before its continuation forms an
//! inbounds byte GEP and load. This internal transport neither exposes address
//! identity. The authenticated foreign bridge may project the same descriptor
//! only as one immediate read-only call operand.
//!
//! Ordinary Lace `Int` retains its own monomorphic identity and maps through
//! the selected target's [`lace_target::LaceDataLayout`]. Equal physical facts
//! never grant it the identity or invocation contract of a C/POSIX ABI integer.
//! Constants, signatures, aggregate members, and compiler-kernel widening all
//! use that same target-language mapping.
//!
//! Raw and recursively typed target pointers retain distinct logical identities
//! through monomorphic LIR, then share LLVM 18's opaque default-address-space
//! `ptr` carrier here. The mapping is transport only and provides no dereference
//! instructions, address-space variants, pointer constants, or inferred
//! parameter attributes.
//!
//! Reachable foreign callables retain separate logical and native identities.
//! Canonical exact-symbol contracts form bodyless LLVM declarations before any
//! Lace body is emitted; distinct compatible Lace declarations then share that
//! physical declaration while retaining independent ordinal maps for direct
//! Unit erasure. Merely dormant foreign source metadata never enters this
//! sealed inventory and consequently emits no LLVM entity.

use std::collections::{HashMap, HashSet};
use std::fmt;

use inkwell::basic_block::BasicBlock;
use inkwell::builder::Builder;
use inkwell::context::Context;
use inkwell::intrinsics::Intrinsic;
use inkwell::module::{Linkage, Module};
use inkwell::types::{ArrayType, BasicMetadataTypeEnum, BasicType, BasicTypeEnum, FunctionType};
use inkwell::values::{
    BasicMetadataValueEnum, BasicValue, BasicValueEnum, FunctionValue, IntValue, PhiValue,
    PointerValue, StructValue, UnnamedAddress,
};
use inkwell::IntPredicate;
use lace_ir::{
    LIRKernelValueType, LIRStaticUTF8Value, LIRStringBoundsEvidence,
    MonomorphicLIRArrayBoundsEvidence, MonomorphicLIRArrayElementUpdate, MonomorphicLIRArrayID,
    MonomorphicLIRBlock, MonomorphicLIRBlockID, MonomorphicLIRBranchDestination,
    MonomorphicLIRCallable, MonomorphicLIRCompilerOperation, MonomorphicLIRCompilerOperationID,
    MonomorphicLIRCompilerOperationKind, MonomorphicLIREnumCaseID,
    MonomorphicLIREnumPayloadInitializer, MonomorphicLIREnumPayloadSlotID, MonomorphicLIRFieldID,
    MonomorphicLIRForeignByteRegionBoundsEvidence, MonomorphicLIRForeignByteRegionSource,
    MonomorphicLIRForeignCallArgument, MonomorphicLIRForeignFunctionID, MonomorphicLIRFunction,
    MonomorphicLIRFunctionID, MonomorphicLIRIncomingOperand, MonomorphicLIRInstruction,
    MonomorphicLIRInstructionKind, MonomorphicLIRKernelIntrinsic, MonomorphicLIRProgram,
    MonomorphicLIRScalarBoundaryOperation, MonomorphicLIRScalarBoundaryRangeEvidence,
    MonomorphicLIRScalarIntegerDomain, MonomorphicLIRStructConstructorID,
    MonomorphicLIRStructFieldInitializer, MonomorphicLIRTerminator, MonomorphicLIRTerminatorKind,
    MonomorphicLIRType, MonomorphicLIRValueID,
};
use lace_target::IntegerSignedness;

mod aggregate_layouts;
mod checked_array_index;
mod checked_byte_region;
mod checked_int32_division;
mod checked_signed_integer_arithmetic;
mod checked_string_index;
mod compiler_operations;
mod foreign_functions;
mod signed_integer_comparison;

use aggregate_layouts::LLVMAggregateLayouts;
use foreign_functions::{LLVMForeignCallArgument, LLVMForeignFunctions};

use crate::backend_target::LLVMBackendTarget;

/// Emits an LLVM module from one structurally valid sealed program.
pub(super) fn lower_lir_to_llvm<'ctx>(
    context: &'ctx Context,
    program: &MonomorphicLIRProgram,
    backend_target: &LLVMBackendTarget<'ctx>,
) -> Module<'ctx> {
    let llvm_module = context.create_module("lace");
    backend_target.configure_module(&llvm_module);
    let builder = context.create_builder();
    let aggregates = LLVMAggregateLayouts::lower(context, program, backend_target);
    let foreign_functions =
        LLVMForeignFunctions::lower(context, &llvm_module, program, backend_target);
    let mut lowerer = LLVMModuleLowerer::new(
        context,
        &llvm_module,
        &builder,
        aggregates,
        foreign_functions,
        backend_target,
        program,
    );

    lowerer.predeclare_functions(program);
    lowerer.lower_function_bodies(program);

    llvm_module
}

/// State shared by all function bodies in one LLVM module.
///
/// The function map is populated completely before any body is visited. Calls
/// to later functions, recursive calls, and calls between mutually recursive
/// functions therefore all take the same exact-ID lookup path.
struct LLVMModuleLowerer<'ctx, 'request> {
    context: &'ctx Context,
    module: &'request Module<'ctx>,
    builder: &'request Builder<'ctx>,
    aggregates: LLVMAggregateLayouts<'ctx>,
    foreign_functions: LLVMForeignFunctions<'ctx>,
    backend_target: &'request LLVMBackendTarget<'ctx>,
    compiler_operations_by_id:
        HashMap<MonomorphicLIRCompilerOperationID, MonomorphicLIRCompilerOperation>,
    functions: HashMap<MonomorphicLIRFunctionID, FunctionValue<'ctx>>,
}

/// The exact LIR block and its precreated physical LLVM entry block.
///
/// Keeping both forms behind the stable block identity prevents later phases
/// from rediscovering a target through presentation position or display text.
/// Instruction expansion may append backend-only blocks, but an LIR branch
/// target must always enter here so its phis execute before its body.
#[derive(Clone, Copy)]
struct LoweredBasicBlock<'lir, 'ctx> {
    lir: &'lir MonomorphicLIRBlock,
    llvm: BasicBlock<'ctx>,
}

/// One control-flow edge whose LIR arguments still need to populate phis.
///
/// This is deliberately an occurrence ledger rather than a map keyed by its
/// endpoints. The current LIR excludes parallel conditional edges, but keeping
/// every occurrence distinct avoids baking that temporary restriction into the
/// lowering architecture. `predecessor` is the physical LLVM tail that emits
/// the branch. It can differ from the LIR block's physical entry after a
/// checked instruction inserts trap and continuation blocks.
struct PendingControlFlowEdge<'ctx> {
    /// The physical LLVM tail that actually owns the outgoing branch.
    predecessor: BasicBlock<'ctx>,
    target: MonomorphicLIRBlockID,
    incoming: Vec<PendingControlFlowOperand<'ctx>>,
}

/// One delayed phi operand, preserving whether its edge produced the value.
///
/// Ordinary branches forward existing SSA identities. Exact enum-case
/// trampolines instead materialize requested payload positions in their own
/// physical block, so the resulting LLVM value cannot enter the function-wide
/// LIR value ledger. Retaining the exact slot identity here lets final phi
/// patching check the edge-local value against the semantic parameter type.
#[derive(Clone, Copy)]
enum PendingControlFlowOperand<'ctx> {
    Existing(MonomorphicLIRValueID),
    EnumPayload {
        slot: MonomorphicLIREnumPayloadSlotID,
        value: LoweredRuntimeValue<'ctx>,
    },
}

/// The sealed proof source for one checked Array-index SSA value.
///
/// Selection and update instructions intentionally carry only the checked
/// value. This function-local registry preserves the defining check's Array
/// identity and executable evidence so each consumer can choose a payload
/// strategy without rediscovering bounds or emitting another guard.
#[derive(Clone, Copy)]
struct LLVMCheckedArrayIndex {
    array: MonomorphicLIRArrayID,
    bounds_evidence: MonomorphicLIRArrayBoundsEvidence,
}

/// Entry-allocated storage needed by runtime Array payload operations.
///
/// Each exact LIR result owns at most one slot. Selection and update use
/// separate maps because their scratch lifetimes and payload algorithms are
/// independent even when both consume the same checked index.
struct LLVMArrayScratchSlots<'ctx> {
    selections: HashMap<MonomorphicLIRValueID, PointerValue<'ctx>>,
    updates: HashMap<MonomorphicLIRValueID, PointerValue<'ctx>>,
}

/// Checked-index provenance and payload storage for one LLVM function.
///
/// Array instruction lowering consults this state after a stable prepass. The
/// state makes the relationship between proof discovery and scratch allocation
/// explicit without mixing either concern into the general SSA value ledger.
struct LLVMArrayFunctionState<'ctx> {
    checked_indices: HashMap<MonomorphicLIRValueID, LLVMCheckedArrayIndex>,
    scratch_slots: LLVMArrayScratchSlots<'ctx>,
}

/// One entry-allocated contiguous byte carrier for one region operand.
///
/// The allocation is private to one exact `ForeignCall` argument and survives
/// for the complete native call. A zero-length logical Array receives a
/// one-byte carrier solely so the adapter can pass a stable address; neither
/// Lace nor the no-retain C contract permits observing that address.
#[derive(Clone, Copy)]
struct LLVMForeignByteRegionScratch<'ctx> {
    storage: PointerValue<'ctx>,
    storage_type: ArrayType<'ctx>,
    array: MonomorphicLIRArrayID,
}

/// One validated backend-private `{ address, count }` String descriptor.
///
/// Keeping its projections here gives ordinary String observation and the
/// call-scoped C adapter one physical-layout authority. The wrapper never
/// enters the LIR value vocabulary and therefore cannot expose the address as
/// an ordinary Lace value.
#[derive(Clone, Copy)]
struct LLVMStringDescriptor<'ctx> {
    carrier: StructValue<'ctx>,
}

impl<'ctx> LLVMStringDescriptor<'ctx> {
    fn address(self, builder: &inkwell::builder::Builder<'ctx>, name: &str) -> PointerValue<'ctx> {
        expect_llvm_builder_result(
            "String descriptor address extraction",
            builder.build_extract_value(self.carrier, 0, name),
        )
        .into_pointer_value()
    }

    fn count(self, builder: &inkwell::builder::Builder<'ctx>, name: &str) -> IntValue<'ctx> {
        expect_llvm_builder_result(
            "String descriptor count extraction",
            builder.build_extract_value(self.carrier, 1, name),
        )
        .into_int_value()
    }
}

/// Entry storage indexed by exact call-result identity and argument ordinal.
struct LLVMForeignByteRegionFunctionState<'ctx> {
    scratches: HashMap<(MonomorphicLIRValueID, usize), LLVMForeignByteRegionScratch<'ctx>>,
}

impl<'ctx> LLVMForeignByteRegionFunctionState<'ctx> {
    fn new() -> Self {
        Self {
            scratches: HashMap::new(),
        }
    }

    fn scratch(
        &self,
        call: MonomorphicLIRValueID,
        argument_ordinal: usize,
    ) -> LLVMForeignByteRegionScratch<'ctx> {
        *self
            .scratches
            .get(&(call, argument_ordinal))
            .expect("every sealed region operand owns one entry scratch")
    }
}

/// The payload operation whose exact result owns an Array scratch slot.
#[derive(Clone, Copy)]
enum LLVMArrayScratchPurpose {
    Selection,
    Update,
}

impl LLVMArrayScratchPurpose {
    /// Returns the stable explanatory component used in LLVM value names.
    ///
    const fn name_component(self) -> &'static str {
        match self {
            Self::Selection => "selection",
            Self::Update => "update",
        }
    }
}

impl LLVMArrayScratchSlots<'_> {
    /// Starts an empty function-local scratch inventory.
    ///
    fn new() -> Self {
        Self {
            selections: HashMap::new(),
            updates: HashMap::new(),
        }
    }
}

impl LLVMArrayFunctionState<'_> {
    /// Starts an empty function-local Array inventory.
    ///
    fn new() -> Self {
        Self {
            checked_indices: HashMap::new(),
            scratch_slots: LLVMArrayScratchSlots::new(),
        }
    }

    /// Resolves the proof source for one checked Array-index SSA value.
    ///
    fn checked_index(&self, id: MonomorphicLIRValueID) -> LLVMCheckedArrayIndex {
        *self
            .checked_indices
            .get(&id)
            .expect("every consumed checked Array index has one defining check")
    }
}

/// Exact identities and delayed work for lowering one function body.
///
/// `block_layout` records the deterministic LLVM presentation order: exact
/// entry first, then source-stable block identity. The body emission order is
/// calculated separately from control flow because presentation order cannot
/// guarantee that a dominating definition has been materialized before a
/// dominated use.
struct LLVMFunctionLoweringState<'lir, 'ctx> {
    function: &'lir MonomorphicLIRFunction,
    llvm_function: FunctionValue<'ctx>,
    block_layout: Vec<MonomorphicLIRBlockID>,
    blocks_by_id: HashMap<MonomorphicLIRBlockID, LoweredBasicBlock<'lir, 'ctx>>,
    values_by_id: HashMap<MonomorphicLIRValueID, LoweredRuntimeValue<'ctx>>,
    phis_by_parameter: HashMap<MonomorphicLIRValueID, PhiValue<'ctx>>,
    arrays: LLVMArrayFunctionState<'ctx>,
    foreign_byte_regions: LLVMForeignByteRegionFunctionState<'ctx>,
    pending_edges: Vec<PendingControlFlowEdge<'ctx>>,
}

impl<'lir, 'ctx> LLVMFunctionLoweringState<'lir, 'ctx> {
    /// Starts the empty exact-ID ledgers for one predeclared LLVM function.
    fn new(function: &'lir MonomorphicLIRFunction, llvm_function: FunctionValue<'ctx>) -> Self {
        Self {
            function,
            llvm_function,
            block_layout: Vec::new(),
            blocks_by_id: HashMap::new(),
            values_by_id: HashMap::new(),
            phis_by_parameter: HashMap::new(),
            arrays: LLVMArrayFunctionState::new(),
            foreign_byte_regions: LLVMForeignByteRegionFunctionState::new(),
            pending_edges: Vec::new(),
        }
    }

    /// Resolves one precreated block by its owner-qualified LIR identity.
    fn block(&self, id: MonomorphicLIRBlockID) -> LoweredBasicBlock<'lir, 'ctx> {
        *self
            .blocks_by_id
            .get(&id)
            .expect("every sealed monomorphic block was precreated in LLVM")
    }

    /// Resolves one already-lowered value by its owner-qualified LIR identity.
    fn value(&self, id: MonomorphicLIRValueID) -> LoweredRuntimeValue<'ctx> {
        *self
            .values_by_id
            .get(&id)
            .expect("the sealed monomorphic value is available at its use")
    }

    /// Records an ordinary edge whose operands are existing SSA definitions.
    fn record_value_edge(
        &mut self,
        predecessor: BasicBlock<'ctx>,
        destination: &MonomorphicLIRBranchDestination,
    ) {
        self.pending_edges.push(PendingControlFlowEdge {
            predecessor,
            target: destination.target(),
            incoming: destination
                .incoming()
                .iter()
                .map(|incoming| {
                    let MonomorphicLIRIncomingOperand::Value(value) = incoming else {
                        panic!("only an enum-switch trampoline can produce payload operands")
                    };
                    PendingControlFlowOperand::Existing(*value)
                })
                .collect(),
        });
    }

    /// Records an exact enum edge after its requested payloads are extracted.
    fn record_enum_edge(
        &mut self,
        predecessor: BasicBlock<'ctx>,
        destination: &MonomorphicLIRBranchDestination,
        incoming: Vec<PendingControlFlowOperand<'ctx>>,
    ) {
        assert_eq!(
            incoming.len(),
            destination.incoming().len(),
            "an exact enum edge preserves its sealed incoming arity"
        );
        self.pending_edges.push(PendingControlFlowEdge {
            predecessor,
            target: destination.target(),
            incoming,
        });
    }
}

/// The LLVM-boundary representation of one semantically real LIR value.
///
/// Unit definitions remain in this ledger so later uses resolve through the
/// same owner-qualified identities as materialized values. `ErasedUnit` means
/// only that the singleton carries no LLVM operand; it is not a statement that
/// Unit has no language-level value or can have no future storage address.
#[derive(Clone, Copy, Debug)]
enum LoweredRuntimeValue<'ctx> {
    /// An ordinary value represented by one LLVM basic value.
    Materialized(BasicValueEnum<'ctx>),
    /// The unique Unit value, intentionally absent from LLVM SSA.
    ErasedUnit,
}

impl<'ctx> LoweredRuntimeValue<'ctx> {
    /// Requires the materialized branch under an already-sealed type invariant.
    fn materialized(self, invariant: &str) -> BasicValueEnum<'ctx> {
        let Self::Materialized(value) = self else {
            panic!("{invariant}")
        };
        value
    }

    /// Returns the LLVM operand for a call, omitting erased Unit arguments.
    fn as_call_argument(self) -> Option<BasicMetadataValueEnum<'ctx>> {
        match self {
            Self::Materialized(value) => Some(value.into()),
            Self::ErasedUnit => None,
        }
    }
}

impl<'ctx, 'request> LLVMModuleLowerer<'ctx, 'request> {
    /// Starts module lowering with no LLVM functions declared yet.
    fn new(
        context: &'ctx Context,
        module: &'request Module<'ctx>,
        builder: &'request Builder<'ctx>,
        aggregates: LLVMAggregateLayouts<'ctx>,
        foreign_functions: LLVMForeignFunctions<'ctx>,
        backend_target: &'request LLVMBackendTarget<'ctx>,
        program: &MonomorphicLIRProgram,
    ) -> Self {
        let mut compiler_operations_by_id =
            HashMap::with_capacity(program.compiler_operations().len());
        for operation in program.compiler_operations() {
            assert!(
                compiler_operations_by_id
                    .insert(operation.id(), operation.clone())
                    .is_none(),
                "sealed monomorphic compiler operations have unique identities"
            );
        }
        assert_eq!(
            compiler_operations_by_id.len(),
            program.compiler_operations().len(),
            "every sealed compiler operation has one LLVM dispatch entry"
        );
        Self {
            context,
            module,
            builder,
            aggregates,
            foreign_functions,
            backend_target,
            compiler_operations_by_id,
            functions: HashMap::new(),
        }
    }

    /// Declares every LLVM function signature before lowering any calls.
    fn predeclare_functions(&mut self, program: &MonomorphicLIRProgram) {
        // Presentation order is deterministic; the hash table is only an exact
        // lookup index and must never choose LLVM output order.
        for function in program.functions() {
            assert!(
                self.module.get_function(function.linkage_name()).is_none(),
                "sealed monomorphic LIR has unique native linkage names"
            );
            let llvm_function = self.module.add_function(
                function.linkage_name(),
                self.llvm_function_type(function),
                None,
            );
            assert!(
                self.functions
                    .insert(function.id(), llvm_function)
                    .is_none(),
                "sealed monomorphic LIR has unique function identities"
            );
        }
        assert_eq!(self.functions.len(), program.functions().len());
    }

    /// Runs the complete block, value, body, and phi phases for each function.
    fn lower_function_bodies(&self, program: &MonomorphicLIRProgram) {
        for function in program.functions() {
            let llvm_function = *self
                .functions
                .get(&function.id())
                .expect("every monomorphic function was predeclared");
            let mut state = LLVMFunctionLoweringState::new(function, llvm_function);

            self.precreate_basic_blocks(&mut state);
            self.seed_parameters(function, llvm_function, &mut state.values_by_id);
            self.precreate_block_parameters(&mut state);
            self.precreate_array_operation_state(&mut state);
            self.precreate_foreign_byte_region_state(&mut state);

            for block in self.reverse_postorder(&state) {
                self.lower_block(block, &mut state);
            }
            self.patch_phi_incoming_values(&state);
        }
    }

    /// Creates every LLVM block before any instruction can refer to a target.
    ///
    /// LLVM interprets its first physical block as the function entry, so the
    /// exact LIR entry must lead the layout even when it appears elsewhere in
    /// the published block vector. Remaining blocks use their source-stable ID
    /// indices for deterministic presentation. Those indices choose only
    /// output order; all relationships still resolve through the exact-ID map.
    fn precreate_basic_blocks(&self, state: &mut LLVMFunctionLoweringState<'_, 'ctx>) {
        let entry = state.function.entry_block_id();
        let mut layout = state.function.blocks().iter().collect::<Vec<_>>();
        layout.sort_by_key(|block| (block.id() != entry, block.id().index()));

        for block in layout {
            let fallback_name = format!("lace.block.{}", block.id().index());
            let llvm_block = self.context.append_basic_block(
                state.llvm_function,
                block.display_name().unwrap_or(&fallback_name),
            );
            assert!(
                state
                    .blocks_by_id
                    .insert(
                        block.id(),
                        LoweredBasicBlock {
                            lir: block,
                            llvm: llvm_block,
                        },
                    )
                    .is_none(),
                "sealed monomorphic LIR presents each block identity once"
            );
            state.block_layout.push(block.id());
        }

        assert_eq!(
            state.blocks_by_id.len(),
            state.function.blocks().len(),
            "every sealed monomorphic block has one LLVM counterpart"
        );
        assert_eq!(
            state.block_layout.first(),
            Some(&entry),
            "the exact monomorphic entry is the first LLVM block"
        );
    }

    /// Defines every block parameter before lowering ordinary instructions.
    ///
    /// Materialized parameters become LLVM phis at the start of their blocks.
    /// Unit parameters instead enter the ordinary value ledger as erased
    /// values, so their later uses resolve exactly without producing LLVM SSA.
    fn precreate_block_parameters(&self, state: &mut LLVMFunctionLoweringState<'_, 'ctx>) {
        let block_layout = state.block_layout.clone();
        for block_id in block_layout {
            let block = state.block(block_id);
            self.builder.position_at_end(block.llvm);

            for parameter in block.lir.parameters() {
                let lowered = match self.llvm_materialized_type(parameter.type_()) {
                    None => LoweredRuntimeValue::ErasedUnit,
                    Some(type_) => {
                        let name = format!("lace.value.{}", parameter.value().index());
                        let phi = expect_llvm_builder_result(
                            "block-parameter phi",
                            self.builder.build_phi(type_, &name),
                        );
                        assert!(
                            state
                                .phis_by_parameter
                                .insert(parameter.value(), phi)
                                .is_none(),
                            "each materialized block parameter owns one LLVM phi"
                        );
                        LoweredRuntimeValue::Materialized(phi.as_basic_value())
                    }
                };
                assert!(
                    state
                        .values_by_id
                        .insert(parameter.value(), lowered)
                        .is_none(),
                    "sealed block parameters define distinct LIR SSA values"
                );
            }
        }
    }

    /// Indexes checked-index proofs and allocates runtime payload scratches.
    ///
    /// The first pass turns every `CheckArrayIndex` result into the local
    /// provenance consumed by selection and update. The second pass assigns
    /// one backend-private slot to each runtime payload operation. Allocating
    /// lazily at an operation site could put `alloca` inside a source loop and
    /// grow the stack on every iteration, so all slots are created at entry in
    /// stable block/instruction order. Known operations remain in aggregate
    /// SSA, and Unit operations retain their checks without receiving storage.
    ///
    fn precreate_array_operation_state(&self, state: &mut LLVMFunctionLoweringState<'_, 'ctx>) {
        for block_id in &state.block_layout {
            for instruction in state.block(*block_id).lir.instructions() {
                let MonomorphicLIRInstructionKind::CheckArrayIndex {
                    array,
                    bounds_evidence,
                    ..
                } = instruction.kind()
                else {
                    continue;
                };
                let checked_index = LLVMCheckedArrayIndex {
                    array: *array,
                    bounds_evidence: *bounds_evidence,
                };
                assert!(
                    state
                        .arrays
                        .checked_indices
                        .insert(instruction.result(), checked_index)
                        .is_none(),
                    "each sealed Array index check defines one exact SSA value",
                );
            }
        }

        let entry = state.block(state.function.entry_block_id()).llvm;
        self.builder.position_at_end(entry);

        // Scratch identity follows LIR identity rather than source position.
        // The stable CFG layout keeps LLVM output reproducible while retaining
        // an independent reusable slot for every repeated payload operation.
        //
        let mut expected_selection_slots = 0_usize;
        let mut expected_update_slots = 0_usize;
        for block_id in &state.block_layout {
            for instruction in state.block(*block_id).lir.instructions() {
                match instruction.kind() {
                    MonomorphicLIRInstructionKind::SelectArrayElement {
                        array,
                        checked_index,
                        ..
                    } => {
                        let checked = state.arrays.checked_index(*checked_index);
                        assert_eq!(
                            checked.array, *array,
                            "a sealed Array selection consumes a same-Array check",
                        );
                        if checked.bounds_evidence
                            != MonomorphicLIRArrayBoundsEvidence::RuntimeGuardRequired
                            || instruction.result_type() == MonomorphicLIRType::Unit
                        {
                            continue;
                        }

                        let scratch = self.create_array_scratch_slot(
                            *array,
                            instruction.result(),
                            LLVMArrayScratchPurpose::Selection,
                        );
                        assert!(
                            state
                                .arrays
                                .scratch_slots
                                .selections
                                .insert(instruction.result(), scratch)
                                .is_none(),
                            "one dynamic materialized selection owns one private scratch slot",
                        );
                        expected_selection_slots += 1;
                    }
                    MonomorphicLIRInstructionKind::UpdateArrayElements {
                        array, updates, ..
                    } => {
                        let (_, element_type) = self.aggregates.array_layout_shape(*array);
                        let requires_runtime_scratch = updates.iter().any(|update| {
                            let checked = state.arrays.checked_index(update.checked_index());
                            assert_eq!(
                                checked.array, *array,
                                "a sealed Array update consumes same-Array checks",
                            );
                            checked.bounds_evidence
                                == MonomorphicLIRArrayBoundsEvidence::RuntimeGuardRequired
                        });
                        if !requires_runtime_scratch || element_type == MonomorphicLIRType::Unit {
                            continue;
                        }

                        let scratch = self.create_array_scratch_slot(
                            *array,
                            instruction.result(),
                            LLVMArrayScratchPurpose::Update,
                        );
                        assert!(
                            state
                                .arrays
                                .scratch_slots
                                .updates
                                .insert(instruction.result(), scratch)
                                .is_none(),
                            "one dynamic materialized update owns one private scratch slot",
                        );
                        expected_update_slots += 1;
                    }
                    _ => {}
                }
            }
        }
        assert_eq!(
            state.arrays.scratch_slots.selections.len(),
            expected_selection_slots,
            "every dynamic materialized selection receives exactly one entry scratch",
        );
        assert_eq!(
            state.arrays.scratch_slots.updates.len(),
            expected_update_slots,
            "every dynamic materialized update receives exactly one entry scratch",
        );
    }

    /// Allocates one exact Array carrier in the current function entry.
    ///
    fn create_array_scratch_slot(
        &self,
        array: MonomorphicLIRArrayID,
        result: MonomorphicLIRValueID,
        purpose: LLVMArrayScratchPurpose,
    ) -> PointerValue<'ctx> {
        let (count, _) = self.aggregates.array_layout_shape(array);
        assert!(
            count > 0,
            "a runtime Array payload operation has at least one possible valid index",
        );
        let name = format!(
            "lace.array.{}.{}.scratch",
            purpose.name_component(),
            result.index()
        );
        expect_llvm_builder_result(
            "runtime Array-payload entry allocation",
            self.builder
                .build_alloca(self.aggregates.array_type(array), &name),
        )
    }

    /// Allocates every region adapter carrier once at function entry.
    ///
    /// A `ForeignCall` performs spill/call/reload atomically in source order,
    /// but allocating at the instruction itself could grow the stack on each
    /// loop iteration. This stable prepass gives each exact region operand its
    /// own call-duration carrier without exposing storage identity in LIR.
    fn precreate_foreign_byte_region_state(&self, state: &mut LLVMFunctionLoweringState<'_, 'ctx>) {
        let entry = state.block(state.function.entry_block_id()).llvm;
        self.builder.position_at_end(entry);

        let mut expected = 0_usize;
        for block_id in &state.block_layout {
            for instruction in state.block(*block_id).lir.instructions() {
                let MonomorphicLIRInstructionKind::ForeignCall { arguments, .. } =
                    instruction.kind()
                else {
                    continue;
                };
                for (argument_ordinal, argument) in arguments.iter().enumerate() {
                    let MonomorphicLIRForeignCallArgument::ByteRegion(region) = argument else {
                        continue;
                    };
                    let Some(array) = region.source().array() else {
                        continue;
                    };
                    let (count, element) = self.aggregates.array_layout_shape(array);
                    assert_eq!(
                        element,
                        MonomorphicLIRType::Byte,
                        "a sealed foreign region has Core.Byte elements",
                    );
                    let carrier_count = count.max(1);
                    let storage_type = self.context.i8_type().array_type(carrier_count);
                    let name = format!(
                        "lace.foreign.region.{}.{}.scratch",
                        instruction.result().index(),
                        argument_ordinal,
                    );
                    let storage = expect_llvm_builder_result(
                        "foreign byte-region entry allocation",
                        self.builder.build_alloca(storage_type, &name),
                    );
                    assert!(
                        state
                            .foreign_byte_regions
                            .scratches
                            .insert(
                                (instruction.result(), argument_ordinal),
                                LLVMForeignByteRegionScratch {
                                    storage,
                                    storage_type,
                                    array,
                                },
                            )
                            .is_none(),
                        "each exact region operand owns one private scratch",
                    );
                    expected += 1;
                }
            }
        }
        assert_eq!(
            state.foreign_byte_regions.scratches.len(),
            expected,
            "every region operand receives exactly one entry carrier",
        );
    }

    /// Orders body emission so dominating ordinary definitions precede uses.
    ///
    /// Sealing already proved reachability and SSA dominance. In any entry-rooted
    /// depth-first tree, a block that dominates another is its ancestor, so
    /// reverse postorder places it first. Precreated phi values handle the one
    /// intentional cyclic case: a loop header can consume a backedge value that
    /// is only materialized later in the loop body.
    fn reverse_postorder(
        &self,
        state: &LLVMFunctionLoweringState<'_, 'ctx>,
    ) -> Vec<MonomorphicLIRBlockID> {
        let entry = state.function.entry_block_id();
        let mut visited = HashSet::from([entry]);
        let mut traversal = vec![(entry, 0_usize)];
        let mut postorder = Vec::with_capacity(state.blocks_by_id.len());

        while let Some((block_id, next_successor)) = traversal.last_mut() {
            let current = *block_id;
            let successor = terminator_successor_at(
                state.block(current).lir.terminator().kind(),
                *next_successor,
            );
            if let Some(successor) = successor {
                *next_successor += 1;
                if visited.insert(successor) {
                    // Exact lookup consumes the seal's target-resolution fact
                    // before placing this target on the traversal stack.
                    state.block(successor);
                    traversal.push((successor, 0));
                }
            } else {
                postorder.push(current);
                traversal.pop();
            }
        }

        assert_eq!(
            visited.len(),
            state.blocks_by_id.len(),
            "sealed monomorphic reachability makes RPO cover every block"
        );
        postorder.reverse();
        postorder
    }

    /// Builds a function signature after erasing zero-information Unit traffic.
    fn llvm_function_type(&self, function: &MonomorphicLIRFunction) -> FunctionType<'ctx> {
        let parameter_types = function
            .parameters()
            .iter()
            .filter_map(|parameter| {
                self.llvm_materialized_type(parameter.type_())
                    .map(BasicMetadataTypeEnum::from)
            })
            .collect::<Vec<BasicMetadataTypeEnum<'ctx>>>();

        match self.llvm_materialized_type(function.return_type()) {
            Some(result_type) => result_type.fn_type(&parameter_types, false),
            None => self.context.void_type().fn_type(&parameter_types, false),
        }
    }

    /// Maps runtime types that carry information to LLVM basic types.
    ///
    /// `None` is the explicit value-erasure contract for Unit. It must never be
    /// interpreted as evidence about addressable Unit storage or pointer ABI.
    fn llvm_materialized_type(&self, type_: MonomorphicLIRType) -> Option<BasicTypeEnum<'ctx>> {
        match type_ {
            MonomorphicLIRType::Unit => None,
            MonomorphicLIRType::Bool => Some(self.context.bool_type().into()),
            MonomorphicLIRType::Byte => Some(self.context.i8_type().into()),
            MonomorphicLIRType::String => Some(self.aggregates.string_type().into()),
            MonomorphicLIRType::Int => Some(self.backend_target.lace_int_type().into()),
            MonomorphicLIRType::Int32 => Some(self.context.i32_type().into()),
            MonomorphicLIRType::TargetInteger(type_) => {
                Some(self.backend_target.integer_type(type_).into())
            }
            MonomorphicLIRType::TargetPointer(type_) => {
                Some(self.backend_target.pointer_type(type_).into())
            }
            MonomorphicLIRType::Tuple(tuple) => Some(self.aggregates.tuple_type(tuple).into()),
            MonomorphicLIRType::Array(array) => Some(self.aggregates.array_type(array)),
            MonomorphicLIRType::Enum(enumeration) => {
                Some(self.aggregates.enum_type(enumeration).into())
            }
            MonomorphicLIRType::Struct(structure) => {
                Some(self.aggregates.struct_type(structure).into())
            }
        }
    }

    /// Seeds every LIR parameter while consuming only materialized LLVM values.
    ///
    /// A simple `zip` would bind the wrong LLVM value after the first erased
    /// Unit parameter. Walking the LIR parameters and advancing the LLVM
    /// iterator selectively preserves the order and names of surrounding
    /// materialized parameters.
    fn seed_parameters(
        &self,
        function: &MonomorphicLIRFunction,
        llvm_function: FunctionValue<'ctx>,
        values_by_id: &mut HashMap<MonomorphicLIRValueID, LoweredRuntimeValue<'ctx>>,
    ) {
        let materialized_parameter_count = function
            .parameters()
            .iter()
            .filter(|parameter| self.llvm_materialized_type(parameter.type_()).is_some())
            .count();
        assert_eq!(
            llvm_function.count_params() as usize,
            materialized_parameter_count,
            "a predeclared LLVM signature preserves every materialized parameter"
        );
        let mut llvm_parameters = llvm_function.get_param_iter();
        for parameter in function.parameters() {
            let lowered = match self.llvm_materialized_type(parameter.type_()) {
                None => LoweredRuntimeValue::ErasedUnit,
                Some(_) => {
                    let llvm_parameter = llvm_parameters
                        .next()
                        .expect("every materialized parameter was predeclared");
                    llvm_parameter.set_name(parameter.name());
                    LoweredRuntimeValue::Materialized(llvm_parameter)
                }
            };
            assert!(
                values_by_id.insert(parameter.value(), lowered).is_none(),
                "sealed monomorphic parameters define distinct LIR SSA values"
            );
        }
        assert!(
            llvm_parameters.next().is_none(),
            "every predeclared LLVM parameter corresponds to one materialized LIR parameter"
        );
    }

    /// Emits one LIR block whose ordinary operands are available in body order.
    ///
    /// Instruction lowering owns the builder insertion point and may split the
    /// physical LLVM CFG. The insertion block after the final instruction is
    /// therefore the only correct predecessor for the LIR terminator's edges.
    fn lower_block(
        &self,
        block_id: MonomorphicLIRBlockID,
        state: &mut LLVMFunctionLoweringState<'_, 'ctx>,
    ) {
        let block = state.block(block_id);
        self.builder.position_at_end(block.llvm);

        for instruction in block.lir.instructions() {
            let value = self.lower_instruction(
                instruction,
                state.llvm_function,
                &state.values_by_id,
                &state.arrays,
                &state.foreign_byte_regions,
            );
            assert!(
                state
                    .values_by_id
                    .insert(instruction.result(), value)
                    .is_none(),
                "sealed monomorphic instructions define distinct LIR SSA values"
            );
        }
        let physical_tail = self
            .builder
            .get_insert_block()
            .expect("instruction lowering leaves the builder at the LIR block's physical tail");
        self.lower_terminator(block_id, physical_tail, block.lir.terminator(), state);
    }

    /// Translates one sealed instruction without performing semantic lookup.
    ///
    /// The builder remains positioned at the physical tail where the following
    /// instruction or the enclosing LIR terminator must be emitted.
    fn lower_instruction(
        &self,
        instruction: &MonomorphicLIRInstruction,
        llvm_function: FunctionValue<'ctx>,
        values_by_id: &HashMap<MonomorphicLIRValueID, LoweredRuntimeValue<'ctx>>,
        arrays: &LLVMArrayFunctionState<'ctx>,
        foreign_byte_regions: &LLVMForeignByteRegionFunctionState<'ctx>,
    ) -> LoweredRuntimeValue<'ctx> {
        match instruction.kind() {
            MonomorphicLIRInstructionKind::UnitConstant => LoweredRuntimeValue::ErasedUnit,
            MonomorphicLIRInstructionKind::BooleanConstant(value) => {
                LoweredRuntimeValue::Materialized(
                    self.context
                        .bool_type()
                        .const_int(u64::from(*value), false)
                        .as_basic_value_enum(),
                )
            }
            MonomorphicLIRInstructionKind::IntegerConstant(value) => {
                let constant = match instruction.result_type() {
                    MonomorphicLIRType::Byte => {
                        self.context.i8_type().const_int(*value as u64, false)
                    }
                    MonomorphicLIRType::Int => self.backend_target.lace_int_constant(*value),
                    MonomorphicLIRType::Int32 => {
                        // Inkwell accepts raw bits plus a signed interpretation
                        // flag. Casting through `u64` preserves the
                        // two's-complement pattern.
                        self.context.i32_type().const_int(*value as u64, true)
                    }
                    MonomorphicLIRType::TargetInteger(type_) => {
                        self.backend_target.integer_constant(type_, *value)
                    }
                    MonomorphicLIRType::Unit
                    | MonomorphicLIRType::Bool
                    | MonomorphicLIRType::String
                    | MonomorphicLIRType::TargetPointer(_)
                    | MonomorphicLIRType::Tuple(_)
                    | MonomorphicLIRType::Array(_)
                    | MonomorphicLIRType::Enum(_)
                    | MonomorphicLIRType::Struct(_) => {
                        panic!("a sealed integer constant has an integer result type")
                    }
                };
                LoweredRuntimeValue::Materialized(constant.as_basic_value_enum())
            }
            MonomorphicLIRInstructionKind::StringLiteral(value) => {
                self.lower_string_literal(instruction, llvm_function, value)
            }
            MonomorphicLIRInstructionKind::StringCodeUnitCount { operand } => {
                self.lower_string_code_unit_count(instruction, *operand, values_by_id)
            }
            MonomorphicLIRInstructionKind::StringCodeUnit {
                operand,
                index,
                bounds_evidence,
            } => self.lower_string_code_unit(
                instruction,
                llvm_function,
                *operand,
                *index,
                *bounds_evidence,
                values_by_id,
            ),
            MonomorphicLIRInstructionKind::ConstructTuple { elements } => {
                self.lower_tuple_construction(instruction, elements, values_by_id)
            }
            MonomorphicLIRInstructionKind::ConstructArray { elements } => {
                self.lower_array_construction(instruction, elements, values_by_id)
            }
            MonomorphicLIRInstructionKind::RepeatArray { element, count } => {
                self.lower_repeated_array_construction(instruction, *element, *count, values_by_id)
            }
            MonomorphicLIRInstructionKind::ArrayCount {
                array,
                evaluated_base,
            } => self.lower_array_count(instruction, *array, *evaluated_base, values_by_id),
            MonomorphicLIRInstructionKind::CheckArrayIndex {
                array,
                index,
                bounds_evidence,
            } => self.lower_array_index_check(
                instruction,
                llvm_function,
                *array,
                *index,
                *bounds_evidence,
                values_by_id,
            ),
            MonomorphicLIRInstructionKind::CheckForeignByteRegionBounds { .. } => self
                .lower_foreign_byte_region_bounds_check(instruction, llvm_function, values_by_id),
            MonomorphicLIRInstructionKind::SelectArrayElement {
                array,
                base,
                checked_index,
            } => self.lower_array_element_selection(
                instruction,
                *array,
                *base,
                *checked_index,
                values_by_id,
                arrays,
            ),
            MonomorphicLIRInstructionKind::UpdateArrayElements {
                array,
                base,
                updates,
            } => self.lower_array_element_updates(
                instruction,
                *array,
                *base,
                updates,
                values_by_id,
                arrays,
            ),
            MonomorphicLIRInstructionKind::ProjectTupleElement { base, ordinal } => {
                self.lower_tuple_projection(instruction, *base, *ordinal, values_by_id)
            }
            MonomorphicLIRInstructionKind::UpdateTupleElement {
                base,
                ordinal,
                value,
            } => self.lower_tuple_update(instruction, *base, *ordinal, *value, values_by_id),
            MonomorphicLIRInstructionKind::ConstructStruct {
                constructor,
                initializers,
            } => self.lower_struct_construction(
                instruction,
                *constructor,
                initializers,
                values_by_id,
            ),
            MonomorphicLIRInstructionKind::ConstructEnumCase { case, initializers } => {
                self.lower_enum_construction(instruction, *case, initializers, values_by_id)
            }
            MonomorphicLIRInstructionKind::ProjectField { base, field } => {
                self.lower_field_projection(instruction, *base, *field, values_by_id)
            }
            MonomorphicLIRInstructionKind::UpdateField { base, field, value } => {
                self.lower_field_update(instruction, *base, *field, *value, values_by_id)
            }
            MonomorphicLIRInstructionKind::Call {
                callable,
                arguments,
                // Monomorphic publication already validated this compile-time
                // evidence against the target callable. It is deliberately not
                // an LLVM operand or calling-convention concern.
                authorization: _,
            } => match callable {
                MonomorphicLIRCallable::Function(target) => {
                    self.lower_function_call(instruction, *target, arguments, values_by_id)
                }
                MonomorphicLIRCallable::ForeignFunction(target) => self
                    .foreign_functions
                    .lower_call(self.builder, instruction, *target, arguments, values_by_id),
                MonomorphicLIRCallable::CompilerOperation(operation) => self
                    .lower_compiler_operation_call(
                        instruction,
                        *operation,
                        arguments,
                        values_by_id,
                    ),
                MonomorphicLIRCallable::KernelIntrinsic(intrinsic) => self.lower_kernel_call(
                    instruction,
                    llvm_function,
                    *intrinsic,
                    arguments,
                    values_by_id,
                ),
            },
            MonomorphicLIRInstructionKind::ForeignCall {
                callable,
                arguments,
                authorization: _,
            } => {
                let MonomorphicLIRCallable::ForeignFunction(target) = callable else {
                    panic!("a sealed ForeignCall targets one foreign declaration")
                };
                self.lower_foreign_byte_region_call(
                    instruction,
                    *target,
                    arguments,
                    values_by_id,
                    foreign_byte_regions,
                )
            }
        }
    }

    /// Emits one private exact-size byte object and its length-bearing value.
    ///
    /// `const_string(..., false)` is essential: an embedded NUL is ordinary
    /// payload and no synthetic terminator belongs to Lace String storage.
    fn lower_string_literal(
        &self,
        instruction: &MonomorphicLIRInstruction,
        llvm_function: FunctionValue<'ctx>,
        value: &LIRStaticUTF8Value,
    ) -> LoweredRuntimeValue<'ctx> {
        assert_eq!(instruction.result_type(), MonomorphicLIRType::String);
        let initializer = self.context.const_string(value.utf8_code_units(), false);
        let function_name = llvm_function.get_name().to_string_lossy();
        let stem = format!(
            "lace.string.{}.{}",
            function_name,
            instruction.result().index(),
        );
        let mut name = stem.clone();
        let mut suffix = 0_u64;
        while self.module.get_global(&name).is_some() || self.module.get_function(&name).is_some() {
            suffix += 1;
            name = format!("{stem}.{suffix}");
        }
        let storage = self.module.add_global(initializer.get_type(), None, &name);
        storage.set_initializer(&initializer);
        storage.set_constant(true);
        storage.set_linkage(Linkage::Private);
        storage.set_unnamed_address(UnnamedAddress::Global);

        let count = i128::try_from(value.utf8_code_unit_count())
            .expect("a sealed static String count fits i128");
        let descriptor = self.aggregates.string_type().const_named_struct(&[
            storage.as_pointer_value().as_basic_value_enum(),
            self.backend_target
                .lace_int_constant(count)
                .as_basic_value_enum(),
        ]);
        LoweredRuntimeValue::Materialized(descriptor.as_basic_value_enum())
    }

    /// Reifies the single backend-private String descriptor layout authority.
    fn string_descriptor(&self, value: BasicValueEnum<'ctx>) -> LLVMStringDescriptor<'ctx> {
        let carrier = value.into_struct_value();
        assert_eq!(
            carrier.get_type(),
            self.aggregates.string_type(),
            "every String consumer receives the exact backend descriptor",
        );
        LLVMStringDescriptor { carrier }
    }

    /// Extracts a descriptor's explicit count without inspecting byte storage.
    fn lower_string_code_unit_count(
        &self,
        instruction: &MonomorphicLIRInstruction,
        operand: MonomorphicLIRValueID,
        values_by_id: &HashMap<MonomorphicLIRValueID, LoweredRuntimeValue<'ctx>>,
    ) -> LoweredRuntimeValue<'ctx> {
        assert_eq!(instruction.result_type(), MonomorphicLIRType::Int);
        let descriptor = self.string_descriptor(
            values_by_id
                .get(&operand)
                .copied()
                .expect("a String count operand is already defined")
                .materialized("a String descriptor is materialized"),
        );
        let name = format!("lace.string.count.{}", instruction.result().index());
        LoweredRuntimeValue::Materialized(descriptor.count(self.builder, &name).into())
    }

    /// Guards a dynamic index before forming an address or loading one byte.
    fn lower_string_code_unit(
        &self,
        instruction: &MonomorphicLIRInstruction,
        llvm_function: FunctionValue<'ctx>,
        operand: MonomorphicLIRValueID,
        index: MonomorphicLIRValueID,
        bounds_evidence: LIRStringBoundsEvidence,
        values_by_id: &HashMap<MonomorphicLIRValueID, LoweredRuntimeValue<'ctx>>,
    ) -> LoweredRuntimeValue<'ctx> {
        assert_eq!(instruction.result_type(), MonomorphicLIRType::Byte);
        let descriptor = self.string_descriptor(
            values_by_id
                .get(&operand)
                .copied()
                .expect("a String code-unit operand is already defined")
                .materialized("a String descriptor is materialized"),
        );
        let pointer = descriptor.address(self.builder, "lace.string.address");
        let count = descriptor.count(self.builder, "lace.string.count");
        let index = values_by_id
            .get(&index)
            .copied()
            .expect("a String code-unit index is already defined")
            .materialized("a String code-unit index is materialized Lace Int")
            .into_int_value();

        if matches!(
            bounds_evidence,
            LIRStringBoundsEvidence::RuntimeGuardRequired
        ) {
            let continuation = checked_string_index::CheckedStringIndexLowerer::new(
                self.context,
                self.module,
                self.builder,
                llvm_function,
            )
            .lower(index, count, instruction.result());
            self.builder.position_at_end(continuation);
        }

        // This is intentionally after the dynamic continuation. An invalid
        // index therefore cannot reach even address calculation, let alone the
        // byte load.
        let name = format!("lace.string.code_unit.{}", instruction.result().index());
        let address = expect_llvm_builder_result("String code-unit address", unsafe {
            self.builder
                .build_in_bounds_gep(self.context.i8_type(), pointer, &[index], &name)
        });
        let byte = expect_llvm_builder_result(
            "String code-unit load",
            self.builder
                .build_load(self.context.i8_type(), address, &name),
        );
        LoweredRuntimeValue::Materialized(byte)
    }

    /// Builds one complete structural aggregate in logical element order.
    ///
    /// A zero initializer materializes every zero-sized Unit slot. Each
    /// information-carrying element then replaces its exact ordinal, so Unit
    /// never shifts the physical position of a later element.
    fn lower_tuple_construction(
        &self,
        instruction: &MonomorphicLIRInstruction,
        elements: &[MonomorphicLIRValueID],
        values_by_id: &HashMap<MonomorphicLIRValueID, LoweredRuntimeValue<'ctx>>,
    ) -> LoweredRuntimeValue<'ctx> {
        let MonomorphicLIRType::Tuple(tuple) = instruction.result_type() else {
            panic!("a sealed tuple construction has a structural tuple result")
        };
        let mut aggregate = self.aggregates.tuple_type(tuple).const_zero();

        for (ordinal, element) in elements.iter().enumerate() {
            let (logical_type, physical_ordinal) = self.aggregates.tuple_element(tuple, ordinal);
            let value = *values_by_id
                .get(element)
                .expect("a sealed tuple operand is already defined");
            match (logical_type, value) {
                (MonomorphicLIRType::Unit, LoweredRuntimeValue::ErasedUnit) => {}
                (
                    MonomorphicLIRType::Bool
                    | MonomorphicLIRType::Byte
                    | MonomorphicLIRType::String
                    | MonomorphicLIRType::Int
                    | MonomorphicLIRType::Int32
                    | MonomorphicLIRType::TargetInteger(_)
                    | MonomorphicLIRType::TargetPointer(_)
                    | MonomorphicLIRType::Tuple(_)
                    | MonomorphicLIRType::Array(_)
                    | MonomorphicLIRType::Enum(_)
                    | MonomorphicLIRType::Struct(_),
                    LoweredRuntimeValue::Materialized(value),
                ) => {
                    let name = format!(
                        "lace.value.{}.element.{physical_ordinal}",
                        instruction.result().index()
                    );
                    aggregate = expect_llvm_builder_result(
                        "tuple element insertion",
                        self.builder
                            .build_insert_value(aggregate, value, physical_ordinal, &name),
                    )
                    .into_struct_value();
                }
                _ => {
                    panic!("sealed tuple typing and LLVM Unit erasure classify each element alike")
                }
            }
        }

        LoweredRuntimeValue::Materialized(aggregate.as_basic_value_enum())
    }

    /// Builds one complete fixed Array in source element order.
    ///
    /// Positive Arrays use an LLVM array value whose exact ordinal is also the
    /// logical Array index. Unit elements need no insertion because the zero
    /// initializer already contains every zero-sized stored placeholder. A
    /// zero-count Array has no operands and materializes the empty structural
    /// carrier without ever asking for an LLVM type for its logical element.
    fn lower_array_construction(
        &self,
        instruction: &MonomorphicLIRInstruction,
        elements: &[MonomorphicLIRValueID],
        values_by_id: &HashMap<MonomorphicLIRValueID, LoweredRuntimeValue<'ctx>>,
    ) -> LoweredRuntimeValue<'ctx> {
        let MonomorphicLIRType::Array(array) = instruction.result_type() else {
            panic!("a sealed Array construction has a structural Array result")
        };
        let (count, element_type) = self.aggregates.array_layout_shape(array);
        assert_eq!(
            elements.len(),
            usize::try_from(count).expect("this host can index Inkwell's u32 Array capacity"),
            "a sealed Array construction supplies its exact logical count"
        );
        let llvm_type = self.aggregates.array_type(array);
        if count == 0 {
            return LoweredRuntimeValue::Materialized(llvm_type.const_zero());
        }
        let mut aggregate = llvm_type.into_array_type().const_zero();

        for (ordinal, element) in elements.iter().enumerate() {
            let value = *values_by_id
                .get(element)
                .expect("a sealed Array operand is already defined");
            match (element_type, value) {
                (MonomorphicLIRType::Unit, LoweredRuntimeValue::ErasedUnit) => {}
                (
                    MonomorphicLIRType::Bool
                    | MonomorphicLIRType::Byte
                    | MonomorphicLIRType::String
                    | MonomorphicLIRType::Int
                    | MonomorphicLIRType::Int32
                    | MonomorphicLIRType::TargetInteger(_)
                    | MonomorphicLIRType::TargetPointer(_)
                    | MonomorphicLIRType::Tuple(_)
                    | MonomorphicLIRType::Array(_)
                    | MonomorphicLIRType::Enum(_)
                    | MonomorphicLIRType::Struct(_),
                    LoweredRuntimeValue::Materialized(value),
                ) => {
                    let physical_ordinal = u32::try_from(ordinal)
                        .expect("an Array element ordinal fits its checked LLVM count");
                    let name = format!(
                        "lace.value.{}.element.{physical_ordinal}",
                        instruction.result().index()
                    );
                    aggregate = expect_llvm_builder_result(
                        "Array element insertion",
                        self.builder
                            .build_insert_value(aggregate, value, physical_ordinal, &name),
                    )
                    .into_array_value();
                }
                _ => {
                    panic!("sealed Array typing and LLVM Unit erasure classify each element alike")
                }
            }
        }

        LoweredRuntimeValue::Materialized(aggregate.as_basic_value_enum())
    }

    /// Builds one fixed Array by inserting the same evaluated value repeatedly.
    ///
    /// Repetition reaches LLVM only after specialization closes its count. The
    /// operand records one lowered element expression regardless of
    /// cardinality, including zero, so any call or other effect that produced
    /// it remains exactly once in the instruction stream. A materialized
    /// element reuses one immutable SSA value, while Unit carries the same
    /// one-evaluation contract through its erased representation. Both forms
    /// initialize disjoint logical elements; later functional updates rebuild
    /// one ordinal without aliasing the others.
    fn lower_repeated_array_construction(
        &self,
        instruction: &MonomorphicLIRInstruction,
        element: MonomorphicLIRValueID,
        repeated_count: usize,
        values_by_id: &HashMap<MonomorphicLIRValueID, LoweredRuntimeValue<'ctx>>,
    ) -> LoweredRuntimeValue<'ctx> {
        let MonomorphicLIRType::Array(array) = instruction.result_type() else {
            panic!("a sealed repeated Array has a structural Array result")
        };
        let (count, element_type) = self.aggregates.array_layout_shape(array);
        assert_eq!(
            usize::try_from(count).ok(),
            Some(repeated_count),
            "a sealed repeated operation agrees with its Array descriptor",
        );
        let llvm_type = self.aggregates.array_type(array);
        if count == 0 {
            return LoweredRuntimeValue::Materialized(llvm_type.const_zero());
        }

        let value = *values_by_id
            .get(&element)
            .expect("the repeated Array operand is already defined");
        let mut aggregate = llvm_type.into_array_type().const_zero();
        match (element_type, value) {
            (MonomorphicLIRType::Unit, LoweredRuntimeValue::ErasedUnit) => {}
            (
                MonomorphicLIRType::Bool
                | MonomorphicLIRType::Byte
                | MonomorphicLIRType::String
                | MonomorphicLIRType::Int
                | MonomorphicLIRType::Int32
                | MonomorphicLIRType::TargetInteger(_)
                | MonomorphicLIRType::TargetPointer(_)
                | MonomorphicLIRType::Tuple(_)
                | MonomorphicLIRType::Array(_)
                | MonomorphicLIRType::Enum(_)
                | MonomorphicLIRType::Struct(_),
                LoweredRuntimeValue::Materialized(value),
            ) => {
                for ordinal in 0..count {
                    aggregate = self
                        .builder
                        .build_insert_value(aggregate, value, ordinal, "array.repeat")
                        .expect("a repeated Array insertion has a valid aggregate ordinal")
                        .into_array_value();
                }
            }
            _ => panic!("a repeated Array element follows its sealed logical representation"),
        }
        LoweredRuntimeValue::Materialized(aggregate.as_basic_value_enum())
    }

    /// Produces structural Array count after preserving value-base evaluation.
    ///
    /// Generic and monomorphic LIR retain an optional base solely to make its
    /// exactly-once source evaluation explicit. By the time this instruction is
    /// lowered, that definition is already in the value ledger; count itself
    /// neither reads nor extracts the aggregate.
    fn lower_array_count(
        &self,
        instruction: &MonomorphicLIRInstruction,
        array: MonomorphicLIRArrayID,
        evaluated_base: Option<MonomorphicLIRValueID>,
        values_by_id: &HashMap<MonomorphicLIRValueID, LoweredRuntimeValue<'ctx>>,
    ) -> LoweredRuntimeValue<'ctx> {
        assert_eq!(
            instruction.result_type(),
            MonomorphicLIRType::Int,
            "a sealed Array count has the target-language Int result"
        );
        if let Some(base) = evaluated_base {
            assert!(
                matches!(
                    values_by_id
                        .get(&base)
                        .expect("a sealed Array count base is already defined"),
                    LoweredRuntimeValue::Materialized(_)
                ),
                "every Array value, including a zero-count one, is materialized"
            );
        }
        let (count, _) = self.aggregates.array_layout_shape(array);
        LoweredRuntimeValue::Materialized(
            self.backend_target
                .lace_int_constant(i128::from(count))
                .as_basic_value_enum(),
        )
    }

    /// Lowers the sole executable bounds proof for one Array index.
    ///
    /// A known proof is an SSA identity: specialization has already established
    /// the exact ordinal, so no machine instruction is required. A runtime
    /// proof splits the current physical block and exposes only its valid
    /// continuation. In both cases the fresh LIR result reuses the original
    /// target-`Int` value; selection and update consume that identity later
    /// without recreating the check.
    ///
    fn lower_array_index_check(
        &self,
        instruction: &MonomorphicLIRInstruction,
        llvm_function: FunctionValue<'ctx>,
        array: MonomorphicLIRArrayID,
        index: MonomorphicLIRValueID,
        bounds_evidence: MonomorphicLIRArrayBoundsEvidence,
        values_by_id: &HashMap<MonomorphicLIRValueID, LoweredRuntimeValue<'ctx>>,
    ) -> LoweredRuntimeValue<'ctx> {
        assert_eq!(
            instruction.result_type(),
            MonomorphicLIRType::Int,
            "a sealed checked Array index has target-language Int type",
        );
        let LoweredRuntimeValue::Materialized(index) = values_by_id
            .get(&index)
            .copied()
            .expect("a sealed Array index-check operand is already defined")
        else {
            panic!("a sealed Array index-check operand is materialized target Int")
        };
        let index = index.into_int_value();
        assert_eq!(
            index.get_type(),
            self.backend_target.lace_int_type(),
            "a sealed Array index check uses the selected Lace Int carrier",
        );

        let (count, _) = self.aggregates.array_layout_shape(array);
        match bounds_evidence {
            MonomorphicLIRArrayBoundsEvidence::KnownInBounds { index: ordinal } => {
                assert!(
                    0 <= ordinal && ordinal < i128::from(count),
                    "a sealed known Array index lies within its backend-ready count",
                );
            }
            MonomorphicLIRArrayBoundsEvidence::RuntimeGuardRequired => {
                assert!(
                    count > 0,
                    "a sealed runtime Array check has at least one possible valid index",
                );
                let continuation = checked_array_index::CheckedArrayIndexLowerer::new(
                    self.context,
                    self.module,
                    self.builder,
                    llvm_function,
                )
                .lower(
                    index,
                    self.backend_target.lace_int_constant(i128::from(count)),
                    instruction.result(),
                );
                self.builder.position_at_end(continuation);
            }
        }

        LoweredRuntimeValue::Materialized(index.as_basic_value_enum())
    }

    /// Lowers the sole executable proof for a call-scoped byte extent.
    ///
    /// Known evidence needs no machine instruction. Runtime evidence splits
    /// the current physical block so every later source argument, spill, and
    /// foreign call is dominated by the successful check. The logical result
    /// is Unit because the proof is consumed by identity in sealed LIR rather
    /// than by a runtime token.
    fn lower_foreign_byte_region_bounds_check(
        &self,
        instruction: &MonomorphicLIRInstruction,
        llvm_function: FunctionValue<'ctx>,
        values_by_id: &HashMap<MonomorphicLIRValueID, LoweredRuntimeValue<'ctx>>,
    ) -> LoweredRuntimeValue<'ctx> {
        let MonomorphicLIRInstructionKind::CheckForeignByteRegionBounds {
            source,
            start,
            count,
            bounds_evidence,
        } = instruction.kind()
        else {
            panic!("byte-region bounds lowering receives its dedicated instruction")
        };
        assert_eq!(
            instruction.result_type(),
            MonomorphicLIRType::Unit,
            "a sealed region check produces only logical evidence",
        );
        let materialized_int = |operand, role| {
            let LoweredRuntimeValue::Materialized(value) = values_by_id
                .get(&operand)
                .copied()
                .unwrap_or_else(|| panic!("a sealed byte-region {role} is already defined"))
            else {
                panic!("a sealed byte-region {role} is materialized Lace Int")
            };
            let value = value.into_int_value();
            assert_eq!(
                value.get_type(),
                self.backend_target.lace_int_type(),
                "a byte-region {role} uses the selected Lace Int carrier",
            );
            value
        };
        let start_value = materialized_int(*start, "start");
        let count_value = materialized_int(*count, "count");
        match *bounds_evidence {
            MonomorphicLIRForeignByteRegionBoundsEvidence::KnownInBounds { start, count } => {
                match *source {
                    MonomorphicLIRForeignByteRegionSource::ReadOnlyArray { array, .. }
                    | MonomorphicLIRForeignByteRegionSource::MutableArray { array, .. } => {
                        let (available, element) = self.aggregates.array_layout_shape(array);
                        assert_eq!(element, MonomorphicLIRType::Byte);
                        assert!(
                            start >= 0
                                && count >= 0
                                && start <= i128::from(available)
                                && count <= i128::from(available) - start,
                            "specialization-established byte-region bounds remain valid",
                        );
                    }
                    MonomorphicLIRForeignByteRegionSource::ReadOnlyString { .. } => {
                        assert!(start >= 0 && count >= 0);
                    }
                }
            }
            MonomorphicLIRForeignByteRegionBoundsEvidence::RuntimeGuardRequired => {
                let available = match *source {
                    MonomorphicLIRForeignByteRegionSource::ReadOnlyArray { array, value }
                    | MonomorphicLIRForeignByteRegionSource::MutableArray { array, value } => {
                        let source_value = values_by_id
                            .get(&value)
                            .copied()
                            .expect("a sealed byte-region source is already defined")
                            .materialized("a byte-region source is a structural Array");
                        let (available, element) = self.aggregates.array_layout_shape(array);
                        assert_eq!(element, MonomorphicLIRType::Byte);
                        assert_eq!(source_value.get_type(), self.aggregates.array_type(array));
                        self.backend_target.lace_int_constant(i128::from(available))
                    }
                    MonomorphicLIRForeignByteRegionSource::ReadOnlyString { value } => {
                        let descriptor = self.string_descriptor(
                            values_by_id
                                .get(&value)
                                .copied()
                                .expect("a sealed String-region source is already defined")
                                .materialized("a String-region source is a descriptor"),
                        );
                        descriptor.count(
                            self.builder,
                            &format!(
                                "lace.foreign.region.{}.available",
                                instruction.result().index()
                            ),
                        )
                    }
                };
                let continuation = checked_byte_region::CheckedByteRegionLowerer::new(
                    self.context,
                    self.module,
                    self.builder,
                    llvm_function,
                )
                .lower(start_value, count_value, available, instruction.result());
                self.builder.position_at_end(continuation);
            }
        }

        LoweredRuntimeValue::ErasedUnit
    }

    /// Selects one fixed-Array value through an already-checked index.
    ///
    /// A compile-time proof permits direct aggregate extraction at one exact
    /// ordinal. A runtime proof permits the backend to spill the complete Array
    /// into the selection's entry-allocated scratch, form an inbounds address,
    /// and load one element. The check instruction has already positioned this
    /// operation in its valid continuation. Unit therefore needs no payload
    /// operation here even though its preceding runtime check remains present.
    ///
    fn lower_array_element_selection(
        &self,
        instruction: &MonomorphicLIRInstruction,
        array: MonomorphicLIRArrayID,
        base: MonomorphicLIRValueID,
        checked_index: MonomorphicLIRValueID,
        values_by_id: &HashMap<MonomorphicLIRValueID, LoweredRuntimeValue<'ctx>>,
        arrays: &LLVMArrayFunctionState<'ctx>,
    ) -> LoweredRuntimeValue<'ctx> {
        let LoweredRuntimeValue::Materialized(base) = values_by_id
            .get(&base)
            .copied()
            .expect("a sealed Array selection base is already defined")
        else {
            panic!("every sealed Array value has a materialized LLVM carrier")
        };
        let LoweredRuntimeValue::Materialized(index) = values_by_id
            .get(&checked_index)
            .copied()
            .expect("a sealed checked Array index is already defined")
        else {
            panic!("a sealed checked Array index has materialized target Int type")
        };
        let checked = arrays.checked_index(checked_index);
        assert_eq!(
            checked.array, array,
            "a sealed Array selection consumes a same-Array checked index",
        );

        // Sealing authenticates the descriptor and operand types. The backend
        // confirms those structural invariants before choosing LLVM aggregate
        // and integer operations.
        //
        let index = index.into_int_value();
        assert_eq!(
            index.get_type(),
            self.backend_target.lace_int_type(),
            "a sealed Array index uses the selected Lace Int carrier",
        );

        let (count, element_type) = self.aggregates.array_layout_shape(array);
        assert_eq!(
            instruction.result_type(),
            element_type,
            "a sealed Array selection produces its descriptor's element type",
        );
        assert_eq!(
            base.get_type(),
            self.aggregates.array_type(array),
            "a sealed Array selection base has its descriptor's private carrier",
        );

        // Bounds evidence chooses the payload mechanism only. The check itself
        // has already run and remains the sole owner of runtime failure.
        //
        match checked.bounds_evidence {
            MonomorphicLIRArrayBoundsEvidence::KnownInBounds { index } => {
                assert!(
                    0 <= index && index < i128::from(count),
                    "a sealed known Array index lies within its backend-ready count",
                );
                assert!(
                    !arrays
                        .scratch_slots
                        .selections
                        .contains_key(&instruction.result()),
                    "a known Array selection needs no dynamic scratch slot",
                );
                if element_type == MonomorphicLIRType::Unit {
                    return LoweredRuntimeValue::ErasedUnit;
                }

                let ordinal = u32::try_from(index).expect(
                    "an in-range index fits after Array adapter readiness admitted its count",
                );
                let name = format!("lace.value.{}", instruction.result().index());
                let selected = expect_llvm_builder_result(
                    "known Array element extraction",
                    self.builder
                        .build_extract_value(base.into_array_value(), ordinal, &name),
                );
                LoweredRuntimeValue::Materialized(selected)
            }
            MonomorphicLIRArrayBoundsEvidence::RuntimeGuardRequired => {
                assert!(
                    count > 0,
                    "a sealed runtime Array selection has at least one valid payload",
                );

                if element_type == MonomorphicLIRType::Unit {
                    assert!(
                        !arrays
                            .scratch_slots
                            .selections
                            .contains_key(&instruction.result()),
                        "an erased Unit selection needs no payload scratch slot",
                    );
                    return LoweredRuntimeValue::ErasedUnit;
                }

                // LLVM has no dynamically indexed `extractvalue`. The valid
                // path therefore realizes the aggregate in its reusable
                // entry-allocated slot, then addresses and loads one element.
                //
                let scratch = *arrays
                    .scratch_slots
                    .selections
                    .get(&instruction.result())
                    .expect("a dynamic materialized selection owns one entry scratch slot");
                expect_llvm_builder_result(
                    "dynamic Array-selection spill",
                    self.builder.build_store(scratch, base),
                );
                let array_type = self.aggregates.array_type(array).into_array_type();
                let zero = self.context.i32_type().const_zero();
                let address_name = format!(
                    "lace.array.selection.{}.address",
                    instruction.result().index()
                );
                // SAFETY: the first index remains at the allocated Array object,
                // and the only incoming edge to this continuation proves the
                // signed element index lies in `0..count`.
                let address = unsafe {
                    expect_llvm_builder_result(
                        "dynamic inbounds Array element address",
                        self.builder.build_in_bounds_gep(
                            array_type,
                            scratch,
                            &[zero, index],
                            &address_name,
                        ),
                    )
                };
                let element_llvm_type = self
                    .llvm_materialized_type(element_type)
                    .expect("only direct Unit values erase at LLVM lowering");
                let value_name = format!("lace.value.{}", instruction.result().index());
                let selected = expect_llvm_builder_result(
                    "dynamic Array element load",
                    self.builder
                        .build_load(element_llvm_type, address, &value_name),
                );
                LoweredRuntimeValue::Materialized(selected)
            }
        }
    }

    /// Returns a new Array with every checked replacement applied.
    ///
    /// Known indices remain entirely in aggregate SSA and chain `insertvalue`
    /// operations in the sealed update order. If any index is runtime-checked,
    /// one entry scratch realizes the base once, receives every replacement,
    /// and yields one complete Array reload. The current LIR contract admits
    /// only a singleton runtime update, but this lowering naturally preserves a
    /// future already-checked disjoint batch without changing its storage
    /// strategy. Unit replacement is the identity on the materialized Array
    /// carrier; all checks have already executed, so no payload work remains.
    ///
    fn lower_array_element_updates(
        &self,
        instruction: &MonomorphicLIRInstruction,
        array: MonomorphicLIRArrayID,
        base: MonomorphicLIRValueID,
        updates: &[MonomorphicLIRArrayElementUpdate],
        values_by_id: &HashMap<MonomorphicLIRValueID, LoweredRuntimeValue<'ctx>>,
        arrays: &LLVMArrayFunctionState<'ctx>,
    ) -> LoweredRuntimeValue<'ctx> {
        assert_eq!(
            instruction.result_type(),
            MonomorphicLIRType::Array(array),
            "a sealed functional Array update preserves its exact base type",
        );
        assert!(
            !updates.is_empty(),
            "a sealed functional Array update has at least one replacement",
        );
        let LoweredRuntimeValue::Materialized(base) = values_by_id
            .get(&base)
            .copied()
            .expect("a sealed Array update base is already defined")
        else {
            panic!("every sealed Array update base has a materialized LLVM carrier")
        };
        assert_eq!(
            base.get_type(),
            self.aggregates.array_type(array),
            "a sealed Array update base has its descriptor's private carrier",
        );
        let (count, element_type) = self.aggregates.array_layout_shape(array);

        let update_evidence = updates
            .iter()
            .map(|update| {
                let checked = arrays.checked_index(update.checked_index());
                assert_eq!(
                    checked.array, array,
                    "a sealed Array update consumes same-Array checked indices",
                );
                checked.bounds_evidence
            })
            .collect::<Vec<_>>();
        let requires_runtime_scratch =
            update_evidence.contains(&MonomorphicLIRArrayBoundsEvidence::RuntimeGuardRequired);

        if element_type == MonomorphicLIRType::Unit {
            for update in updates {
                assert!(
                    matches!(
                        values_by_id.get(&update.value()),
                        Some(LoweredRuntimeValue::ErasedUnit)
                    ),
                    "a sealed Unit Array update replaces each element with erased Unit",
                );
            }
            assert!(
                !arrays
                    .scratch_slots
                    .updates
                    .contains_key(&instruction.result()),
                "an erased Unit Array update needs no payload scratch slot",
            );
            return LoweredRuntimeValue::Materialized(base);
        }

        if !requires_runtime_scratch {
            assert!(
                !arrays
                    .scratch_slots
                    .updates
                    .contains_key(&instruction.result()),
                "a known Array update needs no dynamic scratch slot",
            );
            let mut aggregate = base.into_array_value();
            for (update_ordinal, (update, evidence)) in
                updates.iter().zip(update_evidence).enumerate()
            {
                let MonomorphicLIRArrayBoundsEvidence::KnownInBounds { index } = evidence else {
                    unreachable!("the known update path contains only proven ordinals")
                };
                assert!(
                    0 <= index && index < i128::from(count),
                    "a sealed known Array update index lies within its closed count",
                );
                let replacement = self.materialized_array_update_value(
                    update.value(),
                    element_type,
                    values_by_id,
                );
                let ordinal = u32::try_from(index)
                    .expect("an in-range Array update ordinal fits LLVM's aggregate width");
                let name = format!(
                    "lace.value.{}.update.{update_ordinal}",
                    instruction.result().index()
                );
                aggregate = expect_llvm_builder_result(
                    "known Array element update",
                    self.builder
                        .build_insert_value(aggregate, replacement, ordinal, &name),
                )
                .into_array_value();
            }
            return LoweredRuntimeValue::Materialized(aggregate.as_basic_value_enum());
        }

        // Runtime replacement happens only after its independent check has
        // exposed a valid continuation. One complete spill and reload preserve
        // source value semantics while the scratch performs private mutation.
        //
        let scratch = *arrays
            .scratch_slots
            .updates
            .get(&instruction.result())
            .expect("a dynamic materialized update owns one entry scratch slot");
        expect_llvm_builder_result(
            "dynamic Array-update base spill",
            self.builder.build_store(scratch, base),
        );
        let array_type = self.aggregates.array_type(array).into_array_type();
        let zero = self.context.i32_type().const_zero();
        for (update_ordinal, update) in updates.iter().enumerate() {
            let LoweredRuntimeValue::Materialized(index) = values_by_id
                .get(&update.checked_index())
                .copied()
                .expect("a sealed checked Array update index is already defined")
            else {
                panic!("a sealed checked Array update index is materialized target Int")
            };
            let index = index.into_int_value();
            assert_eq!(
                index.get_type(),
                self.backend_target.lace_int_type(),
                "a sealed Array update index uses the selected Lace Int carrier",
            );
            let replacement =
                self.materialized_array_update_value(update.value(), element_type, values_by_id);
            let address_name = format!(
                "lace.array.update.{}.address.{update_ordinal}",
                instruction.result().index()
            );
            // SAFETY: every update consumes a dominating same-Array check. The
            // first GEP index stays at the allocated Array object, and the
            // checked element index lies in `0..count`.
            let address = unsafe {
                expect_llvm_builder_result(
                    "dynamic inbounds Array element-update address",
                    self.builder.build_in_bounds_gep(
                        array_type,
                        scratch,
                        &[zero, index],
                        &address_name,
                    ),
                )
            };
            expect_llvm_builder_result(
                "dynamic Array element replacement",
                self.builder.build_store(address, replacement),
            );
        }
        let name = format!("lace.value.{}", instruction.result().index());
        let updated = expect_llvm_builder_result(
            "completed dynamic Array update",
            self.builder
                .build_load(self.aggregates.array_type(array), scratch, &name),
        );
        LoweredRuntimeValue::Materialized(updated)
    }

    /// Resolves one non-Unit replacement and verifies its physical type.
    ///
    fn materialized_array_update_value(
        &self,
        value: MonomorphicLIRValueID,
        element_type: MonomorphicLIRType,
        values_by_id: &HashMap<MonomorphicLIRValueID, LoweredRuntimeValue<'ctx>>,
    ) -> BasicValueEnum<'ctx> {
        assert_ne!(
            element_type,
            MonomorphicLIRType::Unit,
            "Unit Array updates erase before requesting a materialized replacement",
        );
        let LoweredRuntimeValue::Materialized(value) = values_by_id
            .get(&value)
            .copied()
            .expect("a sealed Array update replacement is already defined")
        else {
            panic!("a non-Unit Array update replacement is materialized")
        };
        assert_eq!(
            value.get_type(),
            self.llvm_materialized_type(element_type)
                .expect("every non-Unit Array element has a materialized LLVM type"),
            "a sealed Array update replacement has its descriptor's element type",
        );
        value
    }

    /// Extracts one materialized tuple element or recreates erased Unit.
    fn lower_tuple_projection(
        &self,
        instruction: &MonomorphicLIRInstruction,
        base: MonomorphicLIRValueID,
        ordinal: usize,
        values_by_id: &HashMap<MonomorphicLIRValueID, LoweredRuntimeValue<'ctx>>,
    ) -> LoweredRuntimeValue<'ctx> {
        let LoweredRuntimeValue::Materialized(base) = values_by_id
            .get(&base)
            .copied()
            .expect("a sealed tuple projection base is already defined")
        else {
            panic!("a sealed tuple projection base is materialized")
        };

        if instruction.result_type() == MonomorphicLIRType::Unit {
            return LoweredRuntimeValue::ErasedUnit;
        }

        let physical_ordinal =
            u32::try_from(ordinal).expect("a sealed tuple ordinal fits LLVM's aggregate width");
        let name = format!("lace.value.{}", instruction.result().index());
        let projected = expect_llvm_builder_result(
            "tuple element projection",
            self.builder
                .build_extract_value(base.into_struct_value(), physical_ordinal, &name),
        );
        LoweredRuntimeValue::Materialized(projected)
    }

    /// Returns a new tuple with one materialized element replaced.
    ///
    /// The structural layout retains a physical zero-sized slot for Unit, but
    /// the runtime Unit value itself is erased. Replacing that logical element
    /// is therefore the identity on the already-materialized aggregate.
    fn lower_tuple_update(
        &self,
        instruction: &MonomorphicLIRInstruction,
        base: MonomorphicLIRValueID,
        ordinal: usize,
        replacement: MonomorphicLIRValueID,
        values_by_id: &HashMap<MonomorphicLIRValueID, LoweredRuntimeValue<'ctx>>,
    ) -> LoweredRuntimeValue<'ctx> {
        let MonomorphicLIRType::Tuple(tuple) = instruction.result_type() else {
            panic!("a sealed tuple update preserves a structural tuple type")
        };
        let (logical_type, physical_ordinal) = self.aggregates.tuple_element(tuple, ordinal);
        let base = values_by_id
            .get(&base)
            .copied()
            .expect("a sealed tuple update base is already defined");
        let value = values_by_id
            .get(&replacement)
            .copied()
            .expect("a sealed tuple update replacement is already defined");

        match (logical_type, base, value) {
            (
                MonomorphicLIRType::Unit,
                materialized_base @ LoweredRuntimeValue::Materialized(_),
                LoweredRuntimeValue::ErasedUnit,
            ) => materialized_base,
            (
                MonomorphicLIRType::Bool
                | MonomorphicLIRType::Byte
                | MonomorphicLIRType::String
                | MonomorphicLIRType::Int
                | MonomorphicLIRType::Int32
                | MonomorphicLIRType::TargetInteger(_)
                | MonomorphicLIRType::TargetPointer(_)
                | MonomorphicLIRType::Tuple(_)
                | MonomorphicLIRType::Array(_)
                | MonomorphicLIRType::Enum(_)
                | MonomorphicLIRType::Struct(_),
                LoweredRuntimeValue::Materialized(base),
                LoweredRuntimeValue::Materialized(value),
            ) => {
                let name = format!("lace.value.{}", instruction.result().index());
                let updated = expect_llvm_builder_result(
                    "tuple element update",
                    self.builder.build_insert_value(
                        base.into_struct_value(),
                        value,
                        physical_ordinal,
                        &name,
                    ),
                );
                LoweredRuntimeValue::Materialized(updated.as_basic_value_enum())
            }
            _ => panic!("sealed tuple update typing and Unit erasure classify all values alike"),
        }
    }

    /// Builds one complete aggregate by exact owner-qualified field ordinal.
    ///
    /// Starting from a zero aggregate gives skipped Unit and empty-product
    /// components a total physical value. Sealing proves that every meaningful
    /// materialized field is subsequently overwritten exactly once.
    fn lower_struct_construction(
        &self,
        instruction: &MonomorphicLIRInstruction,
        constructor: MonomorphicLIRStructConstructorID,
        initializers: &[MonomorphicLIRStructFieldInitializer],
        values_by_id: &HashMap<MonomorphicLIRValueID, LoweredRuntimeValue<'ctx>>,
    ) -> LoweredRuntimeValue<'ctx> {
        let structure = constructor.structure();
        assert_eq!(
            instruction.result_type(),
            MonomorphicLIRType::Struct(structure),
            "a sealed constructor result has its exact nominal type"
        );
        let mut aggregate = self.aggregates.struct_type(structure).const_zero();

        for initializer in initializers {
            let field = self.aggregates.stored_field(initializer.field());
            assert_eq!(
                initializer.field().structure(),
                structure,
                "a sealed constructor initializer belongs to its result structure"
            );
            let value = *values_by_id
                .get(&initializer.value())
                .expect("a sealed constructor operand is already defined");
            match (field.logical_type(), value) {
                (MonomorphicLIRType::Unit, LoweredRuntimeValue::ErasedUnit) => {}
                (
                    MonomorphicLIRType::Bool
                    | MonomorphicLIRType::Byte
                    | MonomorphicLIRType::String
                    | MonomorphicLIRType::Int
                    | MonomorphicLIRType::Int32
                    | MonomorphicLIRType::TargetInteger(_)
                    | MonomorphicLIRType::TargetPointer(_)
                    | MonomorphicLIRType::Tuple(_)
                    | MonomorphicLIRType::Array(_)
                    | MonomorphicLIRType::Enum(_)
                    | MonomorphicLIRType::Struct(_),
                    LoweredRuntimeValue::Materialized(value),
                ) => {
                    let name = format!(
                        "lace.value.{}.field.{}",
                        instruction.result().index(),
                        field.ordinal()
                    );
                    aggregate = expect_llvm_builder_result(
                        "struct field insertion",
                        self.builder
                            .build_insert_value(aggregate, value, field.ordinal(), &name),
                    )
                    .into_struct_value();
                }
                _ => panic!(
                    "sealed constructor typing and LLVM Unit erasure classify each field alike"
                ),
            }
        }

        LoweredRuntimeValue::Materialized(aggregate.as_basic_value_enum())
    }

    /// Builds one selected enum product inside its private nominal carrier.
    ///
    /// Initializer operands are already SSA values because ordinary instruction
    /// lowering follows monomorphic LIR order. This routine therefore performs
    /// no source evaluation: it only checks the exact case-local slot identity,
    /// preserves declaration order, and inserts each materialized value once.
    /// Unit occupies its logical product position but needs no LLVM insertion.
    /// Unselected case products remain zero without becoming semantically
    /// observable, because only an exact case edge may extract a product.
    fn lower_enum_construction(
        &self,
        instruction: &MonomorphicLIRInstruction,
        case: MonomorphicLIREnumCaseID,
        initializers: &[MonomorphicLIREnumPayloadInitializer],
        values_by_id: &HashMap<MonomorphicLIRValueID, LoweredRuntimeValue<'ctx>>,
    ) -> LoweredRuntimeValue<'ctx> {
        let enumeration = case.enumeration();
        assert_eq!(
            instruction.result_type(),
            MonomorphicLIRType::Enum(enumeration),
            "a sealed enum construction returns its case's exact nominal owner"
        );
        let initializers = initializers
            .iter()
            .map(|initializer| {
                (
                    initializer.slot(),
                    *values_by_id
                        .get(&initializer.value())
                        .expect("a sealed enum initializer operand is already defined"),
                )
            })
            .collect::<Vec<_>>();
        self.lower_enum_value(
            case,
            &initializers,
            &format!("lace.value.{}", instruction.result().index()),
        )
    }

    /// Builds one enum value from already-lowered case-local operands.
    ///
    /// Ordinary enum instructions and compiler operations share this physical
    /// construction primitive. Both callers supply exact sealed case and slot
    /// identities; this helper never accepts names or guesses case ordinals.
    fn lower_enum_value(
        &self,
        case: MonomorphicLIREnumCaseID,
        initializers: &[(MonomorphicLIREnumPayloadSlotID, LoweredRuntimeValue<'ctx>)],
        name: &str,
    ) -> LoweredRuntimeValue<'ctx> {
        let enumeration = case.enumeration();
        let mut carrier = self.aggregates.enum_type(enumeration).const_zero();
        let tag = self.aggregates.enum_case_tag(case);
        let tag_name = format!("{name}.tag");
        carrier = expect_llvm_builder_result(
            "enum tag insertion",
            self.builder.build_insert_value(carrier, tag, 0, &tag_name),
        )
        .into_struct_value();

        let payload_layout = self.aggregates.enum_case_payload(case);
        assert_eq!(
            payload_layout.is_some(),
            !initializers.is_empty(),
            "a sealed payload-bearing case has its complete initializer product"
        );
        if let Some(payload_layout) = payload_layout {
            let mut payload = payload_layout.llvm_type().const_zero();
            for (slot_id, value) in initializers {
                let slot = self.aggregates.stored_enum_payload_slot(*slot_id);
                assert_eq!(
                    slot_id.case(),
                    case,
                    "a sealed enum initializer belongs to the selected exact case"
                );
                match (slot.logical_type(), *value) {
                    (MonomorphicLIRType::Unit, LoweredRuntimeValue::ErasedUnit) => {}
                    (
                        MonomorphicLIRType::Bool
                        | MonomorphicLIRType::Byte
                        | MonomorphicLIRType::String
                        | MonomorphicLIRType::Int
                        | MonomorphicLIRType::Int32
                        | MonomorphicLIRType::TargetInteger(_)
                        | MonomorphicLIRType::TargetPointer(_)
                        | MonomorphicLIRType::Tuple(_)
                        | MonomorphicLIRType::Array(_)
                        | MonomorphicLIRType::Enum(_)
                        | MonomorphicLIRType::Struct(_),
                        LoweredRuntimeValue::Materialized(value),
                    ) => {
                        let slot_name = format!("{name}.payload.{}", slot.product_ordinal());
                        payload = expect_llvm_builder_result(
                            "enum payload insertion",
                            self.builder.build_insert_value(
                                payload,
                                value,
                                slot.product_ordinal(),
                                &slot_name,
                            ),
                        )
                        .into_struct_value();
                    }
                    _ => panic!(
                        "sealed enum construction and Unit erasure classify every slot alike"
                    ),
                }
            }

            let payload_name = format!("{name}.payload");
            carrier = expect_llvm_builder_result(
                "enum case-product insertion",
                self.builder.build_insert_value(
                    carrier,
                    payload,
                    payload_layout.carrier_ordinal(),
                    &payload_name,
                ),
            )
            .into_struct_value();
        }

        LoweredRuntimeValue::Materialized(carrier.as_basic_value_enum())
    }

    /// Extracts one materialized field or recreates the erased Unit singleton.
    fn lower_field_projection(
        &self,
        instruction: &MonomorphicLIRInstruction,
        base: MonomorphicLIRValueID,
        field: MonomorphicLIRFieldID,
        values_by_id: &HashMap<MonomorphicLIRValueID, LoweredRuntimeValue<'ctx>>,
    ) -> LoweredRuntimeValue<'ctx> {
        let layout = self.aggregates.stored_field(field);
        assert_eq!(
            instruction.result_type(),
            layout.logical_type(),
            "a sealed projection result has the selected field type"
        );
        let LoweredRuntimeValue::Materialized(base) = values_by_id
            .get(&base)
            .copied()
            .expect("a sealed projection base is already defined")
        else {
            panic!("a sealed field projection base is a materialized nominal value")
        };

        if layout.logical_type() == MonomorphicLIRType::Unit {
            return LoweredRuntimeValue::ErasedUnit;
        }

        let name = format!("lace.value.{}", instruction.result().index());
        let projected = expect_llvm_builder_result(
            "struct field projection",
            self.builder
                .build_extract_value(base.into_struct_value(), layout.ordinal(), &name),
        );
        LoweredRuntimeValue::Materialized(projected)
    }

    /// Returns a new aggregate with one materialized field replaced.
    ///
    /// LLVM `insertvalue` is functional, so the original aggregate SSA value is
    /// not modified. Replacing Unit is observably the identity operation and
    /// reuses the exact base value without emitting an instruction.
    fn lower_field_update(
        &self,
        instruction: &MonomorphicLIRInstruction,
        base: MonomorphicLIRValueID,
        field: MonomorphicLIRFieldID,
        replacement: MonomorphicLIRValueID,
        values_by_id: &HashMap<MonomorphicLIRValueID, LoweredRuntimeValue<'ctx>>,
    ) -> LoweredRuntimeValue<'ctx> {
        let layout = self.aggregates.stored_field(field);
        assert_eq!(
            instruction.result_type(),
            MonomorphicLIRType::Struct(field.structure()),
            "a sealed field update preserves the exact nominal base type"
        );
        let base = values_by_id
            .get(&base)
            .copied()
            .expect("a sealed update base is already defined");
        let value = values_by_id
            .get(&replacement)
            .copied()
            .expect("a sealed update replacement is already defined");

        match (layout.logical_type(), base, value) {
            (
                MonomorphicLIRType::Unit,
                materialized_base @ LoweredRuntimeValue::Materialized(_),
                LoweredRuntimeValue::ErasedUnit,
            ) => materialized_base,
            (
                MonomorphicLIRType::Bool
                | MonomorphicLIRType::Byte
                | MonomorphicLIRType::String
                | MonomorphicLIRType::Int
                | MonomorphicLIRType::Int32
                | MonomorphicLIRType::TargetInteger(_)
                | MonomorphicLIRType::TargetPointer(_)
                | MonomorphicLIRType::Tuple(_)
                | MonomorphicLIRType::Array(_)
                | MonomorphicLIRType::Enum(_)
                | MonomorphicLIRType::Struct(_),
                LoweredRuntimeValue::Materialized(base),
                LoweredRuntimeValue::Materialized(value),
            ) => {
                let name = format!("lace.value.{}", instruction.result().index());
                let updated = expect_llvm_builder_result(
                    "struct field update",
                    self.builder.build_insert_value(
                        base.into_struct_value(),
                        value,
                        layout.ordinal(),
                        &name,
                    ),
                );
                LoweredRuntimeValue::Materialized(updated.as_basic_value_enum())
            }
            _ => panic!("sealed update typing and LLVM Unit erasure classify all values alike"),
        }
    }

    /// Emits one ordinary monomorphic function call with positional Unit erasure.
    fn lower_function_call(
        &self,
        instruction: &MonomorphicLIRInstruction,
        target: MonomorphicLIRFunctionID,
        arguments: &[MonomorphicLIRValueID],
        values_by_id: &HashMap<MonomorphicLIRValueID, LoweredRuntimeValue<'ctx>>,
    ) -> LoweredRuntimeValue<'ctx> {
        let llvm_arguments = arguments
            .iter()
            .filter_map(|argument| {
                values_by_id
                    .get(argument)
                    .copied()
                    .expect("a monomorphic call operand is already defined")
                    .as_call_argument()
            })
            .collect::<Vec<_>>();
        let target = *self
            .functions
            .get(&target)
            .expect("a monomorphic call target was predeclared");
        assert_eq!(
            target.count_params() as usize,
            llvm_arguments.len(),
            "a monomorphic call preserves the target's materialized arity"
        );

        // LLVM void calls cannot define named SSA results. Passing an empty
        // name prevents the builder from suggesting otherwise; the erased
        // result still enters the LIR value ledger below.
        let result_name = match instruction.result_type() {
            MonomorphicLIRType::Unit => String::new(),
            MonomorphicLIRType::Bool
            | MonomorphicLIRType::Byte
            | MonomorphicLIRType::String
            | MonomorphicLIRType::Int
            | MonomorphicLIRType::Int32
            | MonomorphicLIRType::TargetInteger(_)
            | MonomorphicLIRType::TargetPointer(_)
            | MonomorphicLIRType::Tuple(_)
            | MonomorphicLIRType::Array(_)
            | MonomorphicLIRType::Enum(_)
            | MonomorphicLIRType::Struct(_) => {
                format!("lace.value.{}", instruction.result().index())
            }
        };
        let call = expect_llvm_builder_result(
            "direct call",
            self.builder
                .build_call(target, &llvm_arguments, &result_name),
        );
        match instruction.result_type() {
            MonomorphicLIRType::Unit => {
                assert!(
                    call.try_as_basic_value().is_instruction(),
                    "an erased Unit call must lower to an LLVM void call"
                );
                LoweredRuntimeValue::ErasedUnit
            }
            MonomorphicLIRType::Bool
            | MonomorphicLIRType::Byte
            | MonomorphicLIRType::String
            | MonomorphicLIRType::Int
            | MonomorphicLIRType::Int32
            | MonomorphicLIRType::TargetInteger(_)
            | MonomorphicLIRType::TargetPointer(_)
            | MonomorphicLIRType::Tuple(_)
            | MonomorphicLIRType::Array(_)
            | MonomorphicLIRType::Enum(_)
            | MonomorphicLIRType::Struct(_) => LoweredRuntimeValue::Materialized(
                call.try_as_basic_value()
                    .expect_basic("a materialized LIR call returns an LLVM value"),
            ),
        }
    }

    /// Expands one logical region-bearing call into spill/call/reload.
    ///
    /// The contiguous carrier is an ABI adaptation detail: fixed Arrays remain
    /// structural Lace values before and after this instruction, while Strings
    /// remain immutable length-bearing descriptors. Array regions spill their
    /// complete source before the native call, String regions project their
    /// already-checked interval directly, and only mutable Array operands
    /// reload after a normal return. The hidden tuple result keeps the foreign
    /// result and mutable writebacks atomic, so a trap or non-returning C call
    /// cannot publish a partial mutation.
    fn lower_foreign_byte_region_call(
        &self,
        instruction: &MonomorphicLIRInstruction,
        target: MonomorphicLIRForeignFunctionID,
        arguments: &[MonomorphicLIRForeignCallArgument],
        values_by_id: &HashMap<MonomorphicLIRValueID, LoweredRuntimeValue<'ctx>>,
        regions: &LLVMForeignByteRegionFunctionState<'ctx>,
    ) -> LoweredRuntimeValue<'ctx> {
        let mut prepared = Vec::with_capacity(arguments.len());
        for (argument_ordinal, argument) in arguments.iter().enumerate() {
            match argument {
                MonomorphicLIRForeignCallArgument::Value(value) => {
                    prepared.push(LLVMForeignCallArgument::Value(
                        values_by_id
                            .get(value)
                            .copied()
                            .expect("a sealed foreign value operand is already defined"),
                    ));
                }
                MonomorphicLIRForeignCallArgument::ByteRegion(region) => {
                    let start = values_by_id
                        .get(&region.start())
                        .copied()
                        .expect("a sealed region start is already defined")
                        .materialized("a byte-region start is Lace Int")
                        .into_int_value();
                    let count = values_by_id
                        .get(&region.count())
                        .copied()
                        .expect("a sealed region count is already defined")
                        .materialized("a byte-region count is Lace Int")
                        .into_int_value();
                    assert_eq!(start.get_type(), self.backend_target.lace_int_type());
                    assert_eq!(count.get_type(), self.backend_target.lace_int_type());

                    let address_name = format!(
                        "lace.foreign.region.{}.{}.address",
                        instruction.result().index(),
                        argument_ordinal,
                    );
                    let address = match region.source() {
                        MonomorphicLIRForeignByteRegionSource::ReadOnlyArray { array, value }
                        | MonomorphicLIRForeignByteRegionSource::MutableArray { array, value } => {
                            let scratch = regions.scratch(instruction.result(), argument_ordinal);
                            assert_eq!(
                                scratch.array, array,
                                "an Array region uses its exact preallocated carrier",
                            );
                            let (_, element) = self.aggregates.array_layout_shape(array);
                            assert_eq!(element, MonomorphicLIRType::Byte);
                            let source = values_by_id
                                .get(&value)
                                .copied()
                                .expect("a sealed Array-region source is already defined")
                                .materialized("a fixed byte Array has a structural carrier");
                            self.spill_byte_array_to_foreign_scratch(
                                instruction.result(),
                                argument_ordinal,
                                array,
                                source,
                                scratch,
                            );
                            let zero = self.context.i32_type().const_zero();
                            // SAFETY: the dominating check proves the selected
                            // interval lies within this exact Array carrier.
                            unsafe {
                                expect_llvm_builder_result(
                                    "foreign Array-region address",
                                    self.builder.build_in_bounds_gep(
                                        scratch.storage_type,
                                        scratch.storage,
                                        &[zero, start],
                                        &address_name,
                                    ),
                                )
                            }
                        }
                        MonomorphicLIRForeignByteRegionSource::ReadOnlyString { value } => {
                            let descriptor = self.string_descriptor(
                                values_by_id
                                    .get(&value)
                                    .copied()
                                    .expect("a sealed String-region source is already defined")
                                    .materialized("a String-region source is a descriptor"),
                            );
                            let pointer = descriptor.address(
                                self.builder,
                                &format!(
                                    "lace.foreign.region.{}.{}.base",
                                    instruction.result().index(),
                                    argument_ordinal,
                                ),
                            );
                            // SAFETY: the same-source dominating bounds check
                            // proves `start` is at most the descriptor count.
                            unsafe {
                                expect_llvm_builder_result(
                                    "foreign String-region address",
                                    self.builder.build_in_bounds_gep(
                                        self.context.i8_type(),
                                        pointer,
                                        &[start],
                                        &address_name,
                                    ),
                                )
                            }
                        }
                    };

                    let c_size_type = self.backend_target.c_size_type();
                    assert!(
                        c_size_type.get_bit_width()
                            >= self.backend_target.lace_int_type().get_bit_width(),
                        "the selected byte-region ABI represents every backend-ready Lace extent",
                    );
                    let count = expect_llvm_builder_result(
                        "foreign byte-region C size conversion",
                        self.builder.build_int_cast_sign_flag(
                            count,
                            c_size_type,
                            false,
                            &format!(
                                "lace.foreign.region.{}.{}.count",
                                instruction.result().index(),
                                argument_ordinal,
                            ),
                        ),
                    );
                    prepared.push(LLVMForeignCallArgument::ByteRegion { address, count });
                }
            }
        }

        let logical_result = self.foreign_functions.lower_region_call(
            self.builder,
            instruction.result(),
            target,
            &prepared,
        );

        let MonomorphicLIRType::Tuple(outcome) = instruction.result_type() else {
            panic!("a sealed region-bearing call has one hidden outcome tuple")
        };
        let mut carrier = self.aggregates.tuple_type(outcome).const_zero();
        let (logical_result_type, result_ordinal) = self.aggregates.tuple_element(outcome, 0);
        match (logical_result_type, logical_result) {
            (MonomorphicLIRType::Unit, LoweredRuntimeValue::ErasedUnit) => {}
            (_, LoweredRuntimeValue::Materialized(value)) => {
                carrier = expect_llvm_builder_result(
                    "foreign logical-result insertion",
                    self.builder.build_insert_value(
                        carrier,
                        value,
                        result_ordinal,
                        &format!(
                            "lace.foreign.outcome.{}.result",
                            instruction.result().index()
                        ),
                    ),
                )
                .into_struct_value();
            }
            _ => panic!("a sealed foreign result follows logical Unit erasure"),
        }

        let mut writeback_ordinal = 1_usize;
        for (argument_ordinal, argument) in arguments.iter().enumerate() {
            let MonomorphicLIRForeignCallArgument::ByteRegion(region) = argument else {
                continue;
            };
            if !region.kind().is_mutable() {
                continue;
            }
            let MonomorphicLIRForeignByteRegionSource::MutableArray { array, value } =
                region.source()
            else {
                panic!("only an Array source can authenticate mutable region access")
            };
            let scratch = regions.scratch(instruction.result(), argument_ordinal);
            let (array_count, _) = self.aggregates.array_layout_shape(array);
            let reloaded = if array_count == 0 {
                values_by_id
                    .get(&value)
                    .copied()
                    .expect("a zero byte Array source remains available")
                    .materialized("a zero byte Array has an empty structural carrier")
            } else {
                self.reload_byte_array_from_foreign_scratch(
                    instruction.result(),
                    argument_ordinal,
                    array,
                    scratch,
                )
            };
            let (expected, physical_ordinal) =
                self.aggregates.tuple_element(outcome, writeback_ordinal);
            assert_eq!(
                expected,
                MonomorphicLIRType::Array(array),
                "a hidden writeback preserves its exact source Array",
            );
            carrier = expect_llvm_builder_result(
                "foreign mutable writeback insertion",
                self.builder.build_insert_value(
                    carrier,
                    reloaded,
                    physical_ordinal,
                    &format!(
                        "lace.foreign.outcome.{}.writeback.{}",
                        instruction.result().index(),
                        writeback_ordinal - 1,
                    ),
                ),
            )
            .into_struct_value();
            writeback_ordinal += 1;
        }

        LoweredRuntimeValue::Materialized(carrier.as_basic_value_enum())
    }

    /// Copies one logical byte Array into its private contiguous call carrier.
    ///
    /// This adapter intentionally extracts and stores one logical element at a
    /// time. The current backend happens to use `[N x i8]` for both positive
    /// `Array<N, Byte>` values and the C carrier, but that equality is not a
    /// language invariant and must never become a whole-aggregate copy
    /// dependency. Zero-length Arrays have no logical bytes to transfer; their
    /// separately allocated one-byte carrier exists only to supply an
    /// unobservable stable address.
    fn spill_byte_array_to_foreign_scratch(
        &self,
        call: MonomorphicLIRValueID,
        argument_ordinal: usize,
        array: MonomorphicLIRArrayID,
        source: BasicValueEnum<'ctx>,
        scratch: LLVMForeignByteRegionScratch<'ctx>,
    ) {
        let (count, element) = self.aggregates.array_layout_shape(array);
        assert_eq!(element, MonomorphicLIRType::Byte);
        assert_eq!(scratch.array, array);
        assert_eq!(
            source.get_type(),
            self.aggregates.array_type(array),
            "the adapter receives its exact logical Array carrier",
        );
        if count == 0 {
            return;
        }

        let source = source.into_array_value();
        let zero = self.context.i32_type().const_zero();
        for ordinal in 0..count {
            let extracted = expect_llvm_builder_result(
                "foreign byte-region logical-byte extraction",
                self.builder.build_extract_value(
                    source,
                    ordinal,
                    &format!(
                        "lace.foreign.region.{}.{}.spill.{}.byte",
                        call.index(),
                        argument_ordinal,
                        ordinal,
                    ),
                ),
            );
            assert_eq!(
                extracted.get_type(),
                self.context.i8_type().as_basic_type_enum(),
                "authenticated Core.Byte has the backend's private i8 carrier",
            );
            let index = self.context.i32_type().const_int(u64::from(ordinal), false);
            // SAFETY: `ordinal` comes from `0..count`, while positive region
            // scratch contains exactly `count` i8 elements.
            let destination = unsafe {
                expect_llvm_builder_result(
                    "foreign byte-region logical-byte address",
                    self.builder.build_in_bounds_gep(
                        scratch.storage_type,
                        scratch.storage,
                        &[zero, index],
                        &format!(
                            "lace.foreign.region.{}.{}.spill.{}.address",
                            call.index(),
                            argument_ordinal,
                            ordinal,
                        ),
                    ),
                )
            };
            expect_llvm_builder_result(
                "foreign byte-region logical-byte store",
                self.builder.build_store(destination, extracted),
            );
        }
    }

    /// Reconstructs one complete logical Array from a mutable call carrier.
    ///
    /// Reconstruction mirrors the element-wise spill so the adapter depends
    /// only on Array indexing order and the authenticated byte carrier, never
    /// on aggregate layout equality. The caller invokes this helper only after
    /// the native function returns normally, which is the sole point at which
    /// C mutations become a new Lace Array value.
    fn reload_byte_array_from_foreign_scratch(
        &self,
        call: MonomorphicLIRValueID,
        argument_ordinal: usize,
        array: MonomorphicLIRArrayID,
        scratch: LLVMForeignByteRegionScratch<'ctx>,
    ) -> BasicValueEnum<'ctx> {
        let (count, element) = self.aggregates.array_layout_shape(array);
        assert!(
            count > 0,
            "only positive Arrays require byte reconstruction"
        );
        assert_eq!(element, MonomorphicLIRType::Byte);
        assert_eq!(scratch.array, array);
        let array_type = self.aggregates.array_type(array).into_array_type();
        let mut reloaded = array_type.const_zero();
        let zero = self.context.i32_type().const_zero();
        for ordinal in 0..count {
            let index = self.context.i32_type().const_int(u64::from(ordinal), false);
            // SAFETY: `ordinal` comes from `0..count`, and the scratch has
            // exactly `count` addressable i8 elements for a positive Array.
            let source = unsafe {
                expect_llvm_builder_result(
                    "foreign mutable byte-region logical-byte address",
                    self.builder.build_in_bounds_gep(
                        scratch.storage_type,
                        scratch.storage,
                        &[zero, index],
                        &format!(
                            "lace.foreign.region.{}.{}.reload.{}.address",
                            call.index(),
                            argument_ordinal,
                            ordinal,
                        ),
                    ),
                )
            };
            let byte = expect_llvm_builder_result(
                "foreign mutable byte-region logical-byte load",
                self.builder.build_load(
                    self.context.i8_type(),
                    source,
                    &format!(
                        "lace.foreign.region.{}.{}.reload.{}.byte",
                        call.index(),
                        argument_ordinal,
                        ordinal,
                    ),
                ),
            );
            reloaded = expect_llvm_builder_result(
                "foreign mutable byte-region logical-byte insertion",
                self.builder.build_insert_value(
                    reloaded,
                    byte,
                    ordinal,
                    &format!(
                        "lace.foreign.region.{}.{}.reload.{}.array",
                        call.index(),
                        argument_ordinal,
                        ordinal,
                    ),
                ),
            )
            .into_array_value();
        }
        reloaded.as_basic_value_enum()
    }

    /// Resolves one exact operation identity before delegating inline expansion.
    fn lower_compiler_operation_call(
        &self,
        instruction: &MonomorphicLIRInstruction,
        operation: MonomorphicLIRCompilerOperationID,
        arguments: &[MonomorphicLIRValueID],
        values_by_id: &HashMap<MonomorphicLIRValueID, LoweredRuntimeValue<'ctx>>,
    ) -> LoweredRuntimeValue<'ctx> {
        let operation = self
            .compiler_operations_by_id
            .get(&operation)
            .expect("a sealed compiler-operation call resolves in this program");
        match operation.kind() {
            MonomorphicLIRCompilerOperationKind::Target(_) => {
                compiler_operations::lower_target_operation_call(
                    self.builder,
                    self.backend_target,
                    instruction,
                    operation.kind(),
                    arguments,
                    values_by_id,
                )
            }
            MonomorphicLIRCompilerOperationKind::ScalarBoundary(kind) => self
                .lower_scalar_boundary_call(instruction, kind, operation, arguments, values_by_id),
        }
    }

    /// Expands one explicit integer crossing from sealed range and outcome evidence.
    ///
    /// The range evidence, not LLVM's signless integer type, selects every
    /// comparison predicate and extension rule. Failure values use exact
    /// monomorphic case and payload identities transported from Core
    /// authentication. The conversion itself may execute speculatively for a
    /// failing input, but truncation/extension is total at the LLVM level and
    /// only the success aggregate can expose that value.
    fn lower_scalar_boundary_call(
        &self,
        instruction: &MonomorphicLIRInstruction,
        kind: MonomorphicLIRScalarBoundaryOperation,
        operation: &MonomorphicLIRCompilerOperation,
        arguments: &[MonomorphicLIRValueID],
        values_by_id: &HashMap<MonomorphicLIRValueID, LoweredRuntimeValue<'ctx>>,
    ) -> LoweredRuntimeValue<'ctx> {
        let [argument] = arguments else {
            panic!("sealed scalar boundaries have exactly one source operand")
        };
        let LoweredRuntimeValue::Materialized(argument) = values_by_id
            .get(argument)
            .copied()
            .expect("a sealed scalar-boundary operand is already defined")
        else {
            panic!("integer scalar-boundary operands are materialized")
        };
        let argument = argument.into_int_value();
        let range = operation
            .scalar_range()
            .expect("every sealed scalar boundary retains exact range evidence");
        assert_eq!(
            operation.kind(),
            MonomorphicLIRCompilerOperationKind::ScalarBoundary(kind),
        );
        assert_eq!(
            argument.get_type(),
            self.scalar_domain_type(range.source()),
            "range evidence agrees with the selected source operand type",
        );

        let name = format!("lace.value.{}", instruction.result().index());
        let converted = self.convert_scalar_integer(argument, range, &name);
        if matches!(
            kind,
            MonomorphicLIRScalarBoundaryOperation::CoreInt32FromByte
        ) {
            assert!(operation.scalar_outcome().is_none());
            assert_eq!(instruction.result_type(), MonomorphicLIRType::Int32);
            return LoweredRuntimeValue::Materialized(converted.as_basic_value_enum());
        }

        let evidence = operation
            .scalar_outcome()
            .expect("checked scalar boundaries retain exact outcome constructors");
        assert_eq!(
            instruction.result_type(),
            MonomorphicLIRType::Enum(evidence.result_enum()),
        );
        let success = self.lower_enum_value(
            evidence.success_case(),
            &[(
                evidence.success_payload(),
                LoweredRuntimeValue::Materialized(converted.as_basic_value_enum()),
            )],
            &format!("{name}.success"),
        );
        let below = self.lower_scalar_failure_value(
            evidence.below_minimum_case(),
            evidence.failure_case(),
            evidence.failure_payload(),
            &format!("{name}.below"),
        );
        let above = self.lower_scalar_failure_value(
            evidence.above_maximum_case(),
            evidence.failure_case(),
            evidence.failure_payload(),
            &format!("{name}.above"),
        );
        let LoweredRuntimeValue::Materialized(mut selected) = success else {
            unreachable!("Result is a materialized nominal enum")
        };
        if let Some(condition) = self.scalar_above_condition(argument, range, &name) {
            let LoweredRuntimeValue::Materialized(above) = above else {
                unreachable!("Failure is a materialized nominal enum")
            };
            selected = expect_llvm_builder_result(
                "above-maximum conversion result selection",
                self.builder.build_select(
                    condition,
                    above,
                    selected,
                    &format!("{name}.select.above"),
                ),
            );
        }
        if let Some(condition) = self.scalar_below_condition(argument, range, &name) {
            let LoweredRuntimeValue::Materialized(below) = below else {
                unreachable!("Failure is a materialized nominal enum")
            };
            selected = expect_llvm_builder_result(
                "below-minimum conversion result selection",
                self.builder.build_select(
                    condition,
                    below,
                    selected,
                    &format!("{name}.select.below"),
                ),
            );
        }
        LoweredRuntimeValue::Materialized(selected)
    }

    /// Builds one exact `Failure(IntegerConversionError.case)` value.
    fn lower_scalar_failure_value(
        &self,
        error_case: MonomorphicLIREnumCaseID,
        failure_case: MonomorphicLIREnumCaseID,
        failure_payload: MonomorphicLIREnumPayloadSlotID,
        name: &str,
    ) -> LoweredRuntimeValue<'ctx> {
        let error = self.lower_enum_value(error_case, &[], &format!("{name}.error"));
        self.lower_enum_value(failure_case, &[(failure_payload, error)], name)
    }

    /// Returns the LLVM integer type selected by one exact logical range domain.
    fn scalar_domain_type(
        &self,
        domain: MonomorphicLIRScalarIntegerDomain,
    ) -> inkwell::types::IntType<'ctx> {
        match domain {
            MonomorphicLIRScalarIntegerDomain::Byte => self.context.i8_type(),
            MonomorphicLIRScalarIntegerDomain::Int32 => self.context.i32_type(),
            MonomorphicLIRScalarIntegerDomain::LaceInt(_) => self.backend_target.lace_int_type(),
            MonomorphicLIRScalarIntegerDomain::Target { carrier, .. } => {
                self.backend_target.integer_type(carrier)
            }
        }
    }

    /// Returns width and signed interpretation without consulting LLVM type identity.
    fn scalar_domain_shape(domain: MonomorphicLIRScalarIntegerDomain) -> (u32, bool) {
        match domain {
            MonomorphicLIRScalarIntegerDomain::Byte => (8, false),
            MonomorphicLIRScalarIntegerDomain::Int32 => (32, true),
            MonomorphicLIRScalarIntegerDomain::LaceInt(layout) => {
                (u32::from(layout.bit_width()), true)
            }
            MonomorphicLIRScalarIntegerDomain::Target { layout, .. } => (
                u32::from(layout.bit_width()),
                layout.signedness() == IntegerSignedness::Signed,
            ),
        }
    }

    /// Converts one in-range mathematical integer to its destination carrier.
    fn convert_scalar_integer(
        &self,
        source: IntValue<'ctx>,
        range: MonomorphicLIRScalarBoundaryRangeEvidence,
        name: &str,
    ) -> IntValue<'ctx> {
        let (source_width, source_signed) = Self::scalar_domain_shape(range.source());
        let (destination_width, _) = Self::scalar_domain_shape(range.destination());
        let destination_type = self.scalar_domain_type(range.destination());
        assert_eq!(source.get_type().get_bit_width(), source_width);
        assert_eq!(destination_type.get_bit_width(), destination_width);
        match source_width.cmp(&destination_width) {
            std::cmp::Ordering::Equal => source,
            std::cmp::Ordering::Less if source_signed => expect_llvm_builder_result(
                "signed scalar-boundary extension",
                self.builder.build_int_s_extend(
                    source,
                    destination_type,
                    &format!("{name}.extend"),
                ),
            ),
            std::cmp::Ordering::Less => expect_llvm_builder_result(
                "unsigned scalar-boundary extension",
                self.builder.build_int_z_extend(
                    source,
                    destination_type,
                    &format!("{name}.extend"),
                ),
            ),
            std::cmp::Ordering::Greater => expect_llvm_builder_result(
                "checked scalar-boundary truncation",
                self.builder.build_int_truncate(
                    source,
                    destination_type,
                    &format!("{name}.truncate"),
                ),
            ),
        }
    }

    /// Compares against the destination minimum only when the source can fall below it.
    fn scalar_below_condition(
        &self,
        source: IntValue<'ctx>,
        range: MonomorphicLIRScalarBoundaryRangeEvidence,
        name: &str,
    ) -> Option<IntValue<'ctx>> {
        let (source_width, source_signed) = Self::scalar_domain_shape(range.source());
        let (destination_width, destination_signed) =
            Self::scalar_domain_shape(range.destination());
        let (predicate, boundary) = if !destination_signed && source_signed {
            (IntPredicate::SLT, 0_i128)
        } else if destination_signed && source_signed && destination_width < source_width {
            (
                IntPredicate::SLT,
                -(1_i128 << (destination_width.saturating_sub(1))),
            )
        } else {
            return None;
        };
        let boundary = source.get_type().const_int(boundary as u64, true);
        Some(expect_llvm_builder_result(
            "below-minimum scalar-boundary comparison",
            self.builder.build_int_compare(
                predicate,
                source,
                boundary,
                &format!("{name}.below.minimum"),
            ),
        ))
    }

    /// Compares against the destination maximum only when the source can exceed it.
    fn scalar_above_condition(
        &self,
        source: IntValue<'ctx>,
        range: MonomorphicLIRScalarBoundaryRangeEvidence,
        name: &str,
    ) -> Option<IntValue<'ctx>> {
        let (source_width, source_signed) = Self::scalar_domain_shape(range.source());
        let (destination_width, destination_signed) =
            Self::scalar_domain_shape(range.destination());
        let needs_check = match (source_signed, destination_signed) {
            (true, true) | (false, false) => destination_width < source_width,
            (true, false) => destination_width < source_width.saturating_sub(1),
            (false, true) => source_width >= destination_width,
        };
        if !needs_check {
            return None;
        }
        let maximum = if destination_signed {
            (1_u128 << (destination_width - 1)) - 1
        } else {
            (1_u128 << destination_width) - 1
        };
        let boundary = source.get_type().const_int(maximum as u64, false);
        let predicate = if source_signed {
            IntPredicate::SGT
        } else {
            IntPredicate::UGT
        };
        Some(expect_llvm_builder_result(
            "above-maximum scalar-boundary comparison",
            self.builder.build_int_compare(
                predicate,
                source,
                boundary,
                &format!("{name}.above.maximum"),
            ),
        ))
    }

    /// Expands one executable kernel identity without source-spelling dispatch.
    fn lower_kernel_call(
        &self,
        instruction: &MonomorphicLIRInstruction,
        llvm_function: FunctionValue<'ctx>,
        intrinsic: MonomorphicLIRKernelIntrinsic,
        arguments: &[MonomorphicLIRValueID],
        values_by_id: &HashMap<MonomorphicLIRValueID, LoweredRuntimeValue<'ctx>>,
    ) -> LoweredRuntimeValue<'ctx> {
        if intrinsic == MonomorphicLIRKernelIntrinsic::Trap {
            assert!(
                arguments.is_empty(),
                "a sealed unconditional trap has no operands"
            );
            assert_eq!(instruction.result_type(), MonomorphicLIRType::Unit);
            let trap = Intrinsic::find("llvm.trap")
                .expect("LLVM 18 provides the trap intrinsic")
                .get_declaration(self.module, &[])
                .expect("the non-overloaded trap intrinsic has one declaration");
            expect_llvm_builder_result(
                "unconditional kernel trap call",
                self.builder.build_call(trap, &[], ""),
            );
            return LoweredRuntimeValue::ErasedUnit;
        }
        if intrinsic == MonomorphicLIRKernelIntrinsic::WidenInt32ToInt {
            return self.lower_int32_to_int_widening(instruction, arguments, values_by_id);
        }

        let [left, right] = arguments else {
            panic!("a sealed binary integer kernel call has exactly two operands")
        };
        let expected_operand_type = match intrinsic.call_contract().parameter_types() {
            [LIRKernelValueType::Int32, LIRKernelValueType::Int32] => self.context.i32_type(),
            [LIRKernelValueType::Int, LIRKernelValueType::Int] => {
                self.backend_target.lace_int_type()
            }
            parameter_types => {
                panic!("unsupported binary integer kernel contract {parameter_types:?}")
            }
        };
        let operand = |value| {
            let LoweredRuntimeValue::Materialized(value) = values_by_id
                .get(value)
                .copied()
                .expect("a monomorphic kernel-call operand is already defined")
            else {
                panic!("sealed binary integer kernel operands are materialized")
            };
            let value = value.into_int_value();
            assert_eq!(value.get_type(), expected_operand_type);
            value
        };
        let left = operand(left);
        let right = operand(right);
        match intrinsic {
            MonomorphicLIRKernelIntrinsic::WidenInt32ToInt => {
                unreachable!("widening takes the unary lowering path above")
            }
            MonomorphicLIRKernelIntrinsic::CheckedAddInt32
            | MonomorphicLIRKernelIntrinsic::CheckedAddInt => self
                .lower_checked_signed_integer_arithmetic(
                    llvm_function,
                    checked_signed_integer_arithmetic::CheckedSignedIntegerArithmeticOperation::Add,
                    left,
                    right,
                    instruction.result(),
                ),
            MonomorphicLIRKernelIntrinsic::CheckedSubtractInt32 => self
                .lower_checked_signed_integer_arithmetic(
                    llvm_function,
                    checked_signed_integer_arithmetic::CheckedSignedIntegerArithmeticOperation::Subtract,
                    left,
                    right,
                    instruction.result(),
                ),
            MonomorphicLIRKernelIntrinsic::CheckedSubtractInt => self
                .lower_checked_signed_integer_arithmetic(
                    llvm_function,
                    checked_signed_integer_arithmetic::CheckedSignedIntegerArithmeticOperation::Subtract,
                    left,
                    right,
                    instruction.result(),
                ),
            MonomorphicLIRKernelIntrinsic::CheckedMultiplyInt32
            | MonomorphicLIRKernelIntrinsic::CheckedMultiplyInt => self
                .lower_checked_signed_integer_arithmetic(
                    llvm_function,
                    checked_signed_integer_arithmetic::CheckedSignedIntegerArithmeticOperation::Multiply,
                    left,
                    right,
                    instruction.result(),
                ),
            MonomorphicLIRKernelIntrinsic::CheckedDivideInt32 => self.lower_checked_int32_division(
                llvm_function,
                checked_int32_division::CheckedInt32DivisionOperation::Divide,
                left,
                right,
                instruction.result(),
            ),
            MonomorphicLIRKernelIntrinsic::CheckedRemainderInt32 => self
                .lower_checked_int32_division(
                    llvm_function,
                    checked_int32_division::CheckedInt32DivisionOperation::Remainder,
                    left,
                    right,
                    instruction.result(),
                ),
            MonomorphicLIRKernelIntrinsic::SignedLessThanInt32 => {
                let value = signed_integer_comparison::lower_signed_less_than(
                    self.builder,
                    left,
                    right,
                    self.context.i32_type(),
                    "signed Int32 less-than comparison",
                    instruction.result(),
                );
                LoweredRuntimeValue::Materialized(value.as_basic_value_enum())
            }
            MonomorphicLIRKernelIntrinsic::SignedLessThanInt => {
                let value = signed_integer_comparison::lower_signed_less_than(
                    self.builder,
                    left,
                    right,
                    self.backend_target.lace_int_type(),
                    "signed Int less-than comparison",
                    instruction.result(),
                );
                LoweredRuntimeValue::Materialized(value.as_basic_value_enum())
            }
            MonomorphicLIRKernelIntrinsic::Trap => {
                unreachable!("the unconditional trap takes the nullary lowering path above")
            }
        }
    }

    /// Sign-extends one fixed-width source into target-selected Lace `Int`.
    ///
    /// The kernel contract controls the logical conversion. LLVM width comes
    /// exclusively from the backend target's Lace data layout; no foreign ABI
    /// carrier participates. A future target may select a 32-bit `Int`, in
    /// which case the already-compatible LLVM value is forwarded unchanged.
    fn lower_int32_to_int_widening(
        &self,
        instruction: &MonomorphicLIRInstruction,
        arguments: &[MonomorphicLIRValueID],
        values_by_id: &HashMap<MonomorphicLIRValueID, LoweredRuntimeValue<'ctx>>,
    ) -> LoweredRuntimeValue<'ctx> {
        assert_eq!(
            instruction.result_type(),
            MonomorphicLIRType::Int,
            "the widening kernel produces ordinary Lace Int",
        );
        let [source] = arguments else {
            panic!("a sealed Int32-to-Int widening has exactly one operand")
        };
        let LoweredRuntimeValue::Materialized(source) = values_by_id
            .get(source)
            .copied()
            .expect("a widening operand is already defined")
        else {
            panic!("a sealed Int32 widening operand is materialized")
        };
        let source = source.into_int_value();
        assert_eq!(source.get_type().get_bit_width(), 32);

        let result_type = self.backend_target.lace_int_type();
        assert!(
            result_type.get_bit_width() >= source.get_type().get_bit_width(),
            "the selected Lace Int range contains every Int32 value",
        );
        let result = if result_type == source.get_type() {
            source
        } else {
            let name = format!("lace.value.{}", instruction.result().index());
            expect_llvm_builder_result(
                "signed Int32-to-Int widening",
                self.builder.build_int_s_extend(source, result_type, &name),
            )
        };
        LoweredRuntimeValue::Materialized(result.as_basic_value_enum())
    }

    /// Expands one checked division-family operation after guarding partial LLVM semantics.
    fn lower_checked_int32_division(
        &self,
        llvm_function: FunctionValue<'ctx>,
        operation: checked_int32_division::CheckedInt32DivisionOperation,
        left: IntValue<'ctx>,
        right: IntValue<'ctx>,
        result: MonomorphicLIRValueID,
    ) -> LoweredRuntimeValue<'ctx> {
        let lowered = checked_int32_division::CheckedInt32DivisionLowerer::new(
            self.context,
            self.module,
            self.builder,
            llvm_function,
        )
        .lower(operation, left, right, result);
        self.builder.position_at_end(lowered.continuation());
        LoweredRuntimeValue::Materialized(lowered.value().as_basic_value_enum())
    }

    /// Expands one checked operation and advances to its non-overflow continuation.
    fn lower_checked_signed_integer_arithmetic(
        &self,
        llvm_function: FunctionValue<'ctx>,
        operation: checked_signed_integer_arithmetic::CheckedSignedIntegerArithmeticOperation,
        left: IntValue<'ctx>,
        right: IntValue<'ctx>,
        result: MonomorphicLIRValueID,
    ) -> LoweredRuntimeValue<'ctx> {
        let lowered =
            checked_signed_integer_arithmetic::CheckedSignedIntegerArithmeticLowerer::new(
                self.context,
                self.module,
                self.builder,
                llvm_function,
            )
            .lower(operation, left, right, result);
        self.builder.position_at_end(lowered.continuation());
        LoweredRuntimeValue::Materialized(lowered.value().as_basic_value_enum())
    }

    /// Emits one LLVM terminator and records its ordered LIR edge occurrences.
    fn lower_terminator(
        &self,
        logical_block: MonomorphicLIRBlockID,
        predecessor: BasicBlock<'ctx>,
        terminator: &MonomorphicLIRTerminator,
        state: &mut LLVMFunctionLoweringState<'_, 'ctx>,
    ) {
        match terminator.kind() {
            MonomorphicLIRTerminatorKind::Return(value) => {
                let value = state.value(*value);
                let llvm_return = match value {
                    LoweredRuntimeValue::Materialized(value) => {
                        self.builder.build_return(Some(&value))
                    }
                    LoweredRuntimeValue::ErasedUnit => self.builder.build_return(None),
                };
                expect_llvm_builder_result("return terminator", llvm_return);
            }
            MonomorphicLIRTerminatorKind::Branch(destination) => {
                let target = state.block(destination.target()).llvm;
                expect_llvm_builder_result(
                    "unconditional branch terminator",
                    self.builder.build_unconditional_branch(target),
                );
                state.record_value_edge(predecessor, destination);
            }
            MonomorphicLIRTerminatorKind::ConditionalBranch {
                condition,
                true_destination,
                false_destination,
            } => {
                let LoweredRuntimeValue::Materialized(condition) = state.value(*condition) else {
                    panic!("a sealed Bool branch condition must be materialized in LLVM")
                };
                let condition = condition.into_int_value();
                assert_eq!(
                    condition.get_type().get_bit_width(),
                    1,
                    "the LLVM representation of a sealed Bool condition is i1"
                );
                let when_true = state.block(true_destination.target()).llvm;
                let when_false = state.block(false_destination.target()).llvm;
                expect_llvm_builder_result(
                    "conditional branch terminator",
                    self.builder
                        .build_conditional_branch(condition, when_true, when_false),
                );
                state.record_value_edge(predecessor, true_destination);
                state.record_value_edge(predecessor, false_destination);
            }
            MonomorphicLIRTerminatorKind::SwitchEnum {
                scrutinee,
                case_groups,
            } => {
                let LoweredRuntimeValue::Materialized(scrutinee) = state.value(*scrutinee) else {
                    panic!("a sealed enum switch scrutinee is materialized in LLVM")
                };
                let first_case = case_groups
                    .first()
                    .and_then(|group| group.cases().first())
                    .copied()
                    .expect("a sealed inhabited enum switch has at least one exact case");
                let enumeration = first_case.enumeration();
                assert_eq!(
                    scrutinee.get_type(),
                    self.aggregates.enum_type(enumeration).into(),
                    "a sealed enum switch scrutinee has its cases' exact nominal type"
                );
                let tag_name = format!("lace.enum.tag.{}", logical_block.index());
                let tag = expect_llvm_builder_result(
                    "enum tag extraction",
                    self.builder
                        .build_extract_value(scrutinee.into_struct_value(), 0, &tag_name),
                )
                .into_int_value();
                assert_eq!(
                    tag.get_type(),
                    self.aggregates.enum_tag_type(enumeration),
                    "enum tag extraction preserves the definition's private tag type"
                );

                // LLVM requires a default even though sealed LIR has already
                // proved this logical switch exhaustive. The private block
                // covers only a corrupted or otherwise impossible physical
                // tag. It is not a Lace arm and receives no LIR incoming operands.
                let invalid_name = format!("lace.enum.invalid.{}", logical_block.index());
                let invalid = self
                    .context
                    .append_basic_block(state.llvm_function, &invalid_name);
                let mut physical_cases = Vec::new();
                let mut group_trampolines = Vec::with_capacity(case_groups.len());
                for (group_ordinal, group) in case_groups.iter().enumerate() {
                    let group_name = format!(
                        "lace.enum.group.{}.{}",
                        logical_block.index(),
                        group_ordinal
                    );
                    let trampoline = self
                        .context
                        .append_basic_block(state.llvm_function, &group_name);
                    for case in group.cases() {
                        assert_eq!(
                            case.enumeration(),
                            enumeration,
                            "every sealed physical switch case belongs to one exact enum"
                        );
                        physical_cases.push((self.aggregates.enum_case_tag(*case), trampoline));
                    }
                    group_trampolines.push((
                        group_ordinal,
                        trampoline,
                        group.cases(),
                        group.destination(),
                    ));
                }
                expect_llvm_builder_result(
                    "enum switch terminator",
                    self.builder.build_switch(tag, invalid, &physical_cases),
                );
                for (group_ordinal, trampoline, cases, destination) in group_trampolines {
                    // Several physical tags can select one grouped source arm.
                    // The trampoline turns those parallel switch edges into
                    // the group's one physical predecessor for downstream
                    // phis, matching the one edge represented in sealed LIR.
                    // A payload-producing edge must select one exact case;
                    // sealing has rejected payload origins on a grouped arm.
                    self.builder.position_at_end(trampoline);
                    let incoming = self.lower_enum_switch_edge_incoming(
                        scrutinee,
                        logical_block,
                        group_ordinal,
                        cases,
                        destination,
                    );
                    let target = state.block(destination.target()).llvm;
                    expect_llvm_builder_result(
                        "enum case-group trampoline",
                        self.builder.build_unconditional_branch(target),
                    );
                    state.record_enum_edge(trampoline, destination, incoming);
                }

                self.builder.position_at_end(invalid);
                expect_llvm_builder_result(
                    "invalid enum tag terminator",
                    self.builder.build_unreachable(),
                );
            }
            MonomorphicLIRTerminatorKind::Unreachable { source } => {
                let LoweredRuntimeValue::Materialized(_) = state.value(*source) else {
                    panic!("sealed uninhabited evidence remains materialized at LLVM lowering")
                };
                expect_llvm_builder_result(
                    "unreachable terminator",
                    self.builder.build_unreachable(),
                );
            }
            MonomorphicLIRTerminatorKind::Trap => {
                expect_llvm_builder_result("trap terminator", self.builder.build_unreachable());
            }
        }
    }

    /// Materializes only payload slots requested by one enum-switch edge.
    ///
    /// Existing values remain delayed LIR identities. A payload operand is
    /// legal only for a singleton exact-case group, so its case-local product
    /// can be interpreted without a second tag test. The product is extracted
    /// lazily and at most once even when the arm binds several slots. A direct
    /// Unit binding remains an edge-produced logical value but never causes
    /// product or slot extraction.
    fn lower_enum_switch_edge_incoming(
        &self,
        scrutinee: BasicValueEnum<'ctx>,
        logical_block: MonomorphicLIRBlockID,
        group_ordinal: usize,
        cases: &[MonomorphicLIREnumCaseID],
        destination: &MonomorphicLIRBranchDestination,
    ) -> Vec<PendingControlFlowOperand<'ctx>> {
        let mut case_product = None;
        destination
            .incoming()
            .iter()
            .map(|operand| match operand {
                MonomorphicLIRIncomingOperand::Value(value) => {
                    PendingControlFlowOperand::Existing(*value)
                }
                MonomorphicLIRIncomingOperand::Payload(slot) => {
                    let [case] = cases else {
                        panic!("a sealed payload-producing enum edge selects one exact case")
                    };
                    assert_eq!(
                        slot.case(),
                        *case,
                        "a sealed enum edge extracts a slot from its selected case"
                    );
                    let stored = self.aggregates.stored_enum_payload_slot(*slot);
                    let value = if stored.logical_type() == MonomorphicLIRType::Unit {
                        LoweredRuntimeValue::ErasedUnit
                    } else {
                        let product = *case_product.get_or_insert_with(|| {
                            let layout = self.aggregates.enum_case_payload(*case).expect(
                                "a materialized payload slot belongs to a stored case product",
                            );
                            let product_name = format!(
                                "lace.enum.payload.{}.{}",
                                logical_block.index(),
                                group_ordinal
                            );
                            expect_llvm_builder_result(
                                "enum case-product extraction",
                                self.builder.build_extract_value(
                                    scrutinee.into_struct_value(),
                                    layout.carrier_ordinal(),
                                    &product_name,
                                ),
                            )
                            .into_struct_value()
                        });
                        let value_name = format!(
                            "lace.enum.payload.{}.{}.{}",
                            logical_block.index(),
                            group_ordinal,
                            stored.product_ordinal()
                        );
                        let value = expect_llvm_builder_result(
                            "enum payload-slot extraction",
                            self.builder.build_extract_value(
                                product,
                                stored.product_ordinal(),
                                &value_name,
                            ),
                        );
                        LoweredRuntimeValue::Materialized(value)
                    };
                    PendingControlFlowOperand::EnumPayload { slot: *slot, value }
                }
            })
            .collect()
    }

    /// Supplies each materialized phi after every possible argument exists.
    ///
    /// Pairing happens in the original LIR parameter/operand order. Ordinary
    /// edges resolve existing SSA values here, while enum trampolines retain
    /// their already-extracted edge-local values. Only then does this boundary
    /// erase matched Unit traffic, which prevents Unit in a mixed interface
    /// from shifting later materialized incoming values.
    fn patch_phi_incoming_values(&self, state: &LLVMFunctionLoweringState<'_, 'ctx>) {
        for edge in &state.pending_edges {
            let target = state.block(edge.target);
            assert_eq!(
                target.lir.parameters().len(),
                edge.incoming.len(),
                "sealed monomorphic edges preserve target block arity"
            );

            for (parameter, operand) in target.lir.parameters().iter().zip(&edge.incoming) {
                let parameter_value = state.value(parameter.value());
                let argument_value = match *operand {
                    PendingControlFlowOperand::Existing(argument) => state.value(argument),
                    PendingControlFlowOperand::EnumPayload { slot, value } => {
                        assert_eq!(
                            self.aggregates
                                .stored_enum_payload_slot(slot)
                                .logical_type(),
                            parameter.type_(),
                            "an edge-produced payload retains its exact semantic slot type"
                        );
                        value
                    }
                };
                match (parameter.type_(), parameter_value, argument_value) {
                    (
                        MonomorphicLIRType::Unit,
                        LoweredRuntimeValue::ErasedUnit,
                        LoweredRuntimeValue::ErasedUnit,
                    ) => {
                        assert!(
                            !state.phis_by_parameter.contains_key(&parameter.value()),
                            "an erased Unit block parameter must not own an LLVM phi"
                        );
                    }
                    (
                        MonomorphicLIRType::Bool,
                        LoweredRuntimeValue::Materialized(_),
                        LoweredRuntimeValue::Materialized(incoming),
                    )
                    | (
                        MonomorphicLIRType::Byte,
                        LoweredRuntimeValue::Materialized(_),
                        LoweredRuntimeValue::Materialized(incoming),
                    )
                    | (
                        MonomorphicLIRType::String,
                        LoweredRuntimeValue::Materialized(_),
                        LoweredRuntimeValue::Materialized(incoming),
                    )
                    | (
                        MonomorphicLIRType::Int,
                        LoweredRuntimeValue::Materialized(_),
                        LoweredRuntimeValue::Materialized(incoming),
                    )
                    | (
                        MonomorphicLIRType::Int32,
                        LoweredRuntimeValue::Materialized(_),
                        LoweredRuntimeValue::Materialized(incoming),
                    )
                    | (
                        MonomorphicLIRType::TargetInteger(_),
                        LoweredRuntimeValue::Materialized(_),
                        LoweredRuntimeValue::Materialized(incoming),
                    )
                    | (
                        MonomorphicLIRType::TargetPointer(_),
                        LoweredRuntimeValue::Materialized(_),
                        LoweredRuntimeValue::Materialized(incoming),
                    )
                    | (
                        MonomorphicLIRType::Tuple(_),
                        LoweredRuntimeValue::Materialized(_),
                        LoweredRuntimeValue::Materialized(incoming),
                    )
                    | (
                        MonomorphicLIRType::Array(_),
                        LoweredRuntimeValue::Materialized(_),
                        LoweredRuntimeValue::Materialized(incoming),
                    )
                    | (
                        MonomorphicLIRType::Enum(_),
                        LoweredRuntimeValue::Materialized(_),
                        LoweredRuntimeValue::Materialized(incoming),
                    )
                    | (
                        MonomorphicLIRType::Struct(_),
                        LoweredRuntimeValue::Materialized(_),
                        LoweredRuntimeValue::Materialized(incoming),
                    ) => {
                        let phi = *state
                            .phis_by_parameter
                            .get(&parameter.value())
                            .expect("every materialized block parameter owns an LLVM phi");
                        phi.add_incoming(&[(&incoming, edge.predecessor)]);
                    }
                    _ => panic!(
                        "sealed edge typing and LLVM Unit erasure must classify both sides alike"
                    ),
                }
            }
        }
    }
}

/// Returns the successor at one ordered position in a terminator.
///
/// The helper exposes true before false for a conditional and never consults
/// block presentation. Returning `None` marks the end of that terminator's
/// successor sequence for the iterative depth-first traversal.
fn terminator_successor_at(
    terminator: &MonomorphicLIRTerminatorKind,
    position: usize,
) -> Option<MonomorphicLIRBlockID> {
    match (terminator, position) {
        (MonomorphicLIRTerminatorKind::Return(_), _) => None,
        (MonomorphicLIRTerminatorKind::Unreachable { .. }, _) => None,
        (MonomorphicLIRTerminatorKind::Trap, _) => None,
        (MonomorphicLIRTerminatorKind::Branch(destination), 0) => Some(destination.target()),
        (MonomorphicLIRTerminatorKind::Branch(_), _) => None,
        (
            MonomorphicLIRTerminatorKind::ConditionalBranch {
                true_destination, ..
            },
            0,
        ) => Some(true_destination.target()),
        (
            MonomorphicLIRTerminatorKind::ConditionalBranch {
                false_destination, ..
            },
            1,
        ) => Some(false_destination.target()),
        (MonomorphicLIRTerminatorKind::ConditionalBranch { .. }, _) => None,
        (MonomorphicLIRTerminatorKind::SwitchEnum { case_groups, .. }, position) => case_groups
            .get(position)
            .map(|group| group.destination().target()),
    }
}

fn expect_llvm_builder_result<T, E>(construct: &'static str, result: Result<T, E>) -> T
where
    E: fmt::Debug,
{
    result.unwrap_or_else(|error| {
        panic!("internal compiler error: LLVM builder rejected {construct}: {error:?}")
    })
}
