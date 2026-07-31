//! Canonical LLVM declarations and calls for sealed foreign functions.
//!
//! Monomorphic LIR deliberately retains two kinds of foreign identity. A
//! symbol contract describes the single native entity that LLVM must declare,
//! while each logical foreign function preserves its own Lace parameter labels,
//! Unit positions, effects, and call identity. This module mirrors that split:
//! it declares each exact symbol once, then indexes a lightweight call adapter
//! for every logical callable that refers to the declaration.
//!
//! ABI lowering consumes only contracts retained by the sealed program. The
//! canonical compatibility signature forms the LLVM declaration; the logical
//! callable's ordinal-bearing lowering signature selects operands after Lace
//! has evaluated every argument in source order. Direct Unit parameters are
//! therefore absent from the native call without making a Unit-producing
//! argument expression disappear, and a native `void` result re-enters the
//! enclosing LIR value ledger as its erased logical Unit value.

use std::collections::HashMap;

use inkwell::builder::Builder;
use inkwell::context::Context;
use inkwell::module::Linkage;
use inkwell::module::Module;
use inkwell::types::{BasicMetadataTypeEnum, BasicType, BasicTypeEnum, FunctionType};
use inkwell::values::{BasicMetadataValueEnum, BasicValue, FunctionValue, IntValue, PointerValue};
use lace_ir::{
    LIRForeignABIParameterProjection, LIRForeignABIResult, MonomorphicLIRForeignFunctionID,
    MonomorphicLIRInstruction, MonomorphicLIRProgram, MonomorphicLIRType, MonomorphicLIRValueID,
};

use super::{expect_llvm_builder_result, LoweredRuntimeValue};
use crate::backend_target::{LLVMBackendTarget, LLVMForeignCallingConvention};

/// All foreign-call adapters for one sealed monomorphic program.
pub(super) struct LLVMForeignFunctions<'ctx> {
    callables: HashMap<MonomorphicLIRForeignFunctionID, LLVMForeignCallable<'ctx>>,
}

/// The physical declaration and ABI projection for one logical callable.
///
/// Several records may intentionally carry the same `declaration`: equality
/// of their canonical symbol contracts authorizes physical sharing, while the
/// map key and ordinal list preserve their distinct Lace identities.
#[derive(Clone)]
struct LLVMForeignCallable<'ctx> {
    declaration: FunctionValue<'ctx>,
    logical_parameter_count: usize,
    logical_result_type: MonomorphicLIRType,
    parameters: Box<[LLVMForeignParameter<'ctx>]>,
    result: LLVMForeignResult<'ctx>,
    calling_convention: LLVMForeignCallingConvention,
}

/// One materialized operand selected from a complete logical argument list.
#[derive(Clone, Copy)]
struct LLVMForeignParameter<'ctx> {
    logical_ordinal: usize,
    projection: LIRForeignABIParameterProjection,
    llvm_type: BasicTypeEnum<'ctx>,
}

/// One complete logical operand prepared before physical ABI projection.
///
/// Region operands deliberately carry only call-scoped backend values. Their
/// source descriptor, bounds evidence, and any Array writeback destination remain in
/// monomorphic LIR and are handled by the owning instruction lowerer.
#[derive(Clone, Copy)]
pub(super) enum LLVMForeignCallArgument<'ctx> {
    Value(LoweredRuntimeValue<'ctx>),
    ByteRegion {
        address: PointerValue<'ctx>,
        count: IntValue<'ctx>,
    },
}

/// The physical result shape of one logical foreign callable.
#[derive(Clone, Copy)]
enum LLVMForeignResult<'ctx> {
    /// Direct logical Unit lowers to native `void`.
    Void,
    /// A direct materialized result produces one value of the retained ABI type.
    Direct(BasicTypeEnum<'ctx>),
}

impl<'ctx> LLVMForeignFunctions<'ctx> {
    /// Predeclares exact native symbols, then binds every logical callable.
    ///
    /// Symbol and callable inventories both retain deterministic
    /// first-reachability order. Hash maps serve only exact-ID lookup and never
    /// determine LLVM presentation order.
    pub(super) fn lower(
        context: &'ctx Context,
        module: &Module<'ctx>,
        program: &MonomorphicLIRProgram,
        backend_target: &LLVMBackendTarget<'ctx>,
    ) -> Self {
        let mut declarations =
            HashMap::with_capacity(program.reachable_foreign_symbol_contracts().len());
        for contract in program.reachable_foreign_symbol_contracts() {
            assert_eq!(
                contract.target_description(),
                backend_target.description(),
                "a sealed foreign symbol contract uses the backend request's sole target",
            );
            assert!(
                module.get_function(contract.symbol().as_str()).is_none(),
                "a canonical foreign symbol is declared exactly once in LLVM",
            );

            let calling_convention =
                backend_target.foreign_calling_convention(contract.calling_convention());
            let declaration = module.add_function(
                contract.symbol().as_str(),
                llvm_foreign_function_type(
                    context,
                    backend_target,
                    contract.compatibility_signature(),
                ),
                Some(Linkage::External),
            );
            assert_eq!(
                declaration.get_name().to_bytes(),
                contract.symbol().as_bytes(),
                "LLVM preserves exact checked foreign symbol bytes",
            );
            calling_convention.apply_to_declaration(declaration);
            assert!(
                declarations
                    .insert(contract.id(), (declaration, calling_convention))
                    .is_none(),
                "sealed foreign symbol contracts have unique identities",
            );
        }
        assert_eq!(
            declarations.len(),
            program.reachable_foreign_symbol_contracts().len(),
            "every reachable foreign symbol contract has one LLVM declaration",
        );

        let mut callables = HashMap::with_capacity(program.foreign_functions().len());
        for foreign in program.foreign_functions() {
            let (declaration, calling_convention) = declarations
                .get(&foreign.linkage().symbol_contract())
                .copied()
                .expect("every sealed foreign callable names its canonical LLVM declaration");
            let lowering = foreign.abi_lowering_signature();
            let materialized_parameter_types = lowering
                .parameters()
                .iter()
                .map(|slot| slot.abi_type())
                .collect::<Vec<_>>();
            let contract = program
                .foreign_symbol_contract(foreign.linkage().symbol_contract())
                .expect("every sealed foreign callable resolves its symbol contract");
            assert_eq!(
                materialized_parameter_types,
                contract.compatibility_signature().parameter_types(),
                "a logical foreign callable's ABI slots match its canonical declaration",
            );
            assert_eq!(
                lowering.result(),
                contract.compatibility_signature().result(),
                "a logical foreign callable's ABI result matches its canonical declaration",
            );
            let parameters = lowering
                .parameters()
                .iter()
                .map(|slot| LLVMForeignParameter {
                    logical_ordinal: slot.logical_parameter_ordinal(),
                    projection: slot.projection(),
                    llvm_type: backend_target.foreign_abi_value_type(slot.abi_type()),
                })
                .collect::<Box<[_]>>();
            let result = match lowering.result() {
                LIRForeignABIResult::Void => LLVMForeignResult::Void,
                LIRForeignABIResult::Direct(type_) => {
                    LLVMForeignResult::Direct(backend_target.foreign_abi_value_type(type_))
                }
            };

            assert!(
                callables
                    .insert(
                        foreign.id(),
                        LLVMForeignCallable {
                            declaration,
                            logical_parameter_count: foreign.signature().parameters().len(),
                            logical_result_type: foreign.signature().result_type(),
                            parameters,
                            result,
                            calling_convention,
                        },
                    )
                    .is_none(),
                "sealed foreign functions have unique logical identities",
            );
        }
        assert_eq!(
            callables.len(),
            program.foreign_functions().len(),
            "every reachable logical foreign function has one LLVM call adapter",
        );

        Self { callables }
    }

    /// Emits one call after projecting its materialized ABI arguments.
    pub(super) fn lower_call(
        &self,
        builder: &Builder<'ctx>,
        instruction: &MonomorphicLIRInstruction,
        callable: MonomorphicLIRForeignFunctionID,
        arguments: &[MonomorphicLIRValueID],
        values_by_id: &HashMap<MonomorphicLIRValueID, LoweredRuntimeValue<'ctx>>,
    ) -> LoweredRuntimeValue<'ctx> {
        let callable = self
            .callables
            .get(&callable)
            .expect("a sealed foreign call resolves its logical callable identity");
        assert_eq!(
            arguments.len(),
            callable.logical_parameter_count,
            "a sealed foreign call supplies every logical argument, including Unit",
        );
        assert_eq!(
            instruction.result_type(),
            callable.logical_result_type,
            "a sealed foreign call preserves its logical callable result type",
        );

        // Resolve the complete logical sequence first. Even erased arguments
        // must have definitions: their producing calls or computations were
        // emitted in ordinary LIR instruction order before this projection.
        let logical_arguments = arguments
            .iter()
            .map(|argument| {
                LLVMForeignCallArgument::Value(
                    values_by_id
                        .get(argument)
                        .copied()
                        .expect("a sealed foreign-call operand is already defined"),
                )
            })
            .collect::<Vec<_>>();
        self.lower_prepared_call(
            builder,
            instruction.result(),
            instruction.result_type(),
            callable,
            &logical_arguments,
        )
    }

    /// Emits a region-bearing call after its owner has prepared call storage.
    pub(super) fn lower_region_call(
        &self,
        builder: &Builder<'ctx>,
        result: MonomorphicLIRValueID,
        callable: MonomorphicLIRForeignFunctionID,
        arguments: &[LLVMForeignCallArgument<'ctx>],
    ) -> LoweredRuntimeValue<'ctx> {
        let callable = self
            .callables
            .get(&callable)
            .expect("a sealed foreign call resolves its logical callable identity");
        self.lower_prepared_call(
            builder,
            result,
            callable.logical_result_type,
            callable,
            arguments,
        )
    }

    /// Projects one complete logical sequence into the canonical native ABI.
    fn lower_prepared_call(
        &self,
        builder: &Builder<'ctx>,
        result: MonomorphicLIRValueID,
        logical_result_type: MonomorphicLIRType,
        callable: &LLVMForeignCallable<'ctx>,
        arguments: &[LLVMForeignCallArgument<'ctx>],
    ) -> LoweredRuntimeValue<'ctx> {
        assert_eq!(
            arguments.len(),
            callable.logical_parameter_count,
            "a sealed foreign call supplies every logical argument",
        );
        assert_eq!(
            logical_result_type, callable.logical_result_type,
            "a prepared foreign call preserves its logical result type",
        );

        let mut llvm_arguments = Vec::with_capacity(callable.parameters.len());
        let mut parameters = callable.parameters.iter().peekable();
        for (logical_ordinal, argument) in arguments.iter().copied().enumerate() {
            let mut projected = 0_usize;
            while let Some(parameter) =
                parameters.next_if(|parameter| parameter.logical_ordinal == logical_ordinal)
            {
                let value = match (parameter.projection, argument) {
                    (
                        LIRForeignABIParameterProjection::Direct,
                        LLVMForeignCallArgument::Value(LoweredRuntimeValue::Materialized(value)),
                    ) => value,
                    (
                        LIRForeignABIParameterProjection::ByteRegionAddress,
                        LLVMForeignCallArgument::ByteRegion { address, .. },
                    ) => address.as_basic_value_enum(),
                    (
                        LIRForeignABIParameterProjection::ByteRegionCount,
                        LLVMForeignCallArgument::ByteRegion { count, .. },
                    ) => count.as_basic_value_enum(),
                    _ => panic!("a sealed foreign ABI projection matches its logical operand"),
                };
                assert_eq!(
                    value.get_type(),
                    parameter.llvm_type,
                    "a projected foreign argument has its retained ABI type",
                );
                llvm_arguments.push(BasicMetadataValueEnum::from(value));
                projected += 1;
            }
            match argument {
                LLVMForeignCallArgument::Value(LoweredRuntimeValue::ErasedUnit) => assert_eq!(
                    projected, 0,
                    "only erased Unit contributes no direct foreign ABI slot",
                ),
                LLVMForeignCallArgument::Value(LoweredRuntimeValue::Materialized(_)) => assert_eq!(
                    projected, 1,
                    "one materialized ordinary argument contributes one direct ABI slot",
                ),
                LLVMForeignCallArgument::ByteRegion { .. } => assert_eq!(
                    projected, 2,
                    "one byte region contributes address and count ABI slots",
                ),
            }
        }
        assert!(
            parameters.next().is_none(),
            "every sealed foreign ABI slot maps to one logical argument ordinal",
        );
        assert_eq!(
            callable.declaration.count_params() as usize,
            llvm_arguments.len(),
            "a foreign call supplies the canonical declaration's exact ABI arity",
        );

        let result_name = match callable.result {
            LLVMForeignResult::Void => String::new(),
            LLVMForeignResult::Direct(_) => format!("lace.foreign.result.{}", result.index()),
        };
        let call = expect_llvm_builder_result(
            "foreign call",
            builder.build_call(callable.declaration, &llvm_arguments, &result_name),
        );
        callable.calling_convention.apply_to_call(call);

        match callable.result {
            LLVMForeignResult::Void => {
                assert_eq!(
                    logical_result_type,
                    MonomorphicLIRType::Unit,
                    "a sealed void ABI result restores logical Unit",
                );
                assert!(
                    call.try_as_basic_value().is_instruction(),
                    "a void foreign call produces no LLVM SSA value",
                );
                LoweredRuntimeValue::ErasedUnit
            }
            LLVMForeignResult::Direct(expected_type) => {
                assert_ne!(
                    logical_result_type,
                    MonomorphicLIRType::Unit,
                    "a sealed direct ABI result has a materialized logical carrier",
                );
                let value = call
                    .try_as_basic_value()
                    .expect_basic("a direct foreign result produces one LLVM value");
                assert_eq!(
                    value.get_type(),
                    expected_type,
                    "a direct foreign result has its retained ABI type",
                );
                LoweredRuntimeValue::Materialized(value)
            }
        }
    }
}

/// Forms one canonical LLVM function type from retained compatibility evidence.
fn llvm_foreign_function_type<'ctx>(
    context: &'ctx Context,
    backend_target: &LLVMBackendTarget<'ctx>,
    signature: &lace_ir::LIRForeignABICompatibilitySignature,
) -> FunctionType<'ctx> {
    let parameters = signature
        .parameter_types()
        .iter()
        .copied()
        .map(|type_| BasicMetadataTypeEnum::from(backend_target.foreign_abi_value_type(type_)))
        .collect::<Vec<_>>();
    match signature.result() {
        LIRForeignABIResult::Void => context.void_type().fn_type(&parameters, false),
        LIRForeignABIResult::Direct(type_) => backend_target
            .foreign_abi_value_type(type_)
            .fn_type(&parameters, false),
    }
}
