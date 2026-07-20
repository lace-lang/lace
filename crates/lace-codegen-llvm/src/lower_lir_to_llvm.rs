//! Translation from sealed monomorphic LIR into LLVM IR.
//!
//! Every callable and SSA value arrives structurally sealed: its owner and
//! concrete runtime type have already been established. The lowerer preserves
//! those owner-qualified identities in two deliberately separate tables: a
//! program-wide function table supports calls regardless of declaration order,
//! while a fresh value table for each function prevents operands from leaking
//! across function boundaries.
//!
//! Lace Unit remains a real singleton value through monomorphic LIR, but it
//! carries no runtime information. This boundary therefore erases Unit values:
//! Unit-returning functions use LLVM `void`, Unit parameters and arguments are
//! omitted, and Unit constants and call results occupy the value ledger without
//! producing LLVM SSA values. That value-level convention does not decide how
//! future addressable Unit storage or pointers to Unit are represented.
//!
//! Bool carries one bit of runtime information and maps to LLVM `i1` throughout
//! this generated module. That backend representation is not a promise about a
//! stable Lace ABI, C `_Bool`, argument extension attributes, or storage layout.

use std::collections::HashMap;
use std::fmt;

use inkwell::builder::Builder;
use inkwell::context::Context;
use inkwell::module::Module;
use inkwell::types::{BasicMetadataTypeEnum, BasicType, BasicTypeEnum, FunctionType};
use inkwell::values::{BasicMetadataValueEnum, BasicValue, BasicValueEnum, FunctionValue};
use lace_ir::{
    MonomorphicLIRBlock, MonomorphicLIRCallable, MonomorphicLIRFunction, MonomorphicLIRFunctionID,
    MonomorphicLIRInstruction, MonomorphicLIRInstructionKind, MonomorphicLIRKernelIntrinsic,
    MonomorphicLIRProgram, MonomorphicLIRTerminator, MonomorphicLIRTerminatorKind,
    MonomorphicLIRType, MonomorphicLIRValueID,
};

/// Emits an LLVM module from one structurally valid sealed program.
pub(super) fn lower_lir_to_llvm<'ctx>(
    context: &'ctx Context,
    program: &MonomorphicLIRProgram,
) -> Module<'ctx> {
    assert_program_fits_straight_line_backend_boundary(program);
    let llvm_module = context.create_module("lace");
    let builder = context.create_builder();
    let mut lowerer = LLVMModuleLowerer::new(context, &llvm_module, &builder);

    lowerer.predeclare_functions(program);
    lowerer.lower_function_bodies(program);

    llvm_module
}

/// Rejects CFGs before creating any partial LLVM representation.
///
/// Monomorphic LIR already publishes arbitrary validated graphs. LLVM lowering
/// still needs its next increment to precreate blocks, materialize block
/// parameters as phi nodes, and patch edge arguments without relying on
/// presentation order. Until that complete translation exists, admitting only
/// the historical one-block subset is safer than emitting part of a graph and
/// failing at an individual branch.
fn assert_program_fits_straight_line_backend_boundary(program: &MonomorphicLIRProgram) {
    for function in program.functions() {
        let [block] = function.blocks() else {
            panic!("LLVM lowering currently requires one monomorphic LIR block per function")
        };
        assert_eq!(
            function.entry_block_id(),
            block.id(),
            "LLVM lowering currently requires the sole monomorphic block to be the entry"
        );
        assert!(
            block.parameters().is_empty(),
            "LLVM lowering currently requires no monomorphic block parameters"
        );
        assert!(
            matches!(
                block.terminator().kind(),
                MonomorphicLIRTerminatorKind::Return(_)
            ),
            "LLVM lowering currently requires a return-only monomorphic terminator"
        );
    }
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
    functions: HashMap<MonomorphicLIRFunctionID, FunctionValue<'ctx>>,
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
    /// Returns the LLVM operand for a call, omitting erased Unit arguments.
    fn as_call_argument(self) -> Option<BasicMetadataValueEnum<'ctx>> {
        match self {
            Self::Materialized(value) => Some(value.into()),
            Self::ErasedUnit => None,
        }
    }
}

impl<'ctx, 'request> LLVMModuleLowerer<'ctx, 'request> {
    fn new(
        context: &'ctx Context,
        module: &'request Module<'ctx>,
        builder: &'request Builder<'ctx>,
    ) -> Self {
        Self {
            context,
            module,
            builder,
            functions: HashMap::new(),
        }
    }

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

    fn lower_function_bodies(&self, program: &MonomorphicLIRProgram) {
        for function in program.functions() {
            let llvm_function = *self
                .functions
                .get(&function.id())
                .expect("every monomorphic function was predeclared");
            let mut values = HashMap::new();
            self.seed_parameters(function, llvm_function, &mut values);

            for block in function.blocks() {
                self.lower_block(llvm_function, block, &mut values);
            }
        }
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
            MonomorphicLIRType::Int32 => Some(self.context.i32_type().into()),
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
        values: &mut HashMap<MonomorphicLIRValueID, LoweredRuntimeValue<'ctx>>,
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
            let lowered = match parameter.type_() {
                MonomorphicLIRType::Unit => LoweredRuntimeValue::ErasedUnit,
                MonomorphicLIRType::Bool | MonomorphicLIRType::Int32 => {
                    let llvm_parameter = llvm_parameters
                        .next()
                        .expect("every materialized parameter was predeclared");
                    llvm_parameter.set_name(parameter.name());
                    LoweredRuntimeValue::Materialized(llvm_parameter)
                }
            };
            assert!(
                values.insert(parameter.value(), lowered).is_none(),
                "sealed monomorphic parameters define distinct LIR SSA values"
            );
        }
        assert!(
            llvm_parameters.next().is_none(),
            "every predeclared LLVM parameter corresponds to one materialized LIR parameter"
        );
    }

    fn lower_block(
        &self,
        llvm_function: FunctionValue<'ctx>,
        block: &MonomorphicLIRBlock,
        values: &mut HashMap<MonomorphicLIRValueID, LoweredRuntimeValue<'ctx>>,
    ) {
        let llvm_block = self
            .context
            .append_basic_block(llvm_function, block.display_name().unwrap_or("block"));
        self.builder.position_at_end(llvm_block);

        for instruction in block.instructions() {
            let value = self.lower_instruction(instruction, values);
            assert!(
                values.insert(instruction.result(), value).is_none(),
                "sealed monomorphic instructions define distinct LIR SSA values"
            );
        }
        self.lower_terminator(block.terminator(), values);
    }

    fn lower_instruction(
        &self,
        instruction: &MonomorphicLIRInstruction,
        values: &HashMap<MonomorphicLIRValueID, LoweredRuntimeValue<'ctx>>,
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
                // Inkwell accepts raw bits plus a signed interpretation flag.
                // Casting through `u64` preserves the two's-complement pattern.
                LoweredRuntimeValue::Materialized(
                    self.context
                        .i32_type()
                        .const_int(*value as u64, true)
                        .as_basic_value_enum(),
                )
            }
            MonomorphicLIRInstructionKind::Call {
                callable,
                arguments,
            } => {
                // Validation already proved argument/parameter agreement. The
                // value ledger now applies the same Unit erasure used when the
                // target signature was declared.
                let llvm_arguments = arguments
                    .iter()
                    .filter_map(|argument| {
                        values
                            .get(argument)
                            .copied()
                            .expect("a monomorphic call operand is already defined")
                            .as_call_argument()
                    })
                    .collect::<Vec<_>>();
                let target = match callable {
                    MonomorphicLIRCallable::Function(target) => *self
                        .functions
                        .get(target)
                        .expect("a monomorphic call target was predeclared"),
                    MonomorphicLIRCallable::KernelIntrinsic(
                        MonomorphicLIRKernelIntrinsic::WidenInt32ToInt,
                    ) => {
                        unreachable!("sealed monomorphic LIR cannot contain an Int-producing call")
                    }
                };
                assert_eq!(
                    target.count_params() as usize,
                    llvm_arguments.len(),
                    "a monomorphic call preserves the target's materialized arity"
                );
                // LLVM void calls cannot define named SSA results. Passing an
                // empty name prevents the builder from suggesting otherwise;
                // the erased result still enters the LIR value ledger below.
                let result_name = match instruction.result_type() {
                    MonomorphicLIRType::Unit => String::new(),
                    MonomorphicLIRType::Bool | MonomorphicLIRType::Int32 => {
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
                    MonomorphicLIRType::Bool | MonomorphicLIRType::Int32 => {
                        LoweredRuntimeValue::Materialized(
                            call.try_as_basic_value()
                                .expect_basic("a materialized LIR call returns an LLVM value"),
                        )
                    }
                }
            }
        }
    }

    fn lower_terminator(
        &self,
        terminator: &MonomorphicLIRTerminator,
        values: &HashMap<MonomorphicLIRValueID, LoweredRuntimeValue<'ctx>>,
    ) {
        match terminator.kind() {
            MonomorphicLIRTerminatorKind::Return(value) => {
                let value = *values
                    .get(value)
                    .expect("a monomorphic return operand is already defined");
                let llvm_return = match value {
                    LoweredRuntimeValue::Materialized(value) => {
                        self.builder.build_return(Some(&value))
                    }
                    LoweredRuntimeValue::ErasedUnit => self.builder.build_return(None),
                };
                expect_llvm_builder_result("return terminator", llvm_return);
            }
            MonomorphicLIRTerminatorKind::Branch(_)
            | MonomorphicLIRTerminatorKind::ConditionalBranch { .. } => unreachable!(
                "the whole-program LLVM boundary rejects CFG edges before module construction"
            ),
        }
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
