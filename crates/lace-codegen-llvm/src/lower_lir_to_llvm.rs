//! Translation from sealed monomorphic LIR into LLVM IR.
//!
//! Every callable and SSA value arrives with an owner-qualified identity. The
//! lowerer preserves those identities in two deliberately separate tables: a
//! program-wide function table supports calls regardless of declaration order,
//! while a fresh value table for each function prevents operands from leaking
//! across function boundaries.

use std::collections::HashMap;
use std::fmt;

use inkwell::builder::Builder;
use inkwell::context::Context;
use inkwell::module::Module;
use inkwell::types::{BasicMetadataTypeEnum, FunctionType};
use inkwell::values::{BasicMetadataValueEnum, BasicValue, BasicValueEnum, FunctionValue};
use lace_ir::{
    MonomorphicLIRBlock, MonomorphicLIRCallable, MonomorphicLIRFunction, MonomorphicLIRFunctionID,
    MonomorphicLIRInstruction, MonomorphicLIRInstructionKind, MonomorphicLIRKernelIntrinsic,
    MonomorphicLIRProgram, MonomorphicLIRTerminator, MonomorphicLIRTerminatorKind,
    MonomorphicLIRType, MonomorphicLIRValueID,
};

/// Emits an LLVM module from a program whose generic state has already been sealed away.
pub(super) fn lower_lir_to_llvm<'ctx>(
    context: &'ctx Context,
    program: &MonomorphicLIRProgram,
) -> Module<'ctx> {
    let llvm_module = context.create_module("lace");
    let builder = context.create_builder();
    let mut lowerer = LLVMModuleLowerer::new(context, &llvm_module, &builder);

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
    functions: HashMap<MonomorphicLIRFunctionID, FunctionValue<'ctx>>,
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

    fn llvm_function_type(&self, function: &MonomorphicLIRFunction) -> FunctionType<'ctx> {
        let parameter_types = function
            .parameters()
            .iter()
            .map(|parameter| self.llvm_parameter_type(parameter.type_()))
            .collect::<Vec<BasicMetadataTypeEnum<'ctx>>>();

        match function.return_type() {
            MonomorphicLIRType::Int32 => self.context.i32_type().fn_type(&parameter_types, false),
        }
    }

    fn llvm_parameter_type(&self, type_: MonomorphicLIRType) -> BasicMetadataTypeEnum<'ctx> {
        match type_ {
            MonomorphicLIRType::Int32 => self.context.i32_type().into(),
        }
    }

    fn seed_parameters(
        &self,
        function: &MonomorphicLIRFunction,
        llvm_function: FunctionValue<'ctx>,
        values: &mut HashMap<MonomorphicLIRValueID, BasicValueEnum<'ctx>>,
    ) {
        assert_eq!(
            llvm_function.count_params() as usize,
            function.parameters().len(),
            "a predeclared LLVM signature preserves every monomorphic parameter"
        );
        for (llvm_parameter, parameter) in llvm_function.get_param_iter().zip(function.parameters())
        {
            llvm_parameter.set_name(parameter.name());
            assert!(
                values.insert(parameter.value(), llvm_parameter).is_none(),
                "sealed monomorphic parameters define distinct SSA values"
            );
        }
    }

    fn lower_block(
        &self,
        llvm_function: FunctionValue<'ctx>,
        block: &MonomorphicLIRBlock,
        values: &mut HashMap<MonomorphicLIRValueID, BasicValueEnum<'ctx>>,
    ) {
        let llvm_block = self.context.append_basic_block(llvm_function, block.name());
        self.builder.position_at_end(llvm_block);

        for instruction in block.instructions() {
            let value = self.lower_instruction(instruction, values);
            assert!(
                values.insert(instruction.result(), value).is_none(),
                "sealed monomorphic instructions define distinct SSA values"
            );
        }
        self.lower_terminator(block.terminator(), values);
    }

    fn lower_instruction(
        &self,
        instruction: &MonomorphicLIRInstruction,
        values: &HashMap<MonomorphicLIRValueID, BasicValueEnum<'ctx>>,
    ) -> BasicValueEnum<'ctx> {
        match instruction.kind() {
            MonomorphicLIRInstructionKind::IntegerConstant(value) => {
                // Inkwell accepts raw bits plus a signed interpretation flag.
                // Casting through `u64` preserves the two's-complement pattern.
                self.context
                    .i32_type()
                    .const_int(*value as u64, true)
                    .as_basic_value_enum()
            }
            MonomorphicLIRInstructionKind::Call {
                callable,
                arguments,
            } => {
                let llvm_arguments = arguments
                    .iter()
                    .map(|argument| {
                        let value = *values
                            .get(argument)
                            .expect("a monomorphic call operand is already defined");
                        BasicMetadataValueEnum::from(value)
                    })
                    .collect::<Vec<_>>();
                let target = match callable {
                    MonomorphicLIRCallable::Function(target) => *self
                        .functions
                        .get(target)
                        .expect("a monomorphic call target was predeclared"),
                    MonomorphicLIRCallable::KernelIntrinsic(
                        MonomorphicLIRKernelIntrinsic::WidenInt32ToInt,
                    ) => unreachable!(
                        "sealed Int32-only monomorphic LIR cannot contain an Int-producing call"
                    ),
                };
                assert_eq!(
                    target.count_params() as usize,
                    llvm_arguments.len(),
                    "a monomorphic call preserves the exact target arity"
                );
                let result_name = format!("lace.value.{}", instruction.result().index());
                expect_llvm_builder_result(
                    "direct call",
                    self.builder
                        .build_call(target, &llvm_arguments, &result_name),
                )
                .try_as_basic_value()
                .expect_basic("monomorphic LIR calls return runtime values")
            }
        }
    }

    fn lower_terminator(
        &self,
        terminator: &MonomorphicLIRTerminator,
        values: &HashMap<MonomorphicLIRValueID, BasicValueEnum<'ctx>>,
    ) {
        match terminator.kind() {
            MonomorphicLIRTerminatorKind::Return(value) => {
                let value = values
                    .get(value)
                    .expect("a monomorphic return operand is already defined");
                expect_llvm_builder_result(
                    "return terminator",
                    self.builder.build_return(Some(value)),
                );
            }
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
