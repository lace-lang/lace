//! Lowering of the explicitly prepared ordinary subset into LLVM IR.
//!
//! [`crate::ordinary_subset`] has already rejected every generic or otherwise
//! unsupported operation before this module creates an LLVM module. The closed
//! input types below are therefore an architectural guarantee: emission cannot
//! silently reinterpret symbolic generic LIR as concrete code.

use std::collections::HashMap;
use std::fmt;

use inkwell::builder::Builder;
use inkwell::context::Context;
use inkwell::module::Module;
use inkwell::types::{BasicMetadataTypeEnum, FunctionType};
use inkwell::values::{BasicValue, BasicValueEnum, FunctionValue};
use lace_ir::GenericLIRValueID;

use crate::ordinary_subset::{
    LLVMReadyBlock, LLVMReadyFunction, LLVMReadyInstruction, LLVMReadyProgram, LLVMReadyTerminator,
    LLVMReadyType,
};

/// Emits an LLVM module from input already proven free of generic constructs.
pub(super) fn lower_lir_to_llvm<'ctx>(
    context: &'ctx Context,
    program: &LLVMReadyProgram,
) -> Module<'ctx> {
    let llvm_module = context.create_module("lace");
    let builder = context.create_builder();
    let mut lowerer = LLVMReadyLowerer::new(context, &llvm_module, &builder);

    for function in &program.functions {
        lowerer.lower_function(function);
    }

    llvm_module
}

struct LLVMReadyLowerer<'ctx, 'request> {
    context: &'ctx Context,
    module: &'request Module<'ctx>,
    builder: &'request Builder<'ctx>,
}

impl<'ctx, 'request> LLVMReadyLowerer<'ctx, 'request> {
    fn new(
        context: &'ctx Context,
        module: &'request Module<'ctx>,
        builder: &'request Builder<'ctx>,
    ) -> Self {
        Self {
            context,
            module,
            builder,
        }
    }

    fn lower_function(&mut self, function: &LLVMReadyFunction) {
        assert!(
            self.module.get_function(&function.linkage_name).is_none(),
            "ordinary-subset preparation rejects duplicate LLVM linkage names"
        );
        let function_type = self.llvm_function_type(function);
        let function_value = self
            .module
            .add_function(&function.linkage_name, function_type, None);

        for (parameter_value, parameter) in
            function_value.get_param_iter().zip(&function.parameters)
        {
            parameter_value.set_name(&parameter.name);
        }

        self.lower_block(function_value, &function.block);
    }

    fn llvm_function_type(&self, function: &LLVMReadyFunction) -> FunctionType<'ctx> {
        let parameter_types = function
            .parameters
            .iter()
            .map(|parameter| self.llvm_parameter_type(parameter.type_))
            .collect::<Vec<BasicMetadataTypeEnum<'ctx>>>();

        match function.return_type {
            LLVMReadyType::Int32 => self.context.i32_type().fn_type(&parameter_types, false),
        }
    }

    fn llvm_parameter_type(&self, type_: LLVMReadyType) -> BasicMetadataTypeEnum<'ctx> {
        match type_ {
            LLVMReadyType::Int32 => self.context.i32_type().into(),
        }
    }

    fn lower_block(&mut self, function: FunctionValue<'ctx>, block: &LLVMReadyBlock) {
        let llvm_block = self.context.append_basic_block(function, &block.name);
        let mut values = HashMap::new();
        self.builder.position_at_end(llvm_block);

        for instruction in &block.instructions {
            self.lower_instruction(instruction, &mut values);
        }
        self.lower_terminator(&block.terminator, &values);
    }

    fn lower_instruction(
        &mut self,
        instruction: &LLVMReadyInstruction,
        values: &mut HashMap<GenericLIRValueID, BasicValueEnum<'ctx>>,
    ) {
        match instruction {
            LLVMReadyInstruction::IntegerConstant {
                result,
                value,
                type_: LLVMReadyType::Int32,
            } => {
                // Inkwell accepts raw bits plus a signed interpretation flag.
                // Casting through `u64` preserves the two's-complement pattern.
                let llvm_value = self
                    .context
                    .i32_type()
                    .const_int(*value as u64, true)
                    .as_basic_value_enum();
                values.insert(*result, llvm_value);
            }
        }
    }

    fn lower_terminator(
        &mut self,
        terminator: &LLVMReadyTerminator,
        values: &HashMap<GenericLIRValueID, BasicValueEnum<'ctx>>,
    ) {
        match terminator {
            LLVMReadyTerminator::Return(value) => {
                let value = values
                    .get(value)
                    .expect("ordinary-subset preparation resolves returned values");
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
