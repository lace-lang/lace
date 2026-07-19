// # Lowering LIR Into LLVM IR
//
// LIR-to-LLVM lowering consumes Lace LIR and builds one LLVM module for one code
// generation request. LIR has already crossed semantic checking and HIR-to-LIR
// lowering, so this module treats malformed LIR as an internal compiler bug.
// Unsupported but structurally valid LIR is reported as an explicit LLVM code
// generation capability error.

// ## Dependencies
//
// Lowering needs LLVM builders and values from Inkwell, a block-local value map
// for the instruction results LLVM can currently materialize, Lace diagnostics
// for unsupported code-generation capabilities, and the LIR program owner that
// gives function and value IDs their meaning.

use std::collections::HashMap;
use std::fmt;

use inkwell::builder::Builder;
use inkwell::context::Context;
use inkwell::module::Module;
use inkwell::types::{BasicMetadataTypeEnum, FunctionType};
use inkwell::values::{BasicValue, BasicValueEnum, FunctionValue};

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_ir::{
    LIRBlock, LIRCallInstruction, LIRFunction, LIRInstruction, LIRIntegerConstantInstruction,
    LIRProgram, LIRTerminator, LIRType, LIRValueID,
};

use crate::LLVMCodeGenerationError;

// ## Lowering Into One LLVM Module
//
// The caller owns the LLVM context for the whole target-artifact request. This
// function creates the LLVM module and builder inside that context, lowers every
// function owned by the input LIR program, and returns the finished module while
// the context is still alive in the caller.

pub(super) fn lower_lir_to_llvm<'ctx>(
    context: &'ctx Context,
    lir_program: &LIRProgram,
) -> Result<Module<'ctx>, LLVMCodeGenerationError> {
    let llvm_module = context.create_module("lace");
    let builder = context.create_builder();
    let mut lowerer = LIRToLLVMLowerer::new(context, &llvm_module, &builder);

    for function in lir_program.functions() {
        lowerer.lower_function(function);
    }

    lowerer.finish()?;

    Ok(llvm_module)
}

// ## LIR-To-LLVM Lowerer
//
// The lowerer owns diagnostics for one code-generation request. It borrows the
// LLVM context, module, and builder that are scoped to the top-level request, so
// no Inkwell lifetime appears in the public API.

struct LIRToLLVMLowerer<'ctx, 'request> {
    context: &'ctx Context,
    module: &'request Module<'ctx>,
    builder: &'request Builder<'ctx>,
    diagnostics: Vec<Diagnostic>,
}

impl<'ctx, 'request> LIRToLLVMLowerer<'ctx, 'request> {
    fn new(
        context: &'ctx Context,
        module: &'request Module<'ctx>,
        builder: &'request Builder<'ctx>,
    ) -> Self {
        Self {
            context,
            module,
            builder,
            diagnostics: Vec::new(),
        }
    }

    // ## Functions
    //
    // LLVM module symbols are flat, and the current code-generation slice lowers
    // only single-block function bodies. Lowering a function therefore rejects
    // unsupported control-flow shape, declares one LLVM function symbol, and
    // lowers the sole block into that function. Unsupported but structurally
    // valid LIR becomes a structured diagnostic rather than an internal error.

    fn lower_function(&mut self, function: &LIRFunction) {
        if function.blocks().len() != 1 {
            self.diagnostics.push(Diagnostic::new(
                Severity::Error,
                "LLVM code generator cannot lower multi-block LIR functions yet",
                Label::new(function.span(), "function needs LLVM control-flow lowering"),
            ));
            return;
        }

        let Some(function_value) = self.declare_function(function) else {
            return;
        };

        self.lower_block(function, function_value, &function.blocks()[0]);
    }

    fn declare_function(&mut self, function: &LIRFunction) -> Option<FunctionValue<'ctx>> {
        // Declaring an LLVM function rejects duplicate module-level symbols,
        // lowers the LIR signature into an LLVM function type, and creates the
        // corresponding LLVM function value.
        //
        if self.module.get_function(function.linkage_name()).is_some() {
            self.diagnostics.push(Diagnostic::new(
                Severity::Error,
                format!(
                    "LLVM code generator cannot create duplicate LLVM symbol `{}`",
                    function.linkage_name()
                ),
                Label::new(
                    function.span(),
                    "another function with this LLVM symbol was already lowered",
                ),
            ));
            return None;
        }

        let function_type = self.llvm_function_type(function);
        let function_value = self
            .module
            .add_function(function.linkage_name(), function_type, None);

        // LLVM creates unnamed positional parameters from the function type.
        // Naming them from LIR preserves source-facing parameter names in
        // textual LLVM IR and in debugger-visible symbols.
        //
        for (parameter_value, parameter) in
            function_value.get_param_iter().zip(function.parameters())
        {
            parameter_value.set_name(parameter.name());
        }

        Some(function_value)
    }

    fn llvm_function_type(&self, function: &LIRFunction) -> FunctionType<'ctx> {
        let parameter_types = function
            .parameters()
            .iter()
            .map(|parameter| self.llvm_parameter_type(parameter.parameter_type()))
            .collect::<Vec<BasicMetadataTypeEnum<'ctx>>>();

        match function.return_type() {
            LIRType::Int32 => self.context.i32_type().fn_type(&parameter_types, false),
        }
    }

    fn llvm_parameter_type(&self, lir_type: LIRType) -> BasicMetadataTypeEnum<'ctx> {
        match lir_type {
            LIRType::Int32 => self.context.i32_type().into(),
        }
    }

    // ## Blocks And Values
    //
    // A block-local map connects LIR value IDs to LLVM SSA values. Instructions
    // populate the map in order; the terminator resolves returned values through
    // the same map. If an instruction records an unsupported capability, the
    // terminator is skipped so derivative missing-value panics do not hide the
    // original code-generation error.

    fn lower_block(
        &mut self,
        function: &LIRFunction,
        function_value: FunctionValue<'ctx>,
        block: &LIRBlock,
    ) {
        let llvm_block = self
            .context
            .append_basic_block(function_value, block.name());
        let mut values = HashMap::new();

        self.builder.position_at_end(llvm_block);

        let diagnostics_before = self.diagnostics.len();

        for instruction in block.instructions() {
            self.lower_instruction(instruction, &mut values);
        }

        if self.diagnostics.len() == diagnostics_before {
            self.lower_terminator(function, block.terminator(), &values);
        }
    }

    fn lower_instruction(
        &mut self,
        instruction: &LIRInstruction,
        values: &mut HashMap<LIRValueID, BasicValueEnum<'ctx>>,
    ) {
        match instruction {
            LIRInstruction::IntegerConstant(instruction) => {
                self.lower_integer_constant(instruction, values);
            }
            LIRInstruction::Call(instruction) => self.lower_call(instruction),
        }
    }

    fn lower_call(&mut self, instruction: &LIRCallInstruction) {
        // Direct calls are valid LIR, but the LLVM phase does not acquire its
        // function predeclaration and ID-to-value map until the monomorphic
        // boundary is sealed. Diagnose that deliberate capability gap here;
        // erasing the call or manufacturing an undefined result would change
        // the checked program's meaning.
        self.diagnostics.push(Diagnostic::new(
            Severity::Error,
            "LLVM code generator cannot lower direct LIR calls yet",
            Label::new(
                instruction.span(),
                "direct call lowering requires the monomorphic LIR boundary",
            ),
        ));
    }

    fn lower_integer_constant(
        &mut self,
        instruction: &LIRIntegerConstantInstruction,
        values: &mut HashMap<LIRValueID, BasicValueEnum<'ctx>>,
    ) {
        let llvm_value = match instruction.value_type() {
            LIRType::Int32 => {
                // LIR currently preserves integer literal spelling instead of a
                // normalized value. Until constant normalization moves upstream,
                // this is the first boundary that can prove the literal can be
                // represented as an LLVM i32.
                //
                let Ok(value) = instruction.text().parse::<i32>() else {
                    self.diagnostics.push(Diagnostic::new(
                        Severity::Error,
                        format!(
                            "LLVM code generator cannot encode integer literal `{}` as i32",
                            instruction.text()
                        ),
                        Label::new(
                            instruction.span(),
                            "LIR integer constant is not a signed Int32 value",
                        ),
                    ));
                    return;
                };

                // Inkwell accepts integer constants as raw bits plus a signed
                // interpretation flag. Casting through `u64` preserves the
                // two's-complement bit pattern for negative `Int32` values.
                //
                let llvm_integer_bits = value as u64;

                self.context
                    .i32_type()
                    .const_int(llvm_integer_bits, true)
                    .as_basic_value_enum()
            }
        };

        values.insert(instruction.result(), llvm_value);
    }

    // ## Terminators
    //
    // A return terminator names either an instruction result or a positional
    // parameter from the same LIR function. Instruction results must already be
    // present in the block map. Parameters are valid LIR but remain an explicit
    // backend capability boundary until monomorphic lowering seeds their LLVM
    // values.

    fn lower_terminator(
        &mut self,
        function: &LIRFunction,
        terminator: &LIRTerminator,
        values: &HashMap<LIRValueID, BasicValueEnum<'ctx>>,
    ) {
        match terminator {
            LIRTerminator::Return(terminator) => {
                let value_id = terminator.value();
                let Some(value) = values.get(&value_id) else {
                    if function
                        .parameters()
                        .iter()
                        .any(|parameter| parameter.value() == value_id)
                    {
                        self.diagnostics.push(Diagnostic::new(
                            Severity::Error,
                            "LLVM code generator cannot lower LIR parameter values yet",
                            Label::new(
                                terminator.span(),
                                "parameter value lowering requires the monomorphic LIR boundary",
                            ),
                        ));
                        return;
                    }

                    panic!(
                        "internal compiler error: LIR return references undefined value `%{}`",
                        value_id.index()
                    )
                };

                expect_llvm_builder_result(
                    "return terminator",
                    self.builder.build_return(Some(value)),
                );
            }
        }
    }

    fn finish(self) -> Result<(), LLVMCodeGenerationError> {
        if self.diagnostics.is_empty() {
            return Ok(());
        }

        Err(LLVMCodeGenerationError::unsupported_code_generation_capability(self.diagnostics))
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
