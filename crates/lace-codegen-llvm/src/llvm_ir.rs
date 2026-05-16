// # Translating LIR to LLVM IR
//
// The translator consumes Lace LIR and builds one LLVM module for a backend
// request. LIR has already crossed semantic checking and HIR-to-LIR lowering, so
// this module treats malformed LIR as an internal compiler bug. Unsupported but
// structurally valid LIR is reported as an explicit backend capability error.

// ## Dependencies
//
// Translation needs LLVM builders and values from inkwell, a block-local value
// map for LIR value IDs, Lace diagnostics for unsupported backend capabilities,
// and LIR declarations as the input representation.

use std::collections::HashMap;
use std::fmt;

use inkwell::builder::Builder;
use inkwell::context::Context;
use inkwell::module::Module;
use inkwell::types::{BasicMetadataTypeEnum, FunctionType};
use inkwell::values::{BasicValue, BasicValueEnum, FunctionValue};

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_ir::{
    LIRBlock, LIRFunction, LIRInstruction, LIRIntegerConstantInstruction, LIRModule, LIRTerminator,
    LIRType, LIRValueID,
};

use crate::LLVMBackendError;

/// Creates one LLVM module from LIR and passes it to an artifact-specific continuation.
///
pub(super) fn with_translated_llvm_module<T>(
    modules: &[LIRModule],
    use_translated_module: impl FnOnce(&Module<'_>) -> Result<T, LLVMBackendError>,
) -> Result<T, LLVMBackendError> {
    // Inkwell modules borrow their context, so the context, module, builder, and
    // artifact continuation live in one stack frame. That keeps LLVM lifetimes
    // out of the public backend API without allocating a self-referential owner.
    //
    let context = Context::create();
    let llvm_module = context.create_module("lace");
    let builder = context.create_builder();
    let mut translator = LIRToLLVMIRTranslator::new(&context, &llvm_module, &builder);

    for module in modules {
        translator.translate_module(module);
    }

    translator.finish()?;
    use_translated_module(&llvm_module)
}

/// Verifies generated LLVM IR and treats verifier failures as compiler bugs.
///
pub(super) fn verify_generated_llvm_module(module: &Module<'_>) {
    if let Err(message) = module.verify() {
        panic!(
            "internal compiler error: generated LLVM IR failed verification: {}",
            message.to_string()
        );
    }
}

// ## Module Translation
//
// The translator owns backend diagnostics for one artifact request. It borrows
// LLVM construction objects from the request scope, which keeps inkwell
// lifetimes out of the public API.

struct LIRToLLVMIRTranslator<'ctx, 'backend> {
    context: &'ctx Context,
    module: &'backend Module<'ctx>,
    builder: &'backend Builder<'ctx>,
    diagnostics: Vec<Diagnostic>,
}

impl<'ctx, 'backend> LIRToLLVMIRTranslator<'ctx, 'backend> {
    fn new(
        context: &'ctx Context,
        module: &'backend Module<'ctx>,
        builder: &'backend Builder<'ctx>,
    ) -> Self {
        Self {
            context,
            module,
            builder,
            diagnostics: Vec::new(),
        }
    }

    fn translate_module(&mut self, module: &LIRModule) {
        for function in module.functions() {
            self.translate_function(function);
        }
    }

    // ## Functions
    //
    // LLVM module symbols are flat, and the current backend slice translates
    // only single-block function bodies. Both limits are backend capabilities,
    // so they become structured diagnostics rather than internal errors.

    fn translate_function(&mut self, function: &LIRFunction) {
        if function.blocks().len() != 1 {
            self.diagnostics.push(Diagnostic::new(
                Severity::Error,
                "LLVM backend cannot translate multi-block LIR functions yet",
                Label::new(
                    function.span(),
                    "function needs backend control-flow translation",
                ),
            ));
            return;
        }

        let Some(function_value) = self.declare_function(function) else {
            return;
        };

        self.translate_block(function_value, &function.blocks()[0]);
    }

    fn declare_function(&mut self, function: &LIRFunction) -> Option<FunctionValue<'ctx>> {
        if self.module.get_function(function.name()).is_some() {
            self.diagnostics.push(Diagnostic::new(
                Severity::Error,
                format!(
                    "LLVM backend cannot emit duplicate LLVM symbol `{}`",
                    function.name()
                ),
                Label::new(
                    function.span(),
                    "another function with this LLVM symbol was already translated",
                ),
            ));
            return None;
        }

        let function_type = self.llvm_function_type(function);
        let function_value = self
            .module
            .add_function(function.name(), function_type, None);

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
    // original backend error.

    fn translate_block(&mut self, function_value: FunctionValue<'ctx>, block: &LIRBlock) {
        let llvm_block = self
            .context
            .append_basic_block(function_value, block.name());
        let mut values = HashMap::new();

        self.builder.position_at_end(llvm_block);

        let diagnostics_before = self.diagnostics.len();

        for instruction in block.instructions() {
            self.translate_instruction(instruction, &mut values);
        }

        if self.diagnostics.len() == diagnostics_before {
            self.translate_terminator(block.terminator(), &values);
        }
    }

    fn translate_instruction(
        &mut self,
        instruction: &LIRInstruction,
        values: &mut HashMap<LIRValueID, BasicValueEnum<'ctx>>,
    ) {
        match instruction {
            LIRInstruction::IntegerConstant(instruction) => {
                self.translate_integer_constant(instruction, values);
            }
        }
    }

    fn translate_integer_constant(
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
                            "LLVM backend cannot encode integer literal `{}` as i32",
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
    // A return terminator must name an instruction result from the same LIR
    // block. Missing values and LLVM builder rejection both violate backend
    // invariants, so this code reports them as internal compiler errors.

    fn translate_terminator(
        &self,
        terminator: &LIRTerminator,
        values: &HashMap<LIRValueID, BasicValueEnum<'ctx>>,
    ) {
        match terminator {
            LIRTerminator::Return(terminator) => {
                let value_id = terminator.value();
                let value = values.get(&value_id).unwrap_or_else(|| {
                    panic!(
                        "internal compiler error: LIR return references undefined value `%{}`",
                        value_id.index()
                    )
                });

                expect_llvm_builder_result(
                    "return terminator",
                    self.builder.build_return(Some(value)),
                );
            }
        }
    }

    fn finish(self) -> Result<(), LLVMBackendError> {
        if self.diagnostics.is_empty() {
            return Ok(());
        }

        Err(LLVMBackendError::unsupported_backend_capability(
            self.diagnostics,
        ))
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
