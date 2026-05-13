#![allow(
    clippy::upper_case_acronyms,
    reason = "LLVM and LIR are repository-wide spellings for compiler acronyms."
)]

use std::error::Error;
use std::fmt;

use lace_diagnostics::Diagnostic;
#[cfg(feature = "llvm")]
use lace_diagnostics::{Label, Severity};
use lace_ir::LIRModule;
#[cfg(feature = "llvm")]
use lace_ir::LIRType;
#[cfg(feature = "llvm")]
use lace_source::Span;

/// Returns whether this build includes the LLVM backend implementation.
pub fn llvm_backend_available() -> bool {
    cfg!(feature = "llvm")
}

/// Emits lowered modules as one textual LLVM IR module.
///
/// The first backend slice treats one explicit Lace source-file input as one
/// LLVM IR artifact, even if that input produced more than one lowered module
/// chunk internally.
pub fn emit_llvm_ir_modules(modules: &[LIRModule]) -> Result<String, LLVMCodegenError> {
    emit_llvm_ir_modules_impl(modules)
}

/// Emits one lowered module as textual LLVM IR.
pub fn emit_llvm_ir_module(module: &LIRModule) -> Result<String, LLVMCodegenError> {
    emit_llvm_ir_modules(std::slice::from_ref(module))
}

/// Emits lowered modules as one native object file for the host target.
pub fn emit_object_modules(modules: &[LIRModule]) -> Result<Vec<u8>, LLVMCodegenError> {
    emit_object_modules_impl(modules)
}

/// Emits one lowered module as a native object file for the host target.
pub fn emit_object_module(module: &LIRModule) -> Result<Vec<u8>, LLVMCodegenError> {
    emit_object_modules(std::slice::from_ref(module))
}

/// Error returned when LLVM code generation fails.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LLVMCodegenError {
    message: String,
    diagnostics: Vec<Diagnostic>,
}

impl LLVMCodegenError {
    /// Returns structured diagnostics emitted by LLVM code generation.
    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }

    #[cfg(not(feature = "llvm"))]
    fn backend_unavailable() -> Self {
        Self {
            message: "LLVM backend is not available; rebuild with the `llvm` Cargo feature"
                .to_owned(),
            diagnostics: Vec::new(),
        }
    }

    #[cfg(feature = "llvm")]
    fn message(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
            diagnostics: Vec::new(),
        }
    }

    #[cfg(feature = "llvm")]
    fn from_diagnostics(diagnostics: Vec<Diagnostic>) -> Self {
        Self {
            message: "LLVM code generation failed".to_owned(),
            diagnostics,
        }
    }
}

impl fmt::Display for LLVMCodegenError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.diagnostics.as_slice() {
            [] => formatter.write_str(&self.message),
            [diagnostic] => write!(formatter, "{}: {}", self.message, diagnostic.message()),
            diagnostics => write!(
                formatter,
                "{} with {} diagnostics",
                self.message,
                diagnostics.len()
            ),
        }
    }
}

impl Error for LLVMCodegenError {}

#[cfg(feature = "llvm")]
fn unsupported_lir_type_diagnostic(type_id: LIRType, span: Span) -> Diagnostic {
    Diagnostic::new(
        Severity::Error,
        format!("unsupported LIR type `{type_id:?}`"),
        Label::new(span, "type cannot be emitted as LLVM IR yet"),
    )
}

#[cfg(not(feature = "llvm"))]
fn emit_llvm_ir_modules_impl(_modules: &[LIRModule]) -> Result<String, LLVMCodegenError> {
    Err(LLVMCodegenError::backend_unavailable())
}

#[cfg(feature = "llvm")]
fn emit_llvm_ir_modules_impl(modules: &[LIRModule]) -> Result<String, LLVMCodegenError> {
    real_llvm::emit_llvm_ir_modules(modules)
}

#[cfg(not(feature = "llvm"))]
fn emit_object_modules_impl(_modules: &[LIRModule]) -> Result<Vec<u8>, LLVMCodegenError> {
    Err(LLVMCodegenError::backend_unavailable())
}

#[cfg(feature = "llvm")]
fn emit_object_modules_impl(modules: &[LIRModule]) -> Result<Vec<u8>, LLVMCodegenError> {
    real_llvm::emit_object_modules(modules)
}

#[cfg(feature = "llvm")]
mod real_llvm {
    use std::collections::HashMap;

    use inkwell::builder::Builder;
    use inkwell::context::Context;
    use inkwell::module::Module;
    use inkwell::targets::{
        CodeModel, FileType, InitializationConfig, RelocMode, Target, TargetMachine,
    };
    use inkwell::types::BasicMetadataTypeEnum;
    use inkwell::values::{BasicValue, BasicValueEnum, FunctionValue};
    use inkwell::OptimizationLevel;

    use super::*;
    use lace_ir::{
        LIRBlock, LIRFunction, LIRInstruction, LIRIntegerConstantInstruction, LIRTerminator,
        LIRValueID,
    };

    pub(super) fn emit_llvm_ir_modules(modules: &[LIRModule]) -> Result<String, LLVMCodegenError> {
        with_generated_module(modules, |llvm_module| {
            verify_module(llvm_module)?;

            Ok(llvm_module.print_to_string().to_string())
        })
    }

    pub(super) fn emit_object_modules(modules: &[LIRModule]) -> Result<Vec<u8>, LLVMCodegenError> {
        with_generated_module(modules, |llvm_module| {
            let target_machine = host_target_machine()?;

            llvm_module.set_triple(&target_machine.get_triple());
            llvm_module.set_data_layout(&target_machine.get_target_data().get_data_layout());
            verify_module(llvm_module)?;

            let object = target_machine
                .write_to_memory_buffer(llvm_module, FileType::Object)
                .map_err(|message| {
                    LLVMCodegenError::message(format!(
                        "LLVM object emission failed: {}",
                        message.to_string()
                    ))
                })?;

            Ok(object.as_slice().to_vec())
        })
    }

    fn with_generated_module<T>(
        modules: &[LIRModule],
        finish: impl FnOnce(&Module<'_>) -> Result<T, LLVMCodegenError>,
    ) -> Result<T, LLVMCodegenError> {
        let context = Context::create();
        let llvm_module = context.create_module("lace");
        let builder = context.create_builder();
        let mut generator = LLVMIRGenerator::new(&context, &llvm_module, &builder);

        for module in modules {
            generator.emit_module(module);
        }

        generator.finish_generation()?;
        finish(&llvm_module)
    }

    fn verify_module(module: &Module<'_>) -> Result<(), LLVMCodegenError> {
        module.verify().map_err(|message| {
            LLVMCodegenError::message(format!(
                "LLVM module verification failed: {}",
                message.to_string()
            ))
        })
    }

    fn host_target_machine() -> Result<TargetMachine, LLVMCodegenError> {
        Target::initialize_native(&InitializationConfig::default()).map_err(|message| {
            LLVMCodegenError::message(format!(
                "failed to initialize native LLVM target: {message}"
            ))
        })?;

        let target_triple = TargetMachine::get_default_triple();
        let target = Target::from_triple(&target_triple).map_err(|message| {
            LLVMCodegenError::message(format!(
                "failed to find LLVM target for host triple: {}",
                message.to_string()
            ))
        })?;
        let cpu = TargetMachine::get_host_cpu_name().to_string();
        let features = TargetMachine::get_host_cpu_features().to_string();

        target
            .create_target_machine(
                &target_triple,
                &cpu,
                &features,
                OptimizationLevel::None,
                RelocMode::PIC,
                CodeModel::Default,
            )
            .ok_or_else(|| {
                LLVMCodegenError::message("failed to create LLVM target machine for host target")
            })
    }

    struct LLVMIRGenerator<'ctx, 'backend> {
        context: &'ctx Context,
        module: &'backend Module<'ctx>,
        builder: &'backend Builder<'ctx>,
        diagnostics: Vec<Diagnostic>,
    }

    impl<'ctx, 'backend> LLVMIRGenerator<'ctx, 'backend> {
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

        fn emit_module(&mut self, module: &LIRModule) {
            for function in module.functions() {
                self.emit_function(function);
            }
        }

        fn emit_function(&mut self, function: &LIRFunction) {
            if function.blocks().len() != 1 {
                self.diagnostics.push(Diagnostic::new(
                    Severity::Error,
                    "LLVM backend only supports single-block LIR functions",
                    Label::new(
                        function.span(),
                        "function needs backend control-flow support",
                    ),
                ));
                return;
            }

            let Some(function_value) = self.declare_function(function) else {
                return;
            };

            self.emit_block(function_value, &function.blocks()[0]);
        }

        fn declare_function(&mut self, function: &LIRFunction) -> Option<FunctionValue<'ctx>> {
            if self.module.get_function(function.name()).is_some() {
                self.diagnostics.push(Diagnostic::new(
                    Severity::Error,
                    format!("duplicate LLVM function `{}`", function.name()),
                    Label::new(function.span(), "function was already emitted"),
                ));
                return None;
            }

            let parameter_types = function
                .parameters()
                .iter()
                .map(|parameter| match parameter.parameter_type() {
                    LIRType::Int32 => self.context.i32_type().into(),
                })
                .collect::<Vec<BasicMetadataTypeEnum<'ctx>>>();
            let function_type = match function.return_type() {
                LIRType::Int32 => self.context.i32_type().fn_type(&parameter_types, false),
            };
            let function_value = self
                .module
                .add_function(function.name(), function_type, None);

            for (parameter_value, parameter) in
                function_value.get_param_iter().zip(function.parameters())
            {
                parameter_value.set_name(parameter.name());
            }

            Some(function_value)
        }

        fn emit_block(&mut self, function_value: FunctionValue<'ctx>, block: &LIRBlock) {
            let llvm_block = self
                .context
                .append_basic_block(function_value, block.name());
            let mut values = HashMap::new();

            self.builder.position_at_end(llvm_block);

            for instruction in block.instructions() {
                self.emit_instruction(instruction, &mut values);
            }

            self.emit_terminator(block.terminator(), &values);
        }

        fn emit_instruction(
            &mut self,
            instruction: &LIRInstruction,
            values: &mut HashMap<LIRValueID, BasicValueEnum<'ctx>>,
        ) {
            match instruction {
                LIRInstruction::IntegerConstant(instruction) => {
                    self.emit_integer_constant(instruction, values);
                }
            }
        }

        fn emit_integer_constant(
            &mut self,
            instruction: &LIRIntegerConstantInstruction,
            values: &mut HashMap<LIRValueID, BasicValueEnum<'ctx>>,
        ) {
            if instruction.value_type() != LIRType::Int32 {
                self.diagnostics.push(unsupported_lir_type_diagnostic(
                    instruction.value_type(),
                    instruction.span(),
                ));
                return;
            }

            let Ok(value) = instruction.text().parse::<u32>() else {
                self.diagnostics.push(Diagnostic::new(
                    Severity::Error,
                    format!(
                        "integer literal `{}` cannot be emitted as LLVM i32",
                        instruction.text()
                    ),
                    Label::new(
                        instruction.span(),
                        "literal is outside the Int32 backend subset",
                    ),
                ));
                return;
            };
            let llvm_value = self.context.i32_type().const_int(u64::from(value), false);

            values.insert(instruction.result(), llvm_value.as_basic_value_enum());
        }

        fn emit_terminator(
            &mut self,
            terminator: &LIRTerminator,
            values: &HashMap<LIRValueID, BasicValueEnum<'ctx>>,
        ) {
            match terminator {
                LIRTerminator::Return(terminator) => {
                    let Some(value_id) = terminator.value() else {
                        self.record_builder_result(
                            terminator.span(),
                            self.builder.build_return(None),
                        );
                        return;
                    };
                    let Some(value) = values.get(&value_id) else {
                        self.diagnostics.push(Diagnostic::new(
                            Severity::Error,
                            format!("missing LIR value `%{}`", value_id.index()),
                            Label::new(terminator.span(), "return value was not defined"),
                        ));
                        return;
                    };

                    self.record_builder_result(
                        terminator.span(),
                        self.builder.build_return(Some(value)),
                    );
                }
            }
        }

        fn record_builder_result<T, E>(&mut self, span: Span, result: Result<T, E>)
        where
            E: fmt::Debug,
        {
            if let Err(error) = result {
                self.diagnostics.push(Diagnostic::new(
                    Severity::Error,
                    format!("LLVM builder failed: {error:?}"),
                    Label::new(span, "builder rejected this LIR construct"),
                ));
            }
        }

        fn finish_generation(self) -> Result<(), LLVMCodegenError> {
            if !self.diagnostics.is_empty() {
                return Err(LLVMCodegenError::from_diagnostics(self.diagnostics));
            }

            Ok(())
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(not(feature = "llvm"))]
    #[test]
    fn reports_unavailable_backend_without_llvm_feature() {
        let error = emit_llvm_ir_modules(&[]).expect_err("backend should be unavailable");

        assert_eq!(
            error.to_string(),
            "LLVM backend is not available; rebuild with the `llvm` Cargo feature"
        );
        assert!(error.diagnostics().is_empty());

        let error = emit_object_modules(&[]).expect_err("backend should be unavailable");

        assert_eq!(
            error.to_string(),
            "LLVM backend is not available; rebuild with the `llvm` Cargo feature"
        );
    }

    #[cfg(feature = "llvm")]
    #[test]
    fn llvm_feature_can_emit_an_empty_module() {
        let llvm_ir = emit_llvm_ir_modules(&[]).expect("empty module should emit");

        assert!(llvm_ir.contains("ModuleID = 'lace'"));
    }

    #[cfg(feature = "llvm")]
    #[test]
    fn llvm_feature_can_emit_an_empty_object_file() {
        let object = emit_object_modules(&[]).expect("empty object should emit");

        assert!(!object.is_empty());
    }
}
