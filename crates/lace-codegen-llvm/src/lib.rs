#![allow(
    clippy::upper_case_acronyms,
    reason = "LLVM and LIR are repository-wide spellings for compiler acronyms."
)]

//! LLVM code generation for the Lace compiler.
//!
//! This crate is the backend-facing partner to `lace-ir`. It consumes lowered
//! LIR modules, builds one LLVM module for the requested compile artifact, and
//! then either prints textual LLVM IR or asks LLVM's target machinery for a
//! native object file.
//!
//! The real backend is compiled only with the `llvm` Cargo feature. The public
//! API stays available in all builds so higher-level crates can report a stable
//! "backend unavailable" error instead of hiding LLVM support behind their own
//! conditional compilation.
//!

use std::error::Error;
use std::fmt;

use lace_diagnostics::Diagnostic;
use lace_ir::LIRModule;

// # LLVM Code Generation
//
// LLVM is the first concrete backend for Lace. At this stage the backend's job
// is intentionally narrow: translate the current LIR subset into a single LLVM
// module and emit one artifact for one explicit source-file input. The driver
// owns source loading, semantic analysis, lowering, and output-path policy. This
// crate owns only the final backend boundary: feature availability, LIR-to-LLVM
// construction, LLVM verification, and target-specific object bytes.
//
// The file is arranged in the order a compile request crosses that boundary:
//
// - the public facade used by `lace-driver`,
// - the error type shared by feature-enabled and feature-disabled builds,
// - the conditional dispatch that keeps LLVM types out of non-LLVM builds,
// - the inkwell implementation for LLVM-enabled builds, and
// - tests that exercise the public backend contract.

// ## Public Backend Boundary
//
// Higher-level crates should be able to ask about backend availability and call
// the same emission functions regardless of whether this crate was built with
// LLVM. That keeps feature policy centralized: callers report the same stable
// diagnostic for `--emit llvm-ir`, `--emit object`, and `--emit executable`
// instead of duplicating conditional compilation around each use site.

/// Returns whether this build includes the LLVM backend implementation.
///
/// This is a capability query for callers that want to reject LLVM-backed emit
/// kinds before performing unrelated work. The emission functions still return
/// `LLVMCodegenError` when called in a non-LLVM build.
///
pub fn llvm_backend_available() -> bool {
    cfg!(feature = "llvm")
}

/// Emits lowered modules as one textual LLVM IR module.
///
/// The first backend slice treats one explicit Lace source-file input as one IR
/// artifact. A literate source can produce several lowered module chunks
/// internally, but the backend joins those chunks into the single LLVM module
/// that represents the compile request.
///
pub fn emit_llvm_ir_modules(modules: &[LIRModule]) -> Result<String, LLVMCodegenError> {
    emit_llvm_ir_modules_impl(modules)
}

/// Emits one lowered module as textual LLVM IR.
///
/// This is a convenience wrapper for tests and clients that already have a
/// single lowered module chunk.
///
pub fn emit_llvm_ir_module(module: &LIRModule) -> Result<String, LLVMCodegenError> {
    emit_llvm_ir_modules(std::slice::from_ref(module))
}

/// Emits lowered modules as one native object file for the host target.
///
/// Object emission uses the same LIR-to-LLVM construction path as textual IR,
/// then configures the LLVM module with the host target triple and data layout
/// before asking LLVM for object bytes.
///
pub fn emit_object_modules(modules: &[LIRModule]) -> Result<Vec<u8>, LLVMCodegenError> {
    emit_object_modules_impl(modules)
}

/// Emits one lowered module as a native object file for the host target.
///
/// This is a convenience wrapper for tests and clients that already have a
/// single lowered module chunk.
///
pub fn emit_object_module(module: &LIRModule) -> Result<Vec<u8>, LLVMCodegenError> {
    emit_object_modules(std::slice::from_ref(module))
}

// ## Error Reporting
//
// Backend failures divide into two families. Some failures are environmental:
// LLVM support may be absent from this build, the native target might not
// initialize, or object emission can fail after LLVM accepts the module. Other
// failures are program-structural: the current backend might see well-formed LIR
// that is outside its implemented subset, or LLVM's builder/verification APIs
// might reject a construct. `LLVMCodegenError` keeps those structured
// diagnostics when source spans make the failure useful to present like other
// compiler diagnostics.

/// Error returned when LLVM code generation cannot produce the requested artifact.
///
/// The error always carries a human-readable summary. When the backend can
/// point at Lace source spans or LIR-derived constructs, it also carries
/// structured diagnostics for the driver to render with the rest of the
/// compiler's diagnostics.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LLVMCodegenError {
    message: String,
    diagnostics: Vec<Diagnostic>,
}

impl LLVMCodegenError {
    /// Returns structured diagnostics emitted by LLVM code generation.
    ///
    /// The slice is empty for feature-unavailable and target-environment
    /// failures that do not correspond to a specific source construct.
    ///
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

// ## Feature Gate
//
// The public facade above delegates to a pair of private implementations. The
// non-LLVM versions intentionally fail late with the same error type; this makes
// the disabled-backend behavior easy to test and keeps `lace-driver` free from
// backend-crate internals. The LLVM-enabled versions enter the inkwell module
// below, where LLVM types are allowed to appear.

#[cfg(not(feature = "llvm"))]
fn emit_llvm_ir_modules_impl(_modules: &[LIRModule]) -> Result<String, LLVMCodegenError> {
    Err(LLVMCodegenError::backend_unavailable())
}

#[cfg(feature = "llvm")]
fn emit_llvm_ir_modules_impl(modules: &[LIRModule]) -> Result<String, LLVMCodegenError> {
    llvm_enabled_backend::emit_llvm_ir_modules(modules)
}

#[cfg(not(feature = "llvm"))]
fn emit_object_modules_impl(_modules: &[LIRModule]) -> Result<Vec<u8>, LLVMCodegenError> {
    Err(LLVMCodegenError::backend_unavailable())
}

#[cfg(feature = "llvm")]
fn emit_object_modules_impl(modules: &[LIRModule]) -> Result<Vec<u8>, LLVMCodegenError> {
    llvm_enabled_backend::emit_object_modules(modules)
}

// ## LLVM-Enabled Backend
//
// Everything below this point is compiled only when the `llvm` feature is
// enabled. The private module keeps inkwell's lifetime-rich API away from the
// always-compiled facade, which is valuable for both build hygiene and reader
// orientation: outside the module, code talks in terms of Lace LIR and backend
// artifacts; inside the module, code talks in terms of LLVM contexts, modules,
// builders, target machines, and values.

#[cfg(feature = "llvm")]
mod llvm_enabled_backend {
    use std::collections::HashMap;
    use std::fmt;

    use inkwell::builder::Builder;
    use inkwell::context::Context;
    use inkwell::module::Module;
    use inkwell::targets::{
        CodeModel, FileType, InitializationConfig, RelocMode, Target, TargetMachine,
    };
    use inkwell::types::{BasicMetadataTypeEnum, FunctionType};
    use inkwell::values::{BasicValue, BasicValueEnum, FunctionValue};
    use inkwell::OptimizationLevel;

    use super::LLVMCodegenError;
    use lace_diagnostics::{Diagnostic, Label, Severity};
    use lace_ir::{
        LIRBlock, LIRFunction, LIRInstruction, LIRIntegerConstantInstruction, LIRModule,
        LIRTerminator, LIRType, LIRValueID,
    };
    use lace_source::Span;

    pub(super) fn emit_llvm_ir_modules(modules: &[LIRModule]) -> Result<String, LLVMCodegenError> {
        with_llvm_module_from_lir(modules, |llvm_module| {
            verify_module(llvm_module)?;

            Ok(llvm_module.print_to_string().to_string())
        })
    }

    pub(super) fn emit_object_modules(modules: &[LIRModule]) -> Result<Vec<u8>, LLVMCodegenError> {
        with_llvm_module_from_lir(modules, |llvm_module| {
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

    // Textual IR and object emission share the same front half: create a fresh
    // LLVM context/module pair, translate every lowered LIR module into it, and
    // stop if the translation accumulated source-oriented diagnostics. The
    // caller-supplied continuation then performs the artifact-specific tail:
    // verification plus printing for textual IR, or target setup plus object
    // writing for object output.
    //
    fn with_llvm_module_from_lir<T>(
        modules: &[LIRModule],
        emit_artifact: impl FnOnce(&Module<'_>) -> Result<T, LLVMCodegenError>,
    ) -> Result<T, LLVMCodegenError> {
        let context = Context::create();
        let llvm_module = context.create_module("lace");
        let builder = context.create_builder();
        let mut generator = LIRToLLVMGenerator::new(&context, &llvm_module, &builder);

        for module in modules {
            generator.emit_module(module);
        }

        generator.finish()?;
        emit_artifact(&llvm_module)
    }

    fn verify_module(module: &Module<'_>) -> Result<(), LLVMCodegenError> {
        module.verify().map_err(|message| {
            LLVMCodegenError::message(format!(
                "LLVM module verification failed: {}",
                message.to_string()
            ))
        })
    }

    // Object emission is where LLVM leaves its target-independent IR world.
    // The backend currently emits for the host, which matches the first CLI
    // slice: compile one source file into an object file that the host linker
    // can consume. Cross-compilation will eventually make this a request
    // parameter rather than a process-global query.
    //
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

    fn unsupported_lir_type_diagnostic(type_id: LIRType, span: Span) -> Diagnostic {
        Diagnostic::new(
            Severity::Error,
            format!("unsupported LIR type `{type_id:?}`"),
            Label::new(span, "type cannot be emitted as LLVM IR yet"),
        )
    }

    // `LIRToLLVMGenerator` owns the mutable state for translating one group of
    // LIR modules into one LLVM module. The LLVM context/module/builder are
    // borrowed from `with_llvm_module_from_lir` so their lifetimes match
    // inkwell's expectations, while the generator itself owns only the
    // diagnostics that should be reported after the whole request has been
    // inspected.
    //
    struct LIRToLLVMGenerator<'ctx, 'backend> {
        context: &'ctx Context,
        module: &'backend Module<'ctx>,
        builder: &'backend Builder<'ctx>,
        diagnostics: Vec<Diagnostic>,
    }

    impl<'ctx, 'backend> LIRToLLVMGenerator<'ctx, 'backend> {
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
            // The current lowering pass emits one `entry` block per function.
            // Rejecting multi-block LIR here makes that backend limitation
            // explicit without pretending it is a Lace-language semantic error.
            //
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
            // LLVM functions live in a flat symbol table inside the generated
            // module. LIR currently reaches the backend with source-level names,
            // so the backend diagnoses duplicate LLVM symbols before emitting a
            // body that would be hard to relate back to one source function.
            //
            if self.module.get_function(function.name()).is_some() {
                self.diagnostics.push(Diagnostic::new(
                    Severity::Error,
                    format!("duplicate LLVM function `{}`", function.name()),
                    Label::new(function.span(), "function was already emitted"),
                ));
                return None;
            }

            let function_type = self.llvm_function_type(function);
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

        fn llvm_function_type(&self, function: &LIRFunction) -> FunctionType<'ctx> {
            let parameter_types = function
                .parameters()
                .iter()
                .map(|parameter| self.llvm_metadata_type(parameter.parameter_type()))
                .collect::<Vec<BasicMetadataTypeEnum<'ctx>>>();

            match function.return_type() {
                LIRType::Int32 => self.context.i32_type().fn_type(&parameter_types, false),
            }
        }

        fn llvm_metadata_type(&self, lir_type: LIRType) -> BasicMetadataTypeEnum<'ctx> {
            match lir_type {
                LIRType::Int32 => self.context.i32_type().into(),
            }
        }

        fn emit_block(&mut self, function_value: FunctionValue<'ctx>, block: &LIRBlock) {
            let llvm_block = self
                .context
                .append_basic_block(function_value, block.name());
            let mut values = HashMap::new();

            self.builder.position_at_end(llvm_block);

            // Within one LIR block, instruction results are explicit value IDs.
            // The backend materializes those IDs as LLVM SSA values and keeps a
            // local map so terminators can find the value they reference without
            // holding Rust references into the instruction list.
            //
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
            // LIR has already selected a concrete integer type. The backend
            // still parses the preserved literal spelling here because the
            // current HIR does not yet carry a normalized constant value. That
            // is a deliberate early-slice shortcut, not a long-term constant
            // representation.
            //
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
                    // A value-returning LIR terminator names an instruction
                    // result from the same block. A missing entry is an
                    // internal compiler error: lowering or a future LIR
                    // transformation violated the representation contract, and
                    // the backend must not present that as a Lace-language
                    // diagnostic.
                    //
                    let Some(value_id) = terminator.value() else {
                        self.record_builder_result(
                            terminator.span(),
                            self.builder.build_return(None),
                        );
                        return;
                    };
                    let value = values.get(&value_id).unwrap_or_else(|| {
                        panic!(
                            "internal compiler error: LIR return references undefined value `%{}`",
                            value_id.index()
                        )
                    });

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
            // Inkwell's builder can reject malformed LLVM construction even
            // after LIR has passed the backend's own checks. Keeping these
            // failures as diagnostics lets the driver print all backend
            // complaints gathered for the request before returning an error.
            //
            if let Err(error) = result {
                self.diagnostics.push(Diagnostic::new(
                    Severity::Error,
                    format!("LLVM builder failed: {error:?}"),
                    Label::new(span, "builder rejected this LIR construct"),
                ));
            }
        }

        fn finish(self) -> Result<(), LLVMCodegenError> {
            if !self.diagnostics.is_empty() {
                return Err(LLVMCodegenError::from_diagnostics(self.diagnostics));
            }

            Ok(())
        }
    }
}

// ## Tests
//
// The codegen crate's own tests stay focused on the public backend contract:
// disabled builds report a stable unavailable-backend error, and LLVM-enabled
// builds can emit the smallest legal textual and object artifacts. Richer
// source-to-backend behavior is exercised through `lace-driver` and CLI tests,
// where parsing, semantic analysis, lowering, and code generation meet.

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
