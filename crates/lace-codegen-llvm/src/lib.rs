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

// The always-compiled facade depends only on diagnostics and LIR modules. LLVM
// APIs stay behind the `llvm` feature so callers can use stable Rust signatures
// even when the backend implementation is absent.

use std::error::Error;
use std::fmt;

use lace_diagnostics::Diagnostic;
use lace_ir::LIRModule;

// # Emitting LLVM Artifacts
//
// **Artifact emission** consumes LIR and produces an external compiler artifact:
// textual LLVM IR or host object bytes. This crate does not parse, check, lower,
// link, or choose output paths. It answers the backend question: can this build
// translate the requested LIR into LLVM, verify it, and materialize the artifact?

// ## Public Backend Boundary
//
// The public API is stable across feature sets. Callers may ask for capability
// or invoke emission directly; either path reports the same backend error when
// LLVM support is absent.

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
// Backend failures separate environment from LIR structure. Missing LLVM support
// and target-machine failures have no source span. Unsupported LIR and LLVM
// builder failures can point at source-derived spans, so `LLVMCodegenError`
// carries optional diagnostics alongside its summary.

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
// The feature gate is a dispatch boundary, not a second backend. Non-LLVM builds
// return the same unavailable error from every emission entry point; LLVM builds
// delegate into code that is allowed to name inkwell types.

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
// The enabled backend constructs one LLVM module from all LIR chunks, finishes
// that module as text or object bytes, and converts backend-local failures into
// `LLVMCodegenError`. Inkwell lifetimes remain contained here so the facade can
// keep ordinary Rust signatures.

#[cfg(feature = "llvm")]
mod llvm_enabled_backend {
    // Translation needs stateful LLVM builders, target-machine services for
    // object emission, a per-block value map, and source spans for diagnostics.
    // Keeping those imports local makes the enabled backend's dependencies
    // visible at the boundary where they first matter.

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

    // Textual IR and object output share the translation front end. The
    // continuation receives the completed LLVM module and performs only the
    // artifact-specific tail.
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

    // Host object emission configures the module with LLVM's native target
    // triple and data layout before object writing. Target-dependent state stays
    // out of LIR-to-LLVM translation.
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

    // `LIRToLLVMGenerator` translates one backend request into one mutable LLVM
    // module. It borrows LLVM construction objects and owns diagnostics, so
    // translation can inspect all functions before deciding whether artifact
    // emission may continue.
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
            // The current LLVM backend accepts one-block functions. Seeing more
            // blocks is a backend limitation rather than a source-language
            // error, so the generator records a diagnostic and skips this body.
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
            // LLVM module symbols are flat. The backend diagnoses duplicate
            // source-level names before adding a body, because LLVM's verifier
            // would not relate the conflict back to the Lace function span.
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

            // A block-local map connects LIR value IDs to LLVM SSA values.
            // Instructions populate it in order; the terminator resolves its
            // returned value through the same map. If instruction emission fails,
            // the block stops there so derivative missing-value errors do not
            // hide the original backend diagnostic.
            //
            let diagnostics_before = self.diagnostics.len();

            for instruction in block.instructions() {
                self.emit_instruction(instruction, &mut values);
            }

            if self.diagnostics.len() == diagnostics_before {
                self.emit_terminator(block.terminator(), &values);
            }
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
            // LIR fixes the integer type, but HIR still stores literal spelling
            // instead of a normalized value. The backend parses that spelling at
            // the final boundary where an LLVM constant is required.
            //
            let llvm_value = match instruction.value_type() {
                LIRType::Int32 => {
                    let Ok(value) = instruction.text().parse::<i32>() else {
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

                    self.context
                        .i32_type()
                        .const_int(value as u64, true)
                        .as_basic_value_enum()
                }
            };

            values.insert(instruction.result(), llvm_value);
        }

        fn emit_terminator(
            &mut self,
            terminator: &LIRTerminator,
            values: &HashMap<LIRValueID, BasicValueEnum<'ctx>>,
        ) {
            match terminator {
                LIRTerminator::Return(terminator) => {
                    // A return terminator names an instruction result from the
                    // same block. A missing entry violates LIR structure, so the
                    // backend must not present it as a Lace-language diagnostic.
                    //
                    let value_id = terminator.value();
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
            // Inkwell can reject construction after our local checks. These
            // failures stay diagnostic so a request reports every backend
            // complaint it accumulates.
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
// Tests here protect the backend boundary itself: disabled builds report the
// stable unavailable error, and LLVM-enabled builds can emit minimal textual
// and object artifacts. End-to-end source behavior belongs in driver and CLI
// tests, where the whole compile pipeline meets.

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
    fn llvm_feature_can_emit_a_returning_function_as_textual_ir() {
        let module = lowered_module("func main() -> Int32\n{\n    return 0\n}\n");

        let llvm_ir = emit_llvm_ir_module(&module).expect("function should emit as LLVM IR");

        assert!(llvm_ir.contains("define i32 @main()"));
        assert!(llvm_ir.contains("ret i32 0"));
    }

    #[cfg(feature = "llvm")]
    #[test]
    fn llvm_feature_can_emit_a_returning_function_as_an_object_file() {
        let module = lowered_module("func main() -> Int32\n{\n    return 0\n}\n");

        let object = emit_object_module(&module).expect("function should emit as an object file");

        assert!(!object.is_empty());
    }

    #[cfg(feature = "llvm")]
    #[test]
    fn llvm_feature_rejects_integer_literals_outside_int32_range() {
        let module = lowered_module("func main() -> Int32\n{\n    return 2147483648\n}\n");

        let error = emit_llvm_ir_module(&module).expect_err("literal should exceed Int32 range");

        assert_eq!(error.diagnostics().len(), 1);
        assert_eq!(
            error.diagnostics()[0].message(),
            "integer literal `2147483648` cannot be emitted as LLVM i32"
        );
        assert_eq!(
            error.diagnostics()[0].primary().message(),
            "literal is outside the Int32 backend subset"
        );
    }

    #[cfg(feature = "llvm")]
    fn lowered_module(text: &str) -> LIRModule {
        use lace_ir::lower_hir_module;
        use lace_literate::TokenRange;
        use lace_sema::check_module;
        use lace_source::{BytePosition, SourceManager};

        let mut sources = SourceManager::new();
        let source_id = sources.add_source("test.lace", text);
        let source = sources.source(source_id).unwrap();
        let whole_file_span = source
            .span(BytePosition::new(0), source.text().end_position())
            .unwrap();
        let lexed_code_block = lace_lex::lex_code_block(source, whole_file_span).unwrap();
        let chunks = lace_literate::chunk_code_block(&lexed_code_block);
        let module_chunk = chunks
            .module_chunk()
            .unwrap_or(TokenRange::new(0, lexed_code_block.tokens().len()));
        let syntax_module =
            lace_syntax::parse_module_chunk(&lexed_code_block, module_chunk).unwrap();
        let hir_module = check_module(&syntax_module).expect("source should check");

        lower_hir_module(&hir_module).expect("checked HIR should lower")
    }
}
