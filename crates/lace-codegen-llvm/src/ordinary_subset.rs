//! The explicit boundary between generic LIR and today's LLVM-ready subset.
//!
//! Generic LIR deliberately preserves symbolic templates, substitutions, and
//! compile-time values. LLVM emission must never erase those facts by accident.
//! This module therefore validates and copies the small concrete subset the
//! backend already implements into private, closed data types. Once preparation
//! succeeds, LLVM lowering cannot encounter a generic construct halfway through
//! emitting a module.

use std::collections::{HashMap, HashSet};

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_ir::{
    GenericLIRBindingOrigin, GenericLIRBuiltinType, GenericLIRCallableReference,
    GenericLIRCompileTimeTermKind, GenericLIRDeclarationID, GenericLIRDeclarationKind,
    GenericLIRFunction, GenericLIRFunctionID, GenericLIRInstructionKind, GenericLIRProgram,
    GenericLIRSubstitutionEnvironmentKind, GenericLIRTerminatorKind, GenericLIRType,
    GenericLIRValueID,
};
use lace_source::Span;

use crate::LLVMCodeGenerationError;

#[derive(Debug)]
pub(super) struct LLVMReadyProgram {
    pub(super) functions: Vec<LLVMReadyFunction>,
}

#[derive(Debug)]
pub(super) struct LLVMReadyFunction {
    pub(super) linkage_name: String,
    pub(super) parameters: Vec<LLVMReadyParameter>,
    pub(super) return_type: LLVMReadyType,
    pub(super) block: LLVMReadyBlock,
}

#[derive(Debug)]
pub(super) struct LLVMReadyParameter {
    pub(super) name: String,
    pub(super) value: GenericLIRValueID,
    pub(super) type_: LLVMReadyType,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum LLVMReadyType {
    Int32,
}

#[derive(Debug)]
pub(super) struct LLVMReadyBlock {
    pub(super) name: String,
    pub(super) instructions: Vec<LLVMReadyInstruction>,
    pub(super) terminator: LLVMReadyTerminator,
}

#[derive(Debug)]
pub(super) enum LLVMReadyInstruction {
    IntegerConstant {
        result: GenericLIRValueID,
        value: i32,
        type_: LLVMReadyType,
    },
}

#[derive(Debug)]
pub(super) enum LLVMReadyTerminator {
    Return(GenericLIRValueID),
}

/// Validates and copies precisely the subset that may enter LLVM emission.
pub(super) fn prepare_ordinary_subset(
    program: &GenericLIRProgram,
) -> Result<LLVMReadyProgram, LLVMCodeGenerationError> {
    OrdinarySubsetAdapter::new(program).prepare()
}

struct OrdinarySubsetAdapter<'program> {
    program: &'program GenericLIRProgram,
    functions: Vec<LLVMReadyFunction>,
    emitted_functions: HashSet<GenericLIRFunctionID>,
    linkage_spans: HashMap<String, Option<Span>>,
}

impl<'program> OrdinarySubsetAdapter<'program> {
    fn new(program: &'program GenericLIRProgram) -> Self {
        Self {
            program,
            functions: Vec::new(),
            emitted_functions: HashSet::new(),
            linkage_spans: HashMap::new(),
        }
    }

    fn prepare(mut self) -> Result<LLVMReadyProgram, LLVMCodeGenerationError> {
        for module in self.program.modules() {
            for binding_id in module.bindings() {
                let binding = self
                    .program
                    .binding(*binding_id)
                    .expect("module bindings belong to their generic LIR program");
                self.prepare_top_level_declaration(
                    binding.outermost_content(),
                    module.source_span(),
                )?;
            }
        }

        Ok(LLVMReadyProgram {
            functions: self.functions,
        })
    }

    fn prepare_top_level_declaration(
        &mut self,
        declaration_id: GenericLIRDeclarationID,
        module_span: Option<Span>,
    ) -> Result<(), LLVMCodeGenerationError> {
        let declaration = self
            .program
            .declaration(declaration_id)
            .expect("module declarations belong to their generic LIR program");

        match declaration.kind() {
            GenericLIRDeclarationKind::Function(function_id) => {
                if !self.emitted_functions.insert(function_id) {
                    return Ok(());
                }
                let function = self
                    .program
                    .function(function_id)
                    .expect("function content resolves its generic LIR template");
                let function = self.prepare_function(function, module_span)?;
                self.functions.push(function);
            }
            GenericLIRDeclarationKind::Generic(generic_id) => {
                let generic = self
                    .program
                    .generic(generic_id)
                    .expect("generic content resolves its generic LIR wrapper");
                if self.generic_wraps_executable_function(generic.inner_declaration()) {
                    return Err(capability_error(
                        "LLVM code generator cannot lower generic LIR templates before monomorphization",
                        "generic template requires the monomorphic LIR boundary",
                        generic.source_span().or(module_span),
                    ));
                }
                // Protocol and implementation telescopes are compile-time
                // declarations. They need no emitted definition until a call
                // selects one of their executable members.
            }
            GenericLIRDeclarationKind::Alias
            | GenericLIRDeclarationKind::Protocol(_)
            | GenericLIRDeclarationKind::FunctionRequirement(_)
            | GenericLIRDeclarationKind::Implementation(_)
            | GenericLIRDeclarationKind::BuiltinType(_)
            | GenericLIRDeclarationKind::KernelIntrinsic(_)
            | GenericLIRDeclarationKind::FunctionParameter { .. }
            | GenericLIRDeclarationKind::GenericParameter(_)
            | GenericLIRDeclarationKind::FunctionRequirementParameter { .. } => {}
        }

        Ok(())
    }

    fn generic_wraps_executable_function(&self, mut id: GenericLIRDeclarationID) -> bool {
        loop {
            let declaration = self
                .program
                .declaration(id)
                .expect("generic inner declarations belong to their generic LIR program");
            match declaration.kind() {
                GenericLIRDeclarationKind::Function(_) => return true,
                GenericLIRDeclarationKind::Generic(generic) => {
                    id = self
                        .program
                        .generic(generic)
                        .expect("nested generic content resolves its wrapper")
                        .inner_declaration();
                }
                _ => return false,
            }
        }
    }

    fn prepare_function(
        &mut self,
        function: &GenericLIRFunction,
        module_span: Option<Span>,
    ) -> Result<LLVMReadyFunction, LLVMCodeGenerationError> {
        let function_span = function
            .source_span()
            .or_else(|| self.declaration_span(function.declaration()))
            .or(module_span);
        let [block] = function.blocks() else {
            return Err(capability_error(
                "LLVM code generator cannot lower multi-block LIR functions yet",
                "function needs LLVM control-flow lowering",
                function_span,
            ));
        };

        let linkage_name = function.linkage_stem().to_owned();
        if self
            .linkage_spans
            .insert(linkage_name.clone(), function_span)
            .is_some()
        {
            return Err(capability_error(
                format!("LLVM code generator cannot create duplicate LLVM symbol `{linkage_name}`"),
                "another function with this LLVM symbol was already lowered",
                function_span,
            ));
        }

        let parameters = function
            .parameters()
            .iter()
            .enumerate()
            .map(|(ordinal, parameter)| {
                let span = self
                    .declaration_span(parameter.declaration())
                    .or(function_span);
                Ok(LLVMReadyParameter {
                    name: self
                        .declaration_name_option(parameter.declaration())
                        .unwrap_or_else(|| format!("argument{ordinal}")),
                    value: parameter.value(),
                    type_: self.prepare_type(parameter.type_(), span)?,
                })
            })
            .collect::<Result<Vec<_>, LLVMCodeGenerationError>>()?;
        let return_type = self.prepare_type(function.return_type(), function_span)?;

        let mut instructions = Vec::with_capacity(block.instructions().len());
        let mut defined_values = HashSet::with_capacity(block.instructions().len());
        for instruction in block.instructions() {
            let span = instruction
                .source_span()
                .or(block.source_span())
                .or(function_span);
            let ready = match instruction.kind() {
                GenericLIRInstructionKind::IntegerConstant(value) => {
                    let Ok(value) = i32::try_from(*value) else {
                        return Err(capability_error(
                            format!(
                                "LLVM code generator cannot encode integer literal `{value}` as i32"
                            ),
                            "LIR integer constant is not a signed Int32 value",
                            span,
                        ));
                    };
                    LLVMReadyInstruction::IntegerConstant {
                        result: instruction.result(),
                        value,
                        type_: self.prepare_type(instruction.result_type(), span)?,
                    }
                }
                GenericLIRInstructionKind::MaterializeCompileTimeTerm { .. } => {
                    return Err(capability_error(
                        "LLVM code generator cannot lower compile-time term materialization before monomorphization",
                        "compile-time value requires the monomorphic LIR boundary",
                        span,
                    ));
                }
                GenericLIRInstructionKind::Call { callable, .. } => {
                    let has_generic_context = match callable {
                        GenericLIRCallableReference::Function(reference) => !matches!(
                            self.program
                                .environment(reference.environment())
                                .expect("call environments belong to their generic LIR program")
                                .kind(),
                            GenericLIRSubstitutionEnvironmentKind::Empty
                        ),
                        GenericLIRCallableReference::KernelIntrinsic(_) => false,
                    };
                    if has_generic_context {
                        return Err(capability_error(
                            "LLVM code generator cannot lower calls with generic substitutions or evidence yet",
                            "call requires monomorphization before LLVM emission",
                            span,
                        ));
                    }
                    return Err(capability_error(
                        "LLVM code generator cannot lower direct LIR calls yet",
                        "direct call lowering requires the monomorphic LIR boundary",
                        span,
                    ));
                }
            };
            let inserted = defined_values.insert(instruction.result());
            assert!(
                inserted,
                "generic LIR function defines each value at most once"
            );
            instructions.push(ready);
        }

        let terminator_span = block
            .terminator()
            .source_span()
            .or(block.source_span())
            .or(function_span);
        let terminator = match block.terminator().kind() {
            GenericLIRTerminatorKind::Return(value) => {
                if parameters.iter().any(|parameter| parameter.value == *value) {
                    return Err(capability_error(
                        "LLVM code generator cannot lower LIR parameter values yet",
                        "parameter value lowering requires the monomorphic LIR boundary",
                        terminator_span,
                    ));
                }
                assert!(
                    defined_values.contains(value),
                    "generic LIR return references a value defined in its function"
                );
                LLVMReadyTerminator::Return(*value)
            }
        };

        Ok(LLVMReadyFunction {
            linkage_name,
            parameters,
            return_type,
            block: LLVMReadyBlock {
                name: block.name().to_owned(),
                instructions,
                terminator,
            },
        })
    }

    fn prepare_type(
        &self,
        type_: GenericLIRType,
        span: Option<Span>,
    ) -> Result<LLVMReadyType, LLVMCodeGenerationError> {
        let term = self
            .program
            .term(type_.term())
            .expect("generic LIR types resolve their term in the same program");
        match term.kind() {
            GenericLIRCompileTimeTermKind::Concrete(
                lace_ir::GenericLIRConcreteValue::BuiltinType(GenericLIRBuiltinType::Int32),
            ) => Ok(LLVMReadyType::Int32),
            GenericLIRCompileTimeTermKind::Binder(_)
            | GenericLIRCompileTimeTermKind::IntrinsicApplication { .. }
            | GenericLIRCompileTimeTermKind::Specialization { .. } => Err(capability_error(
                "LLVM code generator cannot lower symbolic generic LIR types before monomorphization",
                "symbolic type requires the monomorphic LIR boundary",
                span,
            )),
            _ => Err(capability_error(
                "LLVM code generator cannot lower this concrete LIR type yet",
                "type is outside the LLVM backend's Int32 subset",
                span,
            )),
        }
    }

    fn declaration_name_option(&self, id: GenericLIRDeclarationID) -> Option<String> {
        let declaration = self.program.declaration(id)?;
        Some(
            self.program
                .binding(declaration.binding())?
                .name()
                .text()?
                .to_owned(),
        )
    }

    fn declaration_span(&self, id: GenericLIRDeclarationID) -> Option<Span> {
        let declaration = self.program.declaration(id)?;
        let binding = self.program.binding(declaration.binding())?;
        match binding.origin() {
            GenericLIRBindingOrigin::Source {
                declaration_span, ..
            }
            | GenericLIRBindingOrigin::Prelude {
                declaration_span, ..
            } => Some(declaration_span),
            GenericLIRBindingOrigin::Synthesized {
                diagnostic_anchor, ..
            } => diagnostic_anchor,
            GenericLIRBindingOrigin::Kernel => None,
        }
    }
}

fn capability_error(
    message: impl Into<String>,
    label: impl Into<String>,
    span: Option<Span>,
) -> LLVMCodeGenerationError {
    let message = message.into();
    let label = label.into();
    match span {
        Some(span) => {
            LLVMCodeGenerationError::unsupported_code_generation_capability(vec![Diagnostic::new(
                Severity::Error,
                message,
                Label::new(span, label),
            )])
        }
        None => LLVMCodeGenerationError::unsupported_code_generation_capability_without_span(
            format!("{message}: {label}"),
        ),
    }
}
