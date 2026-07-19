//! The sealed, owner-independent LIR consumed by native backends.
//!
//! Generic LIR records symbolic templates and compile-time evidence. The
//! private type-specialization draft temporarily borrows those records while
//! cloning the reachable graph. This module is the publication boundary: it
//! copies only executable runtime facts into fresh owner-qualified identities.
//! Consequently a backend cannot observe binders, substitution frames,
//! abstract evidence, or compile-time materialization because none of those
//! concepts occur in the public monomorphic vocabulary.

use std::sync::atomic::{AtomicU64, Ordering};

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_source::Span;

use crate::specialization_plan_dump::format_witness;
use crate::type_specialization::{
    materialize_type_specializations, TypeSpecializationDraft, TypeSpecializedCallable,
    TypeSpecializedInstructionKind, TypeSpecializedTerminatorKind, TypeSpecializedType,
};
use crate::{
    plan_monomorphic_specializations, CanonicalSpecializationTermKind,
    CanonicalSpecializationValue, GenericLIRBuiltinType, GenericLIRKernelIntrinsic,
    GenericLIRProgram, MonomorphizationError, PlannedCallable, PlannedFunctionOrigin,
};

static NEXT_MONOMORPHIC_PROGRAM_ID: AtomicU64 = AtomicU64::new(1);

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct MonomorphicLIRProgramID(u64);

/// A function identity that resolves only in its owning monomorphic program.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct MonomorphicLIRFunctionID {
    owner: MonomorphicLIRProgramID,
    index: usize,
}

impl MonomorphicLIRFunctionID {
    const fn new(owner: MonomorphicLIRProgramID, index: usize) -> Self {
        Self { owner, index }
    }
}

/// An SSA value identity scoped to one exact monomorphic function instance.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct MonomorphicLIRValueID {
    function: MonomorphicLIRFunctionID,
    index: usize,
}

impl MonomorphicLIRValueID {
    const fn new(function: MonomorphicLIRFunctionID, index: usize) -> Self {
        Self { function, index }
    }

    /// Returns the exact monomorphic function that owns this SSA value.
    pub const fn function(self) -> MonomorphicLIRFunctionID {
        self.function
    }

    /// Returns the value's stable arena index within its owning function.
    pub const fn index(self) -> usize {
        self.index
    }
}

/// A complete runtime-only program produced atomically by monomorphization.
#[derive(Debug)]
pub struct MonomorphicLIRProgram {
    id: MonomorphicLIRProgramID,
    roots: Vec<MonomorphicLIRFunctionID>,
    functions: Vec<MonomorphicLIRFunction>,
}

impl MonomorphicLIRProgram {
    /// Returns the concrete entry roots selected by the generic-LIR root policy.
    pub fn roots(&self) -> &[MonomorphicLIRFunctionID] {
        &self.roots
    }

    /// Returns every reachable function in deterministic discovery order.
    pub fn functions(&self) -> &[MonomorphicLIRFunction] {
        &self.functions
    }

    /// Resolves an ID only when it belongs to this exact program owner.
    pub fn function(&self, id: MonomorphicLIRFunctionID) -> Option<&MonomorphicLIRFunction> {
        (id.owner == self.id)
            .then(|| self.functions.get(id.index))
            .flatten()
    }
}

/// Why one concrete function entered the reachable program.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MonomorphicLIRFunctionOrigin {
    /// The generic-LIR root policy selected the function directly.
    Root {
        /// Source location of the root declaration, when source-derived.
        source_span: Option<Span>,
    },
    /// A concrete direct call made the function reachable.
    Call {
        /// The already-monomorphized caller.
        caller: MonomorphicLIRFunctionID,
        /// Source location of the call instruction.
        source_span: Option<Span>,
    },
    /// A closed conformance table made a requirement implementation reachable.
    Evidence {
        /// The concrete function whose environment retained the conformance.
        consumer: MonomorphicLIRFunctionID,
        /// Best available source location for the evidence use.
        source_span: Option<Span>,
    },
}

/// One concrete function instance with no generic environment.
#[derive(Debug)]
pub struct MonomorphicLIRFunction {
    id: MonomorphicLIRFunctionID,
    display_name: String,
    linkage_name: String,
    origin: MonomorphicLIRFunctionOrigin,
    source_span: Option<Span>,
    evidence: Vec<MonomorphicLIRConformance>,
    parameters: Vec<MonomorphicLIRParameter>,
    return_type: MonomorphicLIRType,
    blocks: Vec<MonomorphicLIRBlock>,
}

impl MonomorphicLIRFunction {
    /// Returns this function's identity in the owning monomorphic program.
    pub const fn id(&self) -> MonomorphicLIRFunctionID {
        self.id
    }
    /// Returns the source-facing base name, which need not be unique.
    pub fn display_name(&self) -> &str {
        &self.display_name
    }
    /// Returns the deterministic, program-wide unique native linkage symbol.
    pub fn linkage_name(&self) -> &str {
        &self.linkage_name
    }
    /// Returns the first reachability reason recorded for this instance.
    pub const fn origin(&self) -> MonomorphicLIRFunctionOrigin {
        self.origin
    }
    /// Returns the function declaration's source location.
    pub const fn source_span(&self) -> Option<Span> {
        self.source_span
    }
    /// Returns closed conformance tables in enclosing-to-inner frame order.
    pub fn evidence(&self) -> &[MonomorphicLIRConformance] {
        &self.evidence
    }
    /// Returns runtime parameters in source signature order.
    pub fn parameters(&self) -> &[MonomorphicLIRParameter] {
        &self.parameters
    }
    /// Returns the concrete runtime result type.
    pub const fn return_type(&self) -> MonomorphicLIRType {
        self.return_type
    }
    /// Returns blocks in their LIR presentation order.
    pub fn blocks(&self) -> &[MonomorphicLIRBlock] {
        &self.blocks
    }
}

/// Closed conformance metadata retained for future static requirement calls.
#[derive(Debug)]
pub struct MonomorphicLIRConformance {
    description: String,
    requirement_targets: Vec<MonomorphicLIRCallable>,
}

impl MonomorphicLIRConformance {
    /// Returns a deterministic human-readable description for diagnostics and dumps.
    pub fn description(&self) -> &str {
        &self.description
    }
    /// Returns targets in protocol requirement declaration order.
    pub fn requirement_targets(&self) -> &[MonomorphicLIRCallable] {
        &self.requirement_targets
    }
}

/// One runtime function parameter and its entry SSA definition.
#[derive(Debug)]
pub struct MonomorphicLIRParameter {
    name: String,
    value: MonomorphicLIRValueID,
    type_: MonomorphicLIRType,
}

impl MonomorphicLIRParameter {
    /// Returns the source-facing parameter name or a deterministic fallback.
    pub fn name(&self) -> &str {
        &self.name
    }
    /// Returns the SSA value seeded from the matching native argument.
    pub const fn value(&self) -> MonomorphicLIRValueID {
        self.value
    }
    /// Returns the concrete runtime parameter type.
    pub const fn type_(&self) -> MonomorphicLIRType {
        self.type_
    }
}

/// Runtime types currently admitted by native monomorphization.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MonomorphicLIRType {
    /// A signed, two's-complement 32-bit integer.
    Int32,
}

/// One basic block with an explicit terminator.
#[derive(Debug)]
pub struct MonomorphicLIRBlock {
    name: String,
    source_span: Option<Span>,
    instructions: Vec<MonomorphicLIRInstruction>,
    terminator: MonomorphicLIRTerminator,
}

impl MonomorphicLIRBlock {
    /// Returns the diagnostic and LLVM block label.
    pub fn name(&self) -> &str {
        &self.name
    }
    /// Returns the source location from which this block was lowered.
    pub const fn source_span(&self) -> Option<Span> {
        self.source_span
    }
    /// Returns instructions in execution order.
    pub fn instructions(&self) -> &[MonomorphicLIRInstruction] {
        &self.instructions
    }
    /// Returns the mandatory final control-flow operation.
    pub const fn terminator(&self) -> &MonomorphicLIRTerminator {
        &self.terminator
    }
}

/// One executable instruction and its fresh SSA result.
#[derive(Debug)]
pub struct MonomorphicLIRInstruction {
    result: MonomorphicLIRValueID,
    result_type: MonomorphicLIRType,
    source_span: Option<Span>,
    kind: MonomorphicLIRInstructionKind,
}

impl MonomorphicLIRInstruction {
    /// Returns the value defined by this instruction.
    pub const fn result(&self) -> MonomorphicLIRValueID {
        self.result
    }
    /// Returns the concrete runtime type of the result.
    pub const fn result_type(&self) -> MonomorphicLIRType {
        self.result_type
    }
    /// Returns the source location of this operation, when source-derived.
    pub const fn source_span(&self) -> Option<Span> {
        self.source_span
    }
    /// Returns the executable operation.
    pub const fn kind(&self) -> &MonomorphicLIRInstructionKind {
        &self.kind
    }
}

/// Executable operations only; generic materialization has no counterpart.
#[derive(Debug)]
pub enum MonomorphicLIRInstructionKind {
    /// Materializes one signed Int32 constant.
    IntegerConstant(i32),
    /// Invokes an exact monomorphic function or compiler-known kernel operation.
    Call {
        /// The exact operation selected by semantic checking and specialization.
        callable: MonomorphicLIRCallable,
        /// Function-local SSA operands in parameter order.
        arguments: Vec<MonomorphicLIRValueID>,
    },
}

/// An exact executable call target with no overload or generic selection left.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MonomorphicLIRCallable {
    /// A function owned by the same sealed program.
    Function(MonomorphicLIRFunctionID),
    /// A compiler-known runtime operation.
    KernelIntrinsic(MonomorphicLIRKernelIntrinsic),
}

/// Compiler-known runtime operations admitted by sealed monomorphic LIR.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MonomorphicLIRKernelIntrinsic {
    /// Converts an Int32 operand to the platform `Int` representation.
    WidenInt32ToInt,
}

/// A block's mandatory final control-flow operation and source metadata.
#[derive(Debug)]
pub struct MonomorphicLIRTerminator {
    source_span: Option<Span>,
    kind: MonomorphicLIRTerminatorKind,
}

impl MonomorphicLIRTerminator {
    /// Returns the source location of the terminating operation.
    pub const fn source_span(&self) -> Option<Span> {
        self.source_span
    }
    /// Returns the final control-flow operation.
    pub const fn kind(&self) -> &MonomorphicLIRTerminatorKind {
        &self.kind
    }
}

/// Control-flow operations that end a monomorphic LIR block.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MonomorphicLIRTerminatorKind {
    /// Returns a function-local SSA value to the caller.
    Return(MonomorphicLIRValueID),
}

/// Plans, specializes, and seals one generic-LIR program as an atomic request.
pub fn monomorphize_lir(
    source: &GenericLIRProgram,
) -> Result<MonomorphicLIRProgram, MonomorphizationError> {
    let plan = plan_monomorphic_specializations(source).map_err(MonomorphizationError::from)?;
    let draft = materialize_type_specializations(source, &plan);
    seal_monomorphic_lir(&draft)
}

fn seal_monomorphic_lir(
    draft: &TypeSpecializationDraft<'_>,
) -> Result<MonomorphicLIRProgram, MonomorphizationError> {
    let raw = NEXT_MONOMORPHIC_PROGRAM_ID
        .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |next| {
            next.checked_add(1)
        })
        .expect("monomorphic LIR program identity space exhausted");
    let id = MonomorphicLIRProgramID(raw);
    let function_ids = draft
        .functions
        .iter()
        .enumerate()
        .map(|(index, _)| MonomorphicLIRFunctionID::new(id, index))
        .collect::<Vec<_>>();
    let roots = draft
        .roots
        .iter()
        .map(|root| {
            let function = draft
                .function(*root)
                .expect("a draft root belongs to its type-specialization draft");
            function_ids[function.planned_instance.index()]
        })
        .collect();
    let functions = draft
        .functions
        .iter()
        .enumerate()
        .map(|(index, function)| {
            let id = function_ids[index];
            let planned = draft
                .plan
                .instance(function.planned_instance)
                .expect("a draft function retains its planned instance");
            let source_function = draft
                .source
                .function(function.template)
                .expect("a draft function retains its source template");
            let display_name = draft
                .source
                .declaration(source_function.declaration())
                .and_then(|declaration| draft.source.binding(declaration.binding()))
                .and_then(|binding| binding.name().text())
                .unwrap_or("<anonymous>")
                .to_owned();
            let origin = seal_origin(planned.origin(), &function_ids);
            let function_span = function.source_span;
            let parameters = function
                .parameters
                .iter()
                .enumerate()
                .map(|(ordinal, parameter)| {
                    Ok(MonomorphicLIRParameter {
                        name: declaration_name(draft.source, parameter.source_declaration)
                            .map(str::to_owned)
                            .unwrap_or_else(|| format!("argument{ordinal}")),
                        value: MonomorphicLIRValueID::new(id, parameter.value.index()),
                        type_: seal_type(draft, parameter.type_, function_span)?,
                    })
                })
                .collect::<Result<Vec<_>, MonomorphizationError>>()?;
            let return_type = seal_type(draft, function.return_type, function_span)?;
            let evidence = planned
                .evidence()
                .iter()
                .map(|evidence| MonomorphicLIRConformance {
                    description: format_witness(draft.source, draft.plan, evidence.witness()),
                    requirement_targets: evidence
                        .requirement_targets()
                        .iter()
                        .map(|target| seal_planned_callable(*target, &function_ids))
                        .collect(),
                })
                .collect();
            let blocks = function
                .blocks
                .iter()
                .map(|block| {
                    let instructions = block
                        .instructions
                        .iter()
                        .map(|instruction| {
                            let span = instruction.source_span.or(block.source_span).or(function_span);
                            let result = MonomorphicLIRValueID::new(id, instruction.result.index());
                            let result_type = seal_type(draft, instruction.result_type, span)?;
                            let kind = match &instruction.kind {
                                TypeSpecializedInstructionKind::IntegerConstant(value) => {
                                    let value = i32::try_from(*value).map_err(|_| {
                                        readiness_error(
                                            format!("monomorphic LIR cannot encode integer `{value}` as Int32"),
                                            "this runtime constant is outside the signed Int32 range",
                                            span,
                                        )
                                    })?;
                                    MonomorphicLIRInstructionKind::IntegerConstant(value)
                                }
                                TypeSpecializedInstructionKind::Call { callable, arguments } => {
                                    MonomorphicLIRInstructionKind::Call {
                                        callable: match callable {
                                            TypeSpecializedCallable::Function(target) => {
                                                let target = draft.function(*target).expect(
                                                    "a specialized call target belongs to its draft",
                                                );
                                                MonomorphicLIRCallable::Function(
                                                    function_ids[target.planned_instance.index()],
                                                )
                                            }
                                            TypeSpecializedCallable::KernelIntrinsic(intrinsic) => {
                                                MonomorphicLIRCallable::KernelIntrinsic(
                                                    seal_kernel(*intrinsic),
                                                )
                                            }
                                        },
                                        arguments: arguments
                                            .iter()
                                            .map(|argument| {
                                                MonomorphicLIRValueID::new(id, argument.index())
                                            })
                                            .collect(),
                                    }
                                }
                            };
                            Ok(MonomorphicLIRInstruction {
                                result,
                                result_type,
                                source_span: instruction.source_span,
                                kind,
                            })
                        })
                        .collect::<Result<Vec<_>, MonomorphizationError>>()?;
                    let kind = match block.terminator.kind {
                        TypeSpecializedTerminatorKind::Return(value) => {
                            MonomorphicLIRTerminatorKind::Return(MonomorphicLIRValueID::new(
                                id,
                                value.index(),
                            ))
                        }
                    };
                    Ok(MonomorphicLIRBlock {
                        name: block.name.clone(),
                        source_span: block.source_span,
                        instructions,
                        terminator: MonomorphicLIRTerminator {
                            source_span: block.terminator.source_span,
                            kind,
                        },
                    })
                })
                .collect::<Result<Vec<_>, MonomorphizationError>>()?;
            Ok(MonomorphicLIRFunction {
                id,
                display_name,
                linkage_name: function.linkage_name.clone(),
                origin,
                source_span: function.source_span,
                evidence,
                parameters,
                return_type,
                blocks,
            })
        })
        .collect::<Result<Vec<_>, MonomorphizationError>>()?;
    let program = MonomorphicLIRProgram {
        id,
        roots,
        functions,
    };
    program.assert_structural_invariants();
    Ok(program)
}

fn seal_origin(
    origin: PlannedFunctionOrigin,
    functions: &[MonomorphicLIRFunctionID],
) -> MonomorphicLIRFunctionOrigin {
    match origin {
        PlannedFunctionOrigin::Root { source_span, .. } => {
            MonomorphicLIRFunctionOrigin::Root { source_span }
        }
        PlannedFunctionOrigin::Call {
            caller,
            source_span,
            ..
        } => MonomorphicLIRFunctionOrigin::Call {
            caller: functions[caller.index()],
            source_span,
        },
        PlannedFunctionOrigin::Evidence {
            consumer,
            source_span,
            ..
        } => MonomorphicLIRFunctionOrigin::Evidence {
            consumer: functions[consumer.index()],
            source_span,
        },
    }
}

fn seal_planned_callable(
    callable: PlannedCallable,
    functions: &[MonomorphicLIRFunctionID],
) -> MonomorphicLIRCallable {
    match callable {
        PlannedCallable::Function(function) => {
            MonomorphicLIRCallable::Function(functions[function.index()])
        }
        PlannedCallable::KernelIntrinsic(intrinsic) => {
            MonomorphicLIRCallable::KernelIntrinsic(seal_kernel(intrinsic))
        }
    }
}

fn seal_kernel(intrinsic: GenericLIRKernelIntrinsic) -> MonomorphicLIRKernelIntrinsic {
    match intrinsic {
        GenericLIRKernelIntrinsic::WidenInt32ToInt => {
            MonomorphicLIRKernelIntrinsic::WidenInt32ToInt
        }
    }
}

fn seal_type(
    draft: &TypeSpecializationDraft<'_>,
    type_: TypeSpecializedType,
    span: Option<Span>,
) -> Result<MonomorphicLIRType, MonomorphizationError> {
    let term = draft
        .plan
        .term(type_.term())
        .expect("a specialized runtime type belongs to its plan");
    match term.kind() {
        CanonicalSpecializationTermKind::Concrete(CanonicalSpecializationValue::BuiltinType(
            GenericLIRBuiltinType::Int32,
        )) => Ok(MonomorphicLIRType::Int32),
        _ => Err(readiness_error(
            "monomorphic LIR currently supports only Int32 runtime values",
            "this runtime type is outside the sealed Int32 subset",
            span,
        )),
    }
}

fn readiness_error(
    message: impl Into<String>,
    label: impl Into<String>,
    span: Option<Span>,
) -> MonomorphizationError {
    MonomorphizationError {
        diagnostics: vec![Diagnostic::new(
            Severity::Error,
            message,
            Label::new(
                span.expect("reachable monomorphic LIR has a diagnostic anchor"),
                label,
            ),
        )],
    }
}

fn declaration_name(
    program: &GenericLIRProgram,
    id: crate::GenericLIRDeclarationID,
) -> Option<&str> {
    program
        .declaration(id)
        .and_then(|declaration| program.binding(declaration.binding()))
        .and_then(|binding| binding.name().text())
}

impl MonomorphicLIRProgram {
    fn assert_structural_invariants(&self) {
        for (index, function) in self.functions.iter().enumerate() {
            assert_eq!(function.id, MonomorphicLIRFunctionID::new(self.id, index));
            let mut defined = function
                .parameters
                .iter()
                .map(|parameter| parameter.value)
                .collect::<std::collections::HashSet<_>>();
            for parameter in &function.parameters {
                assert_eq!(parameter.value.function, function.id);
            }
            for evidence in &function.evidence {
                for target in &evidence.requirement_targets {
                    if let MonomorphicLIRCallable::Function(target) = target {
                        self.function(*target)
                            .expect("monomorphic evidence targets its owning program");
                    }
                }
            }
            for block in &function.blocks {
                for instruction in &block.instructions {
                    assert_eq!(instruction.result.function, function.id);
                    if let MonomorphicLIRInstructionKind::Call {
                        callable,
                        arguments,
                    } = &instruction.kind
                    {
                        if let MonomorphicLIRCallable::Function(target) = callable {
                            self.function(*target)
                                .expect("a monomorphic call targets its owning program");
                        }
                        assert!(arguments.iter().all(|argument| {
                            argument.function == function.id && defined.contains(argument)
                        }));
                    }
                    assert!(defined.insert(instruction.result));
                }
                let MonomorphicLIRTerminatorKind::Return(value) = block.terminator.kind;
                assert_eq!(value.function, function.id);
                assert!(defined.contains(&value));
            }
        }
        for root in &self.roots {
            self.function(*root)
                .expect("a monomorphic root belongs to its program");
        }
    }
}
