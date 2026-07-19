#![allow(
    clippy::upper_case_acronyms,
    reason = "LIR, HIR, and ID are repository-wide spellings for compiler acronyms."
)]

//! Lowered intermediate representation for the early Lace compiler.
//!
//! This crate owns the boundary between checked HIR and the representation used
//! by backends. HIR is still close to the user's program: it preserves source
//! declarations, statement scraps, and semantic type handles. LIR is closer to
//! executable control flow: functions contain named basic blocks, non-terminator
//! instructions define explicit value IDs, and every block ends with a
//! terminator.
//!
//! The current LIR is intentionally small. It expresses the initial
//! value-returning function slice with explicit values and terminators, and it
//! rejects checked HIR that has no backend-facing encoding yet.
//! Representation-preserving coercions are different: semantic analysis has
//! already selected their evidence, so lowering erases their HIR wrapper and
//! preserves the operand value without rediscovering the type relation. A
//! user-defined conversion instead denotes an executable call carrying selected
//! conformance evidence and generic substitutions. Until those semantic values
//! have program-owned LIR encodings, lowering diagnoses the missing capability
//! at the coercion rather than silently erasing it.
//!

// Lowering sits between semantic analysis and backend code generation. Its
// dependencies therefore split three ways: diagnostics for unsupported lowered
// constructs, checked HIR as input, and source spans for preserving blame.

use std::collections::HashMap;
use std::error::Error;
use std::fmt::{self, Write};
use std::sync::atomic::{AtomicU64, Ordering};

use lace_diagnostics::{
    format_diagnostic_display, Diagnostic, DiagnosticDisplay, DiagnosticFormatter, Label, Severity,
};
use lace_sema::{
    BuiltinType, CheckedProgram, CheckedTypeTerm, DeclRef, HIRBlock, HIRDeclaration,
    HIRDiscardStatement, HIRExpression, HIRFunction, HIRIntegerLiteralExpression, HIRModule,
    HIRParameter, HIRReturnStatement, HIRStatement, HIRStatementScrapReference,
    TypeConvertibilityWitness, TypeData, TypeStore,
};
use lace_source::Span;

// # Lowering HIR to LIR
//
// **Lowering** consumes checked HIR and produces **LIR**, the first Lace
// representation shaped for backend code generation. Semantic analysis has
// already handled user-language errors, so poisoned HIR is a compiler invariant
// violation here. Missing LIR encodings are different: they are diagnostics
// about the compiler slice this backend path can currently lower.

// ## Public Phase Boundary
//
// Clients interact with lowering at compile-request granularity. A source
// document may yield several checked module chunks, but the backend path wants
// either every chunk lowered or the diagnostics for the chunks that cannot cross
// this phase boundary.

/// Lowers one checked semantic program into one backend-facing LIR program.
///
/// Successful semantic analysis is a precondition for this function. In
/// particular, HIR error expressions and poisoned checked types are compiler
/// invariant violations at this point, not recoverable Lace-language errors.
/// Unsupported-but-well-formed HIR is reported through `LoweringError`.
///
/// The complete [`CheckedProgram`] is the phase boundary because its type store
/// gives meaning to every semantic type handle in its HIR. Accepting detached
/// modules here would let a caller accidentally pair HIR from one program with
/// a matching structural address or interned index from another.
///
pub fn lower_checked_program(program: &CheckedProgram) -> Result<LIRProgram, LoweringError> {
    let program_id = LIRProgramID::fresh();
    let mut lowerer = HIRToLIRLowerer::new(program_id, program.types());

    // Function identity is fixed before any body is visited. Calls can therefore
    // select a later declaration or return to a body already being lowered
    // without depending on source order or recursive Rust references.
    //
    let preindexed = lowerer.preindex_program(program.modules());
    let functions = preindexed
        .functions
        .iter()
        .filter_map(|function| lowerer.lower_function(function))
        .collect();

    lowerer.finish(LIRProgram {
        id: program_id,
        modules: preindexed.modules,
        functions,
    })
}

/// Formats one complete LIR program as a simple debug tree.
///
/// The dump is intended for tests and early compiler debugging, not as a stable
/// interchange format.
///
pub fn dump_lir_program(program: &LIRProgram) -> String {
    let mut dumper = LIRTreeDumper::new(program);

    for module in program.modules() {
        dumper.dump_module(module);
    }

    dumper.finish()
}

/// Formats one module through the program that owns its function definitions.
///
/// The textual form follows LIR structure rather than source syntax. It is a
/// cheap observation point for behavior tests; it is not part of the Lace
/// language surface.
///
pub fn dump_lir_module(program: &LIRProgram, module: &LIRModule) -> String {
    let mut dumper = LIRTreeDumper::new(program);

    dumper.dump_module(module);
    dumper.finish()
}

// ## Representation
//
// LIR keeps modules and functions as backend compilation units, then switches
// function bodies to executable structure. Blocks own ordered value definitions
// and exactly one terminator, while signatures use concrete lowered types
// instead of semantic handles.

/// Complete LIR owned by one lowering request.
///
/// Function definitions live once in this arena. Modules and call instructions
/// carry program-owned IDs into that arena, which makes forward references and
/// recursion ordinary graph edges rather than borrowed Rust structure.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LIRProgram {
    id: LIRProgramID,
    modules: Vec<LIRModule>,
    functions: Vec<LIRFunction>,
}

impl LIRProgram {
    /// Returns lowered modules in source chunk order.
    ///
    pub fn modules(&self) -> &[LIRModule] {
        &self.modules
    }

    /// Returns program-owned function definitions in source order.
    ///
    pub fn functions(&self) -> &[LIRFunction] {
        &self.functions
    }

    /// Resolves a function identity owned by this exact LIR program.
    ///
    /// IDs from another lowering request and unknown indexes return `None`.
    ///
    pub fn function(&self, id: LIRFunctionID) -> Option<&LIRFunction> {
        if id.program != self.id {
            return None;
        }

        self.functions.get(id.index)
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct LIRProgramID(u64);

impl LIRProgramID {
    fn fresh() -> Self {
        static NEXT_PROGRAM_ID: AtomicU64 = AtomicU64::new(1);

        let id = NEXT_PROGRAM_ID
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |next| {
                next.checked_add(1)
            })
            .expect("LIR program identity space exhausted");

        Self(id)
    }
}

/// Stable identity of one function definition in an [`LIRProgram`].
///
/// The owner component prevents a function selected from one compile request
/// from accidentally resolving to the same arena index in another request.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct LIRFunctionID {
    program: LIRProgramID,
    index: usize,
}

impl LIRFunctionID {
    /// Returns the zero-based function index within the owning program.
    ///
    pub fn index(self) -> usize {
        self.index
    }
}

/// LIR membership for one checked module chunk.
///
/// A module preserves its source span and ordered function IDs. Definitions
/// remain in the enclosing program so calls across module chunks use the same
/// identity and lookup operation as calls within one chunk.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LIRModule {
    span: Span,
    function_ids: Vec<LIRFunctionID>,
}

impl LIRModule {
    /// Returns the source span covered by this module.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns member functions in source declaration order.
    ///
    pub fn function_ids(&self) -> &[LIRFunctionID] {
        &self.function_ids
    }
}

/// LIR for a function with explicit basic blocks.
///
/// Functions keep their source-level name and lowered signature, then present
/// their executable body as a sequence of basic blocks. The present lowerer
/// emits one `entry` block, and consumers still treat the body as a block list.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LIRFunction {
    id: LIRFunctionID,
    span: Span,
    display_name: String,
    linkage_name: String,
    parameters: Vec<LIRParameter>,
    return_type: LIRType,
    blocks: Vec<LIRBlock>,
}

impl LIRFunction {
    /// Returns this definition's stable identity in its owning program.
    ///
    pub fn id(&self) -> LIRFunctionID {
        self.id
    }

    /// Returns the source span covered by this function.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the source-facing function name used in diagnostics and dumps.
    ///
    pub fn display_name(&self) -> &str {
        &self.display_name
    }

    /// Returns the collision-free symbol used for backend linkage.
    ///
    pub fn linkage_name(&self) -> &str {
        &self.linkage_name
    }

    /// Returns lowered positional parameters in declaration order.
    ///
    pub fn parameters(&self) -> &[LIRParameter] {
        &self.parameters
    }

    /// Returns the lowered function result type.
    ///
    pub fn return_type(&self) -> LIRType {
        self.return_type
    }

    /// Returns basic blocks in layout order.
    ///
    /// The first lowering slice emits exactly one `entry` block.
    ///
    pub fn blocks(&self) -> &[LIRBlock] {
        &self.blocks
    }
}

/// LIR for a lowered positional function parameter.
///
/// Parameters are part of the backend-facing function signature. The early
/// language slice has positional, unlabeled parameters, so LIR records the
/// source-facing internal name, its function-owned value, and its concrete
/// lowered type.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LIRParameter {
    span: Span,
    name: String,
    value: LIRValueID,
    parameter_type: LIRType,
}

impl LIRParameter {
    /// Returns the source span covered by this parameter.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the parameter name.
    ///
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns the function-local value supplied for this parameter.
    ///
    pub fn value(&self) -> LIRValueID {
        self.value
    }

    /// Returns the lowered parameter type.
    ///
    pub fn parameter_type(&self) -> LIRType {
        self.parameter_type
    }
}

/// Concrete type known to LIR and backend code generation.
///
/// HIR refers to semantic type handles. LIR uses a closed, backend-facing type
/// enum so later phases can pattern-match on representation choices directly.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LIRType {
    /// Signed 32-bit integer.
    ///
    Int32,
}

impl DiagnosticDisplay for LIRType {
    fn fmt_diagnostic(&self, formatter: &mut DiagnosticFormatter<'_>) -> fmt::Result {
        match self {
            LIRType::Int32 => formatter.write_str("Int32"),
        }
    }
}

/// Stable handle for an SSA-like LIR value inside one function.
///
/// Value IDs are local to one function. They identify both incoming parameter
/// values and instruction results, allowing instructions and terminators to use
/// either kind without carrying Rust references through the IR.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct LIRValueID {
    function: LIRFunctionID,
    index: usize,
}

impl LIRValueID {
    /// Returns the function whose value namespace owns this identity.
    ///
    pub fn function(self) -> LIRFunctionID {
        self.function
    }

    /// Returns the zero-based value index inside its function.
    ///
    pub fn index(self) -> usize {
        self.index
    }
}

/// LIR for a basic block with an explicit terminator.
///
/// A block's instruction list deliberately excludes its terminator. This mirrors
/// the standard compiler invariant that control-flow transfer is the final
/// operation in a block.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LIRBlock {
    span: Span,
    name: String,
    instructions: Vec<LIRInstruction>,
    terminator: LIRTerminator,
}

impl LIRBlock {
    /// Returns the source span covered by the HIR block that produced this LIR block.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the block label.
    ///
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns non-terminator instructions in order.
    ///
    pub fn instructions(&self) -> &[LIRInstruction] {
        &self.instructions
    }

    /// Returns the explicit block terminator.
    ///
    pub fn terminator(&self) -> &LIRTerminator {
        &self.terminator
    }
}

/// Non-terminator LIR instructions.
///
/// Each instruction currently defines exactly one value. That is enough for the
/// first expression-lowering slice and keeps value numbering obvious in the
/// debug dump.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LIRInstruction {
    /// Defines an integer constant value.
    ///
    IntegerConstant(LIRIntegerConstantInstruction),
    /// Calls one directly selected function with ordered runtime operands.
    ///
    Call(LIRCallInstruction),
}

impl LIRInstruction {
    /// Returns the value defined by this instruction.
    ///
    pub fn result(&self) -> LIRValueID {
        match self {
            LIRInstruction::IntegerConstant(instruction) => instruction.result(),
            LIRInstruction::Call(instruction) => instruction.result(),
        }
    }
}

/// LIR instruction that defines an integer constant.
///
/// The instruction preserves the literal spelling because HIR has not yet
/// normalized integer constants. Its value type records the concrete integer
/// encoding selected by lowering.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LIRIntegerConstantInstruction {
    span: Span,
    result: LIRValueID,
    text: String,
    value_type: LIRType,
}

impl LIRIntegerConstantInstruction {
    /// Returns the source span covered by the integer literal.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the value defined by this constant instruction.
    ///
    pub fn result(&self) -> LIRValueID {
        self.result
    }

    /// Returns the original integer literal spelling.
    ///
    pub fn text(&self) -> &str {
        &self.text
    }

    /// Returns the lowered type of the produced integer value.
    ///
    pub fn value_type(&self) -> LIRType {
        self.value_type
    }
}

/// LIR instruction for a direct call selected by semantic analysis.
///
/// The callee is a program-owned function identity rather than source text.
/// Arguments and the result are function-local value identities, so nested
/// calls preserve evaluation order and data flow without embedding HIR nodes.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LIRCallInstruction {
    span: Span,
    result: LIRValueID,
    callee: LIRFunctionID,
    arguments: Vec<LIRValueID>,
    value_type: LIRType,
}

impl LIRCallInstruction {
    /// Returns the source span covered by the call expression.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the value defined by this call.
    ///
    pub fn result(&self) -> LIRValueID {
        self.result
    }

    /// Returns the selected program-owned callee.
    ///
    pub fn callee(&self) -> LIRFunctionID {
        self.callee
    }

    /// Returns runtime argument values in parameter order.
    ///
    pub fn arguments(&self) -> &[LIRValueID] {
        &self.arguments
    }

    /// Returns the lowered type of the call result.
    ///
    pub fn value_type(&self) -> LIRType {
        self.value_type
    }
}

/// Terminator instructions that end LIR basic blocks.
///
/// Terminators are separate from ordinary instructions so every block exposes
/// its control-transfer operation without scanning its value definitions.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LIRTerminator {
    /// Returns from the current function.
    ///
    Return(LIRReturnTerminator),
}

impl LIRTerminator {
    /// Returns the source span that produced this terminator.
    ///
    pub fn span(&self) -> Span {
        match self {
            LIRTerminator::Return(terminator) => terminator.span(),
        }
    }
}

/// LIR return terminator.
///
/// The present LIR type system has only value-returning functions, so every
/// return terminator names the value it returns.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LIRReturnTerminator {
    span: Span,
    value: LIRValueID,
}

impl LIRReturnTerminator {
    /// Returns the source span covered by the HIR return statement.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the value returned from the function.
    ///
    pub fn value(&self) -> LIRValueID {
        self.value
    }
}

/// Error returned when lowering cannot produce complete LIR.
///
/// Diagnostics here describe backend-facing lowering failures, such as an HIR
/// type that exists semantically but has not yet been assigned an LIR encoding.
/// Violations of semantic-analysis invariants panic instead of being wrapped in
/// this error.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LoweringError {
    diagnostics: Vec<Diagnostic>,
}

impl LoweringError {
    /// Returns structured diagnostics emitted by lowering.
    ///
    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }
}

impl fmt::Display for LoweringError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.diagnostics.as_slice() {
            [] => formatter.write_str("lowering failed"),
            [diagnostic] => write!(formatter, "lowering failed: {}", diagnostic.message()),
            diagnostics => write!(
                formatter,
                "lowering failed with {} diagnostics",
                diagnostics.len()
            ),
        }
    }
}

impl Error for LoweringError {}

// ## Lowering HIR Into LIR
//
// The lowerer preindexes program structure, then walks function bodies in source
// order and records diagnostics for the whole request. Its transient arenas may
// be incomplete after a failed body, but `finish` publishes only an entirely
// successful program; callers otherwise receive every unsupported construct
// discovered during the pass and no partial LIR.
//

struct PreindexedProgram<'hir> {
    modules: Vec<LIRModule>,
    functions: Vec<PreindexedFunction<'hir>>,
}

struct PreindexedFunction<'hir> {
    id: LIRFunctionID,
    linkage_name: String,
    hir: &'hir HIRFunction,
}

struct LoweredParameters {
    parameters: Vec<LIRParameter>,
    values_by_declaration: HashMap<DeclRef, LIRValueID>,
}

/// Allocates every value identity in one function-wide namespace.
///
/// Parameters and instruction results draw from the same allocator so their
/// numbering cannot collide when a body starts emitting executable values.
struct FunctionValueAllocator {
    function: LIRFunctionID,
    next_index: usize,
}

impl FunctionValueAllocator {
    fn new(function: LIRFunctionID) -> Self {
        Self {
            function,
            next_index: 0,
        }
    }

    fn next(&mut self) -> LIRValueID {
        let value = LIRValueID {
            function: self.function,
            index: self.next_index,
        };
        self.next_index += 1;
        value
    }
}

struct HIRToLIRLowerer<'program> {
    program_id: LIRProgramID,
    types: &'program TypeStore,
    diagnostics: Vec<Diagnostic>,
    function_ids: HashMap<DeclRef, LIRFunctionID>,
}

impl<'program> HIRToLIRLowerer<'program> {
    fn new(program_id: LIRProgramID, types: &'program TypeStore) -> Self {
        Self {
            program_id,
            types,
            diagnostics: Vec::new(),
            function_ids: HashMap::new(),
        }
    }

    /// Allocates identities for every ordinary definition before lowering bodies.
    ///
    /// Module membership and call targets share this identity allocation.
    /// Generic wrappers remain outside the ordinary arena until generic LIR can
    /// preserve their binders.
    fn preindex_program<'hir>(&mut self, modules: &'hir [HIRModule]) -> PreindexedProgram<'hir> {
        let mut name_counts = HashMap::<String, usize>::new();
        let mut valid_entries = Vec::new();
        for declaration in modules.iter().flat_map(HIRModule::declarations) {
            if let HIRDeclaration::Function(function) = declaration {
                *name_counts.entry(function.name().to_owned()).or_default() += 1;
                if self.is_valid_entry_function(function) {
                    valid_entries.push(function.declaration());
                }
            }
        }
        let unique_entry = valid_entries.as_slice();

        let mut overload_ordinals = HashMap::<String, usize>::new();
        let mut preindexed_functions = Vec::new();
        let mut lir_modules = Vec::with_capacity(modules.len());

        for module in modules {
            let mut function_ids = Vec::new();

            for declaration in module.declarations() {
                let HIRDeclaration::Function(function) = declaration else {
                    let HIRDeclaration::Generic(generic) = declaration else {
                        unreachable!("HIR declarations have two exhaustive variants")
                    };

                    // Generic HIR cannot be flattened into an ordinary
                    // function identity. Preserve the established capability
                    // diagnostic at the wrapper without inspecting its body.
                    //
                    self.diagnostics.push(Diagnostic::new(
                        Severity::Error,
                        format!(
                        "generic declaration `{}` cannot be lowered until monomorphization is implemented",
                        generic.name()
                    ),
                    Label::new(
                        generic.name_span(),
                        "generic HIR cannot cross the LIR boundary yet",
                        ),
                    ));

                    continue;
                };

                let id = LIRFunctionID {
                    program: self.program_id,
                    index: preindexed_functions.len(),
                };
                let display_name = function.name().to_owned();
                let overload_ordinal = overload_ordinals.entry(display_name.clone()).or_default();
                let is_unique_entry =
                    matches!(unique_entry, [entry] if *entry == function.declaration());
                let linkage_name = if is_unique_entry {
                    // Only the unique ABI-compatible entry declaration owns
                    // the process symbol. Other `main` overloads remain
                    // ordinary, mangled Lace functions.
                    "main".to_owned()
                } else if display_name != "main" && name_counts[&display_name] == 1 {
                    display_name.clone()
                } else {
                    format!("{display_name}.overload.{overload_ordinal}")
                };
                *overload_ordinal += 1;

                let previous = self.function_ids.insert(function.declaration(), id);
                assert!(
                    previous.is_none(),
                    "one exact HIR function declaration receives one LIR identity"
                );
                function_ids.push(id);
                preindexed_functions.push(PreindexedFunction {
                    id,
                    linkage_name,
                    hir: function,
                });
            }

            lir_modules.push(LIRModule {
                span: module.span(),
                function_ids,
            });
        }

        PreindexedProgram {
            modules: lir_modules,
            functions: preindexed_functions,
        }
    }

    fn is_valid_entry_function(&self, function: &HIRFunction) -> bool {
        function.name() == "main"
            && function.parameters().is_empty()
            && function.return_type() == self.types.int32()
    }

    fn lower_function(&mut self, preindexed: &PreindexedFunction<'_>) -> Option<LIRFunction> {
        let function = preindexed.hir;
        let diagnostics_before = self.diagnostics.len();
        let mut values = FunctionValueAllocator::new(preindexed.id);
        let parameters = self.lower_parameters(&mut values, function.parameters());
        let return_type = self.lower_semantic_type(function.return_type(), function.name_span())?;

        if self.diagnostics.len() != diagnostics_before {
            return None;
        }

        let mut entry_block = EntryBlockBuilder::new(
            function.body().span(),
            parameters.values_by_declaration,
            &mut values,
        );

        // The statement subset has no branches or storage-producing local
        // bindings, so every checked body contributes to one `entry` block.
        // Discards sequence initializer evaluation without naming its result;
        // scrap references supply checked statements rather than runtime edges.
        //
        entry_block.extend_from_hir_block(function.body(), self);

        if self.diagnostics.len() != diagnostics_before {
            return None;
        }

        let block = entry_block.finish(self)?;

        if self.diagnostics.len() == diagnostics_before {
            Some(LIRFunction {
                id: preindexed.id,
                span: function.span(),
                display_name: function.name().to_owned(),
                linkage_name: preindexed.linkage_name.clone(),
                parameters: parameters.parameters,
                return_type,
                blocks: vec![block],
            })
        } else {
            None
        }
    }

    fn lower_parameters(
        &mut self,
        values: &mut FunctionValueAllocator,
        parameters: &[HIRParameter],
    ) -> LoweredParameters {
        let mut lowered = Vec::with_capacity(parameters.len());
        let mut values_by_declaration = HashMap::with_capacity(parameters.len());

        for parameter in parameters {
            let Some(parameter_type) =
                self.lower_semantic_type(parameter.checked_type(), parameter.name_span())
            else {
                continue;
            };
            let value = values.next();
            let previous = values_by_declaration.insert(parameter.declaration(), value);
            assert!(
                previous.is_none(),
                "one HIR parameter declaration receives one LIR value"
            );

            lowered.push(LIRParameter {
                span: parameter.span(),
                name: parameter.name().to_owned(),
                value,
                parameter_type,
            });
        }

        LoweredParameters {
            parameters: lowered,
            values_by_declaration,
        }
    }

    fn lower_semantic_type(
        &mut self,
        checked_type: CheckedTypeTerm,
        label_span: Span,
    ) -> Option<LIRType> {
        assert!(
            !checked_type.contains_error(),
            "poisoned checked types must not reach LIR lowering"
        );
        let type_data = self
            .types
            .data(checked_type.type_id())
            .expect("HIR type identities must belong to the checked program being lowered");

        if matches!(type_data, TypeData::Builtin(BuiltinType::Int32)) {
            return Some(LIRType::Int32);
        }

        self.diagnostics.push(Diagnostic::new(
            Severity::Error,
            format!(
                "unsupported HIR type `{}`",
                format_diagnostic_display(&self.types.display(checked_type))
            ),
            Label::new(label_span, "type cannot be lowered yet"),
        ));

        None
    }

    fn finish<T>(self, value: T) -> Result<T, LoweringError> {
        if self.diagnostics.is_empty() {
            Ok(value)
        } else {
            Err(LoweringError {
                diagnostics: self.diagnostics,
            })
        }
    }
}

struct EntryBlockBuilder<'values> {
    block_span: Span,
    parameter_values: HashMap<DeclRef, LIRValueID>,
    values: &'values mut FunctionValueAllocator,
    instructions: Vec<LIRInstruction>,
    terminator: Option<LIRTerminator>,
}

impl<'values> EntryBlockBuilder<'values> {
    fn new(
        block_span: Span,
        parameter_values: HashMap<DeclRef, LIRValueID>,
        values: &'values mut FunctionValueAllocator,
    ) -> Self {
        Self {
            block_span,
            parameter_values,
            values,
            instructions: Vec::new(),
            terminator: None,
        }
    }

    fn extend_from_hir_block(&mut self, block: &HIRBlock, lowerer: &mut HIRToLIRLowerer<'_>) {
        for statement in block.statements() {
            self.extend_from_hir_statement(statement, lowerer);
        }
    }

    fn extend_from_hir_statement(
        &mut self,
        statement: &HIRStatement,
        lowerer: &mut HIRToLIRLowerer<'_>,
    ) {
        match statement {
            HIRStatement::Discard(statement) => self.lower_discard_statement(statement, lowerer),
            HIRStatement::Return(statement) => self.lower_return_statement(statement, lowerer),
            HIRStatement::ScrapReference(statement) => {
                self.lower_statement_scrap_reference(statement, lowerer);
            }
        }
    }

    fn lower_discard_statement(
        &mut self,
        statement: &HIRDiscardStatement,
        lowerer: &mut HIRToLIRLowerer<'_>,
    ) {
        if !self.require_open_terminator(statement.span(), lowerer) {
            return;
        }

        // Semantic analysis has already selected the initializer's meaning and
        // type. Lowering preserves its evaluation, including future side
        // effects, and discards only the resulting value ID. A separate LIR
        // discard instruction would add no runtime operation or checked fact.
        let _ = self.lower_expression(statement.initializer(), lowerer);
    }

    fn lower_return_statement(
        &mut self,
        statement: &HIRReturnStatement,
        lowerer: &mut HIRToLIRLowerer<'_>,
    ) {
        if !self.require_open_terminator(statement.span(), lowerer) {
            return;
        }

        // A return statement becomes the entry block terminator only if its
        // returned expression lowered cleanly. If expression lowering reports a
        // diagnostic, the enclosing function is discarded along with the partial
        // block.
        //
        let diagnostics_before = lowerer.diagnostics.len();
        let Some(value) = self.lower_expression(statement.expression(), lowerer) else {
            return;
        };

        if lowerer.diagnostics.len() == diagnostics_before {
            self.terminator = Some(LIRTerminator::Return(LIRReturnTerminator {
                span: statement.span(),
                value,
            }));
        }
    }

    fn lower_statement_scrap_reference(
        &mut self,
        statement: &HIRStatementScrapReference,
        lowerer: &mut HIRToLIRLowerer<'_>,
    ) {
        if !self.require_open_terminator(statement.span(), lowerer) {
            return;
        }

        // Resolved scraps are presentation, not control flow. Lowering appends
        // each checked definition body at the reference site, preserving the
        // order semantic analysis already accepted.
        //
        for body in statement.definition_bodies() {
            self.extend_from_hir_block(body, lowerer);
        }
    }

    fn lower_expression(
        &mut self,
        expression: &HIRExpression,
        lowerer: &mut HIRToLIRLowerer<'_>,
    ) -> Option<LIRValueID> {
        match expression {
            HIRExpression::Error(_) => {
                panic!("HIR error expressions must not reach LIR lowering")
            }
            HIRExpression::IntegerLiteral(expression) => {
                self.lower_integer_literal_expression(expression, lowerer)
            }
            HIRExpression::Coercion(expression) => {
                // Identity and true-subtype witnesses prove representation
                // preservation before HIR reaches this phase, so their wrappers
                // erase to the recursively lowered operand. A user-defined
                // witness instead names executable conversion evidence. It must
                // become an explicit call once generic substitutions and their
                // conversion evidence cross the LIR boundary; recursing into only
                // its operand would silently change program meaning.
                match expression.witness() {
                    TypeConvertibilityWitness::Identity(_)
                    | TypeConvertibilityWitness::TrueSubtype(_) => {
                        self.lower_expression(expression.operand(), lowerer)
                    }
                    TypeConvertibilityWitness::UserDefined(_) => {
                        lowerer.diagnostics.push(Diagnostic::new(
                            Severity::Error,
                            "user-defined implicit conversion cannot be lowered yet",
                            Label::new(
                                expression.span(),
                                "LIR conversion calls are not implemented yet",
                            ),
                        ));

                        None
                    }
                }
            }
            HIRExpression::ParameterReference(expression) => Some(
                *self
                    .parameter_values
                    .get(&expression.declaration())
                    .expect("checked parameter references resolve in their function values"),
            ),
            HIRExpression::Call(expression) => {
                let Some(callee) = lowerer.function_ids.get(&expression.callee()).copied() else {
                    lowerer.diagnostics.push(Diagnostic::new(
                        Severity::Error,
                        format!(
                            "call target `{}` does not have an ordinary LIR definition",
                            expression.callee_name()
                        ),
                        Label::new(
                            expression.callee_span(),
                            "the selected declaration requires generic lowering",
                        ),
                    ));

                    return None;
                };
                let mut arguments = Vec::with_capacity(expression.arguments().len());
                for argument in expression.arguments() {
                    arguments.push(self.lower_expression(argument, lowerer)?);
                }
                let value_type =
                    lowerer.lower_semantic_type(expression.checked_type(), expression.span())?;
                let result = self.next_value();

                self.instructions
                    .push(LIRInstruction::Call(LIRCallInstruction {
                        span: expression.span(),
                        result,
                        callee,
                        arguments,
                        value_type,
                    }));

                Some(result)
            }
        }
    }

    fn lower_integer_literal_expression(
        &mut self,
        expression: &HIRIntegerLiteralExpression,
        lowerer: &mut HIRToLIRLowerer<'_>,
    ) -> Option<LIRValueID> {
        let value_type =
            lowerer.lower_semantic_type(expression.checked_type(), expression.span())?;
        let result = self.next_value();

        self.instructions.push(LIRInstruction::IntegerConstant(
            LIRIntegerConstantInstruction {
                span: expression.span(),
                result,
                text: expression.text().to_owned(),
                value_type,
            },
        ));

        Some(result)
    }

    fn next_value(&mut self) -> LIRValueID {
        self.values.next()
    }

    fn require_open_terminator(&mut self, span: Span, lowerer: &mut HIRToLIRLowerer<'_>) -> bool {
        if self.terminator.is_none() {
            return true;
        }

        // In this one-block lowering strategy, a terminator closes the only
        // executable path through the function body. Any later statement is
        // therefore unreachable in LIR, regardless of how it appeared in HIR.
        //
        lowerer.diagnostics.push(Diagnostic::new(
            Severity::Error,
            "statement is unreachable after an LIR terminator",
            Label::new(span, "unreachable statement"),
        ));

        false
    }

    fn finish(self, lowerer: &mut HIRToLIRLowerer<'_>) -> Option<LIRBlock> {
        let Some(terminator) = self.terminator else {
            lowerer.diagnostics.push(Diagnostic::new(
                Severity::Error,
                "function body did not produce an LIR terminator",
                Label::new(self.block_span, "expected a return terminator"),
            ));

            return None;
        };

        Some(LIRBlock {
            span: self.block_span,
            name: "entry".to_owned(),
            instructions: self.instructions,
            terminator,
        })
    }
}

// ## Debug Tree Dumps
//
// A **debug dump** renders public LIR structure for tests and inspection. The
// text is a view over the IR, not a second representation, so the dumper stays
// close to accessors and avoids exposing private lowering state.
//

struct LIRTreeDumper<'program> {
    program: &'program LIRProgram,
    output: String,
    indent: usize,
}

impl<'program> LIRTreeDumper<'program> {
    fn new(program: &'program LIRProgram) -> Self {
        Self {
            program,
            output: String::new(),
            indent: 0,
        }
    }

    fn finish(self) -> String {
        self.output
    }

    fn dump_module(&mut self, module: &LIRModule) {
        self.line("module");
        self.indented(|dumper| {
            for id in module.function_ids() {
                let function = dumper
                    .program
                    .function(*id)
                    .expect("module function IDs belong to their LIR program");
                dumper.dump_function(function);
            }
        });
    }

    fn dump_function(&mut self, function: &LIRFunction) {
        if function.parameters().is_empty() {
            self.line(format_args!(
                "function {} -> {}",
                function.display_name(),
                format_diagnostic_display(&function.return_type())
            ));
        } else {
            let parameters = function
                .parameters()
                .iter()
                .map(|parameter| {
                    format!(
                        "{}: {}",
                        parameter.name(),
                        format_diagnostic_display(&parameter.parameter_type())
                    )
                })
                .collect::<Vec<_>>()
                .join(", ");

            self.line(format_args!(
                "function {}({parameters}) -> {}",
                function.display_name(),
                format_diagnostic_display(&function.return_type())
            ));
        }
        self.indented(|dumper| {
            for block in function.blocks() {
                dumper.dump_block(block);
            }
        });
    }

    fn dump_block(&mut self, block: &LIRBlock) {
        self.line(format_args!("block {}", block.name()));
        self.indented(|dumper| {
            for instruction in block.instructions() {
                dumper.dump_instruction(instruction);
            }

            dumper.dump_terminator(block.terminator());
        });
    }

    fn dump_instruction(&mut self, instruction: &LIRInstruction) {
        match instruction {
            LIRInstruction::IntegerConstant(instruction) => self.line(format_args!(
                "{} = integer {} : {}",
                value_name(instruction.result()),
                instruction.text(),
                format_diagnostic_display(&instruction.value_type())
            )),
            LIRInstruction::Call(instruction) => {
                let callee = self
                    .program
                    .function(instruction.callee())
                    .expect("call target IDs belong to their LIR program");
                let arguments = instruction
                    .arguments()
                    .iter()
                    .map(|argument| value_name(*argument))
                    .collect::<Vec<_>>()
                    .join(", ");
                self.line(format_args!(
                    "{} = call {}({arguments}) : {}",
                    value_name(instruction.result()),
                    callee.display_name(),
                    format_diagnostic_display(&instruction.value_type()),
                ));
            }
        }
    }

    fn dump_terminator(&mut self, terminator: &LIRTerminator) {
        match terminator {
            LIRTerminator::Return(terminator) => {
                self.line(format_args!("return {}", value_name(terminator.value())));
            }
        }
    }

    fn indented(&mut self, write_nested: impl FnOnce(&mut Self)) {
        self.indent += 1;
        write_nested(self);
        self.indent -= 1;
    }

    fn line(&mut self, line: impl fmt::Display) {
        for _ in 0..self.indent {
            self.output.push_str("  ");
        }

        writeln!(&mut self.output, "{line}").expect("writing to a string should not fail");
    }
}

fn value_name(value: LIRValueID) -> String {
    format!("%{}", value.index())
}

// ## Tests
//
// Tests drive lowering through parsed and checked snippets. They inspect public
// LIR accessors for behavior and use dump text sparingly, only to keep the
// inspection view aligned with the structure it claims to render.
//

#[cfg(test)]
mod tests {
    use super::*;
    use lace_literate::{DocumentCodeBlock, TokenRange};
    use lace_sema::{check_module, check_module_with_scraps};
    use lace_source::{BytePosition, SourceManager};
    use lace_syntax::{
        DeclarationSyntax, ModuleSyntax, ParsedDeclarationScrapReference,
        ParsedStatementScrapReference, StatementSyntax,
    };

    #[test]
    fn lowers_return_zero_to_entry_block_with_return_terminator() {
        let checked = checked_program("func main() -> Int32\n{\n    return 0\n}\n");

        let lir_program = lower_checked_program(&checked).expect("checked program should lower");
        let lir_module = only_module(&lir_program);
        let function = only_function(&lir_program, lir_module);

        assert_eq!(function.display_name(), "main");
        assert_eq!(function.linkage_name(), "main");
        assert!(function.parameters().is_empty());
        assert_eq!(function.return_type(), LIRType::Int32);
        assert_eq!(function.blocks().len(), 1);

        let block = &function.blocks()[0];

        assert_eq!(block.name(), "entry");
        assert_eq!(block.instructions().len(), 1);

        let LIRInstruction::IntegerConstant(instruction) = &block.instructions()[0] else {
            panic!("return zero should lower to an integer constant")
        };

        assert_eq!(instruction.result().index(), 0);
        assert_eq!(instruction.text(), "0");
        assert_eq!(instruction.value_type(), LIRType::Int32);

        let LIRTerminator::Return(terminator) = block.terminator();

        assert_eq!(terminator.value(), instruction.result());
        assert_eq!(
            dump_lir_module(&lir_program, lir_module),
            "module\n  function main -> Int32\n    block entry\n      %0 = integer 0 : Int32\n      return %0\n"
        );
    }

    #[test]
    fn lowers_function_parameters() {
        let checked = checked_program(
            "func ignored(value: Int32) -> Int32\n\
             {\n\
                 return 0\n\
             }\n",
        );

        let lir_program = lower_checked_program(&checked).expect("checked program should lower");
        let function = only_function(&lir_program, only_module(&lir_program));

        assert_eq!(function.parameters().len(), 1);

        let parameter = &function.parameters()[0];

        assert_eq!(parameter.name(), "value");
        assert_eq!(parameter.value().index(), 0);
        assert_eq!(parameter.parameter_type(), LIRType::Int32);
    }

    #[test]
    fn lowers_parameter_references_to_their_signature_values() {
        let checked = checked_program(
            "func identity(value: Int32) -> Int32\n\
             {\n\
                 return value\n\
             }\n",
        );

        let lir_program =
            lower_checked_program(&checked).expect("parameter reference should lower");
        let function = only_function(&lir_program, only_module(&lir_program));
        let [parameter] = function.parameters() else {
            panic!("identity should have one parameter")
        };
        let [block] = function.blocks() else {
            panic!("identity should have one entry block")
        };
        let LIRTerminator::Return(returned) = block.terminator();

        assert!(block.instructions().is_empty());
        assert_eq!(returned.value(), parameter.value());
    }

    #[test]
    fn reports_the_program_owned_name_of_an_unsupported_semantic_type() {
        let checked = checked_program("func value() -> Int\n{\n}\n");

        let error = lower_checked_program(&checked)
            .expect_err("the current LIR should reject the platform-default Int type");

        assert_eq!(error.diagnostics().len(), 1);
        assert_eq!(
            error.diagnostics()[0].message(),
            "unsupported HIR type `Int`"
        );
        assert_eq!(
            error.diagnostics()[0].primary().message(),
            "type cannot be lowered yet"
        );
    }

    #[test]
    #[should_panic(expected = "poisoned checked types must not reach LIR lowering")]
    fn rejects_poisoned_types_as_a_phase_invariant() {
        let checked = checked_program("func main() -> Int32\n{\n    return 0\n}\n");
        let mut lowerer = HIRToLIRLowerer::new(LIRProgramID::fresh(), checked.types());

        lowerer.lower_semantic_type(checked.types().error(), checked.modules()[0].span());
    }

    #[test]
    #[should_panic(
        expected = "HIR type identities must belong to the checked program being lowered"
    )]
    fn rejects_type_identities_owned_by_another_program() {
        let owner = checked_program("func owner() -> Int32\n{\n    return 0\n}\n");
        let foreign = checked_program("func foreign() -> Int32\n{\n    return 0\n}\n");
        let HIRDeclaration::Function(foreign_function) = &foreign.modules()[0].declarations()[0]
        else {
            panic!("the ordinary source function should remain an ordinary HIR declaration");
        };
        let mut lowerer = HIRToLIRLowerer::new(LIRProgramID::fresh(), owner.types());

        lowerer.lower_semantic_type(foreign_function.return_type(), foreign_function.name_span());
    }

    #[test]
    fn lowers_a_checked_function_call_to_a_direct_call_instruction() {
        let checked = checked_program(
            "func answer() -> Int32\n\
             {\n\
                 return 42\n\
             }\n\
             func main() -> Int32\n\
             {\n\
                 return answer()\n\
             }\n",
        );

        let lir_program = lower_checked_program(&checked).expect("ordinary calls should lower");
        let [answer, main] = lir_program.functions() else {
            panic!("answer and main should both lower")
        };
        let [block] = main.blocks() else {
            panic!("main should have one entry block")
        };
        let [LIRInstruction::Call(call)] = block.instructions() else {
            panic!("main should contain one call")
        };
        let LIRTerminator::Return(returned) = block.terminator();

        assert_eq!(call.callee(), answer.id());
        assert!(call.arguments().is_empty());
        assert_eq!(returned.value(), call.result());
    }

    #[test]
    fn lowers_statement_scrap_definition_bodies_into_the_entry_block() {
        let checked = checked_program_with_scraps(
            "func main() -> Int32\n\
             {\n\
                 <<program body>>\n\
             }\n\
             <<program body>>=\n\
                 return 0\n",
        );

        let lir_program =
            lower_checked_program(&checked).expect("checked scrap program should lower to LIR");
        let function = only_function(&lir_program, only_module(&lir_program));

        assert_eq!(function.blocks().len(), 1);

        let block = &function.blocks()[0];

        assert_eq!(block.instructions().len(), 1);

        let LIRTerminator::Return(terminator) = block.terminator();

        assert_eq!(terminator.value(), block.instructions()[0].result());
    }

    #[test]
    fn rejects_function_body_without_return_terminator() {
        let checked = checked_program("func main() -> Int32\n{\n}\n");

        let error = lower_checked_program(&checked).expect_err("missing terminator should fail");

        assert_eq!(error.diagnostics().len(), 1);
        assert_eq!(
            error.diagnostics()[0].message(),
            "function body did not produce an LIR terminator"
        );
        assert_eq!(
            error.diagnostics()[0].primary().message(),
            "expected a return terminator"
        );
    }

    #[test]
    fn rejects_statements_after_a_return_terminator() {
        let checked = checked_program("func main() -> Int32\n{\n    return 0\n    return 1\n}\n");

        let error = lower_checked_program(&checked).expect_err("unreachable return should fail");

        assert_eq!(error.diagnostics().len(), 1);
        assert_eq!(
            error.diagnostics()[0].message(),
            "statement is unreachable after an LIR terminator"
        );
        assert_eq!(
            error.diagnostics()[0].primary().message(),
            "unreachable statement"
        );
    }

    fn only_module(program: &LIRProgram) -> &LIRModule {
        let [module] = program.modules() else {
            panic!("a checked program with one module should lower one module")
        };

        module
    }

    fn only_function<'program>(
        program: &'program LIRProgram,
        module: &LIRModule,
    ) -> &'program LIRFunction {
        let [function_id] = module.function_ids() else {
            panic!("the module should contain one function")
        };

        program
            .function(*function_id)
            .expect("module function identity should resolve in its program")
    }

    fn checked_program(text: &str) -> CheckedProgram {
        let module = parse_module(text);

        check_module(&module).expect("source should pass semantic analysis")
    }

    fn checked_program_with_scraps(text: &str) -> CheckedProgram {
        let parsed = parse_source_with_scraps(text);

        check_module_with_scraps(
            0,
            &parsed.module,
            &parsed.declaration_scraps,
            &parsed.statement_scraps,
        )
        .expect("source should pass semantic analysis")
    }

    fn parse_module(text: &str) -> ModuleSyntax {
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

        lace_syntax::parse_module_chunk(&lexed_code_block, module_chunk).unwrap()
    }

    struct ParsedSourceWithScraps {
        module: ModuleSyntax,
        declaration_scraps: Vec<ParsedDeclarationScrapReference>,
        statement_scraps: Vec<ParsedStatementScrapReference>,
    }

    fn parse_source_with_scraps(text: &str) -> ParsedSourceWithScraps {
        let mut sources = SourceManager::new();
        let source_id = sources.add_source("test.lace", text);
        let source = sources.source(source_id).unwrap();
        let whole_file_span = source
            .span(BytePosition::new(0), source.text().end_position())
            .unwrap();
        let lexed_code_block = lace_lex::lex_code_block(source, whole_file_span).unwrap();
        let chunks = lace_literate::chunk_code_block(&lexed_code_block);
        let module_chunk = chunks.module_chunk().unwrap();
        let graph = lace_literate::resolve_scraps_in_document([DocumentCodeBlock::new(
            &lexed_code_block,
            &chunks,
        )])
        .unwrap();
        let module = lace_syntax::parse_module_chunk(&lexed_code_block, module_chunk).unwrap();
        let mut declaration_scraps = Vec::new();
        let mut statement_scraps = Vec::new();
        let lexed_code_blocks = vec![lexed_code_block];

        for declaration in module.declarations() {
            match declaration {
                DeclarationSyntax::Alias(_) => {}
                DeclarationSyntax::Function(function) => {
                    for statement in function.body().statements() {
                        let StatementSyntax::ScrapReference(reference) = statement else {
                            continue;
                        };
                        let parsed_reference =
                            lace_syntax::parse_resolved_statement_scrap_reference(
                                &lexed_code_blocks,
                                &graph,
                                0,
                                reference,
                            )
                            .unwrap();

                        statement_scraps.push(parsed_reference);
                    }
                }
                DeclarationSyntax::Interface(_) | DeclarationSyntax::Implementation(_) => {}
                DeclarationSyntax::ScrapReference(reference) => {
                    let parsed_reference = lace_syntax::parse_resolved_declaration_scrap_reference(
                        &lexed_code_blocks,
                        &graph,
                        0,
                        reference,
                    )
                    .unwrap();

                    declaration_scraps.push(parsed_reference);
                }
            }
        }

        ParsedSourceWithScraps {
            module,
            declaration_scraps,
            statement_scraps,
        }
    }
}
