//! Orchestration boundary for complete Lace compilation requests.
//!
//! The driver loads explicit inputs plus the compiler-distributed kernel,
//! prelude, and activated environment modules. It advances them through the
//! requested front-end, IR, backend, and link stages, and publishes a result
//! only after the full request succeeds. On failure it keeps the concrete stage
//! error together with the exact source manager that gives diagnostic spans
//! meaning, leaving human and machine presentation to clients. Every request
//! selects a compiler-neutral target before source loading and an environment
//! profile that is resolved against that target. The driver preserves both
//! identities in successful results, keeps them in every failure, passes the
//! target unchanged to artifact generation, and gives executable linking the
//! provider and concrete tool chosen by the resolved environment.
//!

mod environment;
mod environment_components;

use std::error::Error;
use std::fmt;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use lace_codegen_llvm::{
    generate_target_artifact_with_llvm, LLVMCodeGenerationError, LLVMCodeGenerationErrorKind,
    TargetArtifact, TargetArtifactFormat,
};
use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_ir::{
    GenericLIRLoweringError, GenericLIRProgram, LIRForeignSymbolName, MonomorphicLIRProgram,
    MonomorphizationError,
};
use lace_lex::{LexError, LexedCodeBlock};
use lace_literate::{
    CodeBlockChunks, DocumentCodeBlock, ResolvedScrapGraph, ScrapResolutionError, TokenRange,
};
use lace_markdown::MarkdownParseError;
use lace_sema::{
    discover_effective_module_imports, CheckedProgram, EnvironmentModuleSyntaxInput,
    HIRDeclaration, HIRFunction, HIRModule, KernelSyntaxInput, LogicalModuleSyntaxInput,
    ModuleName, ModuleSyntaxInput, PreludeSyntaxInput, SemanticError, SemanticProgramCheckError,
    SemanticProgramInput, SemanticProgramInputError, EMBEDDED_KERNEL_SOURCE,
    EMBEDDED_KERNEL_SOURCE_NAME, EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{BytePosition, SourceID, SourceManager, Span};
use lace_syntax::{
    DeclarationSyntax, EnumBodyElementSyntax, ModuleSyntax, ParseError,
    ParsedDeclarationScrapReference, ParsedEnumBodyScrapReference, ParsedStatementScrapReference,
    ParsedStructBodyScrapReference, StatementSyntax, StructBodyElementSyntax,
};
use lace_target::{resolve_target, Target};

use crate::environment_components::{
    compiler_environment_component_catalog, component_for_role, CompilerEnvironmentModuleSources,
};

pub use environment::{
    EnvironmentCapability, EnvironmentProfile, EnvironmentProfileTargetError,
    ExecutableLinkProvider, ExecutableLinkProviderSelection, KernelEnvironmentComponent,
    PreludeEnvironmentComponent, ResolvedEnvironment, RuntimeContract, RuntimeProviderSelection,
};
pub use lace_sema::{EnvironmentModuleKind, EnvironmentModuleRole, KnownEnvironmentModule};

/// Typed native request and failure evidence exposed at the compiler boundary.
pub use lace_link::{
    CompilerDriverFlavor, CompilerDriverSelection, LinkError, LinkErrorKind, LinkExecutableRequest,
    LinkerProcessFailure, NativeInputPath, NativeInputPathKind, NativeInputPreflightFailure,
    NativeInputPreflightFailureReason, NativeLinkInput, NativeLinkInputKind,
};

/// Compiler output stage requested by `lace compile`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[allow(
    clippy::upper_case_acronyms,
    reason = "HIR, LIR, and LLVM are established compiler acronyms."
)]
pub enum EmitKind {
    /// Emit a debug dump of the typed high-level representation.
    HIR,
    /// Emit a debug dump of the lowered intermediate representation.
    LIR,
    /// Emit textual LLVM IR.
    LLVMIR,
    /// Emit object code for the selected target.
    Object,
    /// Emit a linked executable.
    Executable,
}

/// Products and source context retained after one compile request succeeds.
///
/// A result retains the complete resolved environment, including the target and
/// profile selected by its request, even when compilation stops before native
/// code generation.
///
#[derive(Debug)]
pub struct CompileResult {
    resolved_environment: ResolvedEnvironment,
    source_manager: SourceManager,
    embedded_kernel: EmbeddedKernel,
    embedded_prelude: EmbeddedPrelude,
    embedded_environment_modules: Vec<EmbeddedEnvironmentModule>,
    inputs: Vec<CompileInput>,
    lexed_code_blocks: Vec<LexedCodeBlock>,
    chunked_code_blocks: Vec<CodeBlockChunks>,
    resolved_scrap_graphs: Vec<ResolvedScrapGraph>,
    parsed_module_chunks: Vec<ParsedModuleChunk>,
    parsed_declaration_scrap_references: Vec<ParsedInputDeclarationScrapReferences>,
    parsed_enum_body_scrap_references: Vec<ParsedInputEnumBodyScrapReferences>,
    parsed_struct_body_scrap_references: Vec<ParsedInputStructBodyScrapReferences>,
    parsed_statement_scrap_references: Vec<ParsedInputStatementScrapReferences>,
    checked_programs: Vec<CheckedProgram>,
    lowered_programs: Option<Vec<GenericLIRProgram>>,
    monomorphic_programs: Option<Vec<MonomorphicLIRProgram>>,
    reachable_foreign_symbols: Vec<NativeSymbolName>,
    llvm_ir: Option<String>,
    object: Option<Vec<u8>>,
    executable_path: Option<PathBuf>,
}

impl CompileResult {
    /// Returns the compilation target selected by the successful request.
    ///
    pub fn target(&self) -> Target {
        self.resolved_environment.target()
    }

    /// Returns the environment profile selected by the successful request.
    ///
    pub fn environment_profile(&self) -> EnvironmentProfile {
        self.resolved_environment.profile()
    }

    /// Returns every environment dependency resolved for the successful request.
    ///
    pub fn resolved_environment(&self) -> &ResolvedEnvironment {
        &self.resolved_environment
    }

    /// Returns the source manager that owns all loaded source text.
    pub fn source_manager(&self) -> &SourceManager {
        &self.source_manager
    }

    /// Returns the parsed compiler-supplied Lace kernel dependency.
    ///
    /// The kernel belongs to this result's source manager but remains separate
    /// from the ordinary prelude and explicit-input arrays. That distinction is
    /// what lets the driver select the trusted semantic input domain without
    /// treating a virtual filename or source spelling as authority.
    pub fn embedded_kernel(&self) -> &EmbeddedKernel {
        &self.embedded_kernel
    }

    /// Returns the parsed compiler-supplied Lace prelude dependency.
    ///
    /// The prelude belongs to this result's source manager but is deliberately
    /// absent from the explicit-input and user-module arrays. Keeping its
    /// ordinary front-end products together preserves source provenance for
    /// diagnostics without making compiler-supplied code look user-authored.
    pub fn embedded_prelude(&self) -> &EmbeddedPrelude {
        &self.embedded_prelude
    }

    /// Returns compiler-distributed environment modules activated for the request.
    ///
    /// These components are ordinary Lace modules selected through exact
    /// environment roles. Their explicitly separated public-interface and
    /// private-implementation source identities support diagnostics and loading
    /// provenance; neither grants kernel authority.
    pub fn embedded_environment_modules(&self) -> &[EmbeddedEnvironmentModule] {
        &self.embedded_environment_modules
    }

    /// Returns the loaded source-file inputs requested by the command.
    pub fn inputs(&self) -> &[CompileInput] {
        &self.inputs
    }

    /// Returns code blocks lexed from the explicit compile inputs.
    pub fn lexed_code_blocks(&self) -> &[LexedCodeBlock] {
        &self.lexed_code_blocks
    }

    /// Returns literate chunking results for each explicit-input code block.
    ///
    /// Entries are in the same order as `lexed_code_blocks`.
    pub fn chunked_code_blocks(&self) -> &[CodeBlockChunks] {
        &self.chunked_code_blocks
    }

    /// Returns one resolved scrap graph per compile input.
    pub fn resolved_scrap_graphs(&self) -> &[ResolvedScrapGraph] {
        &self.resolved_scrap_graphs
    }

    /// Returns module chunks parsed from the explicit compile inputs.
    pub fn parsed_module_chunks(&self) -> &[ParsedModuleChunk] {
        &self.parsed_module_chunks
    }

    /// Returns declaration-position scrap definitions parsed for each compile input.
    pub fn parsed_declaration_scrap_references(&self) -> &[ParsedInputDeclarationScrapReferences] {
        &self.parsed_declaration_scrap_references
    }

    /// Returns enum-body scrap definitions parsed for each compile input.
    pub fn parsed_enum_body_scrap_references(&self) -> &[ParsedInputEnumBodyScrapReferences] {
        &self.parsed_enum_body_scrap_references
    }

    /// Returns struct-body scrap definitions parsed for each compile input.
    ///
    pub fn parsed_struct_body_scrap_references(&self) -> &[ParsedInputStructBodyScrapReferences] {
        &self.parsed_struct_body_scrap_references
    }

    /// Returns statement-position scrap definitions parsed for each compile input.
    pub fn parsed_statement_scrap_references(&self) -> &[ParsedInputStatementScrapReferences] {
        &self.parsed_statement_scrap_references
    }

    /// Returns input-local semantic programs checked during the compile pipeline.
    ///
    /// Each program owns the declaration identities used by its HIR modules.
    /// Keeping that association explicit prevents equal numeric handles from
    /// separate compile inputs from being mistaken for one another.
    pub fn checked_programs(&self) -> &[CheckedProgram] {
        &self.checked_programs
    }

    /// Returns input-local generic LIR programs when the requested stage required lowering.
    ///
    /// Each entry corresponds to the checked program and explicit input at the
    /// same index. Retaining the program boundary keeps function identities in
    /// the arena that owns and resolves them.
    pub fn lowered_programs(&self) -> Option<&[GenericLIRProgram]> {
        self.lowered_programs.as_deref()
    }

    /// Returns sealed input-local LIR programs when a native stage was requested.
    ///
    /// Each entry corresponds to the generic LIR program and explicit input at
    /// the same index, but owns an independent identity arena. The programs
    /// contain only finite, reachable runtime functions, so native backends do
    /// not need to repeat generic selection or semantic lookup.
    pub fn monomorphic_programs(&self) -> Option<&[MonomorphicLIRProgram]> {
        self.monomorphic_programs.as_deref()
    }

    /// Returns exact symbol names projected from reachable foreign contracts.
    ///
    /// The inventory preserves first-reachability order and contains each
    /// compatible exact symbol once. It is empty when the requested stage did
    /// not seal a monomorphic program or when that program retains no reachable
    /// foreign contract. Merely declaring a foreign function therefore does
    /// not publish a native dependency.
    ///
    pub fn reachable_foreign_symbols(&self) -> &[NativeSymbolName] {
        &self.reachable_foreign_symbols
    }

    /// Formats checked HIR modules as the textual `--emit hir` dump.
    ///
    /// Modules are dumped in the compile-input order preserved by this result.
    pub fn hir_dump(&self) -> String {
        self.checked_programs
            .iter()
            .map(lace_sema::dump_hir_program)
            .collect()
    }

    /// Formats lowered LIR programs as the textual `--emit lir` dump, when present.
    ///
    /// Programs and their modules are concatenated in compile-input order.
    pub fn lir_dump(&self) -> Option<String> {
        self.lowered_programs
            .as_ref()
            .map(|programs| programs.iter().map(lace_ir::dump_lir_program).collect())
    }

    /// Returns generated LLVM IR when the requested emit stage produced it.
    pub fn llvm_ir(&self) -> Option<&str> {
        self.llvm_ir.as_deref()
    }

    /// Returns generated object-file bytes when the requested emit stage produced them.
    pub fn object(&self) -> Option<&[u8]> {
        self.object.as_deref()
    }

    /// Returns the linked executable path when the requested emit stage produced one.
    pub fn executable_path(&self) -> Option<&Path> {
        self.executable_path.as_deref()
    }
}

/// Source-backed front-end products shared by one typed compiler component.
///
/// Kernel, prelude, and activated environment modules expose distinct public
/// wrappers even though all retain this same physical pipeline output. Keeping
/// the shared storage private prevents callers from interchanging their
/// semantic roles.
#[derive(Clone, Debug, Eq, PartialEq)]
struct EmbeddedCompilerModule {
    source_id: SourceID,
    lexed_code_block: LexedCodeBlock,
    chunks: CodeBlockChunks,
    module: ModuleSyntax,
}

impl EmbeddedCompilerModule {
    /// Returns the complete source span retained by this component.
    fn span(&self) -> Span {
        self.lexed_code_block.span()
    }
}

/// Ordinary front-end products retained for the compiler-supplied Lace kernel.
///
/// One invocation parses the kernel once in the same source manager as the
/// prelude and user inputs, then supplies that syntax through the dedicated
/// trusted semantic input for every input-local program. This type records
/// source provenance; authority comes from the typed checker argument, never
/// from the component's display name.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EmbeddedKernel {
    component: EmbeddedCompilerModule,
}

impl EmbeddedKernel {
    /// Returns the virtual source file containing the embedded kernel text.
    pub fn source_id(&self) -> SourceID {
        self.component.source_id
    }

    /// Returns the kernel tokens produced by ordinary Lace lexing.
    pub fn lexed_code_block(&self) -> &LexedCodeBlock {
        &self.component.lexed_code_block
    }

    /// Returns the kernel's ordinary literate chunk classification.
    pub fn chunks(&self) -> &CodeBlockChunks {
        &self.component.chunks
    }

    /// Returns the parsed kernel module supplied to semantic analysis.
    pub fn module(&self) -> &ModuleSyntax {
        &self.component.module
    }

    /// Returns the whole source span lexed for the embedded kernel.
    ///
    /// The parsed module span may omit trailing trivia, so callers interested
    /// in the complete virtual file should use this span instead.
    pub fn span(&self) -> Span {
        self.component.span()
    }
}

/// Ordinary front-end products retained for the compiler-supplied Lace prelude.
///
/// One invocation parses the embedded source once, then supplies that same
/// syntax tree to every input-local semantic program. Semantic identities are
/// still allocated independently by each checked program; this record owns
/// only source and syntax provenance shared across those checks.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EmbeddedPrelude {
    component: EmbeddedCompilerModule,
}

impl EmbeddedPrelude {
    /// Returns the virtual source file containing the embedded prelude text.
    pub fn source_id(&self) -> SourceID {
        self.component.source_id
    }

    /// Returns the prelude tokens produced by ordinary Lace lexing.
    pub fn lexed_code_block(&self) -> &LexedCodeBlock {
        &self.component.lexed_code_block
    }

    /// Returns the prelude's ordinary literate chunk classification.
    pub fn chunks(&self) -> &CodeBlockChunks {
        &self.component.chunks
    }

    /// Returns the parsed prelude module supplied to semantic analysis.
    pub fn module(&self) -> &ModuleSyntax {
        &self.component.module
    }

    /// Returns the whole source span lexed for the embedded prelude.
    ///
    /// The parsed module span may omit trailing trivia, so callers interested
    /// in the complete virtual file should use this span instead.
    pub fn span(&self) -> Span {
        self.component.span()
    }
}

/// Ordinary front-end products for one activated environment module.
///
/// Unlike the kernel and prelude, this component enters semantic checking
/// through [`EnvironmentModuleSyntaxInput`]. Its exact role and logical name
/// are retained beside an explicitly named public interface and optional
/// private implementation. Both parsed sources contribute to one module, while
/// the distinct API prevents physical provenance from implying publication.
/// Clients can therefore observe activation without mistaking compiler
/// distribution for bootstrap authority.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EmbeddedEnvironmentModule {
    role: EnvironmentModuleRole,
    name: ModuleName,
    public_interface: EmbeddedCompilerModule,
    private_implementation: Option<EmbeddedEnvironmentPrivateImplementation>,
}

impl EmbeddedEnvironmentModule {
    /// Returns the exact environment role selected by component activation.
    pub fn role(&self) -> EnvironmentModuleRole {
        self.role
    }

    /// Returns the source-facing logical module name.
    pub fn name(&self) -> &ModuleName {
        &self.name
    }

    /// Returns the public interface source retained by the request source manager.
    pub fn public_interface_source_id(&self) -> SourceID {
        self.public_interface.source_id
    }

    /// Returns tokens produced from the public interface source.
    pub fn public_interface_lexed_code_block(&self) -> &LexedCodeBlock {
        &self.public_interface.lexed_code_block
    }

    /// Returns the public interface's ordinary literate chunk classification.
    pub fn public_interface_chunks(&self) -> &CodeBlockChunks {
        &self.public_interface.chunks
    }

    /// Returns the parsed public interface supplied to semantic analysis.
    pub fn public_interface_module(&self) -> &ModuleSyntax {
        &self.public_interface.module
    }

    /// Returns the explicitly cataloged private contribution, when present.
    pub fn private_implementation(&self) -> Option<&EmbeddedEnvironmentPrivateImplementation> {
        self.private_implementation.as_ref()
    }

    /// Returns the complete public-interface source span.
    pub fn public_interface_span(&self) -> Span {
        self.public_interface.span()
    }
}

/// Ordinary front-end products for an implementation-only component part.
///
/// This wrapper deliberately omits a module name or role: the enclosing
/// [`EmbeddedEnvironmentModule`] owns those identities, while this value owns
/// only exact physical source provenance and syntax.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EmbeddedEnvironmentPrivateImplementation {
    component: EmbeddedCompilerModule,
}

impl EmbeddedEnvironmentPrivateImplementation {
    /// Returns the exact private virtual source retained by the request.
    pub fn source_id(&self) -> SourceID {
        self.component.source_id
    }

    /// Returns the parsed declarations contributed to the owning module.
    pub fn module(&self) -> &ModuleSyntax {
        &self.component.module
    }

    /// Returns the complete private-source span.
    pub fn span(&self) -> Span {
        self.component.span()
    }
}

/// Prepared compiler-distributed modules shared by input-local semantic checks.
///
/// Grouping these source-backed layers preserves their distinct typed wrappers
/// while letting orchestration pass one coherent compiler environment. Profile
/// policy remains in [`ResolvedEnvironment`] rather than being inferred from
/// the presence of any prepared component.
#[derive(Clone, Copy, Debug)]
struct PreparedCompilerModules<'request> {
    kernel: &'request EmbeddedKernel,
    prelude: &'request EmbeddedPrelude,
    environment: &'request [EmbeddedEnvironmentModule],
}

/// Client-selected options for one complete compile-driver request.
///
/// Construction requires the compiler-neutral target, environment profile, and
/// output stage so none can be inferred from another request property or from
/// the compiler process. Builder methods add optional output and linking
/// details without changing those three request-wide choices.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompileOptions {
    target: Target,
    environment_profile: EnvironmentProfile,
    emit: EmitKind,
    output_path: Option<PathBuf>,
    artifact_native_inputs: Vec<NativeLinkInput>,
}

/// Provenance layer for one entry in an executable's ordered native inputs.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeLinkInputLayer {
    /// Inputs supplied before the artifact by its selected environment profile.
    ProfilePrefix,
    /// The generated Lace object and artifact-requested native inputs.
    Artifact,
    /// Inputs supplied after the artifact by its selected environment profile.
    ProfileSuffix,
}

impl NativeLinkInputLayer {
    /// Returns the stable kebab-case name used by diagnostic projections.
    pub const fn name(self) -> &'static str {
        match self {
            Self::ProfilePrefix => "profile-prefix",
            Self::Artifact => "artifact",
            Self::ProfileSuffix => "profile-suffix",
        }
    }
}

/// Exact bytes of one native symbol name in a link unit.
///
/// Native symbol identity is byte-oriented and does not require Unicode. The
/// driver constructs this projection only from a sealed program's canonical
/// foreign-symbol contracts, never from source spelling or linker prose.
///
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct NativeSymbolName {
    bytes: Box<[u8]>,
}

impl NativeSymbolName {
    /// Retains one exact symbol already validated and canonicalized by LIR.
    ///
    fn from_sealed_lir_symbol(symbol: &LIRForeignSymbolName) -> Self {
        Self {
            bytes: symbol.as_bytes().into(),
        }
    }

    /// Returns the exact emitted symbol bytes.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
}

impl CompileOptions {
    /// Creates options for one explicit target, environment, and output stage.
    ///
    pub fn new(target: Target, environment_profile: EnvironmentProfile, emit: EmitKind) -> Self {
        Self {
            target,
            environment_profile,
            emit,
            output_path: None,
            artifact_native_inputs: Vec::new(),
        }
    }

    /// Sets the output path for driver-owned build products.
    ///
    /// Textual intermediate dumps and object-file writes are currently handled
    /// by the CLI layer. Executable linking needs the path in the driver
    /// because the linker must receive it directly.
    pub fn with_output_path(mut self, output_path: impl Into<PathBuf>) -> Self {
        self.output_path = Some(output_path.into());
        self
    }

    /// Appends one artifact-provided native input in link order.
    ///
    /// The generated Lace object precedes this sequence. A nonempty sequence is
    /// valid only with [`EmitKind::Executable`]; every other emit kind produces
    /// [`CompileError::NativeInputsRequireExecutable`] during request validation.
    /// Profile-owned inputs belong to separate environment layers and are not
    /// accepted through this client-facing method.
    pub fn with_artifact_native_input(mut self, native_input: NativeLinkInput) -> Self {
        self.artifact_native_inputs.push(native_input);
        self
    }

    /// Returns the compilation target selected for this request.
    ///
    pub fn target(&self) -> Target {
        self.target
    }

    /// Returns the environment profile selected for this request.
    ///
    pub fn environment_profile(&self) -> EnvironmentProfile {
        self.environment_profile
    }

    /// Returns the requested compiler output stage.
    pub fn emit(&self) -> EmitKind {
        self.emit
    }

    /// Returns the requested output path, if one was supplied.
    pub fn output_path(&self) -> Option<&Path> {
        self.output_path.as_deref()
    }

    /// Returns artifact-provided native inputs in exact link order.
    pub fn artifact_native_inputs(&self) -> &[NativeLinkInput] {
        &self.artifact_native_inputs
    }
}

/// One explicit source-file input prepared for the compile pipeline.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompileInput {
    source_id: SourceID,
    kind: CompileInputKind,
}

impl CompileInput {
    /// Returns the source file loaded for this input.
    pub fn source_id(&self) -> SourceID {
        self.source_id
    }

    /// Returns the interpretation of this input for the compile pipeline.
    pub fn kind(&self) -> &CompileInputKind {
        &self.kind
    }
}

/// Format-specific compile pipeline interpretation of a source-file input.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CompileInputKind {
    /// A plain `.lace` file treated as one whole-file Lace code chunk.
    PlainCode { code_chunk: CodeChunk },
    /// A literate `.lace.md` file whose Lace code blocks are compiler chunks.
    Markdown { code_chunks: Vec<CodeChunk> },
}

/// A contiguous Lace code chunk rooted in original source text.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CodeChunk {
    source_id: SourceID,
    span: Span,
}

impl CodeChunk {
    /// Returns the source file that contains this code chunk.
    pub fn source_id(&self) -> SourceID {
        self.source_id
    }

    /// Returns the source span covered by this code chunk.
    pub fn span(&self) -> Span {
        self.span
    }
}

/// Parsed syntax for one module chunk from a lexed code block.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParsedModuleChunk {
    code_block_index: usize,
    module: ModuleSyntax,
}

impl ParsedModuleChunk {
    /// Returns the zero-based lexed code-block index that produced this module.
    pub fn code_block_index(&self) -> usize {
        self.code_block_index
    }

    /// Returns the parsed module syntax.
    pub fn module(&self) -> &ModuleSyntax {
        &self.module
    }
}

/// Declaration-position scrap references parsed for one explicit compile input.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParsedInputDeclarationScrapReferences {
    input_index: usize,
    references: Vec<ParsedDeclarationScrapReference>,
}

impl ParsedInputDeclarationScrapReferences {
    /// Returns the zero-based compile input index.
    pub fn input_index(&self) -> usize {
        self.input_index
    }

    /// Returns parsed declaration-position scrap references in depth-first traversal order.
    ///
    /// Code-block indexes inside these references are local to this compile
    /// input, matching the corresponding resolved scrap graph.
    pub fn references(&self) -> &[ParsedDeclarationScrapReference] {
        &self.references
    }
}

/// Enum-body scrap references parsed for one explicit compile input.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParsedInputEnumBodyScrapReferences {
    input_index: usize,
    references: Vec<ParsedEnumBodyScrapReference>,
}

impl ParsedInputEnumBodyScrapReferences {
    /// Returns the zero-based compile input index.
    pub fn input_index(&self) -> usize {
        self.input_index
    }

    /// Returns parsed enum-body references in depth-first traversal order.
    ///
    /// Code-block indexes inside these references are local to this compile
    /// input, matching the corresponding resolved scrap graph.
    pub fn references(&self) -> &[ParsedEnumBodyScrapReference] {
        &self.references
    }
}

/// Struct-body scrap references parsed for one explicit compile input.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParsedInputStructBodyScrapReferences {
    input_index: usize,
    references: Vec<ParsedStructBodyScrapReference>,
}

impl ParsedInputStructBodyScrapReferences {
    /// Returns the zero-based compile input index.
    ///
    pub fn input_index(&self) -> usize {
        self.input_index
    }

    /// Returns parsed struct-body scrap references in depth-first traversal order.
    ///
    /// Code-block indexes inside these references are local to this compile
    /// input, matching the corresponding resolved scrap graph.
    ///
    pub fn references(&self) -> &[ParsedStructBodyScrapReference] {
        &self.references
    }
}

/// Statement-position scrap references parsed for one explicit compile input.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParsedInputStatementScrapReferences {
    input_index: usize,
    references: Vec<ParsedStatementScrapReference>,
}

impl ParsedInputStatementScrapReferences {
    /// Returns the zero-based compile input index.
    pub fn input_index(&self) -> usize {
        self.input_index
    }

    /// Returns parsed statement-position scrap references in depth-first traversal order.
    ///
    /// Code-block indexes inside these references are local to this compile
    /// input, matching the corresponding resolved scrap graph.
    pub fn references(&self) -> &[ParsedStatementScrapReference] {
        &self.references
    }
}

/// Convention-derived configuration for a Lace package.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackageConfiguration {
    package_root: PathBuf,
    package_document: PathBuf,
    source_root: PathBuf,
    artifacts: Vec<ArtifactConfiguration>,
}

impl PackageConfiguration {
    /// Returns the package directory that owns this configuration.
    pub fn package_root(&self) -> &Path {
        &self.package_root
    }

    /// Returns the package configuration document path.
    pub fn package_document(&self) -> &Path {
        &self.package_document
    }

    /// Returns the source root selected by convention.
    pub fn source_root(&self) -> &Path {
        &self.source_root
    }

    /// Returns the discovered build artifact configurations.
    pub fn artifacts(&self) -> &[ArtifactConfiguration] {
        &self.artifacts
    }
}

/// Convention-derived configuration for one build artifact.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ArtifactConfiguration {
    name: String,
    root: PathBuf,
    root_module: ModuleConfiguration,
}

impl ArtifactConfiguration {
    /// Returns the artifact name derived from the source-root child directory.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns the artifact root directory.
    pub fn root(&self) -> &Path {
        &self.root
    }

    /// Returns the artifact's root module configuration.
    pub fn root_module(&self) -> &ModuleConfiguration {
        &self.root_module
    }
}

/// Convention-derived configuration for one module.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModuleConfiguration {
    name: String,
    qualified_name: String,
    root: PathBuf,
    primary_document: PathBuf,
    child_modules: Vec<ModuleConfiguration>,
}

impl ModuleConfiguration {
    /// Returns the module name derived from its directory.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns the dot-separated module name from the artifact root.
    pub fn qualified_name(&self) -> &str {
        &self.qualified_name
    }

    /// Returns the module directory.
    pub fn root(&self) -> &Path {
        &self.root
    }

    /// Returns the primary document named after this module's directory.
    pub fn primary_document(&self) -> &Path {
        &self.primary_document
    }

    /// Returns child modules discovered below this module.
    pub fn child_modules(&self) -> &[ModuleConfiguration] {
        &self.child_modules
    }
}

/// Source state and compile input loaded from a plain `.lace` file.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LoadedPlainSource {
    source_manager: SourceManager,
    input: CompileInput,
}

impl LoadedPlainSource {
    /// Returns the source manager that owns the loaded source text.
    pub fn source_manager(&self) -> &SourceManager {
        &self.source_manager
    }

    /// Returns the prepared compile input for the loaded source file.
    pub fn input(&self) -> &CompileInput {
        &self.input
    }
}

/// Error returned when an input source cannot be loaded.
#[derive(Debug)]
pub enum LoadSourceError {
    /// The input kind is not handled by this loader.
    UnsupportedInput { path: PathBuf },
    /// The input could not be read as UTF-8 text.
    ReadFailed { path: PathBuf, source: io::Error },
    /// A Markdown source file could not be converted into Lace source spans.
    ParseMarkdown {
        path: PathBuf,
        source: MarkdownParseError,
    },
}

impl fmt::Display for LoadSourceError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LoadSourceError::UnsupportedInput { path } => {
                write!(formatter, "unsupported Lace input: {}", path.display())
            }
            LoadSourceError::ReadFailed { path, source } => {
                write!(formatter, "failed to read {}: {source}", path.display())
            }
            LoadSourceError::ParseMarkdown { path, source } => {
                write!(
                    formatter,
                    "failed to parse Markdown source {}: {source}",
                    path.display()
                )
            }
        }
    }
}

impl Error for LoadSourceError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            LoadSourceError::ReadFailed { source, .. } => Some(source),
            LoadSourceError::ParseMarkdown { source, .. } => Some(source),
            LoadSourceError::UnsupportedInput { .. } => None,
        }
    }
}

/// Error returned when convention-based package discovery fails.
#[derive(Debug)]
pub enum DiscoverPackageError {
    /// The package root does not contain `package.lace.md`.
    MissingPackageDocument { package_root: PathBuf },
    /// Neither `src/` nor `source/` exists under the package root.
    MissingSourceRoot { package_root: PathBuf },
    /// Both `src/` and `source/` exist and no metadata has disambiguated them.
    AmbiguousSourceRoot { package_root: PathBuf },
    /// A filesystem directory could not be read during discovery.
    ReadDirectoryFailed { path: PathBuf, source: io::Error },
    /// A path needed for package naming was not valid Unicode.
    NonUnicodePath { path: PathBuf },
    /// A discovered artifact or module directory was missing its primary document.
    MissingPrimaryDocument {
        module_root: PathBuf,
        expected_document: PathBuf,
    },
}

impl fmt::Display for DiscoverPackageError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DiscoverPackageError::MissingPackageDocument { package_root } => write!(
                formatter,
                "missing package configuration document: {}",
                package_root.join("package.lace.md").display()
            ),
            DiscoverPackageError::MissingSourceRoot { package_root } => write!(
                formatter,
                "missing source root under {}; expected src/ or source/",
                package_root.display()
            ),
            DiscoverPackageError::AmbiguousSourceRoot { package_root } => write!(
                formatter,
                "ambiguous source root under {}; both src/ and source/ exist",
                package_root.display()
            ),
            DiscoverPackageError::ReadDirectoryFailed { path, source } => {
                write!(
                    formatter,
                    "failed to read directory {}: {source}",
                    path.display()
                )
            }
            DiscoverPackageError::NonUnicodePath { path } => {
                write!(formatter, "path is not valid Unicode: {}", path.display())
            }
            DiscoverPackageError::MissingPrimaryDocument {
                module_root,
                expected_document,
            } => write!(
                formatter,
                "missing primary document for {}: expected {}",
                module_root.display(),
                expected_document.display()
            ),
        }
    }
}

impl Error for DiscoverPackageError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            DiscoverPackageError::ReadDirectoryFailed { source, .. } => Some(source),
            DiscoverPackageError::MissingPackageDocument { .. }
            | DiscoverPackageError::MissingSourceRoot { .. }
            | DiscoverPackageError::AmbiguousSourceRoot { .. }
            | DiscoverPackageError::NonUnicodePath { .. }
            | DiscoverPackageError::MissingPrimaryDocument { .. } => None,
        }
    }
}

// # Preserving Compilation Failures
//
// Compilation failures cross two distinct boundaries. The pipeline identifies
// a concrete cause, while clients decide how to present that cause. Source
// diagnostics cannot survive that handoff as spans alone: their source IDs only
// have meaning together with the source manager that assigned them.
//
// A **compile failure** therefore preserves the error and the complete source
// context accumulated before it. Its **class** tells clients what kind of
// remedy is appropriate, while its **domain** identifies which part of the
// compile request or pipeline reported it. These dimensions remain separate so
// that, for example, user syntax and a broken compiler-supplied prelude both
// belong to parsing even though only the latter is an internal failure.

/// A client-facing category that describes why compilation failed.
///
/// The class distinguishes invalid requests and invalid source from unsupported
/// prototype surface, host-environment problems, and compiler defects. Clients
/// can use it to choose stable presentation or automation policy without
/// reconstructing intent from concrete [`CompileError`] variants.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CompileFailureClass {
    /// The compile request is missing or combines required inputs incorrectly.
    ///
    Invocation,
    /// User-authored source does not satisfy the accepted language contract.
    ///
    Source,
    /// The request reaches language or runtime surface outside the prototype.
    ///
    Unsupported,
    /// A filesystem, target toolchain, or host process prevented compilation.
    ///
    Environment,
    /// Compiler-owned input or an internal pipeline contract is invalid.
    ///
    Internal,
}

/// The compile request or pipeline domain that reported a failure.
///
/// Domains identify responsibility independently of [`CompileFailureClass`].
/// They are intentionally broader than individual error variants so clients do
/// not need to mirror the driver's internal decomposition.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[allow(
    clippy::upper_case_acronyms,
    reason = "LIR, LLVM, and IO are established compiler and systems acronyms."
)]
pub enum CompileFailureDomain {
    /// Validation of the requested inputs, output, or emit stage.
    ///
    Invocation,
    /// Resolving an explicit environment profile and its required capabilities.
    ///
    EnvironmentResolution,
    /// Loading an explicit source file from its requested path.
    ///
    SourceLoading,
    /// Converting Markdown documents or resolving literate scrap structure.
    ///
    LiterateSource,
    /// Partitioning Lace source into lexemes and tokens.
    ///
    Lexing,
    /// Parsing tokens into Lace syntax.
    ///
    Parsing,
    /// Checking parsed syntax and executable entry-point requirements.
    ///
    SemanticAnalysis,
    /// Preserving checked meaning in backend-independent generic LIR.
    ///
    GenericLIRLowering,
    /// Sealing generic LIR into a finite monomorphic runtime program.
    ///
    Monomorphization,
    /// Materializing LLVM IR or target-specific object code.
    ///
    LLVMCodeGeneration,
    /// Creating or writing requested output and compiler-owned artifact files.
    ///
    ArtifactIO,
    /// Invoking the host linker and interpreting its result.
    ///
    Linking,
}

/// A failed compilation together with its request and source context.
///
/// The selected target and profile remain available even when validation stops
/// before environment resolution or source loading. The failure borrows no
/// pipeline state: it owns every source loaded before the failure and the
/// concrete [`CompileError`] that stopped compilation. Structured diagnostics
/// already owned by a compiler stage remain there and are exposed by reference.
/// A stage error that retains only a source span is converted once when the
/// failure is formed. Neither path flattens labels, ranges, or notes before a
/// client chooses a renderer.
///
#[derive(Debug)]
pub struct CompileFailure {
    target: Target,
    environment_profile: EnvironmentProfile,
    source_manager: SourceManager,
    compiler_owned_source_ids: Vec<SourceID>,
    materialized_diagnostics: Vec<Diagnostic>,
    error: Box<CompileError>,
}

impl CompileFailure {
    fn new(
        target: Target,
        environment_profile: EnvironmentProfile,
        source_manager: SourceManager,
        compiler_owned_source_ids: Vec<SourceID>,
        error: CompileError,
    ) -> Self {
        // Lexer errors historically store source spans directly instead of
        // owning diagnostics. Materialize their user-facing form once here so
        // every client sees one honest borrowed diagnostic interface.
        let materialized_diagnostics = match &error {
            CompileError::LexSource { source, .. } => source.diagnostic().into_iter().collect(),
            _ => Vec::new(),
        };

        Self {
            target,
            environment_profile,
            source_manager,
            compiler_owned_source_ids,
            materialized_diagnostics,
            error: Box::new(error),
        }
    }

    /// Returns the compilation target selected by the failed request.
    ///
    pub fn target(&self) -> Target {
        self.target
    }

    /// Returns the environment profile selected by the failed request.
    ///
    pub fn environment_profile(&self) -> EnvironmentProfile {
        self.environment_profile
    }

    /// Returns the source manager that resolves diagnostic source IDs and spans.
    ///
    pub fn source_manager(&self) -> &SourceManager {
        &self.source_manager
    }

    /// Returns the concrete driver error that stopped compilation.
    ///
    pub fn error(&self) -> &CompileError {
        self.error.as_ref()
    }

    /// Returns complete executable-link evidence when linking stopped compilation.
    pub fn executable_link_failure(&self) -> Option<&ExecutableLinkFailure> {
        match self.error.as_ref() {
            CompileError::LinkExecutable { source } => Some(source),
            _ => None,
        }
    }

    /// Returns the client-facing category of this failure.
    ///
    pub fn class(&self) -> CompileFailureClass {
        use CompileError::*;

        match self.error.as_ref() {
            NoInputs | MissingOutput { .. } | NativeInputsRequireExecutable { .. } => {
                CompileFailureClass::Invocation
            }
            UnsupportedMultipleInputs { .. }
            | ResolveEnvironment { .. }
            | MissingEnvironmentCapability { .. } => CompileFailureClass::Unsupported,
            MissingExecutableEntryPoint => CompileFailureClass::Source,
            LoadSource { source } => match source {
                LoadSourceError::UnsupportedInput { .. } => CompileFailureClass::Invocation,
                LoadSourceError::ReadFailed { .. } => CompileFailureClass::Environment,
                LoadSourceError::ParseMarkdown { .. } => CompileFailureClass::Internal,
            },
            InvalidCompilerComponent { .. } | InvalidSemanticProgramInput { .. } => {
                CompileFailureClass::Internal
            }
            LexSource { source, .. } => match source {
                LexError::SpanSourceMismatch { .. }
                | LexError::SpanOutOfBounds { .. }
                | LexError::SpanNotCharBoundary { .. } => CompileFailureClass::Internal,
                LexError::UnterminatedStringLiteral { .. }
                | LexError::UnsupportedMultilineStringLiteral { .. }
                | LexError::UnsupportedStringInterpolation { .. }
                | LexError::UnterminatedBlockComment { .. } => {
                    self.source_failure_class(CompileFailureClass::Source)
                }
            },
            ResolveScraps { .. } | ParseSource { .. } | CheckSource { .. } => {
                self.source_failure_class(CompileFailureClass::Source)
            }
            LowerGenericLIR { .. } => self.source_failure_class(CompileFailureClass::Unsupported),
            MonomorphizeLIR { .. } => self.source_failure_class(CompileFailureClass::Unsupported),
            GenerateLLVMTargetArtifact { source, .. } => match source.kind() {
                LLVMCodeGenerationErrorKind::UnsupportedLIR => CompileFailureClass::Unsupported,
                LLVMCodeGenerationErrorKind::TargetUnavailable => CompileFailureClass::Environment,
                LLVMCodeGenerationErrorKind::LLVMFailure => CompileFailureClass::Internal,
            },
            CreateTemporaryObjectDirectory { .. } | WriteTemporaryObject { .. } => {
                CompileFailureClass::Environment
            }
            LinkExecutable { source } => link_failure_class(source.link_error().kind()),
        }
    }

    /// Returns the compile request or pipeline domain that reported this failure.
    ///
    pub fn domain(&self) -> CompileFailureDomain {
        match self.error.as_ref() {
            CompileError::NoInputs
            | CompileError::MissingOutput { .. }
            | CompileError::NativeInputsRequireExecutable { .. }
            | CompileError::UnsupportedMultipleInputs { .. } => CompileFailureDomain::Invocation,
            CompileError::ResolveEnvironment { .. }
            | CompileError::MissingEnvironmentCapability { .. } => {
                CompileFailureDomain::EnvironmentResolution
            }
            CompileError::LoadSource {
                source: LoadSourceError::ParseMarkdown { .. },
            }
            | CompileError::InvalidCompilerComponent { .. }
            | CompileError::ResolveScraps { .. } => CompileFailureDomain::LiterateSource,
            CompileError::LoadSource { .. } => CompileFailureDomain::SourceLoading,
            CompileError::LexSource { .. } => CompileFailureDomain::Lexing,
            CompileError::ParseSource { .. } => CompileFailureDomain::Parsing,
            CompileError::CheckSource { .. }
            | CompileError::InvalidSemanticProgramInput { .. }
            | CompileError::MissingExecutableEntryPoint => CompileFailureDomain::SemanticAnalysis,
            CompileError::LowerGenericLIR { .. } => CompileFailureDomain::GenericLIRLowering,
            CompileError::MonomorphizeLIR { .. } => CompileFailureDomain::Monomorphization,
            CompileError::GenerateLLVMTargetArtifact { .. } => {
                CompileFailureDomain::LLVMCodeGeneration
            }
            CompileError::CreateTemporaryObjectDirectory { .. }
            | CompileError::WriteTemporaryObject { .. } => CompileFailureDomain::ArtifactIO,
            CompileError::LinkExecutable { .. } => CompileFailureDomain::Linking,
        }
    }

    /// Returns structured source diagnostics supplied by the failing stage.
    ///
    /// Some failures, including invocation and environment errors, have no
    /// source diagnostic and return an empty slice. The returned diagnostics
    /// retain their stage-defined order and resolve through [`Self::source_manager`].
    ///
    pub fn diagnostics(&self) -> &[Diagnostic] {
        match self.error.as_ref() {
            CompileError::InvalidCompilerComponent { diagnostic, .. } => {
                std::slice::from_ref(diagnostic.as_ref())
            }
            CompileError::ResolveScraps { source, .. } => source.diagnostics(),
            CompileError::ParseSource { source, .. } => source.diagnostics(),
            CompileError::CheckSource { source, .. } => source.diagnostics(),
            CompileError::LowerGenericLIR { source, .. } => source.diagnostics(),
            CompileError::MonomorphizeLIR { source, .. } => source.diagnostics(),
            CompileError::LexSource { .. } => &self.materialized_diagnostics,
            CompileError::NoInputs
            | CompileError::MissingOutput { .. }
            | CompileError::NativeInputsRequireExecutable { .. }
            | CompileError::UnsupportedMultipleInputs { .. }
            | CompileError::ResolveEnvironment { .. }
            | CompileError::MissingEnvironmentCapability { .. }
            | CompileError::InvalidSemanticProgramInput { .. }
            | CompileError::MissingExecutableEntryPoint
            | CompileError::LoadSource { .. }
            | CompileError::GenerateLLVMTargetArtifact { .. }
            | CompileError::CreateTemporaryObjectDirectory { .. }
            | CompileError::WriteTemporaryObject { .. }
            | CompileError::LinkExecutable { .. } => &[],
        }
    }

    /// Classifies a source-backed failure without treating compiler input as user input.
    ///
    fn source_failure_class(
        &self,
        non_compiler_source_class: CompileFailureClass,
    ) -> CompileFailureClass {
        let unstructured_source_is_compiler_owned = self
            .error
            .unstructured_source_id()
            .is_some_and(|source_id| self.compiler_owned_source_ids.contains(&source_id));
        // A secondary label may legitimately point into a compiler component
        // while explaining a user-source error. The primary label establishes
        // which source owns the failure itself.
        let any_diagnostic_primary_is_compiler_owned =
            self.diagnostics().iter().any(|diagnostic| {
                self.compiler_owned_source_ids
                    .contains(&diagnostic.primary().span().source_id())
            });

        if unstructured_source_is_compiler_owned || any_diagnostic_primary_is_compiler_owned {
            CompileFailureClass::Internal
        } else {
            non_compiler_source_class
        }
    }
}

/// Classifies a typed link cause without inspecting linker prose.
fn link_failure_class(kind: &LinkErrorKind) -> CompileFailureClass {
    match kind {
        LinkErrorKind::NoObjectFiles => CompileFailureClass::Internal,
        LinkErrorKind::NativeInputUnavailable { .. }
        | LinkErrorKind::InvokeFailed { .. }
        | LinkErrorKind::LinkerFailed { .. } => CompileFailureClass::Environment,
    }
}

impl fmt::Display for CompileFailure {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.error.fmt(formatter)
    }
}

impl Error for CompileFailure {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        Some(self.error.as_ref())
    }
}

/// Driver context retained around one failed executable link request.
///
/// The low-level link error owns the immutable typed request and process or
/// preflight cause. This wrapper adds the environment profile and provider that
/// authorized it, the selected Lace target, ordered input-layer boundaries,
/// and exact native-symbol inventories known to the compiler. It deliberately
/// does not retain the temporary object directory: all public evidence is
/// self-contained and must remain reportable after physical build intermediates
/// have been cleaned up.
#[derive(Debug)]
pub struct ExecutableLinkFailure {
    environment_profile: EnvironmentProfile,
    executable_link_provider: ExecutableLinkProvider,
    target: Target,
    native_input_layers: NativeLinkInputLayerLayout,
    reachable_foreign_symbols: Vec<NativeSymbolName>,
    identified_unresolved_symbol: Option<NativeSymbolName>,
    source: LinkError,
}

impl ExecutableLinkFailure {
    fn new(
        resolved_environment: &ResolvedEnvironment,
        native_input_layers: NativeLinkInputLayerLayout,
        reachable_foreign_symbols: &[NativeSymbolName],
        source: LinkError,
    ) -> Self {
        let executable_link_provider_selection = resolved_environment
            .executable_link_provider_selection()
            .expect("link failure construction requires its validated environment provider");
        debug_assert_eq!(
            source.request().native_inputs().len(),
            native_input_layers.total_input_count,
            "link request and provenance layout must describe the same ordered inputs"
        );
        debug_assert_eq!(
            source.request().compiler_driver_selection(),
            executable_link_provider_selection.compiler_driver_selection(),
            "link request must retain the tool selected by its environment provider"
        );
        Self {
            environment_profile: resolved_environment.profile(),
            executable_link_provider: executable_link_provider_selection.provider(),
            target: resolved_environment.target(),
            native_input_layers,
            reachable_foreign_symbols: reachable_foreign_symbols.to_vec(),
            identified_unresolved_symbol: None,
            source,
        }
    }

    /// Returns the environment profile that authorized executable linking.
    pub const fn environment_profile(&self) -> EnvironmentProfile {
        self.environment_profile
    }

    /// Returns the provider identity selected by environment resolution.
    pub const fn executable_link_provider(&self) -> ExecutableLinkProvider {
        self.executable_link_provider
    }

    /// Returns the stable Lace-level name of the selected target.
    pub fn target_name(&self) -> &'static str {
        self.target.name()
    }

    /// Returns the complete immutable request that reached link orchestration.
    pub fn link_request(&self) -> &LinkExecutableRequest {
        self.source.request()
    }

    /// Returns the low-level typed link failure.
    pub fn link_error(&self) -> &LinkError {
        &self.source
    }

    /// Returns the provenance layer of one zero-based native-input index.
    pub fn native_input_layer(&self, input_index: usize) -> Option<NativeLinkInputLayer> {
        self.native_input_layers.layer(input_index)
    }

    /// Returns profile-owned inputs that precede the artifact layer.
    pub fn profile_prefix_native_inputs(&self) -> &[NativeLinkInput] {
        &self.link_request().native_inputs()[..self.native_input_layers.profile_prefix_end]
    }

    /// Returns the generated object and artifact-requested native inputs.
    pub fn artifact_native_inputs(&self) -> &[NativeLinkInput] {
        &self.link_request().native_inputs()
            [self.native_input_layers.profile_prefix_end..self.native_input_layers.artifact_end]
    }

    /// Returns profile-owned inputs that follow the artifact layer.
    pub fn profile_suffix_native_inputs(&self) -> &[NativeLinkInput] {
        &self.link_request().native_inputs()[self.native_input_layers.artifact_end..]
    }

    /// Returns exact symbol names projected from reachable foreign contracts.
    ///
    /// Evidence-only reachability may retain a contract even when native code
    /// emits no call or relocation for it. The inventory therefore describes
    /// compiler-authored reachability evidence, not a linker inspection.
    ///
    pub fn reachable_foreign_symbols(&self) -> &[NativeSymbolName] {
        &self.reachable_foreign_symbols
    }

    /// Returns an unresolved symbol only when a portable inspection supplied it.
    ///
    /// Compiler-driver prose is never parsed to guess this value.
    pub fn identified_unresolved_symbol(&self) -> Option<&NativeSymbolName> {
        self.identified_unresolved_symbol.as_ref()
    }
}

impl fmt::Display for ExecutableLinkFailure {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.source.fmt(formatter)
    }
}

impl Error for ExecutableLinkFailure {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        Some(&self.source)
    }
}

/// Error returned when the compile driver cannot complete the requested stage.
#[derive(Debug)]
pub enum CompileError {
    /// No source files were provided to the compile driver.
    NoInputs,
    /// The requested emit stage requires an output path owned by the driver.
    MissingOutput { emit: EmitKind },
    /// Native linker inputs were supplied for an output that is not linked.
    NativeInputsRequireExecutable { emit: EmitKind },
    /// The requested emit stage only supports one source-file input for now.
    UnsupportedMultipleInputs { emit: EmitKind, input_count: usize },
    /// The selected environment profile is incompatible with the selected target.
    ResolveEnvironment {
        source: EnvironmentProfileTargetError,
    },
    /// The selected environment does not provide a capability required by the request.
    MissingEnvironmentCapability {
        profile: EnvironmentProfile,
        capability: EnvironmentCapability,
    },
    /// Executable linking requires a supported entry point function.
    MissingExecutableEntryPoint,
    /// An input source file could not be loaded.
    LoadSource { source: LoadSourceError },
    /// A compiler-owned source violated the plain-module component contract.
    InvalidCompilerComponent {
        /// The virtual display name of the rejected compiler component.
        source_name: String,
        /// The structured source diagnostic explaining the invalid shape.
        diagnostic: Box<Diagnostic>,
    },
    /// Compiler-selected semantic components violate their structural contract.
    InvalidSemanticProgramInput { source: SemanticProgramInputError },
    /// A loaded code chunk could not be lexed.
    LexSource {
        source_name: String,
        source: LexError,
    },
    /// A loaded source file contains invalid scrap references or definitions.
    ResolveScraps {
        source_name: String,
        source: ScrapResolutionError,
    },
    /// A loaded module chunk could not be parsed.
    ParseSource {
        source_name: String,
        source: ParseError,
    },
    /// Parsed syntax failed semantic checking.
    CheckSource {
        source_name: String,
        source: SemanticError,
    },
    /// Checked meaning lies outside the current generic-LIR vocabulary.
    ///
    LowerGenericLIR {
        source_name: String,
        source: GenericLIRLoweringError,
    },
    /// Generic LIR could not be sealed for native code generation.
    MonomorphizeLIR {
        source_name: String,
        source: MonomorphizationError,
    },
    /// LLVM could not produce the requested target artifact from monomorphic LIR.
    GenerateLLVMTargetArtifact {
        source_name: String,
        source: LLVMCodeGenerationError,
    },
    /// A temporary directory for linker inputs could not be created.
    CreateTemporaryObjectDirectory { source: io::Error },
    /// The temporary object file used for linking could not be written.
    WriteTemporaryObject { path: PathBuf, source: io::Error },
    /// The host linker driver failed to produce an executable.
    LinkExecutable { source: ExecutableLinkFailure },
}

impl fmt::Display for CompileError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CompileError::NoInputs => write!(formatter, "no source files were provided"),
            CompileError::MissingOutput { emit } => {
                write!(
                    formatter,
                    "emit kind `{}` requires an output path",
                    emit.name()
                )
            }
            CompileError::NativeInputsRequireExecutable { emit } => {
                write!(
                    formatter,
                    "native inputs require emit kind `executable`, but emit kind `{}` was requested",
                    emit.name()
                )
            }
            CompileError::UnsupportedMultipleInputs { emit, input_count } => {
                write!(
                    formatter,
                    "emit kind `{}` currently supports exactly one input source file, but {input_count} were provided",
                    emit.name()
                )
            }
            CompileError::ResolveEnvironment { source } => write!(formatter, "{source}"),
            CompileError::MissingEnvironmentCapability {
                profile,
                capability,
            } => write!(
                formatter,
                "environment profile `{}` does not provide required capability `{}`",
                profile.name(),
                capability.name()
            ),
            CompileError::MissingExecutableEntryPoint => {
                write!(
                    formatter,
                    "emit kind `executable` requires entry point `main() -> Int32`"
                )
            }
            CompileError::LoadSource { source } => write!(formatter, "{source}"),
            CompileError::InvalidCompilerComponent {
                source_name,
                diagnostic,
            } => write!(
                formatter,
                "failed to prepare compiler component {source_name}: {}",
                diagnostic.message()
            ),
            CompileError::InvalidSemanticProgramInput { source } => {
                write!(formatter, "invalid compiler semantic input: {source}")
            }
            CompileError::LexSource {
                source_name,
                source,
            } => {
                write!(formatter, "failed to lex {source_name}: {source}")
            }
            CompileError::ResolveScraps {
                source_name,
                source,
            } => {
                write!(
                    formatter,
                    "failed to resolve scraps in {source_name}: {source}"
                )
            }
            CompileError::ParseSource {
                source_name,
                source,
            } => {
                write!(formatter, "failed to parse {source_name}: {source}")
            }
            CompileError::CheckSource {
                source_name,
                source,
            } => {
                write!(formatter, "failed to check {source_name}: {source}")
            }
            CompileError::LowerGenericLIR {
                source_name,
                source,
            } => {
                write!(
                    formatter,
                    "failed to lower checked program for {source_name}: {source}"
                )
            }
            CompileError::MonomorphizeLIR {
                source_name,
                source,
            } => {
                write!(
                    formatter,
                    "failed to monomorphize LIR for {source_name}: {source}"
                )
            }
            CompileError::GenerateLLVMTargetArtifact {
                source_name,
                source,
            } => {
                write!(
                    formatter,
                    "failed to generate LLVM target artifact for {source_name}: {source}"
                )
            }
            CompileError::CreateTemporaryObjectDirectory { source } => {
                write!(
                    formatter,
                    "failed to create temporary object directory: {source}"
                )
            }
            CompileError::WriteTemporaryObject { path, source } => {
                write!(
                    formatter,
                    "failed to write temporary object {}: {source}",
                    path.display()
                )
            }
            CompileError::LinkExecutable { source } => {
                write!(formatter, "failed to link executable: {source}")
            }
        }
    }
}

impl Error for CompileError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            CompileError::LoadSource { source } => Some(source),
            CompileError::ResolveEnvironment { source } => Some(source),
            CompileError::InvalidSemanticProgramInput { source } => Some(source),
            CompileError::LexSource { source, .. } => Some(source),
            CompileError::ResolveScraps { source, .. } => Some(source),
            CompileError::ParseSource { source, .. } => Some(source),
            CompileError::CheckSource { source, .. } => Some(source),
            CompileError::LowerGenericLIR { source, .. } => Some(source),
            CompileError::MonomorphizeLIR { source, .. } => Some(source),
            CompileError::GenerateLLVMTargetArtifact { source, .. } => Some(source),
            CompileError::CreateTemporaryObjectDirectory { source } => Some(source),
            CompileError::WriteTemporaryObject { source, .. } => Some(source),
            CompileError::LinkExecutable { source } => Some(source),
            CompileError::NoInputs
            | CompileError::MissingOutput { .. }
            | CompileError::NativeInputsRequireExecutable { .. }
            | CompileError::UnsupportedMultipleInputs { .. }
            | CompileError::MissingEnvironmentCapability { .. }
            | CompileError::MissingExecutableEntryPoint => None,
            CompileError::InvalidCompilerComponent { .. } => None,
        }
    }
}

impl CompileError {
    /// Finds source identity carried outside a structured diagnostic, when available.
    ///
    /// Structured producer errors expose their source identities through
    /// [`CompileFailure::diagnostics`]. Lexer errors currently retain spans
    /// directly, so this query keeps their source ownership equally visible to
    /// failure classification without manufacturing a diagnostic in the driver.
    fn unstructured_source_id(&self) -> Option<SourceID> {
        match self {
            CompileError::LexSource { source, .. } => Some(match source {
                LexError::SpanSourceMismatch { source_id, .. }
                | LexError::SpanOutOfBounds { source_id, .. } => *source_id,
                LexError::SpanNotCharBoundary { span }
                | LexError::UnterminatedStringLiteral { span }
                | LexError::UnsupportedMultilineStringLiteral { span }
                | LexError::UnsupportedStringInterpolation { span }
                | LexError::UnterminatedBlockComment { span } => span.source_id(),
            }),
            CompileError::NoInputs
            | CompileError::MissingOutput { .. }
            | CompileError::NativeInputsRequireExecutable { .. }
            | CompileError::UnsupportedMultipleInputs { .. }
            | CompileError::ResolveEnvironment { .. }
            | CompileError::MissingEnvironmentCapability { .. }
            | CompileError::MissingExecutableEntryPoint
            | CompileError::LoadSource { .. }
            | CompileError::InvalidCompilerComponent { .. }
            | CompileError::InvalidSemanticProgramInput { .. }
            | CompileError::ResolveScraps { .. }
            | CompileError::ParseSource { .. }
            | CompileError::CheckSource { .. }
            | CompileError::LowerGenericLIR { .. }
            | CompileError::MonomorphizeLIR { .. }
            | CompileError::GenerateLLVMTargetArtifact { .. }
            | CompileError::CreateTemporaryObjectDirectory { .. }
            | CompileError::WriteTemporaryObject { .. }
            | CompileError::LinkExecutable { .. } => None,
        }
    }
}

impl EmitKind {
    fn name(self) -> &'static str {
        match self {
            EmitKind::HIR => "hir",
            EmitKind::LIR => "lir",
            EmitKind::LLVMIR => "llvm-ir",
            EmitKind::Object => "object",
            EmitKind::Executable => "executable",
        }
    }
}

/// Loads a plain `.lace` file into source and compile input state.
pub fn load_plain_source_file(
    path: impl AsRef<Path>,
) -> Result<LoadedPlainSource, LoadSourceError> {
    let mut source_manager = SourceManager::new();
    let input = load_plain_source_file_into(path.as_ref(), &mut source_manager)?;

    Ok(LoadedPlainSource {
        source_manager,
        input,
    })
}

/// Compiles explicit source-file inputs under one target and environment profile.
///
/// A failed request returns its concrete driver error together with every
/// source loaded before that error, so clients can render structured diagnostic
/// spans through [`CompileFailure::source_manager`].
///
/// The caller must select both the target and environment profile explicitly;
/// the driver derives neither choice from the compiler process or requested
/// output stage.
///
pub fn compile_source_files<I, P>(
    input_paths: I,
    target: Target,
    environment_profile: EnvironmentProfile,
    emit: EmitKind,
) -> Result<CompileResult, CompileFailure>
where
    I: IntoIterator<Item = P>,
    P: AsRef<Path>,
{
    compile_source_files_with_options(
        input_paths,
        CompileOptions::new(target, environment_profile, emit),
    )
}

/// Compiles explicit source-file inputs with the given driver options.
///
/// A failed request returns its concrete driver error together with every
/// source loaded before that error, so clients can render structured diagnostic
/// spans through [`CompileFailure::source_manager`].
///
pub fn compile_source_files_with_options<I, P>(
    input_paths: I,
    options: CompileOptions,
) -> Result<CompileResult, CompileFailure>
where
    I: IntoIterator<Item = P>,
    P: AsRef<Path>,
{
    compile_source_files_with_component_catalog(
        input_paths,
        options,
        compiler_environment_component_catalog(),
    )
}

/// Runs one request against an exact physical component catalog.
///
/// Production always supplies the compiler-distributed static catalog. Keeping
/// the catalog explicit at this private orchestration boundary lets tests
/// substitute component bytes without exposing an injection API or weakening
/// compiler-selected provenance.
fn compile_source_files_with_component_catalog<I, P>(
    input_paths: I,
    options: CompileOptions,
    component_catalog: &[CompilerEnvironmentModuleSources],
) -> Result<CompileResult, CompileFailure>
where
    I: IntoIterator<Item = P>,
    P: AsRef<Path>,
{
    let target = options.target();
    let environment_profile = options.environment_profile();
    let input_paths = input_paths
        .into_iter()
        .map(|path| path.as_ref().to_path_buf())
        .collect::<Vec<_>>();
    let mut source_manager = SourceManager::new();

    if input_paths.is_empty() {
        return Err(CompileFailure::new(
            target,
            environment_profile,
            source_manager,
            Vec::new(),
            CompileError::NoInputs,
        ));
    }

    if let Err(error) = validate_emit_request(input_paths.len(), &options) {
        return Err(CompileFailure::new(
            target,
            environment_profile,
            source_manager,
            Vec::new(),
            error,
        ));
    }

    // Resolve compiler-neutral target facts exactly once before any consumer
    // decides environment availability or checks target-dependent source.
    // Profile resolution is independent of the requested stopping stage: it
    // validates the target already chosen by the client and derives typed
    // dependency inventories from this same immutable description.
    let target_description = resolve_target(target);
    let resolved_environment =
        match environment_profile.resolve_for_target_description(&target_description) {
            Ok(resolved_environment) => resolved_environment,
            Err(source) => {
                return Err(CompileFailure::new(
                    target,
                    environment_profile,
                    source_manager,
                    Vec::new(),
                    CompileError::ResolveEnvironment { source },
                ));
            }
        };

    // Artifact capability is checked only after structural invocation errors
    // have won, but before any compiler-owned or user source is registered.
    if let Err(error) = validate_environment_capabilities(&options, &resolved_environment) {
        return Err(CompileFailure::new(
            target,
            environment_profile,
            source_manager,
            Vec::new(),
            error,
        ));
    }

    // Bootstrap sources exist for every validated request. Optional component
    // sources join the same identity domain only when activation later demands
    // them; the registry therefore remains mutable through the compile attempt.
    let mut compiler_sources =
        register_bootstrap_sources(&mut source_manager, &resolved_environment);
    let compile_attempt = compile_validated_source_files(
        input_paths,
        options,
        resolved_environment,
        &mut source_manager,
        &mut compiler_sources,
        component_catalog,
    );

    match compile_attempt {
        Ok(result) => Ok(result),
        Err(error) => {
            // Dynamic components register before their own front-end work.
            // Taking the ownership snapshot only after failure ensures an
            // activated component diagnostic is classified as internal.
            let compiler_owned_source_ids = compiler_sources.all().collect();
            Err(CompileFailure::new(
                target,
                environment_profile,
                source_manager,
                compiler_owned_source_ids,
                error,
            ))
        }
    }
}

/// Manager-local source identities assigned to the compiler environment.
///
/// Kernel and prelude are registered first. Automatic components normally
/// follow them, while explicitly demanded components may join after primary
/// inputs have been parsed. Environment entries retain their physical
/// descriptors so preparation and semantic construction consume the same exact
/// role/name/public/private source decision without treating numeric source
/// order as policy.
///
#[derive(Clone, Debug, Eq, PartialEq)]
struct RegisteredCompilerSources {
    kernel: SourceID,
    prelude: SourceID,
    environment: Vec<RegisteredEnvironmentModuleSource>,
}

/// One activated ordinary component registered in the request source domain.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct RegisteredEnvironmentModuleSource {
    descriptor: CompilerEnvironmentModuleSources,
    public_interface_source_id: SourceID,
    private_implementation_source_id: Option<SourceID>,
}

/// Registers the compiler-owned bootstrap sources selected by the environment.
///
/// Environment resolution chooses component identities but grants no semantic
/// authority. Optional environment components register later at first demand.
/// Every exact source identity still supplies front-end provenance, retained
/// products, and failure classification, while typed semantic inputs
/// independently distinguish the authenticated kernel from ordinary modules.
///
fn register_bootstrap_sources(
    source_manager: &mut SourceManager,
    resolved_environment: &ResolvedEnvironment,
) -> RegisteredCompilerSources {
    let kernel = match resolved_environment.kernel_component() {
        KernelEnvironmentComponent::LaceKernel => {
            source_manager.add_source(EMBEDDED_KERNEL_SOURCE_NAME, EMBEDDED_KERNEL_SOURCE)
        }
    };
    let prelude = match resolved_environment.prelude_component() {
        PreludeEnvironmentComponent::OrdinaryLacePrelude => {
            source_manager.add_source(EMBEDDED_PRELUDE_SOURCE_NAME, EMBEDDED_PRELUDE_SOURCE)
        }
    };

    RegisteredCompilerSources {
        kernel,
        prelude,
        environment: Vec::new(),
    }
}

impl RegisteredCompilerSources {
    /// Registers one component at first demand or reuses a substituted test source.
    ///
    /// Production reaches this operation once per role. Reusing a pre-existing
    /// exact role supports private failure tests that replace source bytes while
    /// preserving the compiler-selected descriptor and provenance.
    fn register_environment_component(
        &mut self,
        source_manager: &mut SourceManager,
        descriptor: CompilerEnvironmentModuleSources,
    ) -> RegisteredEnvironmentModuleSource {
        if let Some(registered) = self
            .environment
            .iter()
            .find(|registered| registered.descriptor.role() == descriptor.role())
        {
            assert_eq!(
                registered.descriptor, descriptor,
                "one activated role must retain one physical component descriptor",
            );
            return *registered;
        }

        let public_interface_source_id = source_manager.add_source(
            descriptor.public_interface_virtual_source_name(),
            descriptor.public_interface_source(),
        );
        let private_implementation_source_id = descriptor.private_implementation().map(|private| {
            source_manager.add_source(private.virtual_source_name(), private.source())
        });
        let registered = RegisteredEnvironmentModuleSource {
            descriptor,
            public_interface_source_id,
            private_implementation_source_id,
        };
        self.environment.push(registered);
        registered
    }

    /// Enumerates every compiler-owned source identity in registration order.
    fn all(&self) -> impl Iterator<Item = SourceID> + '_ {
        [self.kernel, self.prelude]
            .into_iter()
            .chain(self.environment.iter().flat_map(|source| {
                std::iter::once(source.public_interface_source_id)
                    .chain(source.private_implementation_source_id)
            }))
    }
}

/// Compiles a validated request while leaving source ownership at the outer boundary.
///
/// This routine borrows the source manager throughout the fallible pipeline. It
/// transfers that manager into [`CompileResult`] only after every requested
/// stage succeeds, so any early return leaves the complete source context
/// available for [`CompileFailure`]. The already-resolved environment
/// accompanies the request through source preparation, native emission, link
/// orchestration, and successful result construction. Its accepted target and
/// originating profile must equal the choices still carried by `options`;
/// neither representation can silently replace the client's request.
///
fn compile_validated_source_files(
    input_paths: Vec<PathBuf>,
    options: CompileOptions,
    resolved_environment: ResolvedEnvironment,
    source_manager: &mut SourceManager,
    compiler_sources: &mut RegisteredCompilerSources,
    component_catalog: &[CompilerEnvironmentModuleSources],
) -> Result<CompileResult, CompileError> {
    // Target identity is request context, not a backend default. The resolved
    // environment repeats the accepted value as evidence, so disagreement here
    // would mean driver orchestration violated its own construction path.
    let target = options.target();
    debug_assert_eq!(target, resolved_environment.target());
    debug_assert_eq!(
        options.environment_profile(),
        resolved_environment.profile()
    );
    let emit = options.emit();
    let embedded_kernel = EmbeddedKernel {
        component: prepare_embedded_compiler_module(source_manager, compiler_sources.kernel)?,
    };
    let embedded_prelude = EmbeddedPrelude {
        component: prepare_embedded_compiler_module(source_manager, compiler_sources.prelude)?,
    };
    let mut embedded_environment_modules = Vec::new();

    // Automatic policy supplies the first activation roots. Catalog lookup has
    // no access to known or available inventories, so only this exact policy
    // can load a component before explicit source is parsed.
    activate_environment_component_closure(
        resolved_environment.automatically_imported_module_roles(),
        component_catalog,
        &resolved_environment,
        source_manager,
        compiler_sources,
        &mut embedded_environment_modules,
    )?;
    let mut inputs = Vec::with_capacity(input_paths.len());

    for path in input_paths {
        let input = load_source_file_into(&path, source_manager)
            .map_err(|source| CompileError::LoadSource { source })?;

        inputs.push(input);
    }

    let lexed_code_blocks = lex_compile_inputs(source_manager, &inputs)?;
    let chunked_code_blocks = chunk_lexed_code_blocks(&lexed_code_blocks);
    let resolved_scrap_graphs = resolve_compile_inputs(
        source_manager,
        &inputs,
        &lexed_code_blocks,
        &chunked_code_blocks,
    )?;
    let parsed_module_chunks =
        parse_module_chunks(source_manager, &lexed_code_blocks, &chunked_code_blocks)?;
    let parsed_scrap_references = parse_scrap_references(
        source_manager,
        &inputs,
        &lexed_code_blocks,
        &resolved_scrap_graphs,
        &parsed_module_chunks,
    )?;

    // Only successfully parsed imports effective at a module root can demand
    // optional source. Unknown and unavailable names remain absent here so the
    // semantic import resolver can diagnose their precise catalog boundary.
    let explicit_activation_roots = discover_explicit_environment_activation_roots(
        &resolved_environment,
        &inputs,
        &parsed_module_chunks,
        &parsed_scrap_references,
    );
    activate_environment_component_closure(
        &explicit_activation_roots,
        component_catalog,
        &resolved_environment,
        source_manager,
        compiler_sources,
        &mut embedded_environment_modules,
    )?;
    let prepared_compiler_modules = PreparedCompilerModules {
        kernel: &embedded_kernel,
        prelude: &embedded_prelude,
        environment: &embedded_environment_modules,
    };
    let checked_programs = check_parsed_modules(
        source_manager,
        prepared_compiler_modules,
        &resolved_environment,
        &inputs,
        &parsed_module_chunks,
        &parsed_scrap_references,
    )?;
    validate_executable_entry_point(emit, &checked_programs)?;
    let lowered_programs =
        lower_checked_programs(source_manager, &inputs, emit, &checked_programs)?;
    let monomorphic_programs =
        monomorphize_lowered_programs(source_manager, &inputs, emit, lowered_programs.as_deref())?;
    let reachable_foreign_symbols =
        collect_reachable_foreign_symbols(monomorphic_programs.as_deref());
    let llvm_ir = emit_llvm_ir(
        source_manager,
        &inputs,
        emit,
        monomorphic_programs.as_deref(),
    )?;
    let object = emit_object_code(
        source_manager,
        &inputs,
        emit,
        monomorphic_programs.as_deref(),
    )?;
    let executable_path = link_executable(
        emit,
        target,
        &resolved_environment,
        object.as_deref(),
        options.output_path(),
        options.artifact_native_inputs(),
        &reachable_foreign_symbols,
    )?;
    let object = if emit == EmitKind::Object {
        object
    } else {
        None
    };
    let compile_result = CompileResult {
        resolved_environment,
        source_manager: std::mem::take(source_manager),
        embedded_kernel,
        embedded_prelude,
        embedded_environment_modules,
        inputs,
        lexed_code_blocks,
        chunked_code_blocks,
        resolved_scrap_graphs,
        parsed_module_chunks,
        parsed_declaration_scrap_references: parsed_scrap_references.declarations,
        parsed_enum_body_scrap_references: parsed_scrap_references.enum_bodies,
        parsed_struct_body_scrap_references: parsed_scrap_references.struct_bodies,
        parsed_statement_scrap_references: parsed_scrap_references.statements,
        checked_programs,
        lowered_programs,
        monomorphic_programs,
        reachable_foreign_symbols,
        llvm_ir,
        object,
        executable_path,
    };

    Ok(compile_result)
}

/// Finds profile-authorized activation roots in effective primary syntax order.
///
/// Parsing and literate resolution have already succeeded. The semantic helper
/// expands only declaration scraps referenced at module scope, so an import in
/// a nested implementation cannot load a component merely because its tokens
/// survived the broad declaration-scrap grammar.
fn discover_explicit_environment_activation_roots(
    resolved_environment: &ResolvedEnvironment,
    inputs: &[CompileInput],
    parsed_module_chunks: &[ParsedModuleChunk],
    parsed_scrap_references: &ParsedScrapReferenceGroups,
) -> Vec<EnvironmentModuleRole> {
    debug_assert_eq!(inputs.len(), parsed_scrap_references.declarations.len());

    let mut roots = Vec::new();
    let mut code_block_start = 0usize;
    for (input_index, input) in inputs.iter().enumerate() {
        let code_block_end = code_block_start + compile_input_code_block_count(input);
        let module_chunks = parsed_module_chunks
            .iter()
            .filter(|chunk| (code_block_start..code_block_end).contains(&chunk.code_block_index()))
            .map(|chunk| {
                ModuleSyntaxInput::new(chunk.code_block_index() - code_block_start, chunk.module())
            })
            .collect::<Vec<_>>();
        let scraps = lace_sema::ParsedScrapSyntaxInput::new(
            parsed_scrap_references.declarations[input_index].references(),
            parsed_scrap_references.struct_bodies[input_index].references(),
            parsed_scrap_references.statements[input_index].references(),
        )
        .with_enum_body_references(parsed_scrap_references.enum_bodies[input_index].references());
        let primary = LogicalModuleSyntaxInput::new("<activation-discovery>", &module_chunks);
        roots.extend(
            discover_effective_module_imports(&primary, scraps)
                .into_iter()
                .filter_map(|import| {
                    resolved_environment.available_module_role_named(import.module_name().text())
                }),
        );
        code_block_start = code_block_end;
    }
    roots
}

/// Loads the deterministic first-demand closure of ordinary environment source.
///
/// Exact roots have already passed profile policy. Each newly parsed component
/// may append available roles named by its direct module imports. Checking the
/// retained activated-role inventory before lookup suppresses duplicates and
/// makes cycles terminate without conflating import visibility with loading.
fn activate_environment_component_closure(
    roots: &[EnvironmentModuleRole],
    component_catalog: &[CompilerEnvironmentModuleSources],
    resolved_environment: &ResolvedEnvironment,
    source_manager: &mut SourceManager,
    compiler_sources: &mut RegisteredCompilerSources,
    embedded_environment_modules: &mut Vec<EmbeddedEnvironmentModule>,
) -> Result<(), CompileError> {
    let mut pending = roots.to_vec();
    let mut next = 0usize;
    while let Some(role) = pending.get(next).copied() {
        next += 1;
        if embedded_environment_modules
            .iter()
            .any(|component| component.role() == role)
        {
            continue;
        }
        assert!(
            resolved_environment
                .available_module_roles()
                .contains(&role),
            "activation roots must be authorized by profile availability",
        );

        let descriptor = component_for_role(component_catalog, role);
        let registered =
            compiler_sources.register_environment_component(source_manager, descriptor);
        let public_interface = prepare_embedded_compiler_module(
            source_manager,
            registered.public_interface_source_id,
        )?;
        let private_implementation = registered
            .private_implementation_source_id
            .map(|source_id| {
                prepare_embedded_compiler_module(source_manager, source_id)
                    .map(|component| EmbeddedEnvironmentPrivateImplementation { component })
            })
            .transpose()?;
        let transitive_roles = public_interface
            .module
            .declarations()
            .iter()
            .chain(
                private_implementation
                    .iter()
                    .flat_map(|part| part.module().declarations()),
            )
            .filter_map(|declaration| match declaration {
                DeclarationSyntax::Import(import) => {
                    resolved_environment.available_module_role_named(import.module_name().text())
                }
                DeclarationSyntax::Alias(_)
                | DeclarationSyntax::Enum(_)
                | DeclarationSyntax::Function(_)
                | DeclarationSyntax::Foreign(_)
                | DeclarationSyntax::Interface(_)
                | DeclarationSyntax::Implementation(_)
                | DeclarationSyntax::Operator(_)
                | DeclarationSyntax::PrecedenceGroup(_)
                | DeclarationSyntax::Struct(_)
                | DeclarationSyntax::Kernel(_)
                | DeclarationSyntax::CoreType(_)
                | DeclarationSyntax::CoreFunction(_)
                | DeclarationSyntax::TargetFacility(_)
                | DeclarationSyntax::ScrapReference(_) => None,
            })
            .collect::<Vec<_>>();

        embedded_environment_modules.push(EmbeddedEnvironmentModule {
            role,
            name: ModuleName::new(descriptor.module_name()),
            public_interface,
            private_implementation,
        });
        pending.extend(transitive_roles);
    }

    Ok(())
}

/// Prepares one registered compiler component through ordinary front-end operations.
///
/// The caller registers this exact source before preparation, whether the
/// component is a bootstrap layer, automatic root, or later explicit demand.
/// A compiler component is a complete plain module: an empty or comment-only
/// component parses as an empty module, while a literate scrap definition is
/// rejected instead of silently abandoning its body.
fn prepare_embedded_compiler_module(
    source_manager: &SourceManager,
    source_id: SourceID,
) -> Result<EmbeddedCompilerModule, CompileError> {
    let source = source_manager
        .source(source_id)
        .expect("embedded compiler source was just inserted");
    let span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("whole-file span should fit the embedded compiler source");
    let code_chunk = CodeChunk { source_id, span };
    let lexed_code_block = lex_code_chunk(source_manager, &code_chunk)?;
    let chunks = lace_literate::chunk_code_block(&lexed_code_block);

    if let Some(first_definition) = chunks.scrap_definitions().first() {
        let introduction = &lexed_code_block.tokens()[first_definition.introduction_token_index()];
        let diagnostic = Diagnostic::new(
            Severity::Error,
            "compiler component contains a literate scrap definition",
            Label::new(
                introduction.raw_token().span(),
                "compiler components must be complete plain modules",
            ),
        );

        return Err(CompileError::InvalidCompilerComponent {
            source_name: source.name().to_owned(),
            diagnostic: Box::new(diagnostic),
        });
    }

    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed_code_block.tokens().len()));
    let module =
        lace_syntax::parse_module_chunk(&lexed_code_block, module_chunk).map_err(|source| {
            CompileError::ParseSource {
                source_name: source_name(
                    source_manager,
                    source.diagnostic().primary().span().source_id(),
                ),
                source,
            }
        })?;

    Ok(EmbeddedCompilerModule {
        source_id,
        lexed_code_block,
        chunks,
        module,
    })
}

fn validate_emit_request(input_count: usize, options: &CompileOptions) -> Result<(), CompileError> {
    let emit = options.emit();

    if emit != EmitKind::Executable && !options.artifact_native_inputs().is_empty() {
        return Err(CompileError::NativeInputsRequireExecutable { emit });
    }

    match emit {
        EmitKind::HIR | EmitKind::LIR => Ok(()),
        EmitKind::LLVMIR | EmitKind::Object => {
            if input_count > 1 {
                return Err(CompileError::UnsupportedMultipleInputs { emit, input_count });
            }

            Ok(())
        }
        EmitKind::Executable => {
            if options.output_path().is_none() {
                return Err(CompileError::MissingOutput { emit });
            }

            if input_count > 1 {
                return Err(CompileError::UnsupportedMultipleInputs { emit, input_count });
            }

            Ok(())
        }
    }
}

/// Validates capabilities only after the request shape and profile are valid.
///
/// Separating this check from structural invocation validation preserves useful
/// precedence: a malformed request reports its missing output or misplaced
/// native input before asking whether its otherwise-valid artifact can be
/// provided by the selected environment.
///
fn validate_environment_capabilities(
    options: &CompileOptions,
    resolved_environment: &ResolvedEnvironment,
) -> Result<(), CompileError> {
    if options.emit() != EmitKind::Executable
        || resolved_environment
            .executable_link_provider_selection()
            .is_some()
    {
        return Ok(());
    }

    Err(CompileError::MissingEnvironmentCapability {
        profile: resolved_environment.profile(),
        capability: EnvironmentCapability::ExecutableLinkProvider,
    })
}

/// Discovers package, artifact, and module configuration from filesystem conventions.
pub fn discover_package_configuration(
    package_root: impl AsRef<Path>,
) -> Result<PackageConfiguration, DiscoverPackageError> {
    let package_root = package_root.as_ref().to_path_buf();
    let package_document = package_root.join("package.lace.md");

    if !package_document.is_file() {
        return Err(DiscoverPackageError::MissingPackageDocument { package_root });
    }

    let source_root = convention_source_root(&package_root)?;
    let artifacts = discover_artifacts(&source_root)?;

    Ok(PackageConfiguration {
        package_root,
        package_document,
        source_root,
        artifacts,
    })
}

fn load_plain_source_file_into(
    path: &Path,
    source_manager: &mut SourceManager,
) -> Result<CompileInput, LoadSourceError> {
    if path.extension().and_then(|extension| extension.to_str()) != Some("lace") {
        return Err(LoadSourceError::UnsupportedInput {
            path: path.to_path_buf(),
        });
    }

    let text = fs::read_to_string(path).map_err(|source| LoadSourceError::ReadFailed {
        path: path.to_path_buf(),
        source,
    })?;

    let source_id = source_manager.add_source(path.display().to_string(), text);
    let source_file = source_manager
        .source(source_id)
        .expect("source was just inserted");
    let whole_file_span = source_file
        .span(BytePosition::new(0), source_file.text().end_position())
        .expect("whole-file span should fit the inserted source");

    let code_chunk = CodeChunk {
        source_id,
        span: whole_file_span,
    };

    Ok(CompileInput {
        source_id,
        kind: CompileInputKind::PlainCode { code_chunk },
    })
}

fn load_source_file_into(
    path: &Path,
    source_manager: &mut SourceManager,
) -> Result<CompileInput, LoadSourceError> {
    if path.extension().and_then(|extension| extension.to_str()) == Some("lace") {
        return load_plain_source_file_into(path, source_manager);
    }

    if is_lace_markdown_file(path) {
        return load_markdown_source_file_into(path, source_manager);
    }

    Err(LoadSourceError::UnsupportedInput {
        path: path.to_path_buf(),
    })
}

fn load_markdown_source_file_into(
    path: &Path,
    source_manager: &mut SourceManager,
) -> Result<CompileInput, LoadSourceError> {
    let text = fs::read_to_string(path).map_err(|source| LoadSourceError::ReadFailed {
        path: path.to_path_buf(),
        source,
    })?;

    let source_id = source_manager.add_source(path.display().to_string(), text);
    let source_file = source_manager
        .source(source_id)
        .expect("source was just inserted");
    let markdown_document =
        lace_markdown::parse_markdown_document(source_file).map_err(|source| {
            LoadSourceError::ParseMarkdown {
                path: path.to_path_buf(),
                source,
            }
        })?;
    let code_chunks = markdown_document
        .code_blocks()
        .iter()
        .map(|code_block| CodeChunk {
            source_id: code_block.source_id(),
            span: code_block.body_span(),
        })
        .collect();

    Ok(CompileInput {
        source_id,
        kind: CompileInputKind::Markdown { code_chunks },
    })
}

fn lex_compile_inputs(
    source_manager: &SourceManager,
    inputs: &[CompileInput],
) -> Result<Vec<LexedCodeBlock>, CompileError> {
    let mut lexed_code_blocks = Vec::new();

    for input in inputs {
        match input.kind() {
            CompileInputKind::PlainCode { code_chunk } => {
                lexed_code_blocks.push(lex_code_chunk(source_manager, code_chunk)?);
            }
            CompileInputKind::Markdown { code_chunks } => {
                for code_chunk in code_chunks {
                    lexed_code_blocks.push(lex_code_chunk(source_manager, code_chunk)?);
                }
            }
        }
    }

    Ok(lexed_code_blocks)
}

fn lex_code_chunk(
    source_manager: &SourceManager,
    code_chunk: &CodeChunk,
) -> Result<LexedCodeBlock, CompileError> {
    let source = source_manager
        .source(code_chunk.source_id())
        .expect("code chunk should refer to a loaded source file");

    lace_lex::lex_code_block(source, code_chunk.span()).map_err(|lex_error| {
        CompileError::LexSource {
            source_name: source.name().to_owned(),
            source: lex_error,
        }
    })
}

fn chunk_lexed_code_blocks(lexed_code_blocks: &[LexedCodeBlock]) -> Vec<CodeBlockChunks> {
    lexed_code_blocks
        .iter()
        .map(lace_literate::chunk_code_block)
        .collect()
}

fn resolve_compile_inputs(
    source_manager: &SourceManager,
    inputs: &[CompileInput],
    lexed_code_blocks: &[LexedCodeBlock],
    chunked_code_blocks: &[CodeBlockChunks],
) -> Result<Vec<ResolvedScrapGraph>, CompileError> {
    let mut resolved_scrap_graphs = Vec::with_capacity(inputs.len());
    let mut code_block_start = 0usize;

    for input in inputs {
        let code_block_count = compile_input_code_block_count(input);
        let code_block_end = code_block_start + code_block_count;
        let document_code_blocks = lexed_code_blocks[code_block_start..code_block_end]
            .iter()
            .zip(chunked_code_blocks[code_block_start..code_block_end].iter())
            .map(|(lexed_code_block, chunks)| DocumentCodeBlock::new(lexed_code_block, chunks))
            .collect::<Vec<_>>();
        let graph =
            lace_literate::resolve_scraps_in_document(document_code_blocks).map_err(|source| {
                CompileError::ResolveScraps {
                    source_name: source_name(source_manager, input.source_id()),
                    source,
                }
            })?;

        resolved_scrap_graphs.push(graph);
        code_block_start = code_block_end;
    }

    debug_assert_eq!(code_block_start, lexed_code_blocks.len());
    debug_assert_eq!(lexed_code_blocks.len(), chunked_code_blocks.len());

    Ok(resolved_scrap_graphs)
}

fn parse_module_chunks(
    source_manager: &SourceManager,
    lexed_code_blocks: &[LexedCodeBlock],
    chunked_code_blocks: &[CodeBlockChunks],
) -> Result<Vec<ParsedModuleChunk>, CompileError> {
    debug_assert_eq!(lexed_code_blocks.len(), chunked_code_blocks.len());

    let mut parsed_module_chunks = Vec::new();

    for (code_block_index, (lexed_code_block, chunks)) in lexed_code_blocks
        .iter()
        .zip(chunked_code_blocks.iter())
        .enumerate()
    {
        let Some(module_chunk) = chunks.module_chunk() else {
            continue;
        };
        let module =
            lace_syntax::parse_module_chunk(lexed_code_block, module_chunk).map_err(|source| {
                CompileError::ParseSource {
                    source_name: source_name(source_manager, lexed_code_block.source_id()),
                    source,
                }
            })?;

        parsed_module_chunks.push(ParsedModuleChunk {
            code_block_index,
            module,
        });
    }

    Ok(parsed_module_chunks)
}

struct ParsedScrapReferenceGroups {
    declarations: Vec<ParsedInputDeclarationScrapReferences>,
    enum_bodies: Vec<ParsedInputEnumBodyScrapReferences>,
    struct_bodies: Vec<ParsedInputStructBodyScrapReferences>,
    statements: Vec<ParsedInputStatementScrapReferences>,
}

#[derive(Default)]
struct ParsedInputScrapReferences {
    declarations: Vec<ParsedDeclarationScrapReference>,
    enum_bodies: Vec<ParsedEnumBodyScrapReference>,
    struct_bodies: Vec<ParsedStructBodyScrapReference>,
    statements: Vec<ParsedStatementScrapReference>,
}

fn parse_scrap_references(
    source_manager: &SourceManager,
    inputs: &[CompileInput],
    lexed_code_blocks: &[LexedCodeBlock],
    resolved_scrap_graphs: &[ResolvedScrapGraph],
    parsed_module_chunks: &[ParsedModuleChunk],
) -> Result<ParsedScrapReferenceGroups, CompileError> {
    debug_assert_eq!(inputs.len(), resolved_scrap_graphs.len());

    let mut declarations = Vec::with_capacity(inputs.len());
    let mut enum_bodies = Vec::with_capacity(inputs.len());
    let mut struct_bodies = Vec::with_capacity(inputs.len());
    let mut statements = Vec::with_capacity(inputs.len());
    let mut code_block_start = 0usize;

    for (input_index, input) in inputs.iter().enumerate() {
        let code_block_count = compile_input_code_block_count(input);
        let code_block_end = code_block_start + code_block_count;
        let mut parsed_input = ParsedInputScrapReferences::default();

        for parsed_module in parsed_module_chunks {
            if !(code_block_start..code_block_end).contains(&parsed_module.code_block_index()) {
                continue;
            }

            let local_code_block_index = parsed_module.code_block_index() - code_block_start;
            collect_scrap_references_in_module(
                source_manager,
                &lexed_code_blocks[code_block_start..code_block_end],
                &resolved_scrap_graphs[input_index],
                local_code_block_index,
                parsed_module.module(),
                &mut parsed_input,
            )?;
        }

        declarations.push(ParsedInputDeclarationScrapReferences {
            input_index,
            references: parsed_input.declarations,
        });
        enum_bodies.push(ParsedInputEnumBodyScrapReferences {
            input_index,
            references: parsed_input.enum_bodies,
        });
        struct_bodies.push(ParsedInputStructBodyScrapReferences {
            input_index,
            references: parsed_input.struct_bodies,
        });
        statements.push(ParsedInputStatementScrapReferences {
            input_index,
            references: parsed_input.statements,
        });
        code_block_start = code_block_end;
    }

    debug_assert_eq!(code_block_start, lexed_code_blocks.len());

    Ok(ParsedScrapReferenceGroups {
        declarations,
        enum_bodies,
        struct_bodies,
        statements,
    })
}

fn collect_scrap_references_in_module(
    source_manager: &SourceManager,
    lexed_code_blocks: &[LexedCodeBlock],
    resolved_scrap_graph: &ResolvedScrapGraph,
    local_code_block_index: usize,
    module: &ModuleSyntax,
    parsed_input: &mut ParsedInputScrapReferences,
) -> Result<(), CompileError> {
    collect_scrap_references_in_declarations(
        source_manager,
        lexed_code_blocks,
        resolved_scrap_graph,
        local_code_block_index,
        module.declarations(),
        parsed_input,
    )
}

fn collect_scrap_references_in_declarations(
    source_manager: &SourceManager,
    lexed_code_blocks: &[LexedCodeBlock],
    resolved_scrap_graph: &ResolvedScrapGraph,
    local_code_block_index: usize,
    declarations: &[DeclarationSyntax],
    parsed_input: &mut ParsedInputScrapReferences,
) -> Result<(), CompileError> {
    for declaration in declarations {
        match declaration {
            // Alias values and import names have no literate scrap-reference
            // form. Foreign, kernel, Core-role, and target-facility signatures
            // likewise contain no scrap form; each is also bodyless.
            DeclarationSyntax::Alias(_)
            | DeclarationSyntax::CoreFunction(_)
            | DeclarationSyntax::CoreType(_)
            | DeclarationSyntax::Foreign(_)
            | DeclarationSyntax::Import(_)
            | DeclarationSyntax::Kernel(_)
            | DeclarationSyntax::TargetFacility(_) => {}
            DeclarationSyntax::Function(function) => collect_scrap_references_in_statements(
                source_manager,
                lexed_code_blocks,
                resolved_scrap_graph,
                local_code_block_index,
                function.body().statements(),
                parsed_input,
            )?,
            DeclarationSyntax::Enum(enumeration) => collect_scrap_references_in_enum_body(
                source_manager,
                lexed_code_blocks,
                resolved_scrap_graph,
                local_code_block_index,
                enumeration.body().elements(),
                parsed_input,
            )?,
            DeclarationSyntax::Interface(_)
            | DeclarationSyntax::Operator(_)
            | DeclarationSyntax::PrecedenceGroup(_) => {}
            DeclarationSyntax::Struct(structure) => collect_scrap_references_in_struct_body(
                source_manager,
                lexed_code_blocks,
                resolved_scrap_graph,
                local_code_block_index,
                structure.body().elements(),
                parsed_input,
            )?,
            DeclarationSyntax::Implementation(implementation) => {
                collect_scrap_references_in_declarations(
                    source_manager,
                    lexed_code_blocks,
                    resolved_scrap_graph,
                    local_code_block_index,
                    implementation.body().declarations(),
                    parsed_input,
                )?;
            }
            DeclarationSyntax::ScrapReference(reference) => {
                let parsed_reference = parse_declaration_scrap_reference(
                    source_manager,
                    lexed_code_blocks,
                    resolved_scrap_graph,
                    local_code_block_index,
                    reference,
                )?;
                let nested_modules = parsed_reference.definition_modules().to_vec();

                parsed_input.declarations.push(parsed_reference);

                for definition in nested_modules {
                    collect_scrap_references_in_module(
                        source_manager,
                        lexed_code_blocks,
                        resolved_scrap_graph,
                        definition.code_block_index(),
                        definition.body(),
                        parsed_input,
                    )?;
                }
            }
        }
    }

    Ok(())
}

/// Collects case-position literate references in effective source order.
///
/// Definitions remain in the owning enum's closed case inventory. Recursing
/// with the definition's code-block coordinate preserves exact nested
/// provenance while reusing the same enum-body grammar at every depth.
fn collect_scrap_references_in_enum_body(
    source_manager: &SourceManager,
    lexed_code_blocks: &[LexedCodeBlock],
    resolved_scrap_graph: &ResolvedScrapGraph,
    local_code_block_index: usize,
    elements: &[EnumBodyElementSyntax],
    parsed_input: &mut ParsedInputScrapReferences,
) -> Result<(), CompileError> {
    for element in elements {
        match element {
            EnumBodyElementSyntax::Case(_) => {}
            EnumBodyElementSyntax::ScrapReference(reference) => {
                let parsed_reference = parse_enum_body_scrap_reference(
                    source_manager,
                    lexed_code_blocks,
                    resolved_scrap_graph,
                    local_code_block_index,
                    reference,
                )?;
                let nested_bodies = parsed_reference.definition_bodies().to_vec();

                parsed_input.enum_bodies.push(parsed_reference);

                for definition in nested_bodies {
                    collect_scrap_references_in_enum_body(
                        source_manager,
                        lexed_code_blocks,
                        resolved_scrap_graph,
                        definition.code_block_index(),
                        definition.body().elements(),
                        parsed_input,
                    )?;
                }
            }
        }
    }

    Ok(())
}

/// Collects field-position literate references in effective source order.
///
/// A matching definition remains part of the owning struct's ordered field
/// sequence, so nested references are walked with the definition's code-block
/// identity and the same struct-body parser instead of module grammar.
///
fn collect_scrap_references_in_struct_body(
    source_manager: &SourceManager,
    lexed_code_blocks: &[LexedCodeBlock],
    resolved_scrap_graph: &ResolvedScrapGraph,
    local_code_block_index: usize,
    elements: &[StructBodyElementSyntax],
    parsed_input: &mut ParsedInputScrapReferences,
) -> Result<(), CompileError> {
    for element in elements {
        match element {
            StructBodyElementSyntax::StoredField(_) => {}
            StructBodyElementSyntax::ScrapReference(reference) => {
                let parsed_reference = parse_struct_body_scrap_reference(
                    source_manager,
                    lexed_code_blocks,
                    resolved_scrap_graph,
                    local_code_block_index,
                    reference,
                )?;
                let nested_bodies = parsed_reference.definition_bodies().to_vec();

                parsed_input.struct_bodies.push(parsed_reference);

                for definition in nested_bodies {
                    collect_scrap_references_in_struct_body(
                        source_manager,
                        lexed_code_blocks,
                        resolved_scrap_graph,
                        definition.code_block_index(),
                        definition.body().elements(),
                        parsed_input,
                    )?;
                }
            }
        }
    }

    Ok(())
}

fn collect_scrap_references_in_statements(
    source_manager: &SourceManager,
    lexed_code_blocks: &[LexedCodeBlock],
    resolved_scrap_graph: &ResolvedScrapGraph,
    local_code_block_index: usize,
    statements: &[StatementSyntax],
    parsed_input: &mut ParsedInputScrapReferences,
) -> Result<(), CompileError> {
    for statement in statements {
        match statement {
            StatementSyntax::Expression(_)
            | StatementSyntax::Binding(_)
            | StatementSyntax::Assignment(_)
            | StatementSyntax::Return(_) => {}
            StatementSyntax::If(conditional) => {
                // Conditional arms are nested statement containers, but their
                // scrap references still belong to the code block containing
                // the conditional. Walk every written outcome in source order
                // so the flattened reference inventory remains depth-first.
                collect_scrap_references_in_statements(
                    source_manager,
                    lexed_code_blocks,
                    resolved_scrap_graph,
                    local_code_block_index,
                    conditional.then_block().statements(),
                    parsed_input,
                )?;
                for else_if in conditional.else_if_clauses() {
                    collect_scrap_references_in_statements(
                        source_manager,
                        lexed_code_blocks,
                        resolved_scrap_graph,
                        local_code_block_index,
                        else_if.body().statements(),
                        parsed_input,
                    )?;
                }
                if let Some(final_else) = conditional.else_clause() {
                    collect_scrap_references_in_statements(
                        source_manager,
                        lexed_code_blocks,
                        resolved_scrap_graph,
                        local_code_block_index,
                        final_else.body().statements(),
                        parsed_input,
                    )?;
                }
            }
            StatementSyntax::Match(match_statement) => {
                for arm in match_statement.arms() {
                    collect_scrap_references_in_statements(
                        source_manager,
                        lexed_code_blocks,
                        resolved_scrap_graph,
                        local_code_block_index,
                        arm.body().statements(),
                        parsed_input,
                    )?;
                }
            }
            StatementSyntax::While(loop_statement) => {
                // A loop body is another nested statement container in the
                // same source code block. Discover its references before
                // semantic checking so syntax accepted ahead of HIR support
                // cannot hide unresolved or malformed literate definitions.
                collect_scrap_references_in_statements(
                    source_manager,
                    lexed_code_blocks,
                    resolved_scrap_graph,
                    local_code_block_index,
                    loop_statement.body().statements(),
                    parsed_input,
                )?;
            }
            StatementSyntax::ScrapReference(reference) => {
                let parsed_reference = parse_statement_scrap_reference(
                    source_manager,
                    lexed_code_blocks,
                    resolved_scrap_graph,
                    local_code_block_index,
                    reference,
                )?;
                let nested_statement_bodies = parsed_reference.definition_bodies().to_vec();

                parsed_input.statements.push(parsed_reference);

                for definition in nested_statement_bodies {
                    collect_scrap_references_in_statements(
                        source_manager,
                        lexed_code_blocks,
                        resolved_scrap_graph,
                        definition.code_block_index(),
                        definition.body().statements(),
                        parsed_input,
                    )?;
                }
            }
        }
    }

    Ok(())
}

fn parse_declaration_scrap_reference(
    source_manager: &SourceManager,
    lexed_code_blocks: &[LexedCodeBlock],
    resolved_scrap_graph: &ResolvedScrapGraph,
    local_code_block_index: usize,
    reference: &lace_syntax::ScrapReferenceSyntax,
) -> Result<ParsedDeclarationScrapReference, CompileError> {
    lace_syntax::parse_resolved_declaration_scrap_reference(
        lexed_code_blocks,
        resolved_scrap_graph,
        local_code_block_index,
        reference,
    )
    .map_err(|source| {
        let source_name = source_name(
            source_manager,
            source.diagnostic().primary().span().source_id(),
        );

        CompileError::ParseSource {
            source_name,
            source,
        }
    })
}

fn parse_statement_scrap_reference(
    source_manager: &SourceManager,
    lexed_code_blocks: &[LexedCodeBlock],
    resolved_scrap_graph: &ResolvedScrapGraph,
    local_code_block_index: usize,
    reference: &lace_syntax::ScrapReferenceStatementSyntax,
) -> Result<ParsedStatementScrapReference, CompileError> {
    lace_syntax::parse_resolved_statement_scrap_reference(
        lexed_code_blocks,
        resolved_scrap_graph,
        local_code_block_index,
        reference,
    )
    .map_err(|source| {
        let source_name = source_name(
            source_manager,
            source.diagnostic().primary().span().source_id(),
        );

        CompileError::ParseSource {
            source_name,
            source,
        }
    })
}

fn parse_struct_body_scrap_reference(
    source_manager: &SourceManager,
    lexed_code_blocks: &[LexedCodeBlock],
    resolved_scrap_graph: &ResolvedScrapGraph,
    local_code_block_index: usize,
    reference: &lace_syntax::ScrapReferenceSyntax,
) -> Result<ParsedStructBodyScrapReference, CompileError> {
    lace_syntax::parse_resolved_struct_body_scrap_reference(
        lexed_code_blocks,
        resolved_scrap_graph,
        local_code_block_index,
        reference,
    )
    .map_err(|source| {
        let source_name = source_name(
            source_manager,
            source.diagnostic().primary().span().source_id(),
        );

        CompileError::ParseSource {
            source_name,
            source,
        }
    })
}

fn parse_enum_body_scrap_reference(
    source_manager: &SourceManager,
    lexed_code_blocks: &[LexedCodeBlock],
    resolved_scrap_graph: &ResolvedScrapGraph,
    local_code_block_index: usize,
    reference: &lace_syntax::ScrapReferenceSyntax,
) -> Result<ParsedEnumBodyScrapReference, CompileError> {
    lace_syntax::parse_resolved_enum_body_scrap_reference(
        lexed_code_blocks,
        resolved_scrap_graph,
        local_code_block_index,
        reference,
    )
    .map_err(|source| {
        let source_name = source_name(
            source_manager,
            source.diagnostic().primary().span().source_id(),
        );

        CompileError::ParseSource {
            source_name,
            source,
        }
    })
}

fn check_parsed_modules(
    source_manager: &SourceManager,
    compiler_modules: PreparedCompilerModules<'_>,
    resolved_environment: &ResolvedEnvironment,
    inputs: &[CompileInput],
    parsed_module_chunks: &[ParsedModuleChunk],
    parsed_scrap_references: &ParsedScrapReferenceGroups,
) -> Result<Vec<CheckedProgram>, CompileError> {
    debug_assert_eq!(
        inputs.len(),
        parsed_scrap_references.declarations.len(),
        "parsed declaration scrap groups should match inputs"
    );
    debug_assert_eq!(
        inputs.len(),
        parsed_scrap_references.enum_bodies.len(),
        "parsed enum-body scrap groups should match inputs"
    );
    debug_assert_eq!(
        inputs.len(),
        parsed_scrap_references.struct_bodies.len(),
        "parsed struct-body scrap groups should match inputs"
    );
    debug_assert_eq!(
        inputs.len(),
        parsed_scrap_references.statements.len(),
        "parsed statement scrap groups should match inputs"
    );

    // Each activated component is one logical module assembled from a complete
    // public plain source and an optional complete private plain source. Build
    // stable chunk storage before the logical inputs that borrow it, then reuse
    // the parsed syntax while every input-local semantic check allocates fresh
    // module identities and HIR owners.
    let environment_module_chunks = compiler_modules
        .environment
        .iter()
        .map(|component| {
            [ModuleSyntaxInput::new(
                0,
                component.public_interface_module(),
            )]
        })
        .collect::<Vec<_>>();
    let environment_private_chunks = compiler_modules
        .environment
        .iter()
        .map(|component| {
            component
                .private_implementation()
                .map(|part| vec![ModuleSyntaxInput::new(1, part.module())])
                .unwrap_or_default()
        })
        .collect::<Vec<_>>();
    let environment_inputs = compiler_modules
        .environment
        .iter()
        .zip(&environment_module_chunks)
        .zip(&environment_private_chunks)
        .map(|((component, chunks), private_chunks)| {
            EnvironmentModuleSyntaxInput::new(
                component.role(),
                LogicalModuleSyntaxInput::new(component.name().as_str(), chunks),
            )
            .with_private_implementation_chunks(private_chunks)
        })
        .collect::<Vec<_>>();

    let mut checked_programs = Vec::with_capacity(inputs.len());
    let mut code_block_start = 0usize;

    for (input_index, input) in inputs.iter().enumerate() {
        let code_block_count = compile_input_code_block_count(input);
        let code_block_end = code_block_start + code_block_count;
        let module_inputs = parsed_module_chunks
            .iter()
            .filter(|parsed_module| {
                (code_block_start..code_block_end).contains(&parsed_module.code_block_index())
            })
            .map(|parsed_module| {
                ModuleSyntaxInput::new(
                    parsed_module.code_block_index() - code_block_start,
                    parsed_module.module(),
                )
            })
            .collect::<Vec<_>>();

        let scrap_input = lace_sema::ParsedScrapSyntaxInput::new(
            parsed_scrap_references.declarations[input_index].references(),
            parsed_scrap_references.struct_bodies[input_index].references(),
            parsed_scrap_references.statements[input_index].references(),
        )
        .with_enum_body_references(parsed_scrap_references.enum_bodies[input_index].references());
        let logical_name = source_name(source_manager, input.source_id());
        let input_program = lace_sema::check_semantic_program(
            KernelSyntaxInput::new(compiler_modules.kernel.module()),
            SemanticProgramInput::new_for_target(
                resolved_environment.target_description(),
                Some(PreludeSyntaxInput::new(compiler_modules.prelude.module())),
                &environment_inputs,
                LogicalModuleSyntaxInput::new(logical_name, &module_inputs),
                scrap_input,
            )
            .with_known_environment_modules(resolved_environment.known_environment_modules())
            .with_available_environment_modules(resolved_environment.available_module_roles())
            .with_automatic_environment_imports(
                resolved_environment.automatically_imported_module_roles(),
            ),
        )
        .map_err(|source| match source {
            SemanticProgramCheckError::InvalidInput(source) => {
                CompileError::InvalidSemanticProgramInput { source }
            }
            SemanticProgramCheckError::Semantic(source) => {
                semantic_compile_error(source_manager, input, source)
            }
        })?;

        checked_programs.push(input_program);
        code_block_start = code_block_end;
    }

    Ok(checked_programs)
}

/// Preserves checked programs as generic LIR for stages that consume it.
///
/// Semantic checking intentionally accepts valid types whose runtime meaning
/// the current backend-independent IR cannot preserve. This boundary therefore
/// pairs each checked program with its explicit input for source-aware error
/// routing and publishes the collection only when every translation succeeds.
///
fn lower_checked_programs(
    source_manager: &SourceManager,
    inputs: &[CompileInput],
    emit: EmitKind,
    checked_programs: &[CheckedProgram],
) -> Result<Option<Vec<GenericLIRProgram>>, CompileError> {
    if !matches!(
        emit,
        EmitKind::LIR | EmitKind::LLVMIR | EmitKind::Object | EmitKind::Executable
    ) {
        return Ok(None);
    }

    assert_eq!(
        inputs.len(),
        checked_programs.len(),
        "each checked program must retain one explicit input for diagnostic routing"
    );

    let lowered_programs = checked_programs
        .iter()
        .zip(inputs)
        .map(|(program, input)| {
            lace_ir::lower_checked_program(program)
                .map_err(|source| generic_lir_lowering_compile_error(source_manager, input, source))
        })
        .collect::<Result<Vec<_>, _>>()?;

    Ok(Some(lowered_programs))
}

fn emit_llvm_ir(
    source_manager: &SourceManager,
    inputs: &[CompileInput],
    emit: EmitKind,
    monomorphic_programs: Option<&[MonomorphicLIRProgram]>,
) -> Result<Option<String>, CompileError> {
    if emit != EmitKind::LLVMIR {
        return Ok(None);
    }

    let [monomorphic_program] =
        monomorphic_programs.expect("LLVM IR emit should seal monomorphic programs first")
    else {
        unreachable!("LLVM IR emit validates exactly one input program")
    };
    let artifact = generate_target_artifact_with_llvm(
        monomorphic_program,
        TargetArtifactFormat::TextualLLVMIR,
    )
    .map_err(|source| llvm_code_generation_compile_error(source_manager, inputs, source))?;

    let TargetArtifact::TextualLLVMIR(llvm_ir) = artifact else {
        unreachable!("LLVM IR target artifact request returned object code")
    };

    Ok(Some(llvm_ir))
}

fn emit_object_code(
    source_manager: &SourceManager,
    inputs: &[CompileInput],
    emit: EmitKind,
    monomorphic_programs: Option<&[MonomorphicLIRProgram]>,
) -> Result<Option<Vec<u8>>, CompileError> {
    if !matches!(emit, EmitKind::Object | EmitKind::Executable) {
        return Ok(None);
    }

    let [monomorphic_program] =
        monomorphic_programs.expect("object emit should seal monomorphic programs first")
    else {
        unreachable!("object emit validates exactly one input program")
    };
    let artifact =
        generate_target_artifact_with_llvm(monomorphic_program, TargetArtifactFormat::ObjectCode)
            .map_err(|source| llvm_code_generation_compile_error(source_manager, inputs, source))?;

    let TargetArtifact::ObjectCode(object) = artifact else {
        unreachable!("host object target artifact request returned LLVM IR")
    };

    Ok(Some(object))
}

/// Seals every lowered input at the explicit generic-to-native boundary.
///
/// The vector is published only after every input succeeds. Consequently an
/// unsupported reachable specialization stops compilation before LLVM sees
/// any program, while a successful result retains both the generic source IR
/// and its independent runtime-only closure for later inspection.
fn monomorphize_lowered_programs(
    source_manager: &SourceManager,
    inputs: &[CompileInput],
    emit: EmitKind,
    lowered_programs: Option<&[GenericLIRProgram]>,
) -> Result<Option<Vec<MonomorphicLIRProgram>>, CompileError> {
    if !matches!(
        emit,
        EmitKind::LLVMIR | EmitKind::Object | EmitKind::Executable
    ) {
        return Ok(None);
    }

    let lowered_programs =
        lowered_programs.expect("native emits should lower generic LIR before monomorphizing");
    debug_assert_eq!(inputs.len(), lowered_programs.len());
    let mut monomorphic_programs = Vec::with_capacity(lowered_programs.len());

    for (input, lowered_program) in inputs.iter().zip(lowered_programs) {
        let monomorphic_program = lace_ir::monomorphize_lir(lowered_program)
            .map_err(|source| monomorphization_compile_error(source_manager, input, source))?;
        monomorphic_programs.push(monomorphic_program);
    }

    Ok(Some(monomorphic_programs))
}

/// Projects sealed exact-symbol contracts into driver-owned build evidence.
///
/// A monomorphic program already checks compatibility, canonicalizes equal
/// exact symbols, and orders the surviving contracts by first reachability.
/// Native stages currently accept exactly one input program. A future
/// multi-object build must define and validate cross-program ABI compatibility
/// before joining inventories; byte-only deduplication here would conceal a
/// conflict instead of checking it.
///
fn collect_reachable_foreign_symbols(
    monomorphic_programs: Option<&[MonomorphicLIRProgram]>,
) -> Vec<NativeSymbolName> {
    let Some(monomorphic_programs) = monomorphic_programs else {
        return Vec::new();
    };
    let [program] = monomorphic_programs else {
        unreachable!("native emit validation admits exactly one input program")
    };

    program
        .reachable_foreign_symbol_contracts()
        .iter()
        .map(|contract| NativeSymbolName::from_sealed_lir_symbol(contract.symbol()))
        .collect()
}

fn validate_executable_entry_point(
    emit: EmitKind,
    checked_programs: &[CheckedProgram],
) -> Result<(), CompileError> {
    if emit != EmitKind::Executable {
        return Ok(());
    }

    let has_entry_point = checked_programs.iter().any(|program| {
        direct_hir_functions(program.primary_hir_module()).any(|function| {
            function.name() == "main"
                && function.parameters().is_empty()
                && function.return_type() == program.types().int32()
        })
    });

    if has_entry_point {
        Ok(())
    } else {
        Err(CompileError::MissingExecutableEntryPoint)
    }
}

/// Iterates concrete top-level functions without flattening generic wrappers.
///
/// An executable entry point must already be a concrete declaration. Treating
/// a generic inner function as direct HIR here would erase the template
/// identity preserved by generic LIR before explicit monomorphization.
fn direct_hir_functions(module: &HIRModule) -> impl Iterator<Item = &HIRFunction> {
    module
        .declarations()
        .iter()
        .filter_map(|declaration| match declaration {
            HIRDeclaration::Function(function) => Some(function),
            HIRDeclaration::Generic(_) => None,
        })
}

/// Links an executable through the provider selected by the environment.
///
/// Request validation guarantees that executable emission has both a provider
/// and output path before code generation begins. This final stage composes
/// the environment's native-input prefix and suffix around the artifact layer,
/// then delegates provider-specific process execution without inventing a
/// default provider here.
///
fn link_executable(
    emit: EmitKind,
    target: Target,
    resolved_environment: &ResolvedEnvironment,
    object: Option<&[u8]>,
    output_path: Option<&Path>,
    artifact_native_inputs: &[NativeLinkInput],
    reachable_foreign_symbols: &[NativeSymbolName],
) -> Result<Option<PathBuf>, CompileError> {
    if emit != EmitKind::Executable {
        return Ok(None);
    }

    debug_assert_eq!(
        target,
        resolved_environment.target(),
        "executable linking must preserve the target accepted during environment resolution"
    );

    let executable_link_provider_selection = resolved_environment
        .executable_link_provider_selection()
        .expect("validated executable emit should have a link provider");
    let object = object.expect("executable emit should generate a temporary object first");
    let output_path = output_path.expect("executable emit should require an output path");
    let temporary_directory = tempfile::tempdir()
        .map_err(|source| CompileError::CreateTemporaryObjectDirectory { source })?;
    let generated_object_path = NativeInputPath::new("input.o", temporary_directory.path());
    let object_path = generated_object_path.resolved_path();

    fs::write(&object_path, object).map_err(|source| CompileError::WriteTemporaryObject {
        path: object_path.clone(),
        source,
    })?;

    // Environment resolution keeps profile inputs separate even when both
    // inventories are empty. The artifact layer can therefore grow without
    // inheriting startup or runtime dependencies from an implicit default.
    let native_input_layers = NativeLinkInputLayers {
        profile_prefix: resolved_environment.profile_prefix_native_inputs().to_vec(),
        artifact: std::iter::once(NativeLinkInput::ObjectFile(generated_object_path))
            .chain(artifact_native_inputs.iter().cloned())
            .collect(),
        profile_suffix: resolved_environment.profile_suffix_native_inputs().to_vec(),
    };
    let native_input_layer_layout = native_input_layers.layout();
    let request = native_input_layers.into_ordered_inputs().fold(
        LinkExecutableRequest::new(
            executable_link_provider_selection
                .compiler_driver_selection()
                .clone(),
            output_path,
        ),
        LinkExecutableRequest::with_native_input,
    );

    match executable_link_provider_selection.provider() {
        ExecutableLinkProvider::HostedCompilerDriver => {
            lace_link::link_executable(&request).map_err(|source| {
                CompileError::LinkExecutable {
                    source: ExecutableLinkFailure::new(
                        resolved_environment,
                        native_input_layer_layout,
                        reachable_foreign_symbols,
                        source,
                    ),
                }
            })?;
        }
    }

    Ok(Some(output_path.to_path_buf()))
}

/// Native inputs retained in their environment and artifact composition layers.
///
/// Profiles may need prefix inputs such as startup objects and suffix inputs
/// such as runtime libraries. Artifact inputs remain a distinct middle layer;
/// its generated Lace object is followed by the client-supplied native inputs.
/// Keeping this composition seam in the driver prevents either concern from
/// being represented as unordered per-kind collections.
struct NativeLinkInputLayers {
    profile_prefix: Vec<NativeLinkInput>,
    artifact: Vec<NativeLinkInput>,
    profile_suffix: Vec<NativeLinkInput>,
}

impl NativeLinkInputLayers {
    /// Records the contiguous layer boundaries before inputs are consumed.
    fn layout(&self) -> NativeLinkInputLayerLayout {
        NativeLinkInputLayerLayout {
            profile_prefix_end: self.profile_prefix.len(),
            artifact_end: self.profile_prefix.len() + self.artifact.len(),
            total_input_count: self.profile_prefix.len()
                + self.artifact.len()
                + self.profile_suffix.len(),
        }
    }

    /// Consumes the retained layers in prefix, artifact, then suffix order.
    fn into_ordered_inputs(self) -> impl Iterator<Item = NativeLinkInput> {
        self.profile_prefix
            .into_iter()
            .chain(self.artifact)
            .chain(self.profile_suffix)
    }
}

/// Contiguous layer boundaries for one ordered native-input request.
///
/// Keeping two boundaries and the total count avoids a parallel provenance
/// vector that could drift from the request retained by a link failure.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct NativeLinkInputLayerLayout {
    profile_prefix_end: usize,
    artifact_end: usize,
    total_input_count: usize,
}

impl NativeLinkInputLayerLayout {
    /// Returns the provenance layer for one zero-based request input index.
    fn layer(&self, input_index: usize) -> Option<NativeLinkInputLayer> {
        if input_index < self.profile_prefix_end {
            Some(NativeLinkInputLayer::ProfilePrefix)
        } else if input_index < self.artifact_end {
            Some(NativeLinkInputLayer::Artifact)
        } else if input_index < self.total_input_count {
            Some(NativeLinkInputLayer::ProfileSuffix)
        } else {
            None
        }
    }
}

fn semantic_compile_error(
    source_manager: &SourceManager,
    input: &CompileInput,
    source: SemanticError,
) -> CompileError {
    let source_name = source
        .diagnostics()
        .first()
        .map(|diagnostic| source_name(source_manager, diagnostic.primary().span().source_id()))
        .unwrap_or_else(|| source_name(source_manager, input.source_id()));

    CompileError::CheckSource {
        source_name,
        source,
    }
}

fn generic_lir_lowering_compile_error(
    source_manager: &SourceManager,
    input: &CompileInput,
    source: GenericLIRLoweringError,
) -> CompileError {
    let source_name = source
        .diagnostics()
        .first()
        .map(|diagnostic| source_name(source_manager, diagnostic.primary().span().source_id()))
        .unwrap_or_else(|| source_name(source_manager, input.source_id()));

    CompileError::LowerGenericLIR {
        source_name,
        source,
    }
}

fn monomorphization_compile_error(
    source_manager: &SourceManager,
    input: &CompileInput,
    source: MonomorphizationError,
) -> CompileError {
    let source_name = source
        .diagnostics()
        .first()
        .map(|diagnostic| source_name(source_manager, diagnostic.primary().span().source_id()))
        .unwrap_or_else(|| source_name(source_manager, input.source_id()));

    CompileError::MonomorphizeLIR {
        source_name,
        source,
    }
}

fn llvm_code_generation_compile_error(
    source_manager: &SourceManager,
    inputs: &[CompileInput],
    source: LLVMCodeGenerationError,
) -> CompileError {
    CompileError::GenerateLLVMTargetArtifact {
        source_name: source_name(source_manager, inputs[0].source_id()),
        source,
    }
}

fn compile_input_code_block_count(input: &CompileInput) -> usize {
    match input.kind() {
        CompileInputKind::PlainCode { .. } => 1,
        CompileInputKind::Markdown { code_chunks } => code_chunks.len(),
    }
}

fn source_name(source_manager: &SourceManager, source_id: SourceID) -> String {
    source_manager
        .source(source_id)
        .expect("compile input should refer to a loaded source file")
        .name()
        .to_owned()
}

fn convention_source_root(package_root: &Path) -> Result<PathBuf, DiscoverPackageError> {
    let src_root = package_root.join("src");
    let source_root = package_root.join("source");
    let has_src_root = src_root.is_dir();
    let has_source_root = source_root.is_dir();

    match (has_src_root, has_source_root) {
        (true, false) => Ok(src_root),
        (false, true) => Ok(source_root),
        (true, true) => Err(DiscoverPackageError::AmbiguousSourceRoot {
            package_root: package_root.to_path_buf(),
        }),
        (false, false) => Err(DiscoverPackageError::MissingSourceRoot {
            package_root: package_root.to_path_buf(),
        }),
    }
}

fn discover_artifacts(
    source_root: &Path,
) -> Result<Vec<ArtifactConfiguration>, DiscoverPackageError> {
    let mut artifact_roots = Vec::new();

    for path in read_directory_paths(source_root)? {
        if path_name_is_hidden(&path) || !path.is_dir() {
            continue;
        }

        if contains_lace_markdown_file(&path)? {
            artifact_roots.push(path);
        }
    }

    artifact_roots.sort();
    artifact_roots
        .iter()
        .map(|artifact_root| discover_artifact(artifact_root))
        .collect()
}

fn discover_artifact(artifact_root: &Path) -> Result<ArtifactConfiguration, DiscoverPackageError> {
    let name = path_file_name_string(artifact_root)?;
    let root_module = discover_module(artifact_root, None)?;

    Ok(ArtifactConfiguration {
        name,
        root: artifact_root.to_path_buf(),
        root_module,
    })
}

fn discover_module(
    module_root: &Path,
    parent_qualified_name: Option<&str>,
) -> Result<ModuleConfiguration, DiscoverPackageError> {
    let name = path_file_name_string(module_root)?;
    let qualified_name = match parent_qualified_name {
        Some(parent) => format!("{parent}.{name}"),
        None => name.clone(),
    };
    let primary_document = module_root.join(format!("{name}.lace.md"));

    if !primary_document.is_file() {
        return Err(DiscoverPackageError::MissingPrimaryDocument {
            module_root: module_root.to_path_buf(),
            expected_document: primary_document,
        });
    }

    let mut child_module_roots = Vec::new();

    for path in read_directory_paths(module_root)? {
        if path_name_is_hidden(&path) || !path.is_dir() {
            continue;
        }

        if contains_lace_markdown_file(&path)? {
            child_module_roots.push(path);
        }
    }

    child_module_roots.sort();

    let child_modules = child_module_roots
        .iter()
        .map(|child_module_root| discover_module(child_module_root, Some(&qualified_name)))
        .collect::<Result<Vec<_>, _>>()?;

    Ok(ModuleConfiguration {
        name,
        qualified_name,
        root: module_root.to_path_buf(),
        primary_document,
        child_modules,
    })
}

fn contains_lace_markdown_file(path: &Path) -> Result<bool, DiscoverPackageError> {
    for child_path in read_directory_paths(path)? {
        if path_name_is_hidden(&child_path) {
            continue;
        }

        if child_path.is_dir() {
            if contains_lace_markdown_file(&child_path)? {
                return Ok(true);
            }

            continue;
        }

        if is_lace_markdown_file(&child_path) {
            return Ok(true);
        }
    }

    Ok(false)
}

fn read_directory_paths(path: &Path) -> Result<Vec<PathBuf>, DiscoverPackageError> {
    let entries =
        fs::read_dir(path).map_err(|source| DiscoverPackageError::ReadDirectoryFailed {
            path: path.to_path_buf(),
            source,
        })?;
    let mut paths = Vec::new();

    for entry in entries {
        let entry = entry.map_err(|source| DiscoverPackageError::ReadDirectoryFailed {
            path: path.to_path_buf(),
            source,
        })?;

        paths.push(entry.path());
    }

    paths.sort();

    Ok(paths)
}

fn path_file_name_string(path: &Path) -> Result<String, DiscoverPackageError> {
    path.file_name()
        .and_then(|file_name| file_name.to_str())
        .map(str::to_owned)
        .ok_or_else(|| DiscoverPackageError::NonUnicodePath {
            path: path.to_path_buf(),
        })
}

fn path_name_is_hidden(path: &Path) -> bool {
    path.file_name()
        .and_then(|file_name| file_name.to_str())
        .is_some_and(|file_name| file_name.starts_with('.'))
}

fn is_lace_markdown_file(path: &Path) -> bool {
    path.file_name()
        .and_then(|file_name| file_name.to_str())
        .is_some_and(|file_name| file_name.ends_with(".lace.md"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use lace_lex::{LexError, LexemeKind, TokenKind};
    use lace_literate::TokenRange;
    use lace_sema::{
        HIRStatement, KernelIntrinsic, KernelPrimitiveTypeRole, KernelStructuralTypeRole,
    };
    use lace_source::SourceFile;
    use lace_syntax::{DeclarationSyntax, StatementSyntax};
    use std::time::{SystemTime, UNIX_EPOCH};

    /// Stable LIR metadata contributed by the automatically activated Core component.
    const CORE_SCALAR_OPERATIONS_LIR: &str = concat!(
        "compiler operations\n",
        "  Core.int32(Core.Byte) -> Int32 [range: Byte -> Int32, outcome: total]\n",
        "  Core.byte(Int32) -> Result<Core.Byte, IntegerConversionError> ",
        "[range: Int32 -> Byte, outcome: checked(Result enum<0> Success case<0>.payload<0> ",
        "Failure case<1>.payload<0>; IntegerConversionError enum<1> ",
        "BelowMinimum case<0> AboveMaximum case<1>)]\n",
    );

    /// Public source used to prove a wrapper can depend on a hidden provider.
    const PRIVATE_COMPONENT_PUBLIC_POSIX_SOURCE: &str = concat!(
        include_str!("../../../stdlib/posix.lace"),
        "\n",
        "func invoke_private_provider() -> Int32\n",
        "{\n",
        "    unsafe hidden_provider_call()\n",
        "    return 23\n",
        "}\n",
    );

    /// Production private POSIX source extended by one test-only foreign name.
    ///
    /// The real public POSIX wrappers depend on their private helpers, so this
    /// provenance fixture must extend that implementation rather than replace
    /// it with an unrelated fragment. Only the appended provider is reachable
    /// through the fixture's appended public wrapper.
    const PRIVATE_COMPONENT_POSIX_IMPLEMENTATION_SOURCE: &str = concat!(
        include_str!("../../../stdlib/posix-implementation.lace"),
        "\n",
        "foreign(\"C\", symbol: \"lace_private_environment_provider\")\n",
        "unsafe func hidden_provider_call();\n",
    );

    /// Compiles a driver unit-test input under the hosted test environment.
    ///
    /// Most tests in this module specify pipeline behavior unrelated to
    /// environment selection. Naming their shared profile policy once keeps
    /// that choice explicit without obscuring each test's actual contract. The
    /// dedicated public environment-profile tests call the compile API directly
    /// when profile selection is itself under test.
    ///
    fn compile_source_files_for_hosted_test<I, P>(
        input_paths: I,
        emit: EmitKind,
    ) -> Result<CompileResult, CompileFailure>
    where
        I: IntoIterator<Item = P>,
        P: AsRef<Path>,
    {
        compile_source_files(
            input_paths,
            Target::Host,
            EnvironmentProfile::HostedNativeTest,
            emit,
        )
    }

    #[test]
    fn invalid_semantic_component_inventory_is_an_internal_semantic_failure() {
        let failure = CompileFailure::new(
            Target::Host,
            EnvironmentProfile::MinimalHostTest,
            SourceManager::new(),
            Vec::new(),
            CompileError::InvalidSemanticProgramInput {
                source: SemanticProgramInputError::DuplicateAvailableRole {
                    role: EnvironmentModuleRole::C,
                },
            },
        );

        assert_eq!(failure.class(), CompileFailureClass::Internal);
        assert_eq!(failure.domain(), CompileFailureDomain::SemanticAnalysis);
        assert!(failure.diagnostics().is_empty());
    }

    #[test]
    fn loads_plain_lace_file_as_one_compile_input() {
        let path = temporary_path("lace");
        fs::write(&path, "return 0\n").unwrap();

        let loaded = load_plain_source_file(&path).unwrap();
        fs::remove_file(&path).unwrap();

        let source = loaded
            .source_manager()
            .source(loaded.input().source_id())
            .unwrap();

        assert_eq!(source.name(), path.display().to_string());
        assert_eq!(source.text().as_str(), "return 0\n");

        let CompileInputKind::PlainCode { code_chunk } = loaded.input().kind() else {
            panic!("plain source should load as one plain code chunk")
        };
        let expected_span = source
            .span(BytePosition::new(0), source.text().end_position())
            .unwrap();

        assert_eq!(code_chunk.source_id(), source.id());
        assert_eq!(code_chunk.span(), expected_span);
    }

    #[test]
    fn rejects_non_plain_lace_inputs() {
        let path = PathBuf::from("hello.lace.md");
        let error = load_plain_source_file(&path).unwrap_err();

        match error {
            LoadSourceError::UnsupportedInput { path: rejected } => {
                assert_eq!(rejected, path);
            }
            LoadSourceError::ReadFailed { .. } => {
                panic!("non-.lace inputs should be rejected before reading")
            }
            LoadSourceError::ParseMarkdown { .. } => {
                panic!("plain source loader should not parse Markdown")
            }
        }
    }

    #[test]
    fn compile_hir_loads_multiple_plain_source_files() {
        let first_path = temporary_path("first.lace");
        let second_path = temporary_path("second.lace");
        fs::write(&first_path, "func first() -> Int32\n{\n    return 0\n}\n").unwrap();
        fs::write(&second_path, "func second() -> Int32\n{\n    return 0\n}\n").unwrap();

        let compiled = compile_source_files_for_hosted_test(
            vec![first_path.clone(), second_path.clone()],
            EmitKind::HIR,
        )
        .unwrap();

        fs::remove_file(&first_path).unwrap();
        fs::remove_file(&second_path).unwrap();

        assert_eq!(compiled.inputs().len(), 2);

        let first_source = compiled
            .source_manager()
            .source(compiled.inputs()[0].source_id())
            .unwrap();
        let second_source = compiled
            .source_manager()
            .source(compiled.inputs()[1].source_id())
            .unwrap();

        assert_eq!(first_source.name(), first_path.display().to_string());
        assert_eq!(second_source.name(), second_path.display().to_string());
        assert!(first_source.text().as_str().contains("func first"));
        assert!(second_source.text().as_str().contains("func second"));

        let CompileInputKind::PlainCode {
            code_chunk: first_chunk,
        } = compiled.inputs()[0].kind()
        else {
            panic!("first input should load as plain code")
        };
        let CompileInputKind::PlainCode {
            code_chunk: second_chunk,
        } = compiled.inputs()[1].kind()
        else {
            panic!("second input should load as plain code")
        };

        assert_eq!(first_chunk.source_id(), first_source.id());
        assert_eq!(second_chunk.source_id(), second_source.id());
        assert_eq!(first_chunk.span().end(), first_source.text().end_position());
        assert_eq!(
            second_chunk.span().end(),
            second_source.text().end_position()
        );
        assert_eq!(compiled.lexed_code_blocks().len(), 2);
        assert_eq!(compiled.chunked_code_blocks().len(), 2);
        assert_eq!(compiled.resolved_scrap_graphs().len(), 2);
        assert_eq!(compiled.parsed_module_chunks().len(), 2);
        assert_eq!(compiled.parsed_declaration_scrap_references().len(), 2);
        assert_eq!(compiled.parsed_enum_body_scrap_references().len(), 2);
        assert_eq!(compiled.parsed_struct_body_scrap_references().len(), 2);
        assert_eq!(compiled.parsed_statement_scrap_references().len(), 2);
        assert_eq!(compiled.checked_programs().len(), 2);
        assert_eq!(
            compiled.checked_programs()[0].primary_hir_module().module(),
            compiled.checked_programs()[0].primary_module().id(),
        );
        assert_eq!(
            compiled.checked_programs()[1].primary_hir_module().module(),
            compiled.checked_programs()[1].primary_module().id(),
        );
        assert_eq!(
            lexed_token_texts(&compiled.lexed_code_blocks()[0]),
            vec!["func", "first", "(", ")", "->", "Int32", "{", "return", "0", "}"]
        );
        assert_eq!(
            lexed_token_texts(&compiled.lexed_code_blocks()[1]),
            vec!["func", "second", "(", ")", "->", "Int32", "{", "return", "0", "}"]
        );
        assert_eq!(
            compiled.chunked_code_blocks()[0].module_chunk(),
            Some(TokenRange::new(0, 10))
        );
        assert!(compiled.chunked_code_blocks()[0]
            .scrap_definitions()
            .is_empty());
        assert!(compiled.resolved_scrap_graphs()[0].references().is_empty());
        assert_eq!(
            compiled.chunked_code_blocks()[1].module_chunk(),
            Some(TokenRange::new(0, 10))
        );
        assert!(compiled.chunked_code_blocks()[1]
            .scrap_definitions()
            .is_empty());
        assert!(compiled.resolved_scrap_graphs()[1].references().is_empty());

        assert_eq!(compiled.parsed_module_chunks()[0].code_block_index(), 0);
        assert_eq!(compiled.parsed_module_chunks()[1].code_block_index(), 1);
        assert_eq!(
            parsed_function_name(compiled.parsed_module_chunks()[0].module()),
            "first"
        );
        assert_eq!(
            parsed_function_name(compiled.parsed_module_chunks()[1].module()),
            "second"
        );
        assert_eq!(
            compiled.parsed_statement_scrap_references()[0].input_index(),
            0
        );
        assert_eq!(
            compiled.parsed_declaration_scrap_references()[0].input_index(),
            0
        );
        assert_eq!(
            compiled.parsed_enum_body_scrap_references()[0].input_index(),
            0
        );
        assert!(compiled.parsed_declaration_scrap_references()[0]
            .references()
            .is_empty());
        assert!(compiled.parsed_enum_body_scrap_references()[0]
            .references()
            .is_empty());
        assert!(compiled.parsed_statement_scrap_references()[0]
            .references()
            .is_empty());
        assert_eq!(
            compiled.parsed_struct_body_scrap_references()[0].input_index(),
            0
        );
        assert!(compiled.parsed_struct_body_scrap_references()[0]
            .references()
            .is_empty());
        assert_eq!(
            compiled.parsed_statement_scrap_references()[1].input_index(),
            1
        );
        assert_eq!(
            compiled.parsed_declaration_scrap_references()[1].input_index(),
            1
        );
        assert_eq!(
            compiled.parsed_enum_body_scrap_references()[1].input_index(),
            1
        );
        assert!(compiled.parsed_declaration_scrap_references()[1]
            .references()
            .is_empty());
        assert!(compiled.parsed_enum_body_scrap_references()[1]
            .references()
            .is_empty());
        assert!(compiled.parsed_statement_scrap_references()[1]
            .references()
            .is_empty());
        assert_eq!(
            compiled.parsed_struct_body_scrap_references()[1].input_index(),
            1
        );
        assert!(compiled.parsed_struct_body_scrap_references()[1]
            .references()
            .is_empty());
        assert_eq!(
            direct_hir_functions(compiled.checked_programs()[0].primary_hir_module())
                .next()
                .unwrap()
                .name(),
            "first"
        );
        assert_eq!(
            direct_hir_functions(compiled.checked_programs()[1].primary_hir_module())
                .next()
                .unwrap()
                .name(),
            "second"
        );
        assert!(compiled.lowered_programs().is_none());
        assert!(compiled.monomorphic_programs().is_none());
    }

    #[test]
    fn compile_hir_retains_bootstrap_and_automatic_components_before_explicit_inputs() {
        let path = temporary_path("lace");
        fs::write(&path, "func main() -> Int32\n{\n    return 0\n}\n").unwrap();

        let compiled =
            compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::HIR).unwrap();

        fs::remove_file(&path).unwrap();

        let embedded_kernel = compiled.embedded_kernel();
        let kernel_source = compiled
            .source_manager()
            .source(embedded_kernel.source_id())
            .expect("the compile-owned source manager should retain the embedded kernel");
        let embedded_prelude = compiled.embedded_prelude();
        let prelude_source = compiled
            .source_manager()
            .source(embedded_prelude.source_id())
            .expect("the compile-owned source manager should retain the embedded prelude");
        let [embedded_environment, embedded_utf8] = compiled.embedded_environment_modules() else {
            panic!("the hosted profile should activate Core and UTF8 modules");
        };
        let environment_source = compiled
            .source_manager()
            .source(embedded_environment.public_interface_source_id())
            .expect("the source manager should retain the activated environment module");

        // Bootstrap and automatic-root order is stable. Explicitly demanded
        // components may register after user parsing, so numeric source order
        // is not a general module-precedence or visibility policy.
        assert_eq!(kernel_source.name(), EMBEDDED_KERNEL_SOURCE_NAME);
        assert_eq!(kernel_source.text().as_str(), EMBEDDED_KERNEL_SOURCE);
        assert_eq!(embedded_kernel.source_id().index(), 0);
        assert_eq!(prelude_source.name(), EMBEDDED_PRELUDE_SOURCE_NAME);
        assert_eq!(embedded_prelude.source_id().index(), 1);
        assert_eq!(embedded_environment.role(), EnvironmentModuleRole::Core);
        assert_eq!(embedded_environment.name().as_str(), "Core");
        assert_eq!(environment_source.name(), "<lace-core>");
        assert_eq!(embedded_environment.public_interface_source_id().index(), 2);
        assert_eq!(embedded_utf8.role(), EnvironmentModuleRole::UTF8);
        assert_eq!(embedded_utf8.name().as_str(), "UTF8");
        assert_eq!(embedded_utf8.public_interface_source_id().index(), 3);
        assert_eq!(compiled.inputs()[0].source_id().index(), 4);
        assert!(kernel_source
            .text()
            .as_str()
            .contains("kernel(int32_type) type Int32;"));
        assert!(prelude_source
            .text()
            .as_str()
            .contains("interface ImplicitlyConvertibleTo"));
        assert!(embedded_kernel.chunks().module_chunk().is_some());
        assert!(embedded_kernel.chunks().scrap_definitions().is_empty());
        assert!(embedded_prelude.chunks().module_chunk().is_some());
        assert!(embedded_prelude.chunks().scrap_definitions().is_empty());
        assert!(embedded_environment
            .public_interface_chunks()
            .module_chunk()
            .is_some());
        assert!(embedded_environment
            .public_interface_chunks()
            .scrap_definitions()
            .is_empty());
        assert_eq!(
            embedded_kernel.span(),
            embedded_kernel.lexed_code_block().span()
        );
        assert_eq!(embedded_kernel.span().source_id(), kernel_source.id());
        assert_eq!(
            embedded_kernel.module().span().source_id(),
            kernel_source.id()
        );
        assert_eq!(embedded_kernel.span().start(), BytePosition::new(0));
        assert_eq!(
            embedded_kernel.span().end(),
            kernel_source.text().end_position()
        );
        assert_eq!(
            embedded_prelude.span(),
            embedded_prelude.lexed_code_block().span()
        );
        assert_eq!(embedded_prelude.span().source_id(), prelude_source.id());
        assert_eq!(
            embedded_prelude.module().span().source_id(),
            prelude_source.id()
        );
        assert_eq!(embedded_prelude.span().start(), BytePosition::new(0));
        assert_eq!(
            embedded_prelude.span().end(),
            prelude_source.text().end_position()
        );

        assert_eq!(compiled.inputs().len(), 1);
        assert_ne!(
            compiled.inputs()[0].source_id(),
            embedded_kernel.source_id()
        );
        assert_ne!(
            compiled.inputs()[0].source_id(),
            embedded_prelude.source_id()
        );
        assert_ne!(
            compiled.inputs()[0].source_id(),
            embedded_environment.public_interface_source_id()
        );
        assert_eq!(compiled.lexed_code_blocks().len(), 1);
        assert_eq!(compiled.chunked_code_blocks().len(), 1);
        assert_eq!(compiled.resolved_scrap_graphs().len(), 1);
        assert_eq!(compiled.parsed_module_chunks().len(), 1);
        assert_eq!(compiled.parsed_declaration_scrap_references().len(), 1);
        assert_eq!(compiled.parsed_statement_scrap_references().len(), 1);
        assert_eq!(compiled.checked_programs().len(), 1);
        assert_eq!(
            compiled.checked_programs()[0].primary_hir_module().module(),
            compiled.checked_programs()[0].primary_module().id(),
        );
        assert_eq!(
            parsed_function_name(compiled.parsed_module_chunks()[0].module()),
            "main"
        );
    }

    #[test]
    fn empty_compiler_components_parse_as_empty_modules_for_semantic_bootstrap() {
        for text in ["", "// component intentionally has no declarations\n"] {
            let mut source_manager = SourceManager::new();
            let source_id = source_manager.add_source("<empty-compiler-component>", text);

            let component = prepare_embedded_compiler_module(&source_manager, source_id)
                .expect("empty component syntax should be available for role validation");

            assert_eq!(component.source_id, source_id);
            assert!(component.lexed_code_block.tokens().is_empty());
            assert!(component.chunks.module_chunk().is_none());
            assert!(component.chunks.scrap_definitions().is_empty());
            assert!(component.module.declarations().is_empty());
            assert_eq!(component.module.span().source_id(), source_id);
        }
    }

    #[test]
    fn compiler_component_scrap_definitions_are_structured_internal_failures() {
        let text = "<<body>>=\nfunc hidden() -> Int32 { return 0 }\n";
        let mut source_manager = SourceManager::new();
        let source_id = source_manager.add_source("<compiler-component>", text);
        let error = prepare_embedded_compiler_module(&source_manager, source_id)
            .expect_err("compiler components must not silently discard scrap definitions");
        let failure = CompileFailure::new(
            Target::Host,
            EnvironmentProfile::HostedNativeTest,
            source_manager,
            vec![source_id],
            error,
        );

        assert_eq!(failure.class(), CompileFailureClass::Internal);
        assert_eq!(failure.domain(), CompileFailureDomain::LiterateSource);
        let [diagnostic] = failure.diagnostics() else {
            panic!("one scrap definition should produce one component diagnostic");
        };
        assert_eq!(
            diagnostic.message(),
            "compiler component contains a literate scrap definition"
        );
        assert_eq!(diagnostic.primary().span().source_id(), source_id);
        assert_eq!(diagnostic.primary().span().start(), BytePosition::new(0));
        assert_eq!(
            diagnostic.primary().message(),
            "compiler components must be complete plain modules"
        );
    }

    #[test]
    fn user_kernel_claim_remains_ordinary_through_the_compile_driver() {
        let directory = temporary_directory("kernel-name-spoof");
        fs::create_dir(&directory).unwrap();
        let path = directory.join("<lace-kernel>.lace");
        fs::write(
            &path,
            "kernel(checked_add_int32) func __lace_checked_add_int32(left: Int32, right: Int32) -> Int32;\n",
        )
        .unwrap();

        let failure = compile_source_files_for_hosted_test([&path], EmitKind::HIR).unwrap_err();

        fs::remove_file(&path).unwrap();
        fs::remove_dir(&directory).unwrap();

        assert_eq!(failure.class(), CompileFailureClass::Source);
        assert_eq!(failure.domain(), CompileFailureDomain::SemanticAnalysis);
        let [diagnostic] = failure.diagnostics() else {
            panic!("the user kernel claim should produce one authority diagnostic");
        };
        assert_eq!(
            diagnostic.message(),
            "`kernel` declarations require the authenticated kernel input"
        );
        assert_eq!(diagnostic.primary().span().source_id().index(), 4);
        assert_eq!(
            failure
                .source_manager()
                .source(diagnostic.primary().span().source_id())
                .expect("the failure should retain the ordinary user source")
                .name(),
            path.display().to_string()
        );
    }

    #[test]
    fn malformed_kernel_callable_is_an_internal_semantic_failure() {
        const CLAIM: &str = "kernel(signed_less_than_int32)";
        let declaration_start = EMBEDDED_KERNEL_SOURCE
            .find(CLAIM)
            .expect("the standard kernel fixture must contain the callable under test");
        let declaration_end = declaration_start
            + EMBEDDED_KERNEL_SOURCE[declaration_start..]
                .find(';')
                .expect("the kernel callable must retain its required terminator")
            + 1;
        let declaration = &EMBEDDED_KERNEL_SOURCE[declaration_start..declaration_end];
        assert!(
            declaration.ends_with(" -> Bool;"),
            "the signed-less-than role must have its identity-owned result contract"
        );

        let result_start = declaration_end - "Bool;".len();
        let mut malformed_kernel = EMBEDDED_KERNEL_SOURCE.to_owned();
        malformed_kernel.replace_range(result_start..result_start + "Bool".len(), "Int32");

        let (failure, compiler_sources) = compile_hir_with_compiler_sources(
            malformed_kernel,
            EMBEDDED_PRELUDE_SOURCE.to_owned(),
            "func main() -> Int32 { return 0 }\n",
        );

        assert_compiler_semantic_failure(
            &failure,
            compiler_sources.kernel,
            EMBEDDED_KERNEL_SOURCE_NAME,
        );
    }

    #[test]
    fn a_kernel_claim_in_the_compiler_prelude_is_an_internal_semantic_failure() {
        let copied_claim =
            "kernel(checked_add_int32) func __lace_checked_add_int32(left: Int32, right: Int32) -> Int32;\n";
        let prelude = format!("{EMBEDDED_PRELUDE_SOURCE}\n{copied_claim}");

        let (failure, compiler_sources) = compile_hir_with_compiler_sources(
            EMBEDDED_KERNEL_SOURCE.to_owned(),
            prelude,
            "func main() -> Int32 { return 0 }\n",
        );

        assert_compiler_semantic_failure(
            &failure,
            compiler_sources.prelude,
            EMBEDDED_PRELUDE_SOURCE_NAME,
        );
    }

    #[test]
    fn a_kernel_claim_in_an_environment_component_is_internal_but_unprivileged() {
        let copied_claim =
            "kernel(checked_add_int32) func __lace_checked_add_int32(left: Int32, right: Int32) -> Int32;\n";
        let core = format!(
            "core(array_type) type Array<N: Int, T>;\n\
             core(byte_type) type Byte;\n\
             core(string_type) type String;\n\
             core(utf8_code_unit_count) func utf8_code_unit_count(of text: String) -> Int;\n\
             core(utf8_code_unit) func utf8_code_unit(of text: String, at index: Int) -> Byte;\n\
             {copied_claim}"
        );
        let (failure, compiler_sources) = compile_hir_with_environment_source(
            EMBEDDED_KERNEL_SOURCE.to_owned(),
            EMBEDDED_PRELUDE_SOURCE.to_owned(),
            core,
            "func main() -> Int32 { return 0 }\n",
        );
        let environment_source = compiler_sources
            .environment
            .iter()
            .find(|source| source.descriptor.role() == EnvironmentModuleRole::Core)
            .expect("the substituted profile should retain its Core source");

        assert_compiler_semantic_failure(
            &failure,
            environment_source.public_interface_source_id,
            "<lace-core>",
        );
        let [diagnostic] = failure.diagnostics() else {
            panic!("the copied environment claim should diagnose exactly once");
        };
        assert_eq!(
            diagnostic.message(),
            "`kernel` declarations require the authenticated kernel input",
            "compiler distribution controls failure ownership, not kernel authority",
        );
    }

    #[test]
    fn malformed_compiler_components_keep_exact_lex_and_parse_ownership() {
        for (kernel, prelude, expected_domain, expected_source) in [
            (
                "\"".to_owned(),
                EMBEDDED_PRELUDE_SOURCE.to_owned(),
                CompileFailureDomain::Lexing,
                EMBEDDED_KERNEL_SOURCE_NAME,
            ),
            (
                EMBEDDED_KERNEL_SOURCE.to_owned(),
                "return 0\n".to_owned(),
                CompileFailureDomain::Parsing,
                EMBEDDED_PRELUDE_SOURCE_NAME,
            ),
        ] {
            let (failure, compiler_sources) = compile_hir_with_compiler_sources(
                kernel,
                prelude,
                "func main() -> Int32 { return 0 }\n",
            );
            let expected_source_id = if expected_source == EMBEDDED_KERNEL_SOURCE_NAME {
                compiler_sources.kernel
            } else {
                compiler_sources.prelude
            };

            assert_eq!(failure.class(), CompileFailureClass::Internal);
            assert_eq!(failure.domain(), expected_domain);
            let [diagnostic] = failure.diagnostics() else {
                panic!("one malformed compiler component should diagnose once");
            };
            assert_eq!(diagnostic.primary().span().source_id(), expected_source_id);
            assert_eq!(
                failure
                    .source_manager()
                    .source(expected_source_id)
                    .expect("the failure should retain the exact compiler source")
                    .name(),
                expected_source,
            );
        }
    }

    #[test]
    fn empty_kernel_components_reach_complete_semantic_role_validation() {
        let expected_messages = KernelPrimitiveTypeRole::ALL
            .iter()
            .map(|role| format!("missing compiler-kernel role `{}`", role.role_name()))
            .chain(
                KernelStructuralTypeRole::ALL
                    .iter()
                    .map(|role| format!("missing compiler-kernel role `{}`", role.role_name())),
            )
            .chain(KernelIntrinsic::ALL.iter().map(|intrinsic| {
                format!("missing compiler-kernel role `{}`", intrinsic.role_name())
            }))
            .collect::<Vec<_>>();

        for kernel in ["", "// component intentionally has no declarations\n"] {
            let (failure, compiler_sources) = compile_hir_with_compiler_sources(
                kernel.to_owned(),
                EMBEDDED_PRELUDE_SOURCE.to_owned(),
                "func main() -> Int32 { return 0 }\n",
            );

            assert_eq!(failure.class(), CompileFailureClass::Internal);
            assert_eq!(failure.domain(), CompileFailureDomain::SemanticAnalysis);
            assert_eq!(
                failure
                    .diagnostics()
                    .iter()
                    .map(|diagnostic| diagnostic.message())
                    .collect::<Vec<_>>(),
                expected_messages
            );
            assert!(failure.diagnostics().iter().all(|diagnostic| {
                diagnostic.primary().span().source_id() == compiler_sources.kernel
            }));
        }
    }

    #[test]
    fn a_user_primary_with_prelude_context_remains_a_source_failure() {
        let (failure, compiler_sources) = compile_hir_with_compiler_sources(
            EMBEDDED_KERNEL_SOURCE.to_owned(),
            EMBEDDED_PRELUDE_SOURCE.to_owned(),
            "infix operator + : AdditionPrecedence\n",
        );

        assert_eq!(failure.class(), CompileFailureClass::Source);
        assert_eq!(failure.domain(), CompileFailureDomain::SemanticAnalysis);
        let diagnostic = failure
            .diagnostics()
            .iter()
            .find(|diagnostic| diagnostic.message() == "duplicate infix operator metadata `+`")
            .unwrap_or_else(|| {
                panic!(
                    "the user redeclaration should retain its duplicate-provider diagnostic: {:?}",
                    failure.diagnostics()
                )
            });
        assert!(!compiler_sources
            .all()
            .any(|source_id| source_id == diagnostic.primary().span().source_id()));
        assert!(diagnostic
            .secondary_labels()
            .iter()
            .any(|label| label.span().source_id() == compiler_sources.prelude));
    }

    #[test]
    fn compile_hir_instantiates_environment_roles_per_program_without_emitting_components() {
        let first_path = temporary_path("first.lace");
        let second_path = temporary_path("second.lace");
        fs::write(&first_path, "func first() -> Int32\n{\n    return 0\n}\n").unwrap();
        fs::write(&second_path, "func second() -> Int32\n{\n    return 0\n}\n").unwrap();

        let compiled = compile_source_files_for_hosted_test(
            vec![first_path.clone(), second_path.clone()],
            EmitKind::HIR,
        )
        .unwrap();

        fs::remove_file(&first_path).unwrap();
        fs::remove_file(&second_path).unwrap();

        let first_prelude = compiled.checked_programs()[0]
            .prelude()
            .expect("the first semantic program should own a checked prelude");
        let second_prelude = compiled.checked_programs()[1]
            .prelude()
            .expect("the second semantic program should own a checked prelude");
        let first_role = first_prelude.roles().implicit_conversion().constructor();
        let second_role = second_prelude.roles().implicit_conversion().constructor();
        let first_int32 = compiled.checked_programs()[0]
            .kernel()
            .primitive_type_declarations()
            .declaration(lace_sema::KernelPrimitiveTypeRole::Int32);
        let second_int32 = compiled.checked_programs()[1]
            .kernel()
            .primitive_type_declarations()
            .declaration(lace_sema::KernelPrimitiveTypeRole::Int32);
        let first_core = compiled.checked_programs()[0]
            .environment_module(EnvironmentModuleRole::Core)
            .expect("the first program should instantiate the automatic core");
        let second_core = compiled.checked_programs()[1]
            .environment_module(EnvironmentModuleRole::Core)
            .expect("the second program should instantiate the automatic core");

        assert_ne!(first_role, second_role);
        assert_ne!(first_int32, second_int32);
        assert_ne!(first_core.id(), second_core.id());
        let [first_result, first_error] = first_core
            .hir()
            .expect("first Core HIR should exist")
            .nominal_enums()
        else {
            panic!("the first Core instance should contain Result and IntegerConversionError");
        };
        let [second_result, second_error] = second_core
            .hir()
            .expect("second Core HIR should exist")
            .nominal_enums()
        else {
            panic!("the second Core instance should contain Result and IntegerConversionError");
        };
        assert_ne!(
            first_result, second_result,
            "each checked program owns an exact Core.Result identity",
        );
        assert_ne!(
            first_error, second_error,
            "each checked program owns an exact Core.IntegerConversionError identity",
        );
        assert_eq!(compiled.inputs().len(), 2);
        assert_eq!(compiled.parsed_module_chunks().len(), 2);
        assert_eq!(compiled.checked_programs().len(), 2);
        assert_eq!(
            compiled.checked_programs()[0].primary_hir_module().module(),
            compiled.checked_programs()[0].primary_module().id(),
        );
        assert_eq!(
            compiled.checked_programs()[1].primary_hir_module().module(),
            compiled.checked_programs()[1].primary_module().id(),
        );
        assert_eq!(
            compiled.hir_dump(),
            "module\n  function first -> Int32\n    block\n      return\n        integer 0 : Int32\n\
             module\n  function second -> Int32\n    block\n      return\n        integer 0 : Int32\n"
        );
        assert!(!compiled.hir_dump().contains("ImplicitlyConvertibleTo"));
    }

    #[test]
    fn compile_hir_dump_concatenates_modules_in_input_order() {
        let first_path = temporary_path("first.lace");
        let second_path = temporary_path("second.lace");
        fs::write(&first_path, "func first() -> Int32\n{\n    return 0\n}\n").unwrap();
        fs::write(&second_path, "func second() -> Int32\n{\n    return 0\n}\n").unwrap();

        let compiled = compile_source_files_for_hosted_test(
            vec![first_path.clone(), second_path.clone()],
            EmitKind::HIR,
        )
        .unwrap();

        fs::remove_file(&first_path).unwrap();
        fs::remove_file(&second_path).unwrap();

        assert_eq!(
            compiled.hir_dump(),
            "module\n  function first -> Int32\n    block\n      return\n        integer 0 : Int32\n\
             module\n  function second -> Int32\n    block\n      return\n        integer 0 : Int32\n"
        );
    }

    #[test]
    fn compile_lir_retains_program_owners_and_dumps_in_input_order() {
        let first_path = temporary_path("first.lace");
        let second_path = temporary_path("second.lace");
        fs::write(&first_path, "func first() -> Int32\n{\n    return 0\n}\n").unwrap();
        fs::write(&second_path, "func second() -> Int32\n{\n    return 0\n}\n").unwrap();

        let compiled = compile_source_files_for_hosted_test(
            vec![first_path.clone(), second_path.clone()],
            EmitKind::LIR,
        )
        .unwrap();

        fs::remove_file(&first_path).unwrap();
        fs::remove_file(&second_path).unwrap();

        let lowered_programs = compiled
            .lowered_programs()
            .expect("LIR emit should lower one program per input");
        let [first_program, second_program] = lowered_programs else {
            panic!("the two compile inputs should retain two LIR program owners")
        };
        let [first_binding_id] = first_program.modules()[0].bindings() else {
            panic!("the first LIR module should contain one binding")
        };
        let [second_binding_id] = second_program.modules()[0].bindings() else {
            panic!("the second LIR module should contain one binding")
        };
        let first_binding = first_program
            .binding(*first_binding_id)
            .expect("the first module binding should resolve");
        let second_binding = second_program
            .binding(*second_binding_id)
            .expect("the second module binding should resolve");
        let first_declaration = first_program
            .declaration(first_binding.outermost_content())
            .expect("the first declaration should resolve");
        let second_declaration = second_program
            .declaration(second_binding.outermost_content())
            .expect("the second declaration should resolve");
        let lace_ir::GenericLIRDeclarationKind::Function(first_function_id) =
            first_declaration.kind()
        else {
            panic!("the first binding should contain a function")
        };
        let lace_ir::GenericLIRDeclarationKind::Function(second_function_id) =
            second_declaration.kind()
        else {
            panic!("the second binding should contain a function")
        };
        let first_function = first_program
            .function(first_function_id)
            .expect("the first function should resolve");
        let second_function = second_program
            .function(second_function_id)
            .expect("the second function should resolve");

        assert_eq!(first_binding.name().text(), Some("first"));
        assert_eq!(second_binding.name().text(), Some("second"));
        assert!(first_function.linkage_stem().starts_with("lace_fn_"));
        assert!(second_function.linkage_stem().starts_with("lace_fn_"));
        assert_ne!(
            first_function.linkage_stem(),
            second_function.linkage_stem()
        );
        assert!(second_program.function(first_function.id()).is_none());
        assert!(first_program.function(second_function.id()).is_none());
        assert_eq!(
            compiled.lir_dump().expect("LIR dump should be available"),
            format!(
                "{CORE_SCALAR_OPERATIONS_LIR}module\n  function first -> Int32\n    block block<0>() [entry] [display: entry]\n      %0 = integer 0 : Int32\n      return %0\n\
                 {CORE_SCALAR_OPERATIONS_LIR}module\n  function second -> Int32\n    block block<0>() [entry] [display: entry]\n      %0 = integer 0 : Int32\n      return %0\n"
            )
        );
        assert_eq!(compiled.llvm_ir(), None);
        assert!(compiled.monomorphic_programs().is_none());
    }

    #[test]
    fn compile_llvm_ir_generates_text_for_one_source_file() {
        let path = temporary_path("lace");
        fs::write(&path, "func main() -> Int32\n{\n    return 0\n}\n").unwrap();

        let compiled =
            compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::LLVMIR).unwrap();

        fs::remove_file(&path).unwrap();

        let llvm_ir = compiled
            .llvm_ir()
            .expect("LLVM IR emit should produce textual output");

        assert_eq!(compiled.inputs().len(), 1);
        assert!(compiled.lowered_programs().is_some());
        assert!(compiled.monomorphic_programs().is_some());
        assert!(llvm_ir.contains("define i32 @main()"));
        assert!(llvm_ir.contains("ret i32 0"));
    }

    #[test]
    fn compile_llvm_ir_preserves_function_parameters() {
        let path = temporary_path("lace");
        fs::write(
            &path,
            "func ignored(value: Int32) -> Int32\n{\n    return 0\n}\n",
        )
        .unwrap();

        let compiled =
            compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::LLVMIR).unwrap();

        fs::remove_file(&path).unwrap();

        let llvm_ir = compiled
            .llvm_ir()
            .expect("LLVM IR emit should produce textual output");

        assert!(llvm_ir.contains("define i32 @lace_fn_"));
        assert!(llvm_ir.contains("(i32 %value)"));
        assert!(llvm_ir.contains("ret i32 0"));
    }

    #[test]
    fn compile_llvm_ir_monomorphizes_a_reachable_generic_call() {
        let path = temporary_path("lace");
        fs::write(
            &path,
            "func identity<T>(value: T) -> T { return value }\n\
             func main() -> Int32 { return identity<Int32>(7) }\n",
        )
        .unwrap();

        let compiled =
            compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::LLVMIR).unwrap();

        fs::remove_file(&path).unwrap();

        let llvm_ir = compiled
            .llvm_ir()
            .expect("LLVM IR emit should produce specialized textual output");
        assert!(llvm_ir.contains("define i32 @main()"));
        assert!(llvm_ir.contains("define i32 @lace_fn_"));
        assert!(llvm_ir.contains("call i32 @lace_fn_"));
        assert!(llvm_ir.contains("_lace_specialization_"));
    }

    #[test]
    fn compile_llvm_ir_retains_independently_owned_monomorphic_programs() {
        let first_path = temporary_path("first.lace");
        let second_path = temporary_path("second.lace");
        fs::write(&first_path, "func first() -> Int32 { return 1 }\n").unwrap();
        fs::write(&second_path, "func second() -> Int32 { return 2 }\n").unwrap();

        let first =
            compile_source_files_for_hosted_test(vec![first_path.clone()], EmitKind::LLVMIR)
                .unwrap();
        let second =
            compile_source_files_for_hosted_test(vec![second_path.clone()], EmitKind::LLVMIR)
                .unwrap();

        fs::remove_file(&first_path).unwrap();
        fs::remove_file(&second_path).unwrap();

        let [first_program] = first
            .monomorphic_programs()
            .expect("native emission should retain the first sealed program")
        else {
            panic!("one input should produce one sealed program")
        };
        let [second_program] = second
            .monomorphic_programs()
            .expect("native emission should retain the second sealed program")
        else {
            panic!("one input should produce one sealed program")
        };
        let [first_function] = first_program.functions() else {
            panic!("the first program should contain its direct root")
        };
        let [second_function] = second_program.functions() else {
            panic!("the second program should contain its direct root")
        };

        assert_eq!(first_function.display_name(), "first");
        assert_eq!(second_function.display_name(), "second");
        assert!(second_program.function(first_function.id()).is_none());
        assert!(first_program.function(second_function.id()).is_none());
    }

    #[test]
    fn compile_llvm_ir_seals_type_value_and_evidence_specializations() {
        let source_path = workspace_path(
            "examples/generic-specialization/src/generic-specialization/generic-specialization.lace.md",
        );

        let compiled =
            compile_source_files_for_hosted_test(vec![source_path], EmitKind::LLVMIR).unwrap();
        let generic_dump = compiled
            .lir_dump()
            .expect("native emission should retain generic LIR");
        let [program] = compiled
            .monomorphic_programs()
            .expect("native emission should retain sealed monomorphic LIR")
        else {
            panic!("one input should produce one sealed program")
        };

        assert_eq!(generic_dump.matches("generic choose<").count(), 1);
        assert_eq!(generic_dump.matches("generic relay<").count(), 1);
        assert!(generic_dump.contains("abstract relay.requirement#0"));
        assert_eq!(
            generic_dump.matches("Marker for Int32").count(),
            2,
            "both source call sites should retain their concrete evidence"
        );

        let choose = program
            .functions()
            .iter()
            .filter(|function| function.display_name() == "choose")
            .collect::<Vec<_>>();
        let relay = program
            .functions()
            .iter()
            .find(|function| function.display_name() == "relay")
            .expect("relay should be reachable from main");
        let main = program
            .functions()
            .iter()
            .find(|function| function.display_name() == "main")
            .expect("main should remain a concrete root");

        assert_eq!(choose.len(), 2);
        assert_ne!(choose[0].linkage_name(), choose[1].linkage_name());
        let choose_evidence = choose
            .iter()
            .map(|function| {
                function
                    .evidence()
                    .iter()
                    .map(|evidence| evidence.description())
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        assert!(
            choose_evidence.iter().all(|evidence| evidence
                .iter()
                .any(|description| description.contains("Marker<Int32>"))),
            "closed choose evidence was {choose_evidence:?}"
        );
        assert!(relay
            .evidence()
            .iter()
            .any(|evidence| evidence.description().contains("Marker<Int32>")));

        let choose_with_constant = |value| {
            choose
                .iter()
                .copied()
                .find(|function| {
                    function.blocks().iter().any(|block| {
                        block.instructions().iter().any(|instruction| {
                            matches!(
                                instruction.kind(),
                                lace_ir::MonomorphicLIRInstructionKind::IntegerConstant(
                                    constant
                                ) if *constant == value
                            )
                        })
                    })
                })
                .expect("each compile-time value should select one choose instance")
        };
        let choose_three = choose_with_constant(3);
        let choose_seven = choose_with_constant(7);
        let call_targets = |function: &lace_ir::MonomorphicLIRFunction| {
            function
                .blocks()
                .iter()
                .flat_map(|block| block.instructions())
                .filter_map(|instruction| match instruction.kind() {
                    lace_ir::MonomorphicLIRInstructionKind::Call {
                        callable: lace_ir::MonomorphicLIRCallable::Function(target),
                        ..
                    } => Some(*target),
                    _ => None,
                })
                .collect::<Vec<_>>()
        };

        assert_eq!(call_targets(main), vec![choose_three.id(), relay.id()]);
        assert_eq!(call_targets(relay), vec![choose_seven.id()]);

        let llvm_ir = compiled
            .llvm_ir()
            .expect("LLVM IR emission should consume the sealed program");
        assert!(llvm_ir.contains(choose_three.linkage_name()));
        assert!(llvm_ir.contains(choose_seven.linkage_name()));
        assert!(llvm_ir.contains(relay.linkage_name()));
    }

    #[test]
    fn compile_llvm_ir_emits_target_resolved_int_signatures() {
        let path = temporary_path("lace");
        fs::write(&path, "func keep(value: Int) -> Int { return value }\n").unwrap();

        let compiled = compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::LLVMIR)
            .expect("ordinary Int should cross monomorphization and backend emission");

        fs::remove_file(&path).unwrap();

        let llvm = compiled
            .llvm_ir()
            .expect("LLVM IR emission should retain the target-resolved Int function");
        assert!(
            llvm.contains("define i64 ") && llvm.contains("(i64 %value)"),
            "the audited host should lower ordinary Int parameters and results as i64:\n{llvm}",
        );
    }

    #[test]
    fn compile_llvm_ir_lowers_closed_nominal_aggregates() {
        let path = temporary_path("lace");
        fs::write(
            &path,
            "struct Point { let x: Int32 }\n\
             func make() -> Point { return Point(x: 1) }\n",
        )
        .unwrap();

        let compiled =
            compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::LLVMIR).unwrap();

        fs::remove_file(&path).unwrap();

        let llvm_ir = compiled
            .llvm_ir()
            .expect("LLVM IR emit should lower the sealed nominal program");
        assert!(llvm_ir.contains("%lace.struct.0 = type { i32 }"));
        assert!(llvm_ir.contains("ret %lace.struct.0 { i32 1 }"));
    }

    #[test]
    fn compile_llvm_ir_rejects_multiple_source_files() {
        let first_path = temporary_path("first.lace");
        let second_path = temporary_path("second.lace");
        fs::write(&first_path, "func first() -> Int32\n{\n    return 0\n}\n").unwrap();
        fs::write(&second_path, "func second() -> Int32\n{\n    return 0\n}\n").unwrap();

        let error = compile_source_files_for_hosted_test(
            vec![first_path.clone(), second_path.clone()],
            EmitKind::LLVMIR,
        )
        .unwrap_err();

        fs::remove_file(&first_path).unwrap();
        fs::remove_file(&second_path).unwrap();

        assert_eq!(
            error.to_string(),
            "emit kind `llvm-ir` currently supports exactly one input source file, but 2 were provided"
        );
        assert_eq!(error.class(), CompileFailureClass::Unsupported);
        assert!(matches!(
            error.error(),
            CompileError::UnsupportedMultipleInputs {
                emit: EmitKind::LLVMIR,
                input_count: 2
            }
        ));
    }

    #[test]
    fn compile_object_generates_bytes_for_one_source_file() {
        let path = temporary_path("lace");
        fs::write(&path, "func main() -> Int32\n{\n    return 0\n}\n").unwrap();

        let compiled =
            compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::Object).unwrap();

        fs::remove_file(&path).unwrap();

        let object = compiled.object().expect("object emit should produce bytes");

        assert_eq!(compiled.inputs().len(), 1);
        assert!(compiled.lowered_programs().is_some());
        assert!(compiled.monomorphic_programs().is_some());
        assert!(!object.is_empty());
        assert_eq!(compiled.llvm_ir(), None);
    }

    #[test]
    fn compile_object_rejects_multiple_source_files() {
        let first_path = temporary_path("first.lace");
        let second_path = temporary_path("second.lace");
        fs::write(&first_path, "func first() -> Int32\n{\n    return 0\n}\n").unwrap();
        fs::write(&second_path, "func second() -> Int32\n{\n    return 0\n}\n").unwrap();

        let error = compile_source_files_for_hosted_test(
            vec![first_path.clone(), second_path.clone()],
            EmitKind::Object,
        )
        .unwrap_err();

        fs::remove_file(&first_path).unwrap();
        fs::remove_file(&second_path).unwrap();

        assert_eq!(
            error.to_string(),
            "emit kind `object` currently supports exactly one input source file, but 2 were provided"
        );
        assert!(matches!(
            error.error(),
            CompileError::UnsupportedMultipleInputs {
                emit: EmitKind::Object,
                input_count: 2
            }
        ));
    }

    #[test]
    fn compile_executable_requires_output_path() {
        let path = temporary_path("lace");
        fs::write(&path, "func main() -> Int32\n{\n    return 0\n}\n").unwrap();

        let error = compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::Executable)
            .unwrap_err();

        fs::remove_file(&path).unwrap();

        assert_eq!(
            error.to_string(),
            "emit kind `executable` requires an output path"
        );
        assert!(matches!(
            error.error(),
            CompileError::MissingOutput {
                emit: EmitKind::Executable
            }
        ));
    }

    #[test]
    fn native_link_layers_preserve_prefix_artifact_and_suffix_order() {
        let profile_prefix = vec![NativeLinkInput::object_file("crt-start.o", "/profile")];
        let artifact = vec![
            NativeLinkInput::object_file("input.o", "/temporary"),
            NativeLinkInput::static_library_file("support.a", "/artifact"),
            NativeLinkInput::dynamic_library_name("artifact-runtime"),
        ];
        let profile_suffix = vec![
            NativeLinkInput::library_search_path("lib", "/profile"),
            NativeLinkInput::dynamic_library_name("profile-runtime"),
        ];
        let expected = [
            profile_prefix.as_slice(),
            artifact.as_slice(),
            profile_suffix.as_slice(),
        ]
        .concat();
        let layers = NativeLinkInputLayers {
            profile_prefix,
            artifact,
            profile_suffix,
        };
        let layout = layers.layout();

        assert_eq!(layers.into_ordered_inputs().collect::<Vec<_>>(), expected);
        assert_eq!(layout.layer(0), Some(NativeLinkInputLayer::ProfilePrefix));
        assert_eq!(layout.layer(1), Some(NativeLinkInputLayer::Artifact));
        assert_eq!(layout.layer(3), Some(NativeLinkInputLayer::Artifact));
        assert_eq!(layout.layer(4), Some(NativeLinkInputLayer::ProfileSuffix));
        assert_eq!(layout.layer(5), Some(NativeLinkInputLayer::ProfileSuffix));
        assert_eq!(layout.layer(6), None);
    }

    #[test]
    fn malformed_link_plans_are_internal_failures() {
        assert_eq!(
            link_failure_class(&LinkErrorKind::NoObjectFiles),
            CompileFailureClass::Internal
        );
    }

    #[test]
    fn compile_executable_rejects_multiple_source_files() {
        let first_path = temporary_path("first.lace");
        let second_path = temporary_path("second.lace");
        let output_path = temporary_path("executable");
        fs::write(&first_path, "func first() -> Int32\n{\n    return 0\n}\n").unwrap();
        fs::write(&second_path, "func second() -> Int32\n{\n    return 0\n}\n").unwrap();

        let error = compile_source_files_with_options(
            vec![first_path.clone(), second_path.clone()],
            CompileOptions::new(
                Target::Host,
                EnvironmentProfile::HostedNativeTest,
                EmitKind::Executable,
            )
            .with_output_path(output_path.clone()),
        )
        .unwrap_err();

        fs::remove_file(&first_path).unwrap();
        fs::remove_file(&second_path).unwrap();

        assert_eq!(
            error.to_string(),
            "emit kind `executable` currently supports exactly one input source file, but 2 were provided"
        );
        assert!(matches!(
            error.error(),
            CompileError::UnsupportedMultipleInputs {
                emit: EmitKind::Executable,
                input_count: 2
            }
        ));
        assert!(!output_path.exists());
    }

    #[test]
    fn compile_executable_requires_main_entry_point() {
        let path = temporary_path("lace");
        let output_path = temporary_path("executable");
        fs::write(&path, "func helper() -> Int32\n{\n    return 0\n}\n").unwrap();

        let error = compile_source_files_with_options(
            vec![path.clone()],
            CompileOptions::new(
                Target::Host,
                EnvironmentProfile::HostedNativeTest,
                EmitKind::Executable,
            )
            .with_output_path(output_path.clone()),
        )
        .unwrap_err();

        fs::remove_file(&path).unwrap();

        assert_eq!(
            error.to_string(),
            "emit kind `executable` requires entry point `main() -> Int32`"
        );
        assert!(matches!(
            error.error(),
            CompileError::MissingExecutableEntryPoint
        ));
        assert!(!output_path.exists());
    }

    #[test]
    fn compile_executable_requires_parameterless_main_entry_point() {
        let path = temporary_path("lace");
        let output_path = temporary_path("executable");
        fs::write(
            &path,
            "func main(value: Int32) -> Int32\n{\n    return 0\n}\n",
        )
        .unwrap();

        let error = compile_source_files_with_options(
            vec![path.clone()],
            CompileOptions::new(
                Target::Host,
                EnvironmentProfile::HostedNativeTest,
                EmitKind::Executable,
            )
            .with_output_path(output_path.clone()),
        )
        .unwrap_err();

        fs::remove_file(&path).unwrap();

        assert_eq!(
            error.to_string(),
            "emit kind `executable` requires entry point `main() -> Int32`"
        );
        assert!(matches!(
            error.error(),
            CompileError::MissingExecutableEntryPoint
        ));
        assert!(!output_path.exists());
    }

    #[test]
    fn compile_executable_links_hello_fixture() {
        let source_path = workspace_path("examples/hello/src/hello/hello.lace.md");
        let output_path = temporary_path("executable");

        let compiled = compile_source_files_with_options(
            vec![source_path],
            CompileOptions::new(
                Target::Host,
                EnvironmentProfile::HostedNativeTest,
                EmitKind::Executable,
            )
            .with_output_path(output_path.clone()),
        )
        .unwrap();

        assert_eq!(compiled.executable_path(), Some(output_path.as_path()));

        let status = std::process::Command::new(&output_path).status().unwrap();

        fs::remove_file(&output_path).unwrap();

        assert!(status.success());
        assert_eq!(status.code(), Some(0));
    }

    #[test]
    fn compile_executable_runs_specialized_compile_time_values() {
        let source_path = workspace_path(
            "examples/generic-specialization/src/generic-specialization/generic-specialization.lace.md",
        );
        let output_path = temporary_path("executable");

        let compiled = compile_source_files_with_options(
            vec![source_path],
            CompileOptions::new(
                Target::Host,
                EnvironmentProfile::HostedNativeTest,
                EmitKind::Executable,
            )
            .with_output_path(output_path.clone()),
        )
        .unwrap();

        assert!(compiled.lowered_programs().is_some());
        assert!(compiled.monomorphic_programs().is_some());
        assert_eq!(compiled.executable_path(), Some(output_path.as_path()));

        let output = std::process::Command::new(&output_path).output().unwrap();

        fs::remove_file(&output_path).unwrap();

        assert_eq!(output.status.code(), Some(7));
        assert!(output.stdout.is_empty());
        assert!(output.stderr.is_empty());
    }

    #[test]
    fn compile_hir_loads_markdown_source_file_code_blocks() {
        let path = temporary_path(".lace.md");
        fs::write(
            &path,
            "# Hello\n\n```lace\nfunc main() -> Int32\n{\n    return 0\n}\n```\n\n```rust\nignored();\n```\n",
        )
        .unwrap();

        let compiled =
            compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::HIR).unwrap();

        fs::remove_file(&path).unwrap();

        assert_eq!(compiled.inputs().len(), 1);

        let source = compiled
            .source_manager()
            .source(compiled.inputs()[0].source_id())
            .unwrap();
        let CompileInputKind::Markdown { code_chunks } = compiled.inputs()[0].kind() else {
            panic!("Markdown source should load as Markdown compile input")
        };

        assert_eq!(source.name(), path.display().to_string());
        assert_eq!(code_chunks.len(), 1);
        assert_eq!(code_chunks[0].source_id(), source.id());
        assert_eq!(
            code_chunks[0].span(),
            span_for_text(source, "func main() -> Int32\n{\n    return 0\n}")
        );
        assert_eq!(compiled.lexed_code_blocks().len(), 1);
        assert_eq!(
            compiled.lexed_code_blocks()[0].span(),
            code_chunks[0].span()
        );
        assert_eq!(
            lexed_token_texts(&compiled.lexed_code_blocks()[0]),
            vec!["func", "main", "(", ")", "->", "Int32", "{", "return", "0", "}"]
        );
        assert_eq!(compiled.chunked_code_blocks().len(), 1);
        assert_eq!(
            compiled.chunked_code_blocks()[0].module_chunk(),
            Some(TokenRange::new(0, 10))
        );
        assert!(compiled.chunked_code_blocks()[0]
            .scrap_definitions()
            .is_empty());
        assert_eq!(compiled.resolved_scrap_graphs().len(), 1);
        assert!(compiled.resolved_scrap_graphs()[0].references().is_empty());
        assert_eq!(compiled.parsed_module_chunks().len(), 1);
        assert_eq!(compiled.parsed_module_chunks()[0].code_block_index(), 0);
        assert_eq!(
            parsed_function_name(compiled.parsed_module_chunks()[0].module()),
            "main"
        );
        assert_eq!(compiled.parsed_declaration_scrap_references().len(), 1);
        assert!(compiled.parsed_declaration_scrap_references()[0]
            .references()
            .is_empty());
        assert_eq!(compiled.parsed_statement_scrap_references().len(), 1);
        assert!(compiled.parsed_statement_scrap_references()[0]
            .references()
            .is_empty());
        assert_eq!(compiled.checked_programs().len(), 1);
        assert_eq!(
            compiled.checked_programs()[0].primary_hir_module().module(),
            compiled.checked_programs()[0].primary_module().id(),
        );
        assert_eq!(
            direct_hir_functions(compiled.checked_programs()[0].primary_hir_module())
                .next()
                .unwrap()
                .name(),
            "main"
        );
    }

    #[test]
    fn compile_hir_loads_markdown_source_file_without_code_blocks() {
        let path = temporary_path(".lace.md");
        fs::write(&path, "# Notes\n\nThis document has no Lace code.\n").unwrap();

        let compiled =
            compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::HIR).unwrap();

        fs::remove_file(&path).unwrap();

        assert_eq!(compiled.inputs().len(), 1);

        let CompileInputKind::Markdown { code_chunks } = compiled.inputs()[0].kind() else {
            panic!("Markdown source should load as Markdown compile input")
        };

        assert!(code_chunks.is_empty());
        assert!(compiled.lexed_code_blocks().is_empty());
        assert!(compiled.chunked_code_blocks().is_empty());
        assert_eq!(compiled.resolved_scrap_graphs().len(), 1);
        assert!(compiled.resolved_scrap_graphs()[0].references().is_empty());
        assert!(compiled.parsed_module_chunks().is_empty());
        assert_eq!(compiled.parsed_declaration_scrap_references().len(), 1);
        assert!(compiled.parsed_declaration_scrap_references()[0]
            .references()
            .is_empty());
        assert_eq!(compiled.parsed_statement_scrap_references().len(), 1);
        assert!(compiled.parsed_statement_scrap_references()[0]
            .references()
            .is_empty());
        assert_eq!(compiled.checked_programs().len(), 1);
        assert!(compiled.checked_programs()[0]
            .primary_hir_module()
            .declarations()
            .is_empty());
        assert!(compiled.checked_programs()[0]
            .primary_module()
            .source_chunks()
            .is_empty());
    }

    #[test]
    fn compile_requires_at_least_one_source_file() {
        let error =
            compile_source_files_for_hosted_test(Vec::<PathBuf>::new(), EmitKind::HIR).unwrap_err();

        assert!(matches!(error.error(), CompileError::NoInputs));
        assert_eq!(error.class(), CompileFailureClass::Invocation);
        assert_eq!(error.domain(), CompileFailureDomain::Invocation);
        assert!(error.diagnostics().is_empty());
    }

    #[test]
    fn compile_failure_classifies_unreadable_source_as_environmental() {
        let path = temporary_path("missing.lace");

        let error = compile_source_files_for_hosted_test(vec![path], EmitKind::HIR).unwrap_err();

        assert!(matches!(
            error.error(),
            CompileError::LoadSource {
                source: LoadSourceError::ReadFailed { .. }
            }
        ));
        assert_eq!(error.class(), CompileFailureClass::Environment);
        assert_eq!(error.domain(), CompileFailureDomain::SourceLoading);
        assert!(error.diagnostics().is_empty());
    }

    #[test]
    fn compile_hir_reports_lexer_errors() {
        let path = temporary_path("lace");
        fs::write(
            &path,
            "func broken() -> Int32\n{\n    return \"unterminated\n}\n",
        )
        .unwrap();

        let error =
            compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::HIR).unwrap_err();

        fs::remove_file(&path).unwrap();

        assert_eq!(error.class(), CompileFailureClass::Source);
        assert_eq!(error.domain(), CompileFailureDomain::Lexing);
        assert_eq!(error.diagnostics().len(), 1);
        assert_eq!(
            error.diagnostics()[0].message(),
            "unterminated string literal"
        );

        let CompileError::LexSource {
            source_name,
            source,
        } = error.error()
        else {
            panic!("compile HIR should report lexer errors")
        };

        assert_eq!(source_name, &path.display().to_string());
        assert!(matches!(source, LexError::UnterminatedStringLiteral { .. }));
    }

    #[test]
    fn compile_hir_reports_nested_string_interpolation_at_its_opener() {
        let path = temporary_path("lace");
        let text = r#"func broken() -> String { return "x \(g("y"))" }
"#;
        fs::write(&path, text).unwrap();

        let error =
            compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::HIR).unwrap_err();

        fs::remove_file(&path).unwrap();

        assert_eq!(error.class(), CompileFailureClass::Source);
        assert_eq!(error.domain(), CompileFailureDomain::Lexing);
        let [diagnostic] = error.diagnostics() else {
            panic!("one reserved interpolation opener should produce one diagnostic");
        };
        assert_eq!(
            diagnostic.message(),
            "string interpolation is not implemented"
        );
        let expected_start = text
            .find(r"\(")
            .expect("the fixture should contain one interpolation opener");
        assert_eq!(diagnostic.primary().span().start().offset(), expected_start);
        assert_eq!(diagnostic.primary().span().len(), 2);

        assert!(matches!(
            error.error(),
            CompileError::LexSource {
                source: LexError::UnsupportedStringInterpolation { .. },
                ..
            }
        ));
    }

    #[test]
    fn a_compiler_display_name_does_not_classify_an_ordinary_source_as_internal() {
        let mut source_manager = SourceManager::new();
        let trusted_kernel =
            source_manager.add_source(EMBEDDED_KERNEL_SOURCE_NAME, EMBEDDED_KERNEL_SOURCE);
        let ordinary_source = source_manager.add_source(EMBEDDED_KERNEL_SOURCE_NAME, "\"");
        let span = source_manager
            .span(ordinary_source, BytePosition::new(0), BytePosition::new(1))
            .unwrap();
        let error = CompileError::LexSource {
            source_name: EMBEDDED_KERNEL_SOURCE_NAME.to_owned(),
            source: LexError::UnterminatedStringLiteral { span },
        };
        let failure = CompileFailure::new(
            Target::Host,
            EnvironmentProfile::HostedNativeTest,
            source_manager,
            vec![trusted_kernel],
            error,
        );

        assert_eq!(failure.class(), CompileFailureClass::Source);
        assert_eq!(failure.domain(), CompileFailureDomain::Lexing);
        let [diagnostic] = failure.diagnostics() else {
            panic!("the ordinary source should retain its lexer diagnostic");
        };
        assert_eq!(diagnostic.primary().span().source_id(), ordinary_source);
        assert_eq!(
            failure
                .source_manager()
                .source(ordinary_source)
                .expect("the failure should retain the ordinary source")
                .name(),
            EMBEDDED_KERNEL_SOURCE_NAME
        );
    }

    #[test]
    fn compiler_owned_monomorphization_capability_failure_is_internal() {
        let mut source_manager = SourceManager::new();
        let kernel_source_id =
            source_manager.add_source(EMBEDDED_KERNEL_SOURCE_NAME, EMBEDDED_KERNEL_SOURCE);
        let embedded_kernel = prepare_embedded_compiler_module(&source_manager, kernel_source_id)
            .expect("the embedded kernel should parse for the lowering fixture");
        let source_id = source_manager.add_source(
            EMBEDDED_PRELUDE_SOURCE_NAME,
            "func value<N: Type>() -> Type { return N }\n\
             func compiler_value() -> Type { return value<Int32>() }\n",
        );
        let source = source_manager.source(source_id).unwrap();
        let span = source
            .span(BytePosition::new(0), source.text().end_position())
            .unwrap();
        let lexed_code_block = lace_lex::lex_code_block(source, span).unwrap();
        let chunks = lace_literate::chunk_code_block(&lexed_code_block);
        let module = lace_syntax::parse_module_chunk(
            &lexed_code_block,
            chunks
                .module_chunk()
                .expect("source should be a module chunk"),
        )
        .unwrap();
        let checked =
            lace_sema::check_module(KernelSyntaxInput::new(&embedded_kernel.module), &module)
                .unwrap();
        let generic = lace_ir::lower_checked_program(&checked)
            .expect("the compiler-owned capability fixture should enter generic LIR");
        let monomorphization_error = lace_ir::monomorphize_lir(&generic)
            .expect_err("native specialization cannot materialize a type as runtime data");
        let error = CompileError::MonomorphizeLIR {
            source_name: EMBEDDED_PRELUDE_SOURCE_NAME.to_owned(),
            source: monomorphization_error,
        };
        let failure = CompileFailure::new(
            Target::Host,
            EnvironmentProfile::HostedNativeTest,
            source_manager,
            vec![kernel_source_id, source_id],
            error,
        );

        assert_eq!(failure.class(), CompileFailureClass::Internal);
        assert_eq!(failure.domain(), CompileFailureDomain::Monomorphization);
        assert_eq!(failure.diagnostics().len(), 1);
    }

    #[test]
    fn compile_hir_reports_parse_errors() {
        let path = temporary_path("lace");
        fs::write(&path, "return 0\n").unwrap();

        let error =
            compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::HIR).unwrap_err();

        fs::remove_file(&path).unwrap();

        assert_eq!(error.class(), CompileFailureClass::Source);
        assert_eq!(error.domain(), CompileFailureDomain::Parsing);
        assert_eq!(error.diagnostics().len(), 1);

        let CompileError::ParseSource {
            source_name,
            source,
        } = error.error()
        else {
            panic!("compile HIR should report parse errors")
        };

        assert_eq!(source_name, &path.display().to_string());
        assert_eq!(source.diagnostic().message(), "expected a declaration");
    }

    #[test]
    fn compile_hir_reports_scrap_resolution_errors() {
        let path = temporary_path("lace");
        fs::write(&path, "<<missing>>\n").unwrap();

        let error =
            compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::HIR).unwrap_err();

        fs::remove_file(&path).unwrap();

        let CompileError::ResolveScraps {
            source_name,
            source,
        } = error.error()
        else {
            panic!("compile HIR should report scrap resolution errors")
        };

        assert_eq!(source_name, &path.display().to_string());
        assert_eq!(source.diagnostics().len(), 1);
        assert_eq!(
            source.diagnostics()[0].message(),
            "missing scrap definition `missing`"
        );
    }

    #[test]
    fn compile_hir_reports_semantic_errors() {
        let path = temporary_path("lace");
        fs::write(&path, "func main() -> Number\n{\n    return 0\n}\n").unwrap();

        let error =
            compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::HIR).unwrap_err();

        fs::remove_file(&path).unwrap();

        assert_eq!(error.class(), CompileFailureClass::Source);
        assert_eq!(error.domain(), CompileFailureDomain::SemanticAnalysis);

        let CompileError::CheckSource {
            source_name,
            source,
        } = error.error()
        else {
            panic!("compile HIR should report semantic errors")
        };

        assert_eq!(source_name, &path.display().to_string());
        assert_eq!(source.diagnostics().len(), 1);
        assert_eq!(source.diagnostics()[0].message(), "unknown type `Number`");
        assert!(std::ptr::eq(
            &error.diagnostics()[0],
            &source.diagnostics()[0]
        ));

        let diagnostic_source = error
            .source_manager()
            .source(error.diagnostics()[0].primary().span().source_id())
            .expect("compile failure should retain the diagnosed source");
        assert_eq!(diagnostic_source.name(), path.display().to_string());
        assert_eq!(
            diagnostic_source.text().as_str(),
            "func main() -> Number\n{\n    return 0\n}\n"
        );
    }

    #[test]
    fn compile_hir_and_lir_accept_payload_free_and_generic_enum_meaning() {
        let enum_path = temporary_path("lace");
        fs::write(
            &enum_path,
            "enum Direction { case North; case South; case East }\n\
             enum Empty {}\n\
             func statement(value: Direction) -> Int32 {\n\
                 match value {\n\
                 default: return 9\n\
                 case .North: return 1\n\
                 case .South: return 2\n\
                 }\n\
             }\n\
             func expression(value: Direction) -> Int32 {\n\
                 return match value {\n\
                 case .North: 1\n\
                 case .South: 2\n\
                 default: 9\n\
                 }\n\
             }\n\
             func absurdStatement(value: Empty) -> Int32 { match value {} }\n\
             func absurdExpression(value: Empty) -> Int32 { return match value {} }\n",
        )
        .unwrap();
        let enum_result =
            compile_source_files_for_hosted_test(vec![enum_path.clone()], EmitKind::HIR).unwrap();
        let enum_definitions = enum_result.checked_programs[0]
            .enums()
            .definitions()
            .collect::<Vec<_>>();
        let direction = enum_definitions
            .iter()
            .find(|definition| definition.name() == "Direction")
            .expect("payload-free enum HIR should retain Direction");
        let empty = enum_definitions
            .iter()
            .find(|definition| definition.name() == "Empty")
            .expect("payload-free enum HIR should retain Empty");
        assert_ne!(
            direction.id(),
            empty.id(),
            "the two primary-source enums retain distinct nominal identities",
        );
        let hir = enum_result.hir_dump();
        for expected in [
            "match statement Direction",
            "match expression Direction : Int32",
            ".North -> arm#1",
            ".South -> arm#2",
            "otherwise -> arm#0",
            ".North -> arm#0",
            ".South -> arm#1",
            "otherwise -> arm#2",
            "match statement Empty",
            "match expression Empty : Int32",
            "uninhabited",
        ] {
            assert!(hir.contains(expected), "missing `{expected}` in:\n{hir}");
        }

        let lir_result =
            compile_source_files_for_hosted_test(vec![enum_path.clone()], EmitKind::LIR)
                .expect("checked enum matches should lower through generic LIR");
        fs::remove_file(&enum_path).unwrap();
        let lir = lir_result
            .lir_dump()
            .expect("LIR emission retains its generic program dump");
        assert_eq!(
            lir.matches("switch_enum %0").count(),
            2,
            "the inhabited statement and expression each lower one logical switch",
        );
        assert_eq!(
            lir.matches("unreachable %0").count(),
            2,
            "both empty-enum matches terminate without fabricating values",
        );
        assert!(lir.contains("case Direction.North"));
        assert!(lir.contains("case Direction.South"));
        assert!(lir.contains("case Direction.East"));

        let generic_path = temporary_path("lace");
        fs::write(&generic_path, "enum Generic<T> { case Empty }\n").unwrap();
        compile_source_files_for_hosted_test(vec![generic_path.clone()], EmitKind::HIR)
            .expect("generic enum templates are valid checked HIR");
        let generic_lir =
            compile_source_files_for_hosted_test(vec![generic_path.clone()], EmitKind::LIR)
                .expect("generic enum templates should publish as Generic LIR");
        fs::remove_file(&generic_path).unwrap();
        let generic_lir = generic_lir
            .lir_dump()
            .expect("LIR emission retains the published generic enum template");
        assert!(generic_lir.contains("enum Generic<T: Type> [type: Generic<T>]"));
        assert!(generic_lir.contains("case Empty [runtime: conservatively possible]"));

        let cases = [
            (
                "func classify(value: Int32) -> Int32 {\n\
                     match value { default: return 1 }\n\
                     return 0\n\
                 }\n",
                "match scrutinee must have an enum type",
            ),
            (
                "func classify(value: Int32) -> Int32 {\n\
                     return match value { default: 1 }\n\
                 }\n",
                "match scrutinee must have an enum type",
            ),
        ];

        for (source_text, expected_message) in cases {
            let path = temporary_path("lace");
            fs::write(&path, source_text).unwrap();

            let error = compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::HIR)
                .unwrap_err();

            fs::remove_file(&path).unwrap();

            let CompileError::CheckSource { source, .. } = error.error() else {
                panic!("non-enum match syntax should reach its semantic capability boundary")
            };
            let [diagnostic] = source.diagnostics() else {
                panic!("each unsupported construct should produce one focused diagnostic")
            };
            assert_eq!(diagnostic.message(), expected_message);
        }
    }

    #[test]
    fn compile_hir_reports_missing_return_as_a_semantic_error() {
        let path = temporary_path("lace");
        fs::write(&path, "func main() -> Int32\n{\n}\n").unwrap();

        let error =
            compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::HIR).unwrap_err();

        fs::remove_file(&path).unwrap();

        assert_eq!(error.class(), CompileFailureClass::Source);
        assert_eq!(error.domain(), CompileFailureDomain::SemanticAnalysis);
        let CompileError::CheckSource { source, .. } = error.error() else {
            panic!("missing return should fail during semantic checking")
        };
        let [diagnostic] = source.diagnostics() else {
            panic!("the reachable closing brace should produce one diagnostic")
        };
        assert_eq!(
            diagnostic.message(),
            "function body may reach its closing brace without producing `Int32`"
        );
        assert_eq!(
            diagnostic.primary().message(),
            "this closing brace is reachable"
        );
    }

    #[test]
    fn compile_lir_emits_runtime_ready_struct_definitions() {
        let path = temporary_path("lace");
        fs::write(&path, "struct Point { let x: Int32 }\n").unwrap();

        let compiled = compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::LIR)
            .expect("generic LIR should publish a runtime-ready nominal definition");

        fs::remove_file(&path).unwrap();

        assert_eq!(
            compiled
                .lir_dump()
                .expect("LIR emit should retain the nominal definition"),
            format!("{CORE_SCALAR_OPERATIONS_LIR}module\n  struct Point\n    let x: Int32\n")
        );
    }

    #[test]
    fn compile_lir_emits_struct_fields_of_ordinary_int_type() {
        let path = temporary_path("lace");
        fs::write(&path, "struct Payload { let value: Int }\n").unwrap();

        let compiled = compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::LIR)
            .expect("ordinary Int fields should publish generic LIR");

        fs::remove_file(&path).unwrap();

        assert_eq!(
            compiled
                .lir_dump()
                .expect("LIR emit should retain the nominal Int definition"),
            format!("{CORE_SCALAR_OPERATIONS_LIR}module\n  struct Payload\n    let value: Int\n"),
        );
    }

    #[test]
    fn compile_lir_emits_unit_values() {
        let path = temporary_path("lace");
        fs::write(&path, "func main() -> Unit\n{\n}\n").unwrap();

        let compiled =
            compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::LIR).unwrap();

        fs::remove_file(&path).unwrap();

        assert_eq!(
            compiled
                .lir_dump()
                .expect("LIR emit should retain the lowered Unit program"),
            format!(
                "{CORE_SCALAR_OPERATIONS_LIR}module\n  function main -> Unit\n    block block<0>() [entry] [display: entry]\n      %0 = unit : Unit\n      return %0\n"
            )
        );
    }

    #[test]
    fn compile_llvm_ir_erases_unit_values() {
        let path = temporary_path("lace");
        fs::write(&path, "func main() -> Unit\n{\n}\n").unwrap();

        let compiled =
            compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::LLVMIR).unwrap();

        fs::remove_file(&path).unwrap();

        let llvm_ir = compiled
            .llvm_ir()
            .expect("LLVM IR emit should retain the lowered Unit program");
        assert!(llvm_ir.contains("define void @lace_fn_"));
        assert!(llvm_ir.contains("ret void"));
        assert!(!llvm_ir.contains("zeroinitializer"));
    }

    #[test]
    fn compile_hir_reports_duplicate_functions_across_markdown_code_blocks() {
        let path = temporary_path(".lace.md");
        fs::write(
            &path,
            "# Duplicate\n\n\
             ```lace\n\
             func main() -> Int32\n\
             {\n\
                 return 0\n\
             }\n\
             ```\n\n\
             ```lace\n\
             func main() -> Int32\n\
             {\n\
                 return 0\n\
             }\n\
             ```\n",
        )
        .unwrap();

        let error =
            compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::HIR).unwrap_err();

        fs::remove_file(&path).unwrap();

        let CompileError::CheckSource { source, .. } = error.error() else {
            panic!("compile HIR should reject duplicate functions across code blocks")
        };

        assert_eq!(source.diagnostics().len(), 1);
        assert_eq!(
            source.diagnostics()[0].message(),
            "duplicate declaration `main`"
        );
        assert_eq!(
            source.diagnostics()[0].secondary_labels()[0].message(),
            "first declared here"
        );
    }

    #[test]
    fn compile_hir_reports_non_callable_collisions_across_markdown_code_blocks() {
        for (first, second) in [
            ("alias Shared = Int32", "alias Shared = Int32"),
            (
                "alias Shared = Int32",
                "func Shared() -> Int32 { return 0 }",
            ),
            (
                "func Shared() -> Int32 { return 0 }",
                "alias Shared = Int32",
            ),
        ] {
            let path = temporary_path(".lace.md");
            let text = format!("# Collision\n\n```lace\n{first}\n```\n\n```lace\n{second}\n```\n");
            fs::write(&path, &text).unwrap();

            let error = compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::HIR)
                .unwrap_err();

            fs::remove_file(&path).unwrap();

            let CompileError::CheckSource {
                source_name,
                source,
            } = error.error()
            else {
                panic!("compile HIR should reject a non-callable same-name group")
            };
            let [diagnostic] = source.diagnostics() else {
                panic!("one cross-block pair should produce one declaration diagnostic")
            };

            assert_eq!(source_name, &path.display().to_string());
            assert_eq!(diagnostic.message(), "duplicate declaration `Shared`");
            assert_eq!(
                diagnostic.primary().span().start().offset(),
                text.rfind("Shared").unwrap()
            );
            assert_eq!(
                diagnostic.secondary_labels()[0].span().start().offset(),
                text.find("Shared").unwrap()
            );
            assert_eq!(
                diagnostic.primary().span().source_id(),
                diagnostic.secondary_labels()[0].span().source_id()
            );
        }
    }

    #[test]
    fn compile_hir_retains_distinct_overloads_across_markdown_code_blocks() {
        let path = temporary_path(".lace.md");
        fs::write(
            &path,
            "# Overloads\n\n\
             ```lace\n\
             func choose() -> Int32 { return 0 }\n\
             ```\n\n\
             ```lace\n\
             func choose(value: Int32) -> Int32 { return value }\n\
             ```\n",
        )
        .unwrap();

        let compiled =
            compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::HIR).unwrap();

        fs::remove_file(&path).unwrap();

        let functions = direct_hir_functions(compiled.checked_programs()[0].primary_hir_module())
            .collect::<Vec<_>>();
        assert_eq!(functions.len(), 2);
        assert_eq!(functions[0].name(), "choose");
        assert!(functions[0].parameters().is_empty());
        assert_eq!(functions[1].name(), "choose");
        assert_eq!(functions[1].parameters().len(), 1);
    }

    #[test]
    fn compile_hir_reports_statement_scrap_definition_parse_errors() {
        let path = temporary_path("lace");
        fs::write(
            &path,
            "func main() -> Int32\n\
             {\n\
                 <<program body>>\n\
             }\n\
             <<program body>>=\n\
                 func nested() {}\n",
        )
        .unwrap();

        let error =
            compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::HIR).unwrap_err();

        fs::remove_file(&path).unwrap();

        let CompileError::ParseSource {
            source_name,
            source,
        } = error.error()
        else {
            panic!("compile HIR should report malformed statement scrap bodies as parse errors")
        };

        assert_eq!(source_name, &path.display().to_string());
        assert_eq!(
            source.diagnostic().message(),
            "expected statement terminator"
        );
        assert_eq!(
            source.diagnostic().primary().message(),
            "expected `;`, a line break, a closing delimiter, or end of input"
        );
    }

    #[test]
    fn compile_hir_visits_statement_scraps_inside_while_bodies_before_semantic_checking() {
        let path = temporary_path("lace");
        fs::write(
            &path,
            "func wait(condition: Bool) -> Int32\n\
             {\n\
                 while condition\n\
                 {\n\
                     <<loop body>>\n\
                 }\n\
                 return 0\n\
             }\n\
             <<loop body>>=\n\
                 func nested() {}\n",
        )
        .unwrap();

        let error =
            compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::HIR).unwrap_err();

        fs::remove_file(&path).unwrap();

        let CompileError::ParseSource {
            source_name,
            source,
        } = error.error()
        else {
            panic!("the malformed loop-body scrap should fail before semantic loop checking")
        };
        assert_eq!(source_name, &path.display().to_string());
        assert_eq!(
            source.diagnostic().message(),
            "expected statement terminator"
        );
        assert_eq!(
            source.diagnostic().primary().message(),
            "expected `;`, a line break, a closing delimiter, or end of input"
        );
    }

    #[test]
    fn compile_hir_visits_statement_scraps_inside_match_arms_before_semantic_checking() {
        let path = temporary_path("lace");
        fs::write(
            &path,
            "func inspect(value: Int32) -> Int32\n\
             {\n\
                 match value\n\
                 {\n\
                 default:\n\
                     <<match body>>\n\
                 }\n\
                 return 0\n\
             }\n\
             <<match body>>=\n\
                 func nested() {}\n",
        )
        .unwrap();

        let error =
            compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::HIR).unwrap_err();

        fs::remove_file(&path).unwrap();

        let CompileError::ParseSource {
            source_name,
            source,
        } = error.error()
        else {
            panic!("the malformed arm-body scrap should fail before semantic match checking")
        };
        assert_eq!(source_name, &path.display().to_string());
        assert_eq!(
            source.diagnostic().message(),
            "expected statement terminator"
        );
        assert_eq!(
            source.diagnostic().primary().message(),
            "expected `;`, a line break, a closing delimiter, or end of input"
        );
    }

    #[test]
    fn compile_hir_visits_statement_scraps_inside_implementation_declarations() {
        let path = temporary_path("lace");
        fs::write(
            &path,
            "implement Point {\n\
                 func inspect(this: Point) -> Int32 {\n\
                     <<implementation body>>\n\
                 }\n\
             }\n\
             <<implementation body>>=\n\
                 func nested() {}\n",
        )
        .unwrap();

        let error =
            compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::HIR).unwrap_err();

        fs::remove_file(&path).unwrap();

        let CompileError::ParseSource { source, .. } = error.error() else {
            panic!("the nested scrap must be parsed before the implementation capability check")
        };
        assert_eq!(
            source.diagnostic().message(),
            "expected statement terminator"
        );
        assert_eq!(
            source.diagnostic().primary().message(),
            "expected `;`, a line break, a closing delimiter, or end of input"
        );
    }

    #[test]
    fn compile_hir_checks_fields_reached_through_nested_struct_body_scraps() {
        let path = temporary_path("lace");
        fs::write(
            &path,
            "struct Point {\n\
                 <<coordinates>>\n\
             }\n\
             <<coordinates>>=\n\
                 let x: Int32\n\
                 <<vertical coordinate>>\n\
             <<vertical coordinate>>=\n\
                 var y: Int32\n",
        )
        .unwrap();

        let compiled = compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::HIR)
            .expect("valid nested field scraps should reach checked semantic output");

        fs::remove_file(&path).unwrap();

        let [checked] = compiled.checked_programs() else {
            panic!("one explicit input should produce one checked program");
        };
        let mut structures = checked.structs().definitions();
        let point = structures
            .next()
            .expect("the fixture should define one nominal struct");
        assert!(
            structures.next().is_none(),
            "the fixture should not define a second struct"
        );
        let [x, y] = point.fields() else {
            panic!("both direct and nested scrap definitions should contribute fields");
        };

        assert_eq!((x.name(), y.name()), ("x", "y"));
        assert_eq!(x.source().expansion_path().len(), 1);
        assert_eq!(y.source().expansion_path().len(), 2);
        assert_eq!(
            checked
                .struct_signature(point.id())
                .expect("the struct should retain a checked signature")
                .fields()
                .len(),
            2
        );
        assert_eq!(
            checked.struct_runtime_readiness(point.id()),
            Some(&lace_sema::StructRuntimeReadiness::Ready)
        );
    }

    #[test]
    fn front_end_recursively_plumbs_enum_body_scraps_before_semantic_checking() {
        let path = temporary_path("lace");
        fs::write(
            &path,
            "enum Direction {\n\
                 <<directions>>\n\
             }\n\
             <<directions>>=\n\
                 case North\n\
                 <<remaining directions>>\n\
             <<remaining directions>>=\n\
                 case South\n",
        )
        .unwrap();

        let mut source_manager = SourceManager::new();
        let input = load_source_file_into(&path, &mut source_manager)
            .expect("the enum scrap fixture should load");
        let inputs = vec![input];
        let lexed = lex_compile_inputs(&source_manager, &inputs)
            .expect("the enum scrap fixture should lex");
        let chunks = chunk_lexed_code_blocks(&lexed);
        let graphs = resolve_compile_inputs(&source_manager, &inputs, &lexed, &chunks)
            .expect("the enum scraps should resolve");
        let modules = parse_module_chunks(&source_manager, &lexed, &chunks)
            .expect("the direct enum should parse");
        let groups = parse_scrap_references(&source_manager, &inputs, &lexed, &graphs, &modules)
            .expect("nested enum-body definitions should use case grammar");

        fs::remove_file(&path).unwrap();

        let [input_group] = groups.enum_bodies.as_slice() else {
            panic!("one compile input should retain one enum-body scrap group");
        };
        let [outer, nested] = input_group.references() else {
            panic!("enum-body scraps should be retained in depth-first order");
        };
        assert_eq!(outer.reference().raw_name(), "directions");
        assert_eq!(nested.reference().raw_name(), "remaining directions");
        let [EnumBodyElementSyntax::Case(north), EnumBodyElementSyntax::ScrapReference(_)] =
            outer.definition_bodies()[0].body().elements()
        else {
            panic!("the outer definition should retain its case and nested reference");
        };
        let [EnumBodyElementSyntax::Case(south)] = nested.definition_bodies()[0].body().elements()
        else {
            panic!("the nested definition should retain its case");
        };
        assert_eq!(north.name().text(), "North");
        assert_eq!(south.name().text(), "South");

        let [DeclarationSyntax::Enum(direction)] = modules[0].module().declarations() else {
            panic!("the module should retain the enum declaration");
        };
        let [EnumBodyElementSyntax::ScrapReference(reference)] = direction.body().elements() else {
            panic!("the direct enum body should retain its exact reference");
        };
        let semantic_input = lace_sema::ParsedScrapSyntaxInput::empty()
            .with_enum_body_references(input_group.references());
        assert_eq!(
            semantic_input
                .enum_body_reference(0, reference)
                .expect("the semantic boundary should match the exact reference")
                .definition_bodies()
                .len(),
            1
        );
    }

    #[test]
    fn compile_hir_reports_malformed_nested_struct_body_scraps_before_semantic_analysis() {
        let path = temporary_path("lace");
        fs::write(
            &path,
            "struct Point {\n\
                 <<coordinates>>\n\
             }\n\
             <<coordinates>>=\n\
                 <<invalid field>>\n\
             <<invalid field>>=\n\
                 func nested() {}\n",
        )
        .unwrap();

        let error =
            compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::HIR).unwrap_err();

        fs::remove_file(&path).unwrap();

        let CompileError::ParseSource { source, .. } = error.error() else {
            panic!("a malformed nested field scrap should fail during parsing");
        };
        assert_eq!(
            source.diagnostic().message(),
            "expected a stored field or struct-body scrap reference"
        );
        assert_eq!(
            source.diagnostic().primary().message(),
            "associated declarations belong in an `implement` block"
        );
        assert!(source
            .diagnostic()
            .notes()
            .iter()
            .any(|note| note.message().contains("struct-body scrap `invalid field`")));
    }

    #[test]
    fn compile_hir_parses_declaration_scrap_definitions() {
        let path = temporary_path("lace");
        fs::write(
            &path,
            "<<module declarations>>\n\
             <<module declarations>>=\n\
             func helper() -> Int32\n\
             {\n\
                 return 0\n\
             }\n",
        )
        .unwrap();

        let compiled =
            compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::HIR).unwrap();

        fs::remove_file(&path).unwrap();

        assert_eq!(compiled.parsed_module_chunks().len(), 1);

        let DeclarationSyntax::ScrapReference(reference) =
            &compiled.parsed_module_chunks()[0].module().declarations()[0]
        else {
            panic!("module chunk should preserve the declaration scrap reference");
        };

        assert_eq!(reference.raw_name(), "module declarations");
        assert_eq!(compiled.parsed_declaration_scrap_references().len(), 1);

        let parsed_declaration_scraps = &compiled.parsed_declaration_scrap_references()[0];

        assert_eq!(parsed_declaration_scraps.input_index(), 0);
        assert_eq!(parsed_declaration_scraps.references().len(), 1);

        let parsed_scrap = &parsed_declaration_scraps.references()[0];

        assert_eq!(parsed_scrap.reference_code_block_index(), 0);
        assert_eq!(parsed_scrap.reference().raw_name(), "module declarations");
        assert_eq!(parsed_scrap.definition_modules().len(), 1);
        assert_eq!(parsed_scrap.definition_modules()[0].code_block_index(), 0);
        assert_eq!(
            parsed_function_name(parsed_scrap.definition_modules()[0].body()),
            "helper"
        );
        assert_eq!(compiled.checked_programs().len(), 1);
        assert_eq!(
            direct_hir_functions(compiled.checked_programs()[0].primary_hir_module())
                .next()
                .unwrap()
                .name(),
            "helper"
        );
    }

    #[test]
    fn compile_hir_reports_declaration_scrap_definition_parse_errors() {
        let path = temporary_path("lace");
        fs::write(
            &path,
            "<<module declarations>>\n\
             <<module declarations>>=\n\
                 return 0\n",
        )
        .unwrap();

        let error =
            compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::HIR).unwrap_err();

        fs::remove_file(&path).unwrap();

        let CompileError::ParseSource {
            source_name,
            source,
        } = error.error()
        else {
            panic!("compile HIR should report malformed declaration scrap bodies as parse errors")
        };

        assert_eq!(source_name, &path.display().to_string());
        assert_eq!(source.diagnostic().message(), "expected a declaration");
        assert_eq!(
            source.diagnostic().primary().message(),
            "this token cannot start a declaration"
        );
    }

    #[test]
    fn compile_hir_recursively_parses_nested_statement_scraps() {
        let path = temporary_path("lace");
        fs::write(
            &path,
            "func main() -> Int32\n\
             {\n\
                 <<outer>>\n\
             }\n\
             <<outer>>=\n\
                 <<inner>>\n\
             <<inner>>=\n\
                 return 0\n",
        )
        .unwrap();

        let compiled =
            compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::HIR).unwrap();

        fs::remove_file(&path).unwrap();

        let parsed_statement_scraps = &compiled.parsed_statement_scrap_references()[0];

        assert_eq!(parsed_statement_scraps.references().len(), 2);
        assert_eq!(
            parsed_statement_scraps.references()[0]
                .reference()
                .reference()
                .raw_name(),
            "outer"
        );
        assert_eq!(
            parsed_statement_scraps.references()[1]
                .reference()
                .reference()
                .raw_name(),
            "inner"
        );

        let inner_definition = &parsed_statement_scraps.references()[1].definition_bodies()[0];

        assert_eq!(inner_definition.body().statements().len(), 1);
        assert!(matches!(
            inner_definition.body().statements()[0],
            StatementSyntax::Return(_)
        ));
    }

    #[test]
    fn compile_hir_finds_nested_scraps_in_conditional_arms_without_losing_document_identity() {
        let path = temporary_path(".lace.md");
        fs::write(
            &path,
            concat!(
                "# Conditional scraps\n\n",
                "~~~lace\n",
                "func choose(outer: Bool, inner: Bool) -> Int32 {\n",
                "    if outer {\n",
                "        <<outer branch>>\n",
                "    } else {\n",
                "        return 0\n",
                "    }\n",
                "}\n",
                "~~~\n\n",
                "~~~lace\n",
                "<<outer branch>>=\n",
                "if inner {\n",
                "    <<nested branch>>\n",
                "} else {\n",
                "    return 1\n",
                "}\n",
                "~~~\n\n",
                "~~~lace\n",
                "<<nested branch>>=\n",
                "return 2\n",
                "~~~\n",
            ),
        )
        .unwrap();

        let compiled =
            compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::HIR).unwrap();

        fs::remove_file(&path).unwrap();

        let source = compiled
            .source_manager()
            .source(compiled.inputs()[0].source_id())
            .expect("the compiled Markdown input should retain its source");
        let code_blocks = compiled.lexed_code_blocks();
        let [module_block, outer_definition_block, nested_definition_block] = code_blocks else {
            panic!("the fixture should retain its three Lace code blocks");
        };
        let references = compiled.parsed_statement_scrap_references()[0].references();
        let [outer_reference, nested_reference] = references else {
            panic!("conditional-arm traversal should find both scraps in depth-first order");
        };

        assert_eq!(outer_reference.reference_code_block_index(), 0);
        assert_eq!(
            outer_reference.reference().reference().raw_name(),
            "outer branch"
        );
        assert_eq!(
            outer_reference.reference().reference().span(),
            span_for_text(source, "<<outer branch>>")
        );
        assert_eq!(
            outer_reference.reference().span().source_id(),
            module_block.source_id()
        );

        let [outer_definition] = outer_reference.definition_bodies() else {
            panic!("outer branch should resolve to one definition");
        };
        assert_eq!(outer_definition.code_block_index(), 1);
        let [StatementSyntax::If(nested_conditional)] = outer_definition.body().statements() else {
            panic!("outer branch should retain its nested conditional");
        };
        assert_eq!(
            nested_conditional.span(),
            span_for_text(
                source,
                "if inner {\n    <<nested branch>>\n} else {\n    return 1\n}",
            )
        );
        assert_eq!(
            nested_conditional.span().source_id(),
            outer_definition_block.source_id()
        );
        let [StatementSyntax::ScrapReference(nested_syntax)] =
            nested_conditional.then_block().statements()
        else {
            panic!("the nested conditional's true arm should retain its scrap reference");
        };

        assert_eq!(nested_reference.reference_code_block_index(), 1);
        assert_eq!(
            nested_reference.reference().reference().raw_name(),
            "nested branch"
        );
        assert_eq!(
            nested_reference.reference().reference().span(),
            nested_syntax.reference().span()
        );
        assert_eq!(
            nested_reference.reference().span().source_id(),
            outer_definition_block.source_id()
        );

        let [nested_definition] = nested_reference.definition_bodies() else {
            panic!("nested branch should resolve to one definition");
        };
        assert_eq!(nested_definition.code_block_index(), 2);
        let [StatementSyntax::Return(returned)] = nested_definition.body().statements() else {
            panic!("nested branch should retain its return statement");
        };
        assert_eq!(returned.span(), span_for_text(source, "return 2"));
        assert_eq!(
            returned.span().source_id(),
            nested_definition_block.source_id()
        );

        let [checked_program] = compiled.checked_programs() else {
            panic!("the Markdown input should produce one checked semantic program");
        };
        let mut functions = direct_hir_functions(checked_program.primary_hir_module());
        let choose = functions
            .next()
            .expect("the checked module should retain choose");
        assert!(
            functions.next().is_none(),
            "the checked module should retain only choose"
        );
        let [HIRStatement::Conditional(checked_outer)] = choose.body().statements() else {
            panic!("choose should retain its outer conditional as checked HIR");
        };
        let [checked_outer_arm] = checked_outer.arms() else {
            panic!("the outer conditional should retain one condition-bearing arm");
        };
        let [HIRStatement::ScrapReference(checked_outer_reference)] =
            checked_outer_arm.body().statements()
        else {
            panic!("the outer true arm should retain its checked scrap wrapper");
        };
        let [checked_outer_definition] = checked_outer_reference.definition_bodies() else {
            panic!("the checked outer wrapper should retain one definition body");
        };
        let [HIRStatement::Conditional(checked_nested)] = checked_outer_definition.statements()
        else {
            panic!("the checked outer definition should retain its nested conditional");
        };
        assert_eq!(checked_nested.span(), nested_conditional.span());
        assert_eq!(
            checked_nested.span().source_id(),
            outer_definition_block.source_id()
        );
        let [checked_nested_arm] = checked_nested.arms() else {
            panic!("the nested conditional should retain one condition-bearing arm");
        };
        let [HIRStatement::ScrapReference(checked_nested_reference)] =
            checked_nested_arm.body().statements()
        else {
            panic!("the nested true arm should retain its checked scrap wrapper");
        };
        let [checked_nested_definition] = checked_nested_reference.definition_bodies() else {
            panic!("the checked nested wrapper should retain one definition body");
        };
        let [HIRStatement::Return(checked_return)] = checked_nested_definition.statements() else {
            panic!("the checked nested definition should retain its return");
        };
        assert_eq!(checked_return.span(), returned.span());
        assert_eq!(
            checked_return.span().source_id(),
            nested_definition_block.source_id()
        );
    }

    #[test]
    fn compile_hir_recursively_parses_nested_declaration_scraps() {
        let path = temporary_path("lace");
        fs::write(
            &path,
            "<<outer declarations>>\n\
             <<outer declarations>>=\n\
                 <<inner declarations>>\n\
             <<inner declarations>>=\n\
             func helper() -> Int32\n\
             {\n\
                 return 0\n\
             }\n",
        )
        .unwrap();

        let compiled =
            compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::HIR).unwrap();

        fs::remove_file(&path).unwrap();

        let parsed_declaration_scraps = &compiled.parsed_declaration_scrap_references()[0];

        assert_eq!(parsed_declaration_scraps.references().len(), 2);
        assert_eq!(
            parsed_declaration_scraps.references()[0]
                .reference()
                .raw_name(),
            "outer declarations"
        );
        assert_eq!(
            parsed_declaration_scraps.references()[1]
                .reference()
                .raw_name(),
            "inner declarations"
        );
        assert_eq!(
            parsed_function_name(
                parsed_declaration_scraps.references()[1].definition_modules()[0].body()
            ),
            "helper"
        );
    }

    #[test]
    fn compile_hir_reports_nested_statement_scrap_definition_parse_errors() {
        let path = temporary_path("lace");
        fs::write(
            &path,
            "func main() -> Int32\n\
             {\n\
                 <<outer>>\n\
             }\n\
             <<outer>>=\n\
                 <<inner>>\n\
             <<inner>>=\n\
                 func nested() {}\n",
        )
        .unwrap();

        let error =
            compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::HIR).unwrap_err();

        fs::remove_file(&path).unwrap();

        let CompileError::ParseSource {
            source_name,
            source,
        } = error.error()
        else {
            panic!("compile HIR should report malformed nested statement scrap bodies")
        };

        assert_eq!(source_name, &path.display().to_string());
        assert_eq!(
            source.diagnostic().message(),
            "expected statement terminator"
        );
        assert_eq!(
            source.diagnostic().primary().message(),
            "expected `;`, a line break, a closing delimiter, or end of input"
        );
    }

    #[test]
    fn compile_hir_reports_statement_scrap_definition_semantic_errors() {
        let path = temporary_path("lace");
        fs::write(
            &path,
            "func main() -> Int32\n\
             {\n\
                 <<program body>>\n\
             }\n\
             <<program body>>=\n\
                 return answer\n",
        )
        .unwrap();

        let error =
            compile_source_files_for_hosted_test(vec![path.clone()], EmitKind::HIR).unwrap_err();

        fs::remove_file(&path).unwrap();

        let CompileError::CheckSource {
            source_name,
            source,
        } = error.error()
        else {
            panic!("compile HIR should report semantic errors in statement scrap bodies")
        };

        assert_eq!(source_name, &path.display().to_string());
        assert_eq!(source.diagnostics().len(), 1);
        assert_eq!(source.diagnostics()[0].message(), "unknown name `answer`");
    }

    #[test]
    fn compile_hir_resolves_explicit_inputs_independently() {
        let defining_path = temporary_path("defining.lace");
        let missing_path = temporary_path("missing.lace");
        fs::write(&defining_path, "<<shared>>\n<<shared>>=\n    first\n").unwrap();
        fs::write(&missing_path, "<<shared>>\n").unwrap();

        let error = compile_source_files_for_hosted_test(
            vec![defining_path.clone(), missing_path.clone()],
            EmitKind::HIR,
        )
        .unwrap_err();

        fs::remove_file(&defining_path).unwrap();
        fs::remove_file(&missing_path).unwrap();

        let CompileError::ResolveScraps {
            source_name,
            source,
        } = error.error()
        else {
            panic!("compile HIR should resolve each input independently")
        };

        assert_eq!(source_name, &missing_path.display().to_string());
        assert_eq!(source.diagnostics().len(), 1);
        assert_eq!(
            source.diagnostics()[0].message(),
            "missing scrap definition `shared`"
        );
    }

    #[test]
    fn compile_hir_lexes_examples_hello_fixture_scraps() {
        let source_path = workspace_path("examples/hello/src/hello/hello.lace.md");

        let compiled =
            compile_source_files_for_hosted_test(vec![source_path], EmitKind::HIR).unwrap();

        assert_eq!(compiled.inputs().len(), 1);
        assert_eq!(compiled.lexed_code_blocks().len(), 2);
        assert_eq!(compiled.chunked_code_blocks().len(), 2);
        assert_eq!(compiled.resolved_scrap_graphs().len(), 1);
        assert_eq!(compiled.parsed_module_chunks().len(), 1);
        assert_eq!(compiled.parsed_declaration_scrap_references().len(), 1);
        assert_eq!(compiled.parsed_statement_scrap_references().len(), 1);
        assert_eq!(
            lexed_token_texts(&compiled.lexed_code_blocks()[0]),
            vec![
                "func",
                "main",
                "(",
                ")",
                "->",
                "Int32",
                "{",
                "<<program body>>",
                "}"
            ]
        );
        assert_eq!(
            lexed_token_kinds(&compiled.lexed_code_blocks()[0]),
            vec![
                TokenKind::Identifier,
                TokenKind::Identifier,
                TokenKind::LeftParenthesis,
                TokenKind::RightParenthesis,
                TokenKind::Arrow,
                TokenKind::Identifier,
                TokenKind::LeftBrace,
                TokenKind::ScrapReference,
                TokenKind::RightBrace,
            ]
        );
        assert_eq!(
            lexed_token_texts(&compiled.lexed_code_blocks()[1]),
            vec!["<<program body>>=", "return", "0"]
        );
        assert_eq!(
            lexed_token_kinds(&compiled.lexed_code_blocks()[1]),
            vec![
                TokenKind::ScrapDefinition { append: false },
                TokenKind::Identifier,
                TokenKind::IntegerLiteral,
            ]
        );

        let module_chunks = &compiled.chunked_code_blocks()[0];
        let definition_chunks = &compiled.chunked_code_blocks()[1];

        assert_eq!(module_chunks.module_chunk(), Some(TokenRange::new(0, 9)));
        assert!(module_chunks.scrap_definitions().is_empty());
        assert_eq!(definition_chunks.module_chunk(), None);
        assert_eq!(definition_chunks.scrap_definitions().len(), 1);

        let program_body = &definition_chunks.scrap_definitions()[0];

        assert_eq!(program_body.introduction_token_index(), 0);
        assert_eq!(program_body.raw_name(), "program body");
        assert!(!program_body.append());
        assert_eq!(program_body.body(), TokenRange::new(1, 3));

        let resolved_graph = &compiled.resolved_scrap_graphs()[0];

        assert_eq!(resolved_graph.references().len(), 1);
        assert_eq!(
            resolved_graph.references()[0].reference().raw_name(),
            "program body"
        );
        assert_eq!(resolved_graph.references()[0].definitions().len(), 1);
        assert_eq!(
            resolved_graph.references()[0].definitions()[0].raw_name(),
            "program body"
        );

        let parsed_module = &compiled.parsed_module_chunks()[0];

        assert_eq!(parsed_module.code_block_index(), 0);
        assert_eq!(parsed_function_name(parsed_module.module()), "main");

        let DeclarationSyntax::Function(function) = &parsed_module.module().declarations()[0]
        else {
            panic!("hello module should parse as a function declaration");
        };
        let StatementSyntax::ScrapReference(statement) = &function.body().statements()[0] else {
            panic!("hello function body should parse as a scrap reference statement");
        };

        assert_eq!(statement.reference().raw_name(), "program body");
        assert!(compiled.parsed_declaration_scrap_references()[0]
            .references()
            .is_empty());

        let parsed_statement_scraps = &compiled.parsed_statement_scrap_references()[0];

        assert_eq!(parsed_statement_scraps.input_index(), 0);
        assert_eq!(parsed_statement_scraps.references().len(), 1);

        let parsed_scrap = &parsed_statement_scraps.references()[0];

        assert_eq!(parsed_scrap.reference_code_block_index(), 0);
        assert_eq!(
            parsed_scrap.reference().reference().raw_name(),
            "program body"
        );
        assert_eq!(parsed_scrap.definition_bodies().len(), 1);
        assert_eq!(parsed_scrap.definition_bodies()[0].code_block_index(), 1);

        let StatementSyntax::Return(return_statement) =
            &parsed_scrap.definition_bodies()[0].body().statements()[0]
        else {
            panic!("program body should parse as a return statement");
        };

        assert!(return_statement.expression().is_some());
        assert_eq!(compiled.checked_programs().len(), 1);
        assert_eq!(
            direct_hir_functions(compiled.checked_programs()[0].primary_hir_module())
                .next()
                .unwrap()
                .name(),
            "main"
        );

        let function = direct_hir_functions(compiled.checked_programs()[0].primary_hir_module())
            .next()
            .unwrap();
        let HIRStatement::ScrapReference(reference) = &function.body().statements()[0] else {
            panic!("checked hello function body should preserve the statement scrap reference");
        };

        assert_eq!(reference.raw_name(), "program body");
        assert_eq!(reference.definition_bodies().len(), 1);
        assert!(matches!(
            reference.definition_bodies()[0].statements()[0],
            HIRStatement::Return(_)
        ));
    }

    #[test]
    fn discovers_examples_hello_package_by_convention() {
        let package_root = workspace_path("examples/hello");

        let configuration = discover_package_configuration(&package_root).unwrap();

        assert_eq!(configuration.package_root(), package_root);
        assert_eq!(
            configuration.package_document(),
            package_root.join("package.lace.md")
        );
        assert_eq!(configuration.source_root(), package_root.join("src"));
        assert_eq!(configuration.artifacts().len(), 1);

        let artifact = &configuration.artifacts()[0];
        assert_eq!(artifact.name(), "hello");
        assert_eq!(artifact.root(), package_root.join("src/hello"));

        let root_module = artifact.root_module();
        assert_eq!(root_module.name(), "hello");
        assert_eq!(root_module.qualified_name(), "hello");
        assert_eq!(
            root_module.primary_document(),
            package_root.join("src/hello/hello.lace.md")
        );
        assert!(root_module.child_modules().is_empty());
    }

    #[test]
    fn discovers_nested_modules_by_primary_document_convention() {
        let package_root = temporary_directory("package");
        write_file(&package_root.join("package.lace.md"), "# Package\n");
        write_file(&package_root.join("src/app/app.lace.md"), "# App\n");
        write_file(
            &package_root.join("src/app/parser/parser.lace.md"),
            "# Parser\n",
        );
        write_file(
            &package_root.join("src/app/overview.lace.md"),
            "# Overview\n",
        );

        let configuration = discover_package_configuration(&package_root).unwrap();

        fs::remove_dir_all(&package_root).unwrap();

        let artifact = &configuration.artifacts()[0];
        let root_module = artifact.root_module();
        let child_module = &root_module.child_modules()[0];

        assert_eq!(artifact.name(), "app");
        assert_eq!(root_module.qualified_name(), "app");
        assert_eq!(child_module.name(), "parser");
        assert_eq!(child_module.qualified_name(), "app.parser");
        assert_eq!(
            child_module.primary_document(),
            package_root.join("src/app/parser/parser.lace.md")
        );
    }

    #[test]
    fn reports_ambiguous_convention_source_roots() {
        let package_root = temporary_directory("ambiguous");
        write_file(&package_root.join("package.lace.md"), "# Package\n");
        fs::create_dir_all(package_root.join("src")).unwrap();
        fs::create_dir_all(package_root.join("source")).unwrap();

        let error = discover_package_configuration(&package_root).unwrap_err();

        fs::remove_dir_all(&package_root).unwrap();

        assert!(matches!(
            error,
            DiscoverPackageError::AmbiguousSourceRoot { .. }
        ));
    }

    #[test]
    fn reports_missing_primary_document_for_discovered_artifact() {
        let package_root = temporary_directory("missing-primary");
        write_file(&package_root.join("package.lace.md"), "# Package\n");
        write_file(&package_root.join("src/app/notes.lace.md"), "# Notes\n");

        let error = discover_package_configuration(&package_root).unwrap_err();

        fs::remove_dir_all(&package_root).unwrap();

        let DiscoverPackageError::MissingPrimaryDocument {
            module_root,
            expected_document,
        } = error
        else {
            panic!("artifact with Lace Markdown files should require a primary document");
        };

        assert_eq!(module_root, package_root.join("src/app"));
        assert_eq!(expected_document, package_root.join("src/app/app.lace.md"));
    }

    #[test]
    fn demand_activation_closes_transitive_component_cycles_once() {
        let catalog = compiler_environment_component_catalog()
            .iter()
            .copied()
            .map(|component| match component.role() {
                EnvironmentModuleRole::C => component.with_test_public_interface_source(
                    "target(c_int) type Int;\n\
                     target(c_size) type Size;\n\
                     target(c_raw_pointer) type RawPtr;\n\
                     target(c_pointer) type Ptr<T>;\n\
                     target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Bool;\n\
                     import POSIX\n",
                ),
                // This graph fixture substitutes a deliberately minimal public
                // POSIX vocabulary. Its matching private half must therefore
                // also be minimal; retaining the production implementation
                // would introduce dependencies outside the graph under test.
                EnvironmentModuleRole::POSIX => component
                    .with_test_public_interface_source(
                        "target(posix_ssize) type SSize;\n\
                         import C\n",
                    )
                    .with_test_private_implementation_source(
                        "<empty-posix-implementation-cycle-contract>",
                        "",
                    ),
                EnvironmentModuleRole::Core | EnvironmentModuleRole::UTF8 => component,
            })
            .collect::<Vec<_>>();
        let compiled = compile_hir_with_component_catalog(
            "import C\nfunc main() -> Int32 { return 0 }\n",
            &catalog,
        )
        .expect("a cyclic component graph should reach a finite activation closure");

        assert_eq!(
            compiled
                .embedded_environment_modules()
                .iter()
                .map(EmbeddedEnvironmentModule::role)
                .collect::<Vec<_>>(),
            [
                EnvironmentModuleRole::Core,
                EnvironmentModuleRole::UTF8,
                EnvironmentModuleRole::C,
                EnvironmentModuleRole::POSIX,
            ],
        );
        let program = &compiled.checked_programs()[0];
        let c = program
            .environment_module(EnvironmentModuleRole::C)
            .expect("C should be activated by primary source");
        let posix = program
            .environment_module(EnvironmentModuleRole::POSIX)
            .expect("POSIX should be activated by the C component");
        let imports = program.module_inventory().module_imports();
        assert!(imports.edge(c.id(), posix.id()).is_some());
        assert!(imports.edge(posix.id(), c.id()).is_some());
        let closure = program
            .module_inventory()
            .provider_closures()
            .closure_for_module(program.primary_module().id())
            .expect("the primary should own one provider closure");
        assert_eq!(
            closure.provider_modules(),
            [
                program.prelude_module().expect("prelude").id(),
                program
                    .environment_module(EnvironmentModuleRole::Core)
                    .expect("automatic core")
                    .id(),
                program
                    .environment_module(EnvironmentModuleRole::UTF8)
                    .expect("automatic UTF8")
                    .id(),
                c.id(),
                posix.id(),
                program.primary_module().id(),
            ],
        );
    }

    #[test]
    fn activated_environment_module_retains_explicit_private_source_provenance() {
        let catalog = private_posix_component_catalog();
        let compiled = compile_hir_with_component_catalog(
            "import POSIX\nfunc main() -> Int32 { return 0 }\n",
            &catalog,
        )
        .expect("an activated module should check its public and private parts together");
        let posix = compiled
            .embedded_environment_modules()
            .iter()
            .find(|module| module.role() == EnvironmentModuleRole::POSIX)
            .expect("the explicit import activates POSIX");
        let implementation = posix
            .private_implementation()
            .expect("the substituted POSIX descriptor has one private part");

        assert_eq!(
            compiled
                .source_manager()
                .source(posix.public_interface_source_id())
                .expect("the public source remains registered")
                .name(),
            "<lace-posix>",
        );
        assert_eq!(
            compiled
                .source_manager()
                .source(implementation.source_id())
                .expect("the private source remains registered")
                .name(),
            "<lace-posix-implementation-contract>",
        );
        let checked_posix = compiled.checked_programs()[0]
            .environment_module(EnvironmentModuleRole::POSIX)
            .expect("the activated component receives one logical module identity");
        assert_eq!(checked_posix.source_chunks().len(), 2);
        assert_eq!(
            checked_posix.source_chunks()[0].part_role(),
            Some(lace_sema::EnvironmentModuleSourcePartRole::PublicInterface),
        );
        assert_eq!(
            checked_posix.source_chunks()[1].part_role(),
            Some(lace_sema::EnvironmentModuleSourcePartRole::PrivateImplementation),
        );
        let declarations = compiled.checked_programs()[0].declarations();
        assert!(checked_posix
            .exported_declarations()
            .iter()
            .all(|declaration| {
                declarations
                    .binding_for_reference(*declaration)
                    .and_then(|binding| binding.name().text())
                    != Some("hidden_provider_call")
            }));
        assert!(
            compiled.reachable_foreign_symbols().is_empty(),
            "a dormant private foreign declaration contributes no executable root",
        );
    }

    #[test]
    fn dormant_private_source_is_not_touched_until_its_module_is_activated() {
        let catalog = compiler_environment_component_catalog()
            .iter()
            .copied()
            .map(|component| {
                if component.role() == EnvironmentModuleRole::POSIX {
                    component.with_test_private_implementation_source(
                        "<malformed-posix-implementation>",
                        "\"",
                    )
                } else {
                    component
                }
            })
            .collect::<Vec<_>>();

        compile_hir_with_component_catalog("func main() -> Int32 { return 0 }\n", &catalog)
            .expect("unactivated private bytes must not enter the source manager or front end");

        let failure = compile_hir_with_component_catalog(
            "import POSIX\nfunc main() -> Int32 { return 0 }\n",
            &catalog,
        )
        .expect_err("activation must prepare the malformed private part");
        assert_eq!(failure.class(), CompileFailureClass::Internal);
        assert_eq!(failure.domain(), CompileFailureDomain::Lexing);
        let [diagnostic] = failure.diagnostics() else {
            panic!("the malformed private part should produce one diagnostic");
        };
        assert_eq!(
            failure
                .source_manager()
                .source(diagnostic.primary().span().source_id())
                .expect("the exact private source identity remains available")
                .name(),
            "<malformed-posix-implementation>",
        );
    }

    #[test]
    fn reachable_private_foreign_call_lowers_and_links_but_dormant_import_does_not() {
        if resolve_target(Target::Host).posix_abi().is_none() {
            return;
        }
        let sandbox = tempfile::tempdir().expect("private environment component sandbox");
        let catalog = private_posix_component_catalog();

        let dormant_source = sandbox.path().join("dormant.lace");
        let dormant_output = sandbox.path().join("dormant");
        fs::write(
            &dormant_source,
            "import POSIX\nfunc main() -> Int32 { return 0 }\n",
        )
        .expect("write dormant private-provider fixture");
        let dormant = compile_source_files_with_component_catalog(
            [&dormant_source],
            CompileOptions::new(
                Target::Host,
                EnvironmentProfile::HostedNativeTest,
                EmitKind::Executable,
            )
            .with_output_path(&dormant_output),
            &catalog,
        )
        .expect("a dormant private foreign declaration must not require its symbol");
        assert!(dormant.reachable_foreign_symbols().is_empty());
        assert!(dormant_output.is_file());

        let reachable_source = sandbox.path().join("reachable.lace");
        let reachable_output = sandbox.path().join("reachable");
        fs::write(
            &reachable_source,
            "import POSIX\n\
             func main() -> Int32\n\
             {\n\
                 return POSIX.invoke_private_provider()\n\
             }\n",
        )
        .expect("write reachable private-provider fixture");
        let unresolved = compile_source_files_with_component_catalog(
            [&reachable_source],
            CompileOptions::new(
                Target::Host,
                EnvironmentProfile::HostedNativeTest,
                EmitKind::Executable,
            )
            .with_output_path(&reachable_output),
            &catalog,
        )
        .expect_err("the reachable private provider remains an explicit artifact dependency");
        assert_eq!(unresolved.class(), CompileFailureClass::Environment);
        assert_eq!(unresolved.domain(), CompileFailureDomain::Linking);
        assert_eq!(
            unresolved
                .executable_link_failure()
                .expect("link failures retain request evidence")
                .reachable_foreign_symbols()
                .iter()
                .map(NativeSymbolName::bytes)
                .collect::<Vec<_>>(),
            [b"lace_private_environment_provider".as_slice()],
        );

        let sidecar_source = sandbox.path().join("provider.c");
        let sidecar_object = sandbox.path().join("provider.o");
        fs::write(
            &sidecar_source,
            "void lace_private_environment_provider(void) {}\n",
        )
        .expect("write private provider sidecar");
        let compilation = std::process::Command::new("cc")
            .arg("-std=c11")
            .arg("-c")
            .arg(&sidecar_source)
            .arg("-o")
            .arg(&sidecar_object)
            .output()
            .expect("run the host C compiler");
        assert!(
            compilation.status.success(),
            "the private provider sidecar should compile: {}",
            String::from_utf8_lossy(&compilation.stderr),
        );

        let linked = compile_source_files_with_component_catalog(
            [&reachable_source],
            CompileOptions::new(
                Target::Host,
                EnvironmentProfile::HostedNativeTest,
                EmitKind::Executable,
            )
            .with_output_path(&reachable_output)
            .with_artifact_native_input(NativeLinkInput::object_file(
                sidecar_object
                    .file_name()
                    .expect("the sidecar object has one file name"),
                sandbox.path(),
            )),
            &catalog,
        )
        .expect("an explicit provider object should satisfy the reachable private call");
        assert_eq!(
            linked
                .reachable_foreign_symbols()
                .iter()
                .map(NativeSymbolName::bytes)
                .collect::<Vec<_>>(),
            [b"lace_private_environment_provider".as_slice()],
        );
        let lir_dump = linked
            .lir_dump()
            .expect("executable emission retains generic LIR");
        assert!(
            lir_dump.contains("environment posix private implementation"),
            "LIR presentation should retain the private source-part provenance:\n{lir_dump}",
        );
        assert_eq!(
            std::process::Command::new(&reachable_output)
                .status()
                .expect("run linked private-provider fixture")
                .code(),
            Some(23),
        );
    }

    /// Substitutes one explicit private POSIX source without changing policy.
    fn private_posix_component_catalog() -> Vec<CompilerEnvironmentModuleSources> {
        compiler_environment_component_catalog()
            .iter()
            .copied()
            .map(|component| {
                if component.role() == EnvironmentModuleRole::POSIX {
                    component
                        .with_test_public_interface_source(PRIVATE_COMPONENT_PUBLIC_POSIX_SOURCE)
                        .with_test_private_implementation_source(
                            "<lace-posix-implementation-contract>",
                            PRIVATE_COMPONENT_POSIX_IMPLEMENTATION_SOURCE,
                        )
                } else {
                    component
                }
            })
            .collect()
    }

    #[test]
    fn only_valid_module_scope_demand_touches_a_malformed_component() {
        let catalog = compiler_environment_component_catalog()
            .iter()
            .copied()
            .map(|component| {
                if component.role() == EnvironmentModuleRole::C {
                    component.with_test_public_interface_source("\"")
                } else {
                    component
                }
            })
            .collect::<Vec<_>>();

        compile_hir_with_component_catalog("func main() -> Int32 { return 0 }\n", &catalog)
            .expect("an unimported malformed component must remain untouched");

        let unavailable = compile_hir_with_profile_and_component_catalog(
            "import C\nfunc main() -> Int32 { return 0 }\n",
            EnvironmentProfile::MinimalHostTest,
            &catalog,
        )
        .expect_err("an unavailable component must not be prepared before diagnosis");
        assert_eq!(unavailable.class(), CompileFailureClass::Source);
        assert_eq!(unavailable.domain(), CompileFailureDomain::SemanticAnalysis);
        assert_eq!(
            unavailable.diagnostics()[0].message(),
            "module `C` is unavailable in the selected environment",
        );

        for source in [
            "import C\nfunc main() -> Int32 { return 0 }\n",
            "<<dependencies>>\n\
             func main() -> Int32 { return 0 }\n\
             <<dependencies>>=\n\
             import C\n",
        ] {
            let failure = compile_hir_with_component_catalog(source, &catalog)
                .expect_err("valid module demand should activate malformed C");
            assert_eq!(failure.class(), CompileFailureClass::Internal);
            assert_eq!(failure.domain(), CompileFailureDomain::Lexing);
            let [diagnostic] = failure.diagnostics() else {
                panic!("the malformed component should retain one lex diagnostic");
            };
            assert_eq!(
                failure
                    .source_manager()
                    .source(diagnostic.primary().span().source_id())
                    .expect("component source should be retained")
                    .name(),
                "<lace-c>",
            );
        }

        let nested = compile_hir_with_component_catalog(
            "implement Unit { <<members>> }\n\
             <<members>>=\n\
             import C\n",
            &catalog,
        )
        .expect_err("a nested scrap import should fail placement without activating C");
        assert_eq!(nested.class(), CompileFailureClass::Source);
        assert_eq!(nested.domain(), CompileFailureDomain::SemanticAnalysis);
        assert_eq!(
            nested.diagnostics()[0].message(),
            "`import` declarations are only allowed at module scope",
        );

        let direct_nested =
            compile_hir_with_component_catalog("func nested() -> Unit { import C }\n", &catalog)
                .expect_err("invalid nested import syntax must not activate C");
        assert_eq!(direct_nested.class(), CompileFailureClass::Source);
        assert_eq!(direct_nested.domain(), CompileFailureDomain::Parsing);
        let [diagnostic] = direct_nested.diagnostics() else {
            panic!("the invalid nested import should retain one parse diagnostic");
        };
        assert_ne!(
            direct_nested
                .source_manager()
                .source(diagnostic.primary().span().source_id())
                .expect("the diagnosed primary source should be retained")
                .name(),
            "<lace-c>",
        );
    }

    #[test]
    fn dynamically_activated_failures_retain_exact_domains_and_primary_ownership() {
        for (role, source, written_import, expected_domain, expected_name) in [
            (
                EnvironmentModuleRole::C,
                "return 0\n",
                "C",
                CompileFailureDomain::Parsing,
                "<lace-c>",
            ),
            (
                EnvironmentModuleRole::POSIX,
                "target(posix_ssize) type SSize;\n\
                 kernel(int32_type) type Forged;\n",
                "POSIX",
                CompileFailureDomain::SemanticAnalysis,
                "<lace-posix>",
            ),
        ] {
            let catalog = compiler_environment_component_catalog()
                .iter()
                .copied()
                .map(|component| {
                    if component.role() == role {
                        let component = component.with_test_public_interface_source(source);
                        if role == EnvironmentModuleRole::POSIX {
                            // Replacing the public POSIX vocabulary makes the
                            // production private implementation incompatible
                            // by construction. Keep this failure contract
                            // focused on the deliberately malformed public
                            // part rather than accumulating dependent errors.
                            component.with_test_private_implementation_source(
                                "<empty-posix-implementation-failure-contract>",
                                "",
                            )
                        } else {
                            component
                        }
                    } else {
                        component
                    }
                })
                .collect::<Vec<_>>();
            let failure = compile_hir_with_component_catalog(
                &format!("import {written_import}\nfunc main() -> Int32 {{ return 0 }}\n"),
                &catalog,
            )
            .expect_err("the activated substituted component should fail");
            assert_eq!(failure.class(), CompileFailureClass::Internal);
            assert_eq!(failure.domain(), expected_domain);
            let [diagnostic] = failure.diagnostics() else {
                panic!("the substituted component should have one root diagnostic");
            };
            assert_eq!(
                failure
                    .source_manager()
                    .source(diagnostic.primary().span().source_id())
                    .expect("component source should be retained")
                    .name(),
                expected_name,
            );
        }

        let provider_source = "target(c_int) type Int;\n\
                               target(c_size) type Size;\n\
                               target(c_raw_pointer) type RawPtr;\n\
                               target(c_pointer) type Ptr<T>;\n\
                               target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Bool;\n\
                               precedence Imported {}\n\
                               infix operator ^^ : Imported\n";
        let catalog = compiler_environment_component_catalog()
            .iter()
            .copied()
            .map(|component| {
                if component.role() == EnvironmentModuleRole::C {
                    component.with_test_public_interface_source(provider_source)
                } else {
                    component
                }
            })
            .collect::<Vec<_>>();
        let failure = compile_hir_with_component_catalog(
            "import C\n\
             precedence Local {}\n\
             infix operator ^^ : Local\n",
            &catalog,
        )
        .expect_err("the primary duplicate should retain a source-owned diagnostic");
        assert_eq!(failure.class(), CompileFailureClass::Source);
        assert_eq!(failure.domain(), CompileFailureDomain::SemanticAnalysis);
        let duplicate = failure
            .diagnostics()
            .iter()
            .find(|diagnostic| diagnostic.message() == "duplicate infix operator metadata `^^`")
            .expect("the provider collision should retain its duplicate diagnostic");
        assert_ne!(
            failure
                .source_manager()
                .source(duplicate.primary().span().source_id())
                .expect("primary source should be retained")
                .name(),
            "<lace-c>",
        );
        assert!(duplicate.secondary_labels().iter().any(|label| {
            failure
                .source_manager()
                .source(label.span().source_id())
                .is_some_and(|source| source.name() == "<lace-c>")
        }));
    }

    /// Runs the complete public pipeline against private substituted components.
    fn compile_hir_with_component_catalog(
        source: &str,
        catalog: &[CompilerEnvironmentModuleSources],
    ) -> Result<CompileResult, CompileFailure> {
        compile_hir_with_profile_and_component_catalog(
            source,
            EnvironmentProfile::HostedNativeTest,
            catalog,
        )
    }

    /// Runs the complete pipeline under one profile and substituted catalog.
    fn compile_hir_with_profile_and_component_catalog(
        source: &str,
        profile: EnvironmentProfile,
        catalog: &[CompilerEnvironmentModuleSources],
    ) -> Result<CompileResult, CompileFailure> {
        let path = temporary_path("lace");
        fs::write(&path, source).expect("write component activation fixture");
        let result = compile_source_files_with_component_catalog(
            [&path],
            CompileOptions::new(Target::Host, profile, EmitKind::HIR),
            catalog,
        );
        fs::remove_file(path).expect("remove component activation fixture");
        result
    }

    /// Runs the validated compiler pipeline with deliberately substituted components.
    ///
    /// Tests retain the exact registered identities so they can distinguish
    /// compiler ownership from display-name coincidence after failure wrapping.
    fn compile_hir_with_compiler_sources(
        kernel_source: String,
        prelude_source: String,
        user_source: &str,
    ) -> (CompileFailure, RegisteredCompilerSources) {
        let core = component_for_role(
            compiler_environment_component_catalog(),
            EnvironmentModuleRole::Core,
        );
        compile_hir_with_environment_source(
            kernel_source,
            prelude_source,
            core.public_interface_source().to_owned(),
            user_source,
        )
    }

    /// Runs the validated pipeline with a substituted ordinary environment component.
    fn compile_hir_with_environment_source(
        kernel_source: String,
        prelude_source: String,
        environment_source: String,
        user_source: &str,
    ) -> (CompileFailure, RegisteredCompilerSources) {
        let path = temporary_path("lace");
        fs::write(&path, user_source).unwrap();

        let mut source_manager = SourceManager::new();
        let core = component_for_role(
            compiler_environment_component_catalog(),
            EnvironmentModuleRole::Core,
        );
        let mut compiler_sources = RegisteredCompilerSources {
            kernel: source_manager.add_source(EMBEDDED_KERNEL_SOURCE_NAME, kernel_source),
            prelude: source_manager.add_source(EMBEDDED_PRELUDE_SOURCE_NAME, prelude_source),
            environment: vec![RegisteredEnvironmentModuleSource {
                descriptor: core,
                public_interface_source_id: source_manager.add_source(
                    core.public_interface_virtual_source_name(),
                    environment_source,
                ),
                private_implementation_source_id: None,
            }],
        };
        let compile_attempt = compile_validated_source_files(
            vec![path.clone()],
            CompileOptions::new(
                Target::Host,
                EnvironmentProfile::HostedNativeTest,
                EmitKind::HIR,
            ),
            EnvironmentProfile::HostedNativeTest
                .resolve_for_target_description(&resolve_target(Target::Host))
                .expect("the hosted test environment should admit the host target"),
            &mut source_manager,
            &mut compiler_sources,
            compiler_environment_component_catalog(),
        );

        fs::remove_file(path).unwrap();

        let error = compile_attempt
            .expect_err("the substituted compiler environment should fail compilation");

        (
            CompileFailure::new(
                Target::Host,
                EnvironmentProfile::HostedNativeTest,
                source_manager,
                compiler_sources.all().collect(),
                error,
            ),
            compiler_sources,
        )
    }

    fn assert_compiler_semantic_failure(
        failure: &CompileFailure,
        expected_source_id: SourceID,
        expected_source_name: &str,
    ) {
        assert_eq!(failure.class(), CompileFailureClass::Internal);
        assert_eq!(failure.domain(), CompileFailureDomain::SemanticAnalysis);

        let CompileError::CheckSource { source_name, .. } = failure.error() else {
            panic!("a malformed compiler declaration should fail semantic checking");
        };
        assert_eq!(source_name, expected_source_name);

        let [diagnostic] = failure.diagnostics() else {
            panic!("the malformed compiler declaration should produce one focused diagnostic");
        };
        assert_eq!(diagnostic.primary().span().source_id(), expected_source_id);
        assert_eq!(
            failure
                .source_manager()
                .source(expected_source_id)
                .expect("the failure should retain its compiler-owned source")
                .name(),
            expected_source_name
        );
    }

    fn temporary_path(extension: &str) -> PathBuf {
        let unique = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();

        let file_name = if extension.contains('.') {
            format!("lace-driver-{}-{unique}-{extension}", std::process::id())
        } else {
            format!("lace-driver-{}-{unique}.{extension}", std::process::id())
        };

        std::env::temp_dir().join(file_name)
    }

    fn temporary_directory(label: &str) -> PathBuf {
        let unique = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();

        std::env::temp_dir().join(format!(
            "lace-driver-{}-{unique}-{label}",
            std::process::id()
        ))
    }

    fn workspace_path(relative_path: &str) -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../..")
            .join(relative_path)
    }

    fn span_for_text(source: &SourceFile, text: &str) -> Span {
        let start = source
            .text()
            .as_str()
            .find(text)
            .expect("test text should appear in source");
        let end = start + text.len();

        source
            .span(BytePosition::new(start), BytePosition::new(end))
            .unwrap()
    }

    fn parsed_function_name(module: &ModuleSyntax) -> &str {
        assert_eq!(module.declarations().len(), 1);

        let DeclarationSyntax::Function(function) = &module.declarations()[0] else {
            panic!("parsed module should contain one function declaration");
        };

        function.name().text()
    }

    fn write_file(path: &Path, text: &str) {
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).unwrap();
        }

        fs::write(path, text).unwrap();
    }

    fn lexed_token_texts(lexed_code_block: &LexedCodeBlock) -> Vec<&str> {
        lexed_code_block
            .tokens()
            .iter()
            .map(|token| lexed_code_block.lexeme_info(token.raw_token()).text())
            .collect()
    }

    fn lexed_token_kinds(lexed_code_block: &LexedCodeBlock) -> Vec<TokenKind> {
        lexed_code_block
            .tokens()
            .iter()
            .map(|token| {
                let info = lexed_code_block.lexeme_info(token.raw_token());
                let LexemeKind::Token(kind) = info.kind() else {
                    panic!("attached token should point to a raw token")
                };

                kind.clone()
            })
            .collect()
    }
}
