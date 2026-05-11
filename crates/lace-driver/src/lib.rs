use std::error::Error;
use std::fmt;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use lace_source::{BytePosition, DocumentID, SourceDocumentManager, SourceManager};

/// Compiler output stage requested by `lace compile`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[allow(
    clippy::upper_case_acronyms,
    reason = "HIR, LIR, and LLVM are established compiler acronyms."
)]
pub enum EmitKind {
    /// Validate through semantic analysis without producing an artifact.
    Check,
    /// Emit a debug dump of the typed high-level representation.
    HIR,
    /// Emit a debug dump of the lowered intermediate representation.
    LIR,
    /// Emit textual LLVM IR.
    LLVMIR,
    /// Emit a native object file.
    Object,
    /// Emit a linked executable.
    Executable,
}

/// Source and document state accepted by the requested compile stage.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompileResult {
    source_manager: SourceManager,
    document_manager: SourceDocumentManager,
    document_ids: Vec<DocumentID>,
}

impl CompileResult {
    /// Returns the source manager that owns all loaded source text.
    pub fn source_manager(&self) -> &SourceManager {
        &self.source_manager
    }

    /// Returns the source document manager for all loaded inputs.
    pub fn document_manager(&self) -> &SourceDocumentManager {
        &self.document_manager
    }

    /// Returns the root documents loaded from the explicit source-file inputs.
    pub fn document_ids(&self) -> &[DocumentID] {
        &self.document_ids
    }
}

/// Source and document state loaded from a plain `.lace` file.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LoadedPlainSource {
    source_manager: SourceManager,
    document_manager: SourceDocumentManager,
    document_id: DocumentID,
}

impl LoadedPlainSource {
    /// Returns the source manager that owns the loaded source text.
    pub fn source_manager(&self) -> &SourceManager {
        &self.source_manager
    }

    /// Returns the source document manager that owns document and chunk state.
    pub fn document_manager(&self) -> &SourceDocumentManager {
        &self.document_manager
    }

    /// Returns the root document loaded from the input file.
    pub fn document_id(&self) -> DocumentID {
        self.document_id
    }
}

/// Error returned when an input source cannot be loaded.
#[derive(Debug)]
pub enum LoadSourceError {
    /// The input kind is not handled by this loader.
    UnsupportedInput { path: PathBuf },
    /// The input could not be read as UTF-8 text.
    ReadFailed { path: PathBuf, source: io::Error },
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
        }
    }
}

impl Error for LoadSourceError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            LoadSourceError::ReadFailed { source, .. } => Some(source),
            LoadSourceError::UnsupportedInput { .. } => None,
        }
    }
}

/// Error returned when the compile driver cannot complete the requested stage.
#[derive(Debug)]
pub enum CompileError {
    /// No source files were provided to the compile driver.
    NoInputs,
    /// The requested emit stage has not been implemented yet.
    UnsupportedEmit { emit: EmitKind },
    /// An input source file could not be loaded.
    LoadSource { source: LoadSourceError },
}

impl fmt::Display for CompileError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CompileError::NoInputs => write!(formatter, "no source files were provided"),
            CompileError::UnsupportedEmit { emit } => {
                write!(
                    formatter,
                    "emit kind `{}` is not implemented yet",
                    emit.name()
                )
            }
            CompileError::LoadSource { source } => write!(formatter, "{source}"),
        }
    }
}

impl Error for CompileError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            CompileError::LoadSource { source } => Some(source),
            CompileError::NoInputs | CompileError::UnsupportedEmit { .. } => None,
        }
    }
}

impl EmitKind {
    fn name(self) -> &'static str {
        match self {
            EmitKind::Check => "check",
            EmitKind::HIR => "hir",
            EmitKind::LIR => "lir",
            EmitKind::LLVMIR => "llvm-ir",
            EmitKind::Object => "object",
            EmitKind::Executable => "executable",
        }
    }
}

/// Loads a plain `.lace` file into source and document managers.
pub fn load_plain_source_file(
    path: impl AsRef<Path>,
) -> Result<LoadedPlainSource, LoadSourceError> {
    let mut source_manager = SourceManager::new();
    let mut document_manager = SourceDocumentManager::new();
    let document_id =
        load_plain_source_file_into(path.as_ref(), &mut source_manager, &mut document_manager)?;

    Ok(LoadedPlainSource {
        source_manager,
        document_manager,
        document_id,
    })
}

/// Compiles explicit source-file inputs through the requested compiler stage.
pub fn compile_source_files<I, P>(
    input_paths: I,
    emit: EmitKind,
) -> Result<CompileResult, CompileError>
where
    I: IntoIterator<Item = P>,
    P: AsRef<Path>,
{
    let input_paths = input_paths
        .into_iter()
        .map(|path| path.as_ref().to_path_buf())
        .collect::<Vec<_>>();

    if input_paths.is_empty() {
        return Err(CompileError::NoInputs);
    }

    if emit != EmitKind::Check {
        return Err(CompileError::UnsupportedEmit { emit });
    }

    let mut source_manager = SourceManager::new();
    let mut document_manager = SourceDocumentManager::new();
    let mut document_ids = Vec::with_capacity(input_paths.len());

    for path in input_paths {
        let document_id =
            load_plain_source_file_into(&path, &mut source_manager, &mut document_manager)
                .map_err(|source| CompileError::LoadSource { source })?;

        document_ids.push(document_id);
    }

    let compile_result = CompileResult {
        source_manager,
        document_manager,
        document_ids,
    };

    run_trivial_semantic_check(&compile_result);

    Ok(compile_result)
}

fn load_plain_source_file_into(
    path: &Path,
    source_manager: &mut SourceManager,
    document_manager: &mut SourceDocumentManager,
) -> Result<DocumentID, LoadSourceError> {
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

    let document_id = document_manager.add_plain_code_document(whole_file_span);

    Ok(document_id)
}

fn run_trivial_semantic_check(_compile_result: &CompileResult) {
    // This is the temporary semantic-analysis boundary recorded in the
    // Real semantic checks will replace this temporary placeholder.
}

#[cfg(test)]
mod tests {
    use super::*;
    use lace_source::{SourceDocumentKind, Span};
    use std::time::{SystemTime, UNIX_EPOCH};

    #[test]
    fn loads_plain_lace_file_as_one_source_document() {
        let path = temporary_path("lace");
        fs::write(&path, "return 0\n").unwrap();

        let loaded = load_plain_source_file(&path).unwrap();
        fs::remove_file(&path).unwrap();

        let document = loaded
            .document_manager()
            .document(loaded.document_id())
            .unwrap();
        let source = loaded
            .source_manager()
            .source(document.source_id())
            .unwrap();

        assert_eq!(source.name(), path.display().to_string());
        assert_eq!(source.text().as_str(), "return 0\n");

        let SourceDocumentKind::PlainCode { code_chunk_id } = document.kind();
        let code_chunk = loaded.document_manager().code_chunk(code_chunk_id).unwrap();
        let expected_span = Span::new(
            document.source_id(),
            BytePosition::new(0),
            source.text().end_position(),
        )
        .unwrap();

        assert_eq!(code_chunk.source_id(), document.source_id());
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
        }
    }

    #[test]
    fn compile_check_loads_multiple_plain_source_files() {
        let first_path = temporary_path("first.lace");
        let second_path = temporary_path("second.lace");
        fs::write(&first_path, "func first() -> Int32\n{\n    return 0\n}\n").unwrap();
        fs::write(&second_path, "func second() -> Int32\n{\n    return 0\n}\n").unwrap();

        let compiled = compile_source_files(
            vec![first_path.clone(), second_path.clone()],
            EmitKind::Check,
        )
        .unwrap();

        fs::remove_file(&first_path).unwrap();
        fs::remove_file(&second_path).unwrap();

        assert_eq!(compiled.document_ids().len(), 2);

        let first_document = compiled
            .document_manager()
            .document(compiled.document_ids()[0])
            .unwrap();
        let second_document = compiled
            .document_manager()
            .document(compiled.document_ids()[1])
            .unwrap();
        let first_source = compiled
            .source_manager()
            .source(first_document.source_id())
            .unwrap();
        let second_source = compiled
            .source_manager()
            .source(second_document.source_id())
            .unwrap();

        assert_eq!(first_source.name(), first_path.display().to_string());
        assert_eq!(second_source.name(), second_path.display().to_string());
        assert!(first_source.text().as_str().contains("func first"));
        assert!(second_source.text().as_str().contains("func second"));
    }

    #[test]
    fn compile_requires_at_least_one_source_file() {
        let error = compile_source_files(Vec::<PathBuf>::new(), EmitKind::Check).unwrap_err();

        assert!(matches!(error, CompileError::NoInputs));
    }

    #[test]
    fn compile_reports_unimplemented_emit_kind() {
        let path = temporary_path("lace");
        fs::write(&path, "return 0\n").unwrap();

        let error = compile_source_files(vec![path.clone()], EmitKind::HIR).unwrap_err();

        fs::remove_file(&path).unwrap();

        assert_eq!(error.to_string(), "emit kind `hir` is not implemented yet");
        assert!(matches!(
            error,
            CompileError::UnsupportedEmit {
                emit: EmitKind::HIR
            }
        ));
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
}
