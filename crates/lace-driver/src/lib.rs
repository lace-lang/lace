use std::error::Error;
use std::fmt;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use lace_source::{BytePosition, DocumentID, SourceDocumentManager, SourceManager};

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

/// Loads a plain `.lace` file into source and document managers.
pub fn load_plain_source_file(
    path: impl AsRef<Path>,
) -> Result<LoadedPlainSource, LoadSourceError> {
    let path = path.as_ref();

    if path.extension().and_then(|extension| extension.to_str()) != Some("lace") {
        return Err(LoadSourceError::UnsupportedInput {
            path: path.to_path_buf(),
        });
    }

    let text = fs::read_to_string(path).map_err(|source| LoadSourceError::ReadFailed {
        path: path.to_path_buf(),
        source,
    })?;

    let mut source_manager = SourceManager::new();
    let source_id = source_manager.add_source(path.display().to_string(), text);
    let source_file = source_manager
        .source(source_id)
        .expect("source was just inserted");
    let whole_file_span = source_file
        .span(BytePosition::new(0), source_file.text().end_position())
        .expect("whole-file span should fit the inserted source");

    let mut document_manager = SourceDocumentManager::new();
    let document_id = document_manager.add_plain_code_document(whole_file_span);

    Ok(LoadedPlainSource {
        source_manager,
        document_manager,
        document_id,
    })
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

    fn temporary_path(extension: &str) -> PathBuf {
        let unique = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();

        std::env::temp_dir().join(format!(
            "lace-driver-{}-{unique}.{extension}",
            std::process::id()
        ))
    }
}
