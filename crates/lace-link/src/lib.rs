use std::env;
use std::error::Error;
use std::ffi::{OsStr, OsString};
use std::fmt;
use std::io;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus};

/// Returns the linker-driver path selected for executable output.
///
/// `LACE_LINKER` overrides the default host C compiler driver. When the
/// variable is unset, Lace invokes `cc` and lets the host toolchain provide its
/// usual startup files and linker defaults.
pub fn default_linker_path() -> PathBuf {
    linker_path_from_environment(env::var_os("LACE_LINKER"))
}

fn linker_path_from_environment(linker_path: Option<OsString>) -> PathBuf {
    linker_path
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("cc"))
}

/// Linker-driver request for one Lace executable artifact.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LinkExecutableRequest {
    linker_path: PathBuf,
    output_path: PathBuf,
    object_paths: Vec<PathBuf>,
}

impl LinkExecutableRequest {
    /// Creates a link request that writes the executable to `output_path`.
    pub fn new(output_path: impl Into<PathBuf>) -> Self {
        Self {
            linker_path: default_linker_path(),
            output_path: output_path.into(),
            object_paths: Vec::new(),
        }
    }

    /// Uses an explicit linker driver instead of the default selected by Lace.
    pub fn with_linker_path(mut self, linker_path: impl Into<PathBuf>) -> Self {
        self.linker_path = linker_path.into();
        self
    }

    /// Adds one object file path to the linker command line.
    pub fn with_object_path(mut self, object_path: impl Into<PathBuf>) -> Self {
        self.object_paths.push(object_path.into());
        self
    }

    /// Returns the linker-driver executable path.
    pub fn linker_path(&self) -> &Path {
        &self.linker_path
    }

    /// Returns the requested executable output path.
    pub fn output_path(&self) -> &Path {
        &self.output_path
    }

    /// Returns object file paths passed to the linker.
    pub fn object_paths(&self) -> &[PathBuf] {
        &self.object_paths
    }
}

/// Invokes the configured linker driver to produce an executable.
pub fn link_executable(request: &LinkExecutableRequest) -> Result<(), LinkError> {
    if request.object_paths().is_empty() {
        return Err(LinkError::NoObjectFiles {
            linker_path: request.linker_path.clone(),
            output_path: request.output_path.clone(),
        });
    }

    let mut command = Command::new(request.linker_path());

    for object_path in request.object_paths() {
        command.arg(object_path);
    }

    command.arg(OsStr::new("-o")).arg(request.output_path());

    let output = command.output().map_err(|source| LinkError::InvokeFailed {
        linker_path: request.linker_path.clone(),
        source,
    })?;

    if output.status.success() {
        return Ok(());
    }

    Err(LinkError::LinkerFailed {
        linker_path: request.linker_path.clone(),
        status: output.status,
        stdout: output.stdout,
        stderr: output.stderr,
    })
}

/// Error returned when executable linking cannot complete.
#[derive(Debug)]
pub enum LinkError {
    /// The request did not include any object files.
    NoObjectFiles {
        linker_path: PathBuf,
        output_path: PathBuf,
    },
    /// The linker driver process could not be started.
    InvokeFailed {
        linker_path: PathBuf,
        source: io::Error,
    },
    /// The linker driver ran and reported failure.
    LinkerFailed {
        linker_path: PathBuf,
        status: ExitStatus,
        stdout: Vec<u8>,
        stderr: Vec<u8>,
    },
}

impl LinkError {
    /// Returns the linker-driver path involved in the failure.
    pub fn linker_path(&self) -> &Path {
        match self {
            LinkError::NoObjectFiles { linker_path, .. }
            | LinkError::InvokeFailed { linker_path, .. }
            | LinkError::LinkerFailed { linker_path, .. } => linker_path,
        }
    }

    /// Returns the linker exit status when the linker process ran.
    pub fn status(&self) -> Option<ExitStatus> {
        match self {
            LinkError::LinkerFailed { status, .. } => Some(*status),
            LinkError::NoObjectFiles { .. } | LinkError::InvokeFailed { .. } => None,
        }
    }

    /// Returns captured linker standard output.
    pub fn stdout(&self) -> &[u8] {
        match self {
            LinkError::LinkerFailed { stdout, .. } => stdout,
            LinkError::NoObjectFiles { .. } | LinkError::InvokeFailed { .. } => &[],
        }
    }

    /// Returns captured linker standard error.
    pub fn stderr(&self) -> &[u8] {
        match self {
            LinkError::LinkerFailed { stderr, .. } => stderr,
            LinkError::NoObjectFiles { .. } | LinkError::InvokeFailed { .. } => &[],
        }
    }
}

impl fmt::Display for LinkError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LinkError::NoObjectFiles {
                linker_path,
                output_path,
            } => write!(
                formatter,
                "linker `{}` cannot produce {} without object files",
                linker_path.display(),
                output_path.display()
            ),
            LinkError::InvokeFailed {
                linker_path,
                source,
            } => write!(
                formatter,
                "failed to invoke linker `{}`: {source}",
                linker_path.display()
            ),
            LinkError::LinkerFailed {
                linker_path,
                status,
                stdout,
                stderr,
            } => {
                write!(
                    formatter,
                    "linker `{}` failed with {status}",
                    linker_path.display()
                )?;
                write_process_output(formatter, "stderr", stderr)?;
                write_process_output(formatter, "stdout", stdout)
            }
        }
    }
}

impl Error for LinkError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            LinkError::InvokeFailed { source, .. } => Some(source),
            LinkError::NoObjectFiles { .. } | LinkError::LinkerFailed { .. } => None,
        }
    }
}

fn write_process_output(
    formatter: &mut fmt::Formatter<'_>,
    label: &str,
    output: &[u8],
) -> fmt::Result {
    let text = String::from_utf8_lossy(output);
    let text = text.trim();

    if text.is_empty() {
        return Ok(());
    }

    write!(formatter, "; {label}: {text}")
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};

    #[test]
    fn request_records_output_linker_and_objects() {
        let request = LinkExecutableRequest::new("hello")
            .with_linker_path("custom-cc")
            .with_object_path("main.o")
            .with_object_path("support.o");

        assert_eq!(request.output_path(), Path::new("hello"));
        assert_eq!(request.linker_path(), Path::new("custom-cc"));
        assert_eq!(
            request.object_paths(),
            &[PathBuf::from("main.o"), PathBuf::from("support.o")]
        );
    }

    #[test]
    fn default_linker_uses_environment_override_when_present() {
        assert_eq!(
            linker_path_from_environment(Some(OsString::from("custom-cc"))),
            PathBuf::from("custom-cc")
        );
        assert_eq!(linker_path_from_environment(None), PathBuf::from("cc"));
    }

    #[test]
    fn rejects_requests_without_object_files() {
        let error = link_executable(&LinkExecutableRequest::new("hello"))
            .expect_err("empty object list should fail before invoking a linker");

        assert_eq!(error.linker_path(), default_linker_path());
        assert!(error.status().is_none());
        assert!(error.stdout().is_empty());
        assert!(error.stderr().is_empty());
        assert!(matches!(error, LinkError::NoObjectFiles { .. }));
    }

    #[test]
    fn reports_missing_linker_driver() {
        let linker_path = temporary_path("missing-linker");
        let request = LinkExecutableRequest::new("hello")
            .with_linker_path(&linker_path)
            .with_object_path("main.o");

        let error = link_executable(&request).expect_err("missing linker should fail");

        assert_eq!(error.linker_path(), linker_path);
        assert!(error.status().is_none());
        assert!(error.stdout().is_empty());
        assert!(error.stderr().is_empty());
        assert!(matches!(error, LinkError::InvokeFailed { .. }));
    }

    fn temporary_path(label: &str) -> PathBuf {
        let unique = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();

        std::env::temp_dir().join(format!("lace-link-{}-{unique}-{label}", std::process::id()))
    }
}
