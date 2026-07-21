//! Typed construction and invocation of native compiler-driver link commands.
//!
//! Lace invokes a compiler driver rather than exposing its callers to an
//! unstructured list of target-linker flags. Native inputs retain their source
//! kind and order until this crate flattens them according to one explicit
//! driver dialect. Path-bearing inputs also retain both their written spelling
//! and resolution base, so any dependence on the process working directory is
//! explicit rather than inferred, and no filesystem canonicalization occurs.
//!
//! This crate owns command construction and process invocation only. The
//! compiler's driver layer decides which native inputs belong to a build;
//! later layers classify failures and attach target/provenance evidence.

use std::env;
use std::error::Error;
use std::ffi::{OsStr, OsString};
use std::fmt;
use std::io;
use std::path::{Component, Path, PathBuf};
use std::process::{Command, ExitStatus};

/// Returns the compiler-driver path selected for executable output.
///
/// `LACE_LINKER` overrides the default host C compiler driver. When the
/// variable is unset, Lace invokes `cc` and lets the host toolchain provide its
/// usual startup files and linker defaults. Selecting a path never infers or
/// changes the request's explicit [`CompilerDriverFlavor`].
pub fn default_linker_path() -> PathBuf {
    linker_path_from_environment(env::var_os("LACE_LINKER"))
}

fn linker_path_from_environment(linker_path: Option<OsString>) -> PathBuf {
    linker_path
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("cc"))
}

/// Compiler-driver command-line dialect used to flatten typed native inputs.
///
/// The flavor describes argument spelling, not the target ABI. Clang, GCC, and
/// compatible `cc` drivers all accept the initial GNU-compatible form.
// Repository terminology treats GNU as an all-capital initialism.
#[allow(clippy::upper_case_acronyms)]
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum CompilerDriverFlavor {
    /// GNU-compatible `-l name`, `-L path`, and `-o output` arguments.
    #[default]
    GNUCompatible,
}

/// A path spelling together with the directory that resolves it.
///
/// Resolution is purely lexical: an absolute spelling is used unchanged, and
/// a relative spelling is joined to `resolution_base`. No existence check,
/// symlink traversal, or canonicalization occurs, so unavailable prospective
/// inputs can still be represented and diagnosed later.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativeInputPath {
    spelling: PathBuf,
    resolution_base: PathBuf,
}

impl NativeInputPath {
    /// Records a path exactly as supplied and the base used to resolve it.
    pub fn new(spelling: impl Into<PathBuf>, resolution_base: impl Into<PathBuf>) -> Self {
        Self {
            spelling: spelling.into(),
            resolution_base: resolution_base.into(),
        }
    }

    /// Returns the retained path spelling before resolution.
    pub fn spelling(&self) -> &Path {
        &self.spelling
    }

    /// Returns the retained base for a relative spelling.
    pub fn resolution_base(&self) -> &Path {
        &self.resolution_base
    }

    /// Resolves the spelling without consulting the filesystem.
    pub fn resolved_path(&self) -> PathBuf {
        if self.spelling.is_absolute() {
            self.spelling.clone()
        } else {
            self.resolution_base.join(&self.spelling)
        }
    }
}

/// One native input in its exact compiler-driver sequence position.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NativeLinkInput {
    /// A relocatable object file supplied by path.
    ObjectFile(NativeInputPath),
    /// A static-library archive supplied by path rather than lookup name.
    StaticLibraryFile(NativeInputPath),
    /// A dynamic library selected by the compiler driver's lookup name.
    DynamicLibraryName(OsString),
    /// A directory added to the compiler driver's library search sequence.
    LibrarySearchPath(NativeInputPath),
}

impl NativeLinkInput {
    /// Creates an object-file input with explicit lexical path provenance.
    pub fn object_file(spelling: impl Into<PathBuf>, resolution_base: impl Into<PathBuf>) -> Self {
        Self::ObjectFile(NativeInputPath::new(spelling, resolution_base))
    }

    /// Creates a static-library file input with explicit path provenance.
    pub fn static_library_file(
        spelling: impl Into<PathBuf>,
        resolution_base: impl Into<PathBuf>,
    ) -> Self {
        Self::StaticLibraryFile(NativeInputPath::new(spelling, resolution_base))
    }

    /// Creates a dynamic-library lookup-name input.
    pub fn dynamic_library_name(name: impl Into<OsString>) -> Self {
        Self::DynamicLibraryName(name.into())
    }

    /// Creates a library-search path with explicit lexical provenance.
    pub fn library_search_path(
        spelling: impl Into<PathBuf>,
        resolution_base: impl Into<PathBuf>,
    ) -> Self {
        Self::LibrarySearchPath(NativeInputPath::new(spelling, resolution_base))
    }

    fn is_object_file(&self) -> bool {
        matches!(self, Self::ObjectFile(_))
    }
}

/// Compiler-driver request for one Lace executable artifact.
///
/// `native_inputs` remains the semantic source of truth, while
/// `flattened_input_arguments` retains the exact ordered driver arguments that
/// will be invoked. Keeping both lets callers and future diagnostics inspect
/// intent without reconstructing the command line.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LinkExecutableRequest {
    linker_path: PathBuf,
    compiler_driver_flavor: CompilerDriverFlavor,
    output_path: PathBuf,
    native_inputs: Vec<NativeLinkInput>,
    flattened_input_arguments: Vec<OsString>,
}

impl LinkExecutableRequest {
    /// Creates a GNU-compatible link request that writes to `output_path`.
    pub fn new(output_path: impl Into<PathBuf>) -> Self {
        Self {
            linker_path: default_linker_path(),
            compiler_driver_flavor: CompilerDriverFlavor::default(),
            output_path: output_path.into(),
            native_inputs: Vec::new(),
            flattened_input_arguments: Vec::new(),
        }
    }

    /// Uses an explicit compiler-driver executable without inferring its flavor.
    pub fn with_linker_path(mut self, linker_path: impl Into<PathBuf>) -> Self {
        self.linker_path = linker_path.into();
        self
    }

    /// Selects the compiler-driver dialect and re-flattens existing inputs.
    pub fn with_compiler_driver_flavor(
        mut self,
        compiler_driver_flavor: CompilerDriverFlavor,
    ) -> Self {
        self.compiler_driver_flavor = compiler_driver_flavor;
        self.rebuild_flattened_inputs();
        self
    }

    /// Appends one typed input without disturbing cross-kind sequence order.
    pub fn with_native_input(mut self, input: NativeLinkInput) -> Self {
        flatten_native_input(
            self.compiler_driver_flavor,
            &input,
            &mut self.flattened_input_arguments,
        );
        self.native_inputs.push(input);
        self
    }

    /// Adds one object path relative to `.` for the existing driver integration.
    ///
    /// New callers that have a meaningful source/build directory should use
    /// [`Self::with_native_input`] and supply that explicit resolution base.
    pub fn with_object_path(self, object_path: impl Into<PathBuf>) -> Self {
        self.with_native_input(NativeLinkInput::object_file(object_path, "."))
    }

    /// Returns the compiler-driver executable path.
    pub fn linker_path(&self) -> &Path {
        &self.linker_path
    }

    /// Returns the explicit argument dialect independently of driver path.
    pub fn compiler_driver_flavor(&self) -> CompilerDriverFlavor {
        self.compiler_driver_flavor
    }

    /// Returns the requested executable output path.
    pub fn output_path(&self) -> &Path {
        &self.output_path
    }

    /// Returns typed native inputs in exact driver sequence order.
    pub fn native_inputs(&self) -> &[NativeLinkInput] {
        &self.native_inputs
    }

    /// Returns flattened input arguments in exact invocation order.
    ///
    /// Output placement is deliberately absent: `-o` and the output path are
    /// appended after this slice by [`link_executable`].
    pub fn flattened_input_arguments(&self) -> &[OsString] {
        &self.flattened_input_arguments
    }

    fn rebuild_flattened_inputs(&mut self) {
        self.flattened_input_arguments.clear();
        for input in &self.native_inputs {
            flatten_native_input(
                self.compiler_driver_flavor,
                input,
                &mut self.flattened_input_arguments,
            );
        }
    }
}

/// Invokes the configured compiler driver to produce an executable.
pub fn link_executable(request: &LinkExecutableRequest) -> Result<(), LinkError> {
    if !request
        .native_inputs()
        .iter()
        .any(NativeLinkInput::is_object_file)
    {
        return Err(LinkError::NoObjectFiles {
            linker_path: request.linker_path.clone(),
            output_path: request.output_path.clone(),
        });
    }

    let mut command = Command::new(request.linker_path());
    command.args(request.flattened_input_arguments());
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
    /// The compiler-driver process could not be started.
    InvokeFailed {
        linker_path: PathBuf,
        source: io::Error,
    },
    /// The compiler driver ran and reported failure.
    LinkerFailed {
        linker_path: PathBuf,
        status: ExitStatus,
        stdout: Vec<u8>,
        stderr: Vec<u8>,
    },
}

impl LinkError {
    /// Returns the compiler-driver path involved in the failure.
    pub fn linker_path(&self) -> &Path {
        match self {
            LinkError::NoObjectFiles { linker_path, .. }
            | LinkError::InvokeFailed { linker_path, .. }
            | LinkError::LinkerFailed { linker_path, .. } => linker_path,
        }
    }

    /// Returns the driver exit status when the process ran.
    pub fn status(&self) -> Option<ExitStatus> {
        match self {
            LinkError::LinkerFailed { status, .. } => Some(*status),
            LinkError::NoObjectFiles { .. } | LinkError::InvokeFailed { .. } => None,
        }
    }

    /// Returns captured compiler-driver standard output.
    pub fn stdout(&self) -> &[u8] {
        match self {
            LinkError::LinkerFailed { stdout, .. } => stdout,
            LinkError::NoObjectFiles { .. } | LinkError::InvokeFailed { .. } => &[],
        }
    }

    /// Returns captured compiler-driver standard error.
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

fn flatten_native_input(
    flavor: CompilerDriverFlavor,
    input: &NativeLinkInput,
    arguments: &mut Vec<OsString>,
) {
    match flavor {
        CompilerDriverFlavor::GNUCompatible => match input {
            NativeLinkInput::ObjectFile(path) | NativeLinkInput::StaticLibraryFile(path) => {
                arguments.push(protect_driver_operand(path.resolved_path()).into_os_string());
            }
            NativeLinkInput::DynamicLibraryName(name) => {
                arguments.push(OsString::from("-l"));
                arguments.push(name.clone());
            }
            NativeLinkInput::LibrarySearchPath(path) => {
                arguments.push(OsString::from("-L"));
                arguments.push(protect_driver_operand(path.resolved_path()).into_os_string());
            }
        },
    }
}

/// Gives every relative file operand an explicit path prefix.
///
/// Besides preventing `-build/main.o` from becoming an option, this prevents a
/// spelling such as `@response` from activating compiler-driver response-file
/// handling. Parent components remain intact; this is not canonicalization.
fn protect_driver_operand(path: PathBuf) -> PathBuf {
    if path.is_absolute() {
        return path;
    }

    let mut protected = PathBuf::from(".");
    for component in path.components() {
        if component != Component::CurDir {
            protected.push(component.as_os_str());
        }
    }
    protected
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

    #[test]
    fn request_retains_typed_inputs_flavor_and_exact_flattened_order() {
        let request = LinkExecutableRequest::new("hello")
            .with_linker_path("custom-cc")
            .with_compiler_driver_flavor(CompilerDriverFlavor::GNUCompatible)
            .with_native_input(NativeLinkInput::object_file("-main.o", "/build"))
            .with_native_input(NativeLinkInput::static_library_file("support.a", "/vendor"))
            .with_native_input(NativeLinkInput::dynamic_library_name("runtime"))
            .with_native_input(NativeLinkInput::library_search_path("-libs", "/sdk"));

        assert_eq!(request.output_path(), Path::new("hello"));
        assert_eq!(request.linker_path(), Path::new("custom-cc"));
        assert_eq!(
            request.compiler_driver_flavor(),
            CompilerDriverFlavor::GNUCompatible
        );
        assert_eq!(
            request.native_inputs(),
            &[
                NativeLinkInput::object_file("-main.o", "/build"),
                NativeLinkInput::static_library_file("support.a", "/vendor"),
                NativeLinkInput::dynamic_library_name("runtime"),
                NativeLinkInput::library_search_path("-libs", "/sdk"),
            ]
        );
        assert_eq!(
            request.flattened_input_arguments(),
            &[
                OsString::from("/build/-main.o"),
                OsString::from("/vendor/support.a"),
                OsString::from("-l"),
                OsString::from("runtime"),
                OsString::from("-L"),
                OsString::from("/sdk/-libs"),
            ]
        );
    }

    #[test]
    fn path_resolution_retains_spelling_and_base_without_canonicalization() {
        let path = NativeInputPath::new("missing/../-input.o", "/prospective/build");
        let absolute = NativeInputPath::new("/already/absolute.o", "/retained/not-applied");

        assert_eq!(path.spelling(), Path::new("missing/../-input.o"));
        assert_eq!(path.resolution_base(), Path::new("/prospective/build"));
        assert_eq!(
            path.resolved_path(),
            PathBuf::from("/prospective/build/missing/../-input.o")
        );
        assert_eq!(
            absolute.resolution_base(),
            Path::new("/retained/not-applied")
        );
        assert_eq!(
            absolute.resolved_path(),
            PathBuf::from("/already/absolute.o")
        );
    }

    #[test]
    fn every_relative_driver_operand_keeps_an_explicit_path_prefix() {
        let bare = NativeInputPath::new("-main.o", "");
        let nested = NativeInputPath::new("main.o", "-build");
        let ordinary = NativeInputPath::new("main.o", "");
        let response = NativeInputPath::new("@response", "");

        assert_eq!(
            protect_driver_operand(bare.resolved_path()),
            PathBuf::from("./-main.o")
        );
        assert_eq!(
            protect_driver_operand(nested.resolved_path()),
            PathBuf::from("./-build/main.o")
        );
        assert_eq!(
            protect_driver_operand(ordinary.resolved_path()),
            PathBuf::from("./main.o")
        );
        assert_eq!(
            protect_driver_operand(response.resolved_path()),
            PathBuf::from("./@response")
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
        let request = LinkExecutableRequest::new("hello")
            .with_native_input(NativeLinkInput::static_library_file("support.a", "."));
        let error = link_executable(&request)
            .expect_err("a request without an object file should fail before invocation");

        assert_eq!(error.linker_path(), default_linker_path());
        assert!(error.status().is_none());
        assert!(error.stdout().is_empty());
        assert!(error.stderr().is_empty());
        assert!(matches!(error, LinkError::NoObjectFiles { .. }));
    }

    #[test]
    fn reports_missing_compiler_driver() {
        let sandbox = tempfile::tempdir().expect("missing-driver sandbox");
        let linker_path = sandbox.path().join("missing-linker");
        let request = LinkExecutableRequest::new("hello")
            .with_linker_path(&linker_path)
            .with_native_input(NativeLinkInput::object_file("main.o", sandbox.path()));

        let error = link_executable(&request).expect_err("missing driver should fail");

        assert_eq!(error.linker_path(), linker_path);
        assert!(error.status().is_none());
        assert!(error.stdout().is_empty());
        assert!(error.stderr().is_empty());
        assert!(matches!(error, LinkError::InvokeFailed { .. }));
    }
}
