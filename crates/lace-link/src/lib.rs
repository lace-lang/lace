//! Typed construction and invocation of native compiler-driver link commands.
//!
//! Lace invokes a compiler driver rather than exposing its callers to an
//! unstructured list of target-linker flags. Native inputs retain their source
//! kind and order until this crate flattens them according to one explicit
//! driver dialect. Path-bearing inputs also retain both their written spelling
//! and resolution base, so any dependence on the process working directory is
//! explicit rather than inferred, and no filesystem canonicalization occurs.
//!
//! Before starting the driver, the crate checks every path-bearing input in
//! exact request order. Object and static-library inputs must be files, while a
//! library-search input must be a directory. Dynamic-library names deliberately
//! bypass this preflight because only the selected driver knows its effective
//! search policy. The check narrows an otherwise toolchain-specific missing-path
//! failure into portable evidence without pretending to eliminate filesystem
//! races: once the driver starts, its status and byte-exact output remain the
//! authoritative failure evidence.
//!
//! Every failure owns an immutable copy of the complete request that reached
//! this boundary. This crate supplies typed request, preflight, and process
//! evidence; the compiler's driver layer decides which inputs belong to a build
//! and attaches target, composition-layer, and reachable-symbol context.

use std::env;
use std::error::Error;
use std::ffi::{OsStr, OsString};
use std::fmt;
use std::fs;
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

impl CompilerDriverFlavor {
    /// Returns the stable kebab-case name used by diagnostic projections.
    pub const fn name(self) -> &'static str {
        match self {
            Self::GNUCompatible => "gnu-compatible",
        }
    }
}

/// A path spelling together with the directory that resolves it.
///
/// Resolution is purely lexical: an absolute spelling is used unchanged, and
/// a relative spelling is joined to `resolution_base`. Constructing or
/// resolving this value performs no existence check, symlink traversal, or
/// canonicalization, so unavailable prospective inputs remain representable.
/// Link orchestration later inspects the resolved path without changing any of
/// these retained spellings.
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

/// Stable category of one typed native input.
///
/// This is semantic request evidence rather than a compiler-driver argument
/// classification. In particular, one dynamic-library input expands to two GNU
/// compatible arguments while retaining a single sequence position here.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeLinkInputKind {
    /// A relocatable object file supplied by path.
    ObjectFile,
    /// A static-library archive supplied by path.
    StaticLibraryFile,
    /// A dynamic library selected by lookup name.
    DynamicLibraryName,
    /// A directory added to the library search sequence.
    LibrarySearchPath,
}

impl NativeLinkInputKind {
    /// Returns the stable kebab-case name used by diagnostic projections.
    pub const fn name(self) -> &'static str {
        match self {
            Self::ObjectFile => "object-file",
            Self::StaticLibraryFile => "static-library-file",
            Self::DynamicLibraryName => "dynamic-library-name",
            Self::LibrarySearchPath => "library-search-path",
        }
    }
}

impl fmt::Display for NativeLinkInputKind {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(self.name())
    }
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

    /// Returns the typed input category without flattening it to driver flags.
    pub const fn kind(&self) -> NativeLinkInputKind {
        match self {
            Self::ObjectFile(_) => NativeLinkInputKind::ObjectFile,
            Self::StaticLibraryFile(_) => NativeLinkInputKind::StaticLibraryFile,
            Self::DynamicLibraryName(_) => NativeLinkInputKind::DynamicLibraryName,
            Self::LibrarySearchPath(_) => NativeLinkInputKind::LibrarySearchPath,
        }
    }

    /// Returns the retained path evidence for a path-bearing input.
    ///
    /// Dynamic-library names return `None`: their lookup is owned by the
    /// compiler driver and cannot be reduced to one filesystem path here.
    pub const fn path(&self) -> Option<&NativeInputPath> {
        match self {
            Self::ObjectFile(path)
            | Self::StaticLibraryFile(path)
            | Self::LibrarySearchPath(path) => Some(path),
            Self::DynamicLibraryName(_) => None,
        }
    }

    fn is_object_file(&self) -> bool {
        matches!(self, Self::ObjectFile(_))
    }

    /// Returns the filesystem shape required before this input reaches a driver.
    fn required_path_kind(&self) -> Option<NativeInputPathKind> {
        match self {
            Self::ObjectFile(_) | Self::StaticLibraryFile(_) => Some(NativeInputPathKind::File),
            Self::LibrarySearchPath(_) => Some(NativeInputPathKind::Directory),
            Self::DynamicLibraryName(_) => None,
        }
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

/// Filesystem shape required or observed for a path-bearing native input.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeInputPathKind {
    /// A regular file, including a symlink whose target is a regular file.
    File,
    /// A directory, including a symlink whose target is a directory.
    Directory,
    /// Another filesystem object such as a socket or device.
    Other,
}

impl NativeInputPathKind {
    /// Returns the stable lowercase name used in diagnostic projections.
    pub const fn name(self) -> &'static str {
        match self {
            Self::File => "file",
            Self::Directory => "directory",
            Self::Other => "other",
        }
    }

    /// Classifies metadata after ordinary symlink-following path resolution.
    fn from_metadata(metadata: &fs::Metadata) -> Self {
        if metadata.is_file() {
            Self::File
        } else if metadata.is_dir() {
            Self::Directory
        } else {
            Self::Other
        }
    }
}

impl fmt::Display for NativeInputPathKind {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(self.name())
    }
}

/// Reason one path-bearing native input failed preflight.
#[derive(Debug)]
pub enum NativeInputPreflightFailureReason {
    /// Filesystem metadata for the lexically resolved path was unavailable.
    InspectFailed { source: io::Error },
    /// The path exists but does not have the shape required by its input kind.
    UnexpectedPathKind {
        expected: NativeInputPathKind,
        actual: NativeInputPathKind,
    },
}

impl NativeInputPreflightFailureReason {
    /// Returns the required path shape for a wrong-shape failure.
    pub const fn expected_path_kind(&self) -> Option<NativeInputPathKind> {
        match self {
            Self::UnexpectedPathKind { expected, .. } => Some(*expected),
            Self::InspectFailed { .. } => None,
        }
    }

    /// Returns the observed path shape for a wrong-shape failure.
    pub const fn actual_path_kind(&self) -> Option<NativeInputPathKind> {
        match self {
            Self::UnexpectedPathKind { actual, .. } => Some(*actual),
            Self::InspectFailed { .. } => None,
        }
    }

    /// Returns the operating-system error that prevented metadata inspection.
    pub fn inspection_error(&self) -> Option<&io::Error> {
        match self {
            Self::InspectFailed { source } => Some(source),
            Self::UnexpectedPathKind { .. } => None,
        }
    }
}

/// Portable evidence for one path-bearing native input rejected before spawn.
///
/// `input_index` is the zero-based position in the request's single ordered
/// typed-input sequence. The spelling, base, and resolved path are captured
/// before control returns to a caller; reporting therefore does not depend on a
/// temporary generated input still existing.
#[derive(Debug)]
pub struct NativeInputPreflightFailure {
    input_index: usize,
    input_kind: NativeLinkInputKind,
    path: NativeInputPath,
    resolved_path: PathBuf,
    reason: NativeInputPreflightFailureReason,
}

impl NativeInputPreflightFailure {
    /// Returns the zero-based position in the ordered native-input request.
    pub const fn input_index(&self) -> usize {
        self.input_index
    }

    /// Returns the semantic kind of the unavailable input.
    pub const fn input_kind(&self) -> NativeLinkInputKind {
        self.input_kind
    }

    /// Returns the path spelling exactly as supplied by the request source.
    pub fn spelling(&self) -> &Path {
        self.path.spelling()
    }

    /// Returns the retained directory used to resolve a relative spelling.
    pub fn resolution_base(&self) -> &Path {
        self.path.resolution_base()
    }

    /// Returns the lexically resolved path inspected during preflight.
    pub fn resolved_path(&self) -> &Path {
        &self.resolved_path
    }

    /// Returns why the resolved path did not satisfy its input contract.
    pub fn reason(&self) -> &NativeInputPreflightFailureReason {
        &self.reason
    }

    fn inspect_failed(
        input_index: usize,
        input: &NativeLinkInput,
        path: &NativeInputPath,
        resolved_path: PathBuf,
        source: io::Error,
    ) -> Self {
        Self {
            input_index,
            input_kind: input.kind(),
            path: path.clone(),
            resolved_path,
            reason: NativeInputPreflightFailureReason::InspectFailed { source },
        }
    }

    fn unexpected_path_kind(
        input_index: usize,
        input: &NativeLinkInput,
        path: &NativeInputPath,
        resolved_path: PathBuf,
        expected: NativeInputPathKind,
        actual: NativeInputPathKind,
    ) -> Self {
        Self {
            input_index,
            input_kind: input.kind(),
            path: path.clone(),
            resolved_path,
            reason: NativeInputPreflightFailureReason::UnexpectedPathKind { expected, actual },
        }
    }
}

impl fmt::Display for NativeInputPreflightFailure {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "native input {} (`{}`) at `{}` is unavailable",
            self.input_index,
            self.input_kind,
            self.resolved_path.display()
        )?;
        match &self.reason {
            NativeInputPreflightFailureReason::InspectFailed { source } => {
                write!(formatter, ": {source}")
            }
            NativeInputPreflightFailureReason::UnexpectedPathKind { expected, actual } => {
                write!(formatter, ": expected {expected}, found {actual}")
            }
        }
    }
}

impl Error for NativeInputPreflightFailure {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        self.reason.inspection_error().map(|error| error as _)
    }
}

/// Complete compiler-driver outcome after a process reported nonzero status.
///
/// Standard output and standard error remain separate byte sequences. No
/// decoding, whitespace normalization, or linker-specific parsing occurs at
/// this boundary.
#[derive(Debug)]
pub struct LinkerProcessFailure {
    status: ExitStatus,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
}

impl LinkerProcessFailure {
    /// Returns the exact process exit status.
    pub const fn status(&self) -> ExitStatus {
        self.status
    }

    /// Returns byte-exact compiler-driver standard output.
    pub fn stdout(&self) -> &[u8] {
        &self.stdout
    }

    /// Returns byte-exact compiler-driver standard error.
    pub fn stderr(&self) -> &[u8] {
        &self.stderr
    }
}

/// Typed reason an executable link request could not complete.
#[derive(Debug)]
pub enum LinkErrorKind {
    /// The request did not include any object files.
    NoObjectFiles,
    /// One path-bearing native input was unavailable before process spawn.
    NativeInputUnavailable {
        failure: NativeInputPreflightFailure,
    },
    /// The compiler-driver process could not be started.
    InvokeFailed { source: io::Error },
    /// The compiler driver ran and reported nonzero status.
    LinkerFailed { failure: LinkerProcessFailure },
}

/// Failed executable linking with the complete immutable attempted request.
///
/// Keeping the request separate from [`LinkErrorKind`] prevents individual
/// failure variants from retaining only the fields convenient to their local
/// implementation. Every client can inspect the same linker path, driver
/// flavor, output path, typed inputs, and flattened arguments regardless of
/// whether validation, spawn, or the compiler-driver process failed.
#[derive(Debug)]
pub struct LinkError {
    request: Box<LinkExecutableRequest>,
    kind: Box<LinkErrorKind>,
}

impl LinkError {
    /// Returns the complete link request as it reached process orchestration.
    pub fn request(&self) -> &LinkExecutableRequest {
        &self.request
    }

    /// Returns the typed reason linking stopped.
    pub fn kind(&self) -> &LinkErrorKind {
        &self.kind
    }

    /// Returns path preflight evidence when one input was unavailable.
    pub fn native_input_preflight_failure(&self) -> Option<&NativeInputPreflightFailure> {
        match self.kind.as_ref() {
            LinkErrorKind::NativeInputUnavailable { failure } => Some(failure),
            LinkErrorKind::NoObjectFiles
            | LinkErrorKind::InvokeFailed { .. }
            | LinkErrorKind::LinkerFailed { .. } => None,
        }
    }

    /// Returns the operating-system error that prevented process spawn.
    pub fn invocation_error(&self) -> Option<&io::Error> {
        match self.kind.as_ref() {
            LinkErrorKind::InvokeFailed { source } => Some(source),
            LinkErrorKind::NoObjectFiles
            | LinkErrorKind::NativeInputUnavailable { .. }
            | LinkErrorKind::LinkerFailed { .. } => None,
        }
    }

    /// Returns the complete nonzero compiler-driver process outcome.
    pub fn linker_process_failure(&self) -> Option<&LinkerProcessFailure> {
        match self.kind.as_ref() {
            LinkErrorKind::LinkerFailed { failure } => Some(failure),
            LinkErrorKind::NoObjectFiles
            | LinkErrorKind::NativeInputUnavailable { .. }
            | LinkErrorKind::InvokeFailed { .. } => None,
        }
    }

    fn new(request: &LinkExecutableRequest, kind: LinkErrorKind) -> Self {
        Self {
            request: Box::new(request.clone()),
            kind: Box::new(kind),
        }
    }
}

/// Invokes the configured compiler driver to produce an executable.
///
/// Structural validation and path preflight occur before spawn. After spawn no
/// filesystem result can replace the process outcome: a path removed between
/// preflight and driver access is reported through the driver's status and
/// captured output rather than being guessed from a second inspection.
pub fn link_executable(request: &LinkExecutableRequest) -> Result<(), LinkError> {
    if !request
        .native_inputs()
        .iter()
        .any(NativeLinkInput::is_object_file)
    {
        return Err(LinkError::new(request, LinkErrorKind::NoObjectFiles));
    }

    preflight_native_inputs(request).map_err(|failure| {
        LinkError::new(request, LinkErrorKind::NativeInputUnavailable { failure })
    })?;

    let mut command = Command::new(request.linker_path());
    command.args(request.flattened_input_arguments());
    command.arg(OsStr::new("-o")).arg(request.output_path());

    let output = command
        .output()
        .map_err(|source| LinkError::new(request, LinkErrorKind::InvokeFailed { source }))?;

    if output.status.success() {
        return Ok(());
    }

    Err(LinkError::new(
        request,
        LinkErrorKind::LinkerFailed {
            failure: LinkerProcessFailure {
                status: output.status,
                stdout: output.stdout,
                stderr: output.stderr,
            },
        },
    ))
}

/// Validates every path-bearing input in one deterministic sequence pass.
fn preflight_native_inputs(
    request: &LinkExecutableRequest,
) -> Result<(), NativeInputPreflightFailure> {
    for (input_index, input) in request.native_inputs().iter().enumerate() {
        let Some(expected) = input.required_path_kind() else {
            // Dynamic names are resolved by the compiler driver's complete
            // search policy and therefore have no honest local path to inspect.
            continue;
        };
        let path = input
            .path()
            .expect("every input with a required filesystem shape retains a path");
        let resolved_path = path.resolved_path();
        let metadata = fs::metadata(&resolved_path).map_err(|source| {
            NativeInputPreflightFailure::inspect_failed(
                input_index,
                input,
                path,
                resolved_path.clone(),
                source,
            )
        })?;
        let actual = NativeInputPathKind::from_metadata(&metadata);
        if actual != expected {
            return Err(NativeInputPreflightFailure::unexpected_path_kind(
                input_index,
                input,
                path,
                resolved_path,
                expected,
                actual,
            ));
        }
    }

    Ok(())
}

impl fmt::Display for LinkError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.kind.as_ref() {
            LinkErrorKind::NoObjectFiles => write!(
                formatter,
                "linker `{}` cannot produce {} without object files",
                self.request.linker_path().display(),
                self.request.output_path().display()
            ),
            LinkErrorKind::NativeInputUnavailable { failure } => failure.fmt(formatter),
            LinkErrorKind::InvokeFailed { source } => write!(
                formatter,
                "failed to invoke linker `{}`: {source}",
                self.request.linker_path().display()
            ),
            LinkErrorKind::LinkerFailed { failure } => {
                write!(
                    formatter,
                    "linker `{}` failed with {}",
                    self.request.linker_path().display(),
                    failure.status()
                )
            }
        }
    }
}

impl Error for LinkError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self.kind.as_ref() {
            LinkErrorKind::NativeInputUnavailable { failure } => Some(failure),
            LinkErrorKind::InvokeFailed { source } => Some(source),
            LinkErrorKind::NoObjectFiles | LinkErrorKind::LinkerFailed { .. } => None,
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

#[cfg(test)]
mod tests {
    use super::*;
    #[cfg(unix)]
    use std::os::unix::fs::PermissionsExt;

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
            request
                .native_inputs()
                .iter()
                .map(NativeLinkInput::kind)
                .collect::<Vec<_>>(),
            [
                NativeLinkInputKind::ObjectFile,
                NativeLinkInputKind::StaticLibraryFile,
                NativeLinkInputKind::DynamicLibraryName,
                NativeLinkInputKind::LibrarySearchPath,
            ]
        );
        assert_eq!(
            request.native_inputs()[0]
                .path()
                .expect("an object input retains its path")
                .spelling(),
            Path::new("-main.o")
        );
        assert!(request.native_inputs()[2].path().is_none());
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
        let expected_request = request.clone();
        let error = link_executable(&request)
            .expect_err("a request without an object file should fail before invocation");

        assert_eq!(error.request(), &expected_request);
        assert!(matches!(error.kind(), LinkErrorKind::NoObjectFiles));
        assert!(error.native_input_preflight_failure().is_none());
        assert!(error.invocation_error().is_none());
        assert!(error.linker_process_failure().is_none());
    }

    #[test]
    fn reports_missing_compiler_driver() {
        let sandbox = tempfile::tempdir().expect("missing-driver sandbox");
        let linker_path = sandbox.path().join("missing-linker");
        fs::write(sandbox.path().join("main.o"), []).expect("write valid preflight input");
        let request = LinkExecutableRequest::new("hello")
            .with_linker_path(&linker_path)
            .with_native_input(NativeLinkInput::object_file("main.o", sandbox.path()));
        let expected_request = request.clone();

        let error = link_executable(&request).expect_err("missing driver should fail");

        assert_eq!(error.request(), &expected_request);
        assert!(matches!(error.kind(), LinkErrorKind::InvokeFailed { .. }));
        assert_eq!(
            error
                .invocation_error()
                .expect("spawn error should remain available")
                .kind(),
            io::ErrorKind::NotFound
        );
        assert!(error.native_input_preflight_failure().is_none());
        assert!(error.linker_process_failure().is_none());
    }

    #[cfg(unix)]
    #[test]
    fn missing_path_evidence_prevents_process_spawn() {
        let sandbox = tempfile::tempdir().expect("missing-input sandbox");
        let driver_path = sandbox.path().join("fake-cc");
        let marker_path = driver_invocation_marker(&driver_path);
        write_executable_driver(&driver_path, "#!/bin/sh\nset -eu\n: > \"${0}.invoked\"\n");
        let request = LinkExecutableRequest::new(sandbox.path().join("program"))
            .with_linker_path(&driver_path)
            .with_native_input(NativeLinkInput::object_file(
                "missing/../main.o",
                sandbox.path(),
            ));
        let expected_request = request.clone();

        let error = link_executable(&request).expect_err("missing object should fail preflight");

        assert_eq!(error.request(), &expected_request);
        assert!(matches!(
            error.kind(),
            LinkErrorKind::NativeInputUnavailable { .. }
        ));
        let failure = error
            .native_input_preflight_failure()
            .expect("missing input should retain structured preflight evidence");
        assert_eq!(failure.input_index(), 0);
        assert_eq!(failure.input_kind(), NativeLinkInputKind::ObjectFile);
        assert_eq!(failure.spelling(), Path::new("missing/../main.o"));
        assert_eq!(failure.resolution_base(), sandbox.path());
        assert_eq!(
            failure.resolved_path(),
            sandbox.path().join("missing/../main.o")
        );
        assert_eq!(
            failure
                .reason()
                .inspection_error()
                .expect("missing metadata should retain the operating-system error")
                .kind(),
            io::ErrorKind::NotFound
        );
        assert!(!marker_path.exists(), "preflight must prevent driver spawn");
    }

    #[test]
    fn preflight_skips_dynamic_names_and_reports_the_first_missing_path_in_order() {
        let sandbox = tempfile::tempdir().expect("ordered preflight sandbox");
        fs::write(sandbox.path().join("main.o"), []).expect("write object input");
        let request = LinkExecutableRequest::new(sandbox.path().join("program"))
            .with_linker_path(sandbox.path().join("unused-driver"))
            .with_native_input(NativeLinkInput::object_file("main.o", sandbox.path()))
            .with_native_input(NativeLinkInput::dynamic_library_name(
                "not-a-filesystem-path",
            ))
            .with_native_input(NativeLinkInput::static_library_file(
                "first-missing.a",
                sandbox.path(),
            ))
            .with_native_input(NativeLinkInput::library_search_path(
                "second-missing",
                sandbox.path(),
            ));

        let error = link_executable(&request).expect_err("the first missing path should win");
        let failure = error
            .native_input_preflight_failure()
            .expect("path failure should remain typed");

        assert_eq!(failure.input_index(), 2);
        assert_eq!(failure.input_kind(), NativeLinkInputKind::StaticLibraryFile);
        assert_eq!(failure.spelling(), Path::new("first-missing.a"));
    }

    #[test]
    fn preflight_requires_files_for_file_inputs_and_directories_for_search_inputs() {
        let sandbox = tempfile::tempdir().expect("path-shape sandbox");
        fs::write(sandbox.path().join("main.o"), []).expect("write object input");
        fs::create_dir(sandbox.path().join("archive.a")).expect("create archive-shaped directory");
        fs::write(sandbox.path().join("not-a-directory"), []).expect("write search-shaped file");

        let archive_request = LinkExecutableRequest::new(sandbox.path().join("program"))
            .with_native_input(NativeLinkInput::object_file("main.o", sandbox.path()))
            .with_native_input(NativeLinkInput::static_library_file(
                "archive.a",
                sandbox.path(),
            ));
        let archive_error =
            link_executable(&archive_request).expect_err("an archive path must be a file");
        let archive_failure = archive_error
            .native_input_preflight_failure()
            .expect("wrong archive shape should be retained");
        assert_eq!(archive_failure.input_index(), 1);
        assert_eq!(
            archive_failure.reason().expected_path_kind(),
            Some(NativeInputPathKind::File)
        );
        assert_eq!(
            archive_failure.reason().actual_path_kind(),
            Some(NativeInputPathKind::Directory)
        );

        let search_request = LinkExecutableRequest::new(sandbox.path().join("program"))
            .with_native_input(NativeLinkInput::object_file("main.o", sandbox.path()))
            .with_native_input(NativeLinkInput::library_search_path(
                "not-a-directory",
                sandbox.path(),
            ));
        let search_error =
            link_executable(&search_request).expect_err("a search path must be a directory");
        let search_failure = search_error
            .native_input_preflight_failure()
            .expect("wrong search shape should be retained");
        assert_eq!(search_failure.input_index(), 1);
        assert_eq!(
            search_failure.input_kind(),
            NativeLinkInputKind::LibrarySearchPath
        );
        assert_eq!(
            search_failure.reason().expected_path_kind(),
            Some(NativeInputPathKind::Directory)
        );
        assert_eq!(
            search_failure.reason().actual_path_kind(),
            Some(NativeInputPathKind::File)
        );
    }

    #[cfg(unix)]
    #[test]
    fn dynamic_library_names_reach_the_driver_without_path_preflight() {
        let sandbox = tempfile::tempdir().expect("dynamic-name sandbox");
        let driver_path = sandbox.path().join("fake-cc");
        fs::write(sandbox.path().join("main.o"), []).expect("write object input");
        write_executable_driver(&driver_path, "#!/bin/sh\nexit 0\n");
        let request = LinkExecutableRequest::new(sandbox.path().join("program"))
            .with_linker_path(driver_path)
            .with_native_input(NativeLinkInput::object_file("main.o", sandbox.path()))
            .with_native_input(NativeLinkInput::dynamic_library_name(
                "name/that/is/not/a/path",
            ));

        link_executable(&request)
            .expect("a dynamic lookup name should be passed directly to the driver");
    }

    #[cfg(unix)]
    #[test]
    fn a_post_preflight_race_preserves_the_driver_status_and_both_streams() {
        let sandbox = tempfile::tempdir().expect("link race sandbox");
        let driver_path = sandbox.path().join("fake-cc");
        let object_path = sandbox.path().join("main.o");
        fs::write(&object_path, []).expect("write object input");
        write_executable_driver(
            &driver_path,
            "#!/bin/sh\nset -eu\nrm \"$1\"\nprintf 'driver stdout\\n'\nprintf 'driver stderr\\n' >&2\nexit 23\n",
        );
        let request = LinkExecutableRequest::new(sandbox.path().join("program"))
            .with_linker_path(driver_path)
            .with_native_input(NativeLinkInput::object_file("main.o", sandbox.path()));
        let expected_request = request.clone();

        let error = link_executable(&request).expect_err("fake driver should report failure");

        assert_eq!(error.request(), &expected_request);
        assert!(
            !object_path.exists(),
            "the driver should create the filesystem race"
        );
        assert!(error.native_input_preflight_failure().is_none());
        assert!(error.invocation_error().is_none());
        let failure = error
            .linker_process_failure()
            .expect("a started driver remains the authoritative failure source");
        assert_eq!(failure.status().code(), Some(23));
        assert_eq!(failure.stdout(), b"driver stdout\n");
        assert_eq!(failure.stderr(), b"driver stderr\n");
    }

    #[cfg(unix)]
    fn write_executable_driver(path: &Path, contents: &str) {
        fs::write(path, contents).expect("write fake compiler driver");
        let mut permissions = fs::metadata(path)
            .expect("read fake-driver metadata")
            .permissions();
        permissions.set_mode(0o755);
        fs::set_permissions(path, permissions).expect("make fake compiler driver executable");
    }

    #[cfg(unix)]
    fn driver_invocation_marker(driver_path: &Path) -> PathBuf {
        let mut marker = driver_path.as_os_str().to_os_string();
        marker.push(".invoked");
        PathBuf::from(marker)
    }
}
