//! Command parsing and compilation dispatch for the `lace` executable.
//!
//! Clap owns failures that occur while interpreting arguments. Once a compile
//! command has been parsed, this module translates its options into a driver
//! request and checks that the explicit output does not alias a source input.
//! The driver can write an executable during dispatch, while the CLI writes
//! text and object output after dispatch. Every failure after argument parsing
//! goes through the selected diagnostic renderer.

mod file_identity;

use std::ffi::{OsStr, OsString};
use std::fs;
use std::io::{self, Write};
use std::path::Path;
use std::path::PathBuf;
use std::process::ExitCode;

use clap::{Args, Parser, Subcommand, ValueEnum};
use lace_driver::{CompileFailureClass, CompileFailureDomain};
use lace_target::Target;

use crate::diagnostics::{
    render_os_value, report_compile_failure, report_unlocated_failure, DiagnosticFormat,
};
use file_identity::FileIdentity;

/// Parses command-line arguments, dispatches the selected command, and returns
/// the process exit code for the Lace executable.
pub fn run<I, T>(arguments: I) -> ExitCode
where
    I: IntoIterator<Item = T>,
    T: Into<OsString>,
{
    let arguments = arguments.into_iter().map(Into::into).collect::<Vec<_>>();

    if arguments.len() == 1 {
        println!("{}", crate::version_line());
        return ExitCode::SUCCESS;
    }

    match LaceCommand::try_parse_from(arguments) {
        Ok(command) => command.execute(),
        Err(error) => {
            let exit_code = error.exit_code();

            if let Err(print_error) = error.print() {
                eprintln!("failed to write command-line diagnostic: {print_error}");
                return ExitCode::FAILURE;
            }

            exit_code_from_i32(exit_code)
        }
    }
}

fn exit_code_from_i32(exit_code: i32) -> ExitCode {
    let Ok(exit_code) = u8::try_from(exit_code) else {
        return ExitCode::FAILURE;
    };

    ExitCode::from(exit_code)
}

#[derive(Debug, Parser)]
#[command(
    name = "lace",
    version = crate::version(),
    about = "Command-line frontend for the Lace programming system.",
    arg_required_else_help = true
)]
struct LaceCommand {
    #[command(subcommand)]
    command: LaceSubcommand,
}

impl LaceCommand {
    fn execute(self) -> ExitCode {
        match self.command {
            LaceSubcommand::Compile(command) => command.execute(),
        }
    }
}

#[derive(Debug, Subcommand)]
enum LaceSubcommand {
    /// Compile one or more Lace source files.
    Compile(CompileCommand),
}

#[derive(Debug, Args)]
struct CompileCommand {
    /// Lace source file to compile.
    #[arg(value_name = "INPUT", num_args = 1..)]
    inputs: Vec<PathBuf>,

    /// Build environment whose facilities this compilation may use.
    #[arg(long, value_enum, required = true, value_name = "PROFILE")]
    environment_profile: EnvironmentProfileArgument,

    /// Compiler stage or artifact to emit.
    #[arg(long, value_enum, required = true, value_name = "KIND")]
    emit: EmitKind,

    /// Write output to the given path.
    #[arg(short = 'o', long, value_name = "PATH")]
    output: Option<PathBuf>,

    /// Diagnostic output format.
    #[arg(long, value_enum, default_value = "human", value_name = "FORMAT")]
    diagnostic_format: DiagnosticFormat,

    /// Add one ordered native input to an executable artifact.
    ///
    /// KIND is `object-file`, `static-library-file`, `dynamic-library`, or
    /// `library-search-path`. Repetition order is link order. Path-bearing
    /// values are resolved relative to the invocation directory.
    #[arg(long, action = clap::ArgAction::Append, value_name = "KIND=VALUE")]
    native_input: Vec<OsString>,
}

impl CompileCommand {
    fn execute(self) -> ExitCode {
        let CompileCommand {
            inputs,
            environment_profile,
            emit,
            output,
            diagnostic_format,
            native_input,
        } = self;
        if emit == EmitKind::Object && output.is_none() {
            report_unlocated_failure(
                diagnostic_format,
                CompileFailureClass::Invocation,
                CompileFailureDomain::Invocation,
                "--emit object requires -o <PATH>",
            );
            return ExitCode::FAILURE;
        }

        let native_input_resolution_base = if native_input.is_empty() {
            None
        } else {
            match std::env::current_dir() {
                Ok(path) => Some(path),
                Err(error) => {
                    report_unlocated_failure(
                        diagnostic_format,
                        CompileFailureClass::Environment,
                        CompileFailureDomain::Invocation,
                        format!(
                            "failed to capture the invocation directory for native inputs: {error}"
                        ),
                    );
                    return ExitCode::FAILURE;
                }
            }
        };
        let native_inputs = match parse_native_input_arguments(
            &native_input,
            native_input_resolution_base
                .as_deref()
                .unwrap_or(Path::new(".")),
        ) {
            Ok(inputs) => inputs,
            Err(message) => {
                report_unlocated_failure(
                    diagnostic_format,
                    CompileFailureClass::Invocation,
                    CompileFailureDomain::Invocation,
                    &message,
                );
                return ExitCode::FAILURE;
            }
        };

        // Target and environment answer independent build questions. The
        // prototype still has only the host target, while the required profile
        // argument prevents an executable emit from silently opting into host
        // startup and linker policy.
        let target = Target::Host;
        let environment_profile = environment_profile.into();
        let driver_options = match emit {
            EmitKind::Executable => match output.as_ref() {
                Some(output_path) => {
                    lace_driver::CompileOptions::new(target, environment_profile, emit.into())
                        .with_output_path(output_path.clone())
                }
                None => lace_driver::CompileOptions::new(target, environment_profile, emit.into()),
            },
            EmitKind::HIR | EmitKind::LIR | EmitKind::LLVMIR | EmitKind::Object => {
                lace_driver::CompileOptions::new(target, environment_profile, emit.into())
            }
        };
        let driver_options = native_inputs.into_iter().fold(
            driver_options,
            lace_driver::CompileOptions::with_artifact_native_input,
        );

        if let Err(rejection) = check_output_for_source_alias(output.as_deref(), &inputs) {
            rejection.report(diagnostic_format);
            return ExitCode::FAILURE;
        }

        match lace_driver::compile_source_files_with_options(inputs, driver_options) {
            Ok(result) => {
                match emit {
                    EmitKind::HIR | EmitKind::LIR | EmitKind::LLVMIR => {
                        let text_output = match emit {
                            EmitKind::HIR => result.hir_dump(),
                            EmitKind::LIR => result
                                .lir_dump()
                                .expect("LIR emit should produce lowered modules"),
                            EmitKind::LLVMIR => result
                                .llvm_ir()
                                .expect("LLVM IR emit should produce textual output")
                                .to_owned(),
                            EmitKind::Object | EmitKind::Executable => unreachable!(),
                        };

                        if let Err(error) = write_text_output(output.as_deref(), &text_output) {
                            report_output_error(diagnostic_format, output.as_deref(), error);
                            return ExitCode::FAILURE;
                        }
                    }
                    EmitKind::Object => {
                        let output_path = output
                            .as_deref()
                            .expect("object emit output path should be validated before compile");
                        let object = result.object().expect("object emit should produce bytes");

                        if let Err(error) = fs::write(output_path, object) {
                            report_output_error(diagnostic_format, Some(output_path), error);
                            return ExitCode::FAILURE;
                        }
                    }
                    EmitKind::Executable => {
                        debug_assert!(result.executable_path().is_some());
                    }
                }

                ExitCode::SUCCESS
            }
            Err(failure) => {
                report_compile_failure(diagnostic_format, &failure);
                ExitCode::FAILURE
            }
        }
    }
}

/// An explicit output aliases a source or the available evidence cannot
/// establish distinctness. Paths retain the spellings from the invocation.
enum OutputPathRejection<'path> {
    SourceAlias {
        input: &'path Path,
        output: &'path Path,
    },
    IdentityLookup {
        path: &'path Path,
        error: io::Error,
    },
    IdentityComparison {
        input: &'path Path,
        output: &'path Path,
        reason: &'static str,
    },
}

/// Checks an explicit output against the sources in argument order. A known
/// alias takes priority over inconclusive identity evidence on another input.
fn check_output_for_source_alias<'path>(
    output: Option<&'path Path>,
    inputs: &'path [PathBuf],
) -> Result<(), OutputPathRejection<'path>> {
    // Standard output and a destination that has yet to be created have no
    // existing file to compare against the explicit source paths.
    let Some(output) = output else {
        return Ok(());
    };
    let output_identity =
        FileIdentity::read(output).map_err(|error| OutputPathRejection::IdentityLookup {
            path: output,
            error,
        })?;
    let Some(output_identity) = output_identity else {
        return Ok(());
    };

    // Keep the first failure to establish distinctness while checking later
    // inputs for a definite alias. Missing sources reach the source loader if
    // the comparison finds neither an alias nor an identity failure.
    let mut first_identity_failure = None;
    for input in inputs {
        let comparison = match FileIdentity::read(input) {
            Ok(Some(identity)) => output_identity.is_same_file(&identity).map_err(|reason| {
                OutputPathRejection::IdentityComparison {
                    input,
                    output,
                    reason,
                }
            }),
            Ok(None) => continue,
            Err(error) => Err(OutputPathRejection::IdentityLookup { path: input, error }),
        };
        match comparison {
            Ok(true) => {
                return Err(OutputPathRejection::SourceAlias { input, output });
            }
            Ok(false) => {}
            Err(failure) => {
                first_identity_failure.get_or_insert(failure);
            }
        }
    }

    first_identity_failure.map_or(Ok(()), Err)
}

impl OutputPathRejection<'_> {
    /// Reports the reason the CLI cannot proceed with the requested output.
    fn report(self, format: DiagnosticFormat) {
        let (class, message) = match self {
            Self::SourceAlias { input, output } => {
                let input = render_os_value(input.as_os_str());
                let output = render_os_value(output.as_os_str());
                (
                    CompileFailureClass::Invocation,
                    format!("output {output} refers to the same file as source input {input}"),
                )
            }
            Self::IdentityLookup { path, error } => {
                let path = render_os_value(path.as_os_str());
                (
                    CompileFailureClass::Environment,
                    format!("failed to determine file identity for {path} ({error})"),
                )
            }
            Self::IdentityComparison {
                input,
                output,
                reason,
            } => {
                let input = render_os_value(input.as_os_str());
                let output = render_os_value(output.as_os_str());
                (
                    CompileFailureClass::Environment,
                    format!("could not establish whether output {output} and source input {input} refer to distinct files ({reason})"),
                )
            }
        };
        report_unlocated_failure(format, class, CompileFailureDomain::Invocation, message);
    }
}

/// Translates repeated `--native-input KIND=VALUE` arguments without regrouping them.
///
/// The ASCII tag is interpreted as CLI vocabulary while the payload remains an
/// exact [`OsString`]. Keeping this translation separate makes kind validation
/// and the single path-resolution base testable without mutating the process
/// working directory.
fn parse_native_input_arguments(
    arguments: &[OsString],
    resolution_base: &Path,
) -> Result<Vec<lace_driver::NativeLinkInput>, String> {
    arguments
        .iter()
        .map(|argument| {
            let (kind, value) = split_native_input_argument(argument)?;
            if value.is_empty() {
                return Err(format!("native input `{kind}` requires a non-empty VALUE"));
            }

            match kind {
                "object-file" => Ok(lace_driver::NativeLinkInput::object_file(
                    PathBuf::from(&value),
                    resolution_base,
                )),
                "static-library-file" => Ok(lace_driver::NativeLinkInput::static_library_file(
                    PathBuf::from(&value),
                    resolution_base,
                )),
                "dynamic-library" => Ok(lace_driver::NativeLinkInput::dynamic_library_name(value)),
                "library-search-path" => Ok(lace_driver::NativeLinkInput::library_search_path(
                    PathBuf::from(&value),
                    resolution_base,
                )),
                _ => Err(format!(
                    "unknown native input kind `{kind}`; expected `object-file`, \
                     `static-library-file`, `dynamic-library`, or `library-search-path`"
                )),
            }
        })
        .collect()
}

/// Splits one tagged native input while preserving the raw operating-system payload.
fn split_native_input_argument(argument: &OsStr) -> Result<(&str, OsString), String> {
    let encoded = argument.as_encoded_bytes();
    let Some(separator) = encoded.iter().position(|byte| *byte == b'=') else {
        return Err("native input must use `KIND=VALUE`".to_owned());
    };
    let kind = std::str::from_utf8(&encoded[..separator]).map_err(|_| {
        "native input KIND must be valid ASCII before `=`: expected `object-file`, \
         `static-library-file`, `dynamic-library`, or `library-search-path`"
            .to_owned()
    })?;
    if !kind.is_ascii() {
        return Err(
            "native input KIND must be valid ASCII before `=`: expected `object-file`, \
             `static-library-file`, `dynamic-library`, or `library-search-path`"
                .to_owned(),
        );
    }
    let value_bytes = &encoded[separator + 1..];
    // SAFETY: both slices come from this exact `OsStr` on this target, and an
    // ASCII `=` byte is a valid boundary in Rust's self-synchronizing platform
    // encoding. Reconstructing only the suffix therefore preserves the payload
    // without mixing encodings or cutting through an encoded code point.
    let value = unsafe { OsStr::from_encoded_bytes_unchecked(value_bytes) }.to_os_string();

    Ok((kind, value))
}

fn write_text_output(output_path: Option<&Path>, text: &str) -> io::Result<()> {
    match output_path {
        Some(path) => fs::write(path, text),
        None => io::stdout().lock().write_all(text.as_bytes()),
    }
}

fn report_output_error(format: DiagnosticFormat, output_path: Option<&Path>, error: io::Error) {
    let message = match output_path {
        Some(path) => format!("failed to write {}: {error}", path.display()),
        None => format!("failed to write standard output: {error}"),
    };

    report_unlocated_failure(
        format,
        CompileFailureClass::Environment,
        CompileFailureDomain::ArtifactIO,
        message,
    );
}

/// One environment profile accepted at the command-line boundary.
///
/// Clap vocabulary stays private to the CLI while the exhaustive conversion
/// below preserves the driver-owned environment identity without introducing
/// a default or deriving it from the requested artifact kind.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq, ValueEnum)]
enum EnvironmentProfileArgument {
    /// Host-targeted compilation without an executable-link provider.
    #[value(name = "minimal-host-test")]
    MinimalHostTest,
    /// Host-targeted compilation with the audited executable-link provider.
    #[value(name = "hosted-native-test")]
    HostedNativeTest,
}

impl From<EnvironmentProfileArgument> for lace_driver::EnvironmentProfile {
    fn from(profile: EnvironmentProfileArgument) -> Self {
        match profile {
            EnvironmentProfileArgument::MinimalHostTest => Self::MinimalHostTest,
            EnvironmentProfileArgument::HostedNativeTest => Self::HostedNativeTest,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, ValueEnum)]
#[allow(
    clippy::upper_case_acronyms,
    reason = "HIR, LIR, and LLVM are established compiler acronyms."
)]
enum EmitKind {
    #[value(name = "hir")]
    HIR,
    #[value(name = "lir")]
    LIR,
    #[value(name = "llvm-ir")]
    LLVMIR,
    #[value(name = "object")]
    Object,
    #[value(name = "executable")]
    Executable,
}

impl From<EmitKind> for lace_driver::EmitKind {
    fn from(emit: EmitKind) -> Self {
        match emit {
            EmitKind::HIR => lace_driver::EmitKind::HIR,
            EmitKind::LIR => lace_driver::EmitKind::LIR,
            EmitKind::LLVMIR => lace_driver::EmitKind::LLVMIR,
            EmitKind::Object => lace_driver::EmitKind::Object,
            EmitKind::Executable => lace_driver::EmitKind::Executable,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compile_requires_emit_option() {
        let error = LaceCommand::try_parse_from([
            "lace",
            "compile",
            "input.lace",
            "--environment-profile",
            "minimal-host-test",
        ])
        .expect_err("compile command should require an explicit emit kind");

        assert_eq!(
            error.kind(),
            clap::error::ErrorKind::MissingRequiredArgument
        );
        assert!(error.to_string().contains("--emit <KIND>"));
    }

    #[test]
    fn compile_accepts_emit_and_defaults_to_human_diagnostics() {
        let command = LaceCommand::try_parse_from([
            "lace",
            "compile",
            "input.lace",
            "--environment-profile",
            "minimal-host-test",
            "--emit",
            "hir",
        ])
        .expect("compile command should parse");
        let LaceSubcommand::Compile(command) = command.command;

        assert_eq!(command.inputs, vec![PathBuf::from("input.lace")]);
        assert_eq!(
            command.environment_profile,
            EnvironmentProfileArgument::MinimalHostTest
        );
        assert_eq!(command.emit, EmitKind::HIR);
        assert_eq!(command.output, None);
        assert_eq!(command.diagnostic_format, DiagnosticFormat::Human);
        assert!(command.native_input.is_empty());
    }

    #[test]
    fn compile_accepts_output_emit_and_diagnostic_options() {
        let command = LaceCommand::try_parse_from([
            "lace",
            "compile",
            "--environment-profile",
            "minimal-host-test",
            "examples/hello",
            "--emit",
            "llvm-ir",
            "-o",
            "hello.ll",
            "--diagnostic-format",
            "json",
        ])
        .expect("compile command should parse");
        let LaceSubcommand::Compile(command) = command.command;

        assert_eq!(command.inputs, vec![PathBuf::from("examples/hello")]);
        assert_eq!(command.emit, EmitKind::LLVMIR);
        assert_eq!(command.output, Some(PathBuf::from("hello.ll")));
        assert_eq!(command.diagnostic_format, DiagnosticFormat::JSON);
    }

    #[test]
    fn compile_preserves_repeated_native_input_order_and_one_path_base() {
        let command = LaceCommand::try_parse_from([
            "lace",
            "compile",
            "--environment-profile",
            "hosted-native-test",
            "input.lace",
            "--emit",
            "executable",
            "-o",
            "program",
            "--native-input",
            "object-file=first.o",
            "--native-input",
            "dynamic-library=runtime",
            "--native-input",
            "library-search-path=-sdk",
            "--native-input",
            "static-library-file=last.a",
        ])
        .expect("ordered native input pairs should parse");
        let LaceSubcommand::Compile(command) = command.command;

        assert_eq!(
            command.native_input,
            [
                "object-file=first.o",
                "dynamic-library=runtime",
                "library-search-path=-sdk",
                "static-library-file=last.a",
            ]
            .map(OsString::from)
        );
        assert_eq!(
            parse_native_input_arguments(&command.native_input, Path::new("/invocation"))
                .expect("known input kinds should translate"),
            [
                lace_driver::NativeLinkInput::object_file("first.o", "/invocation"),
                lace_driver::NativeLinkInput::dynamic_library_name("runtime"),
                lace_driver::NativeLinkInput::library_search_path("-sdk", "/invocation"),
                lace_driver::NativeLinkInput::static_library_file("last.a", "/invocation"),
            ]
        );
    }

    #[test]
    fn native_input_translation_rejects_unknown_empty_and_incomplete_pairs() {
        let unknown = parse_native_input_arguments(
            &[OsString::from("framework=AppKit")],
            Path::new("/invocation"),
        )
        .expect_err("unmodeled target-specific kinds should remain outside this option");
        assert_eq!(
            unknown,
            "unknown native input kind `framework`; expected `object-file`, \
             `static-library-file`, `dynamic-library`, or `library-search-path`"
        );

        let empty = parse_native_input_arguments(
            &[OsString::from("object-file=")],
            Path::new("/invocation"),
        )
        .expect_err("an empty path should not become the resolution base itself");
        assert_eq!(
            empty,
            "native input `object-file` requires a non-empty VALUE"
        );

        let incomplete = parse_native_input_arguments(
            &[OsString::from("object-file")],
            Path::new("/invocation"),
        )
        .expect_err("a kind without its delimiter and value should not translate");
        assert_eq!(incomplete, "native input must use `KIND=VALUE`");
    }

    #[test]
    fn incomplete_native_input_does_not_consume_the_following_option() {
        let command = LaceCommand::try_parse_from([
            "lace",
            "compile",
            "--environment-profile",
            "hosted-native-test",
            "input.lace",
            "--emit",
            "executable",
            "-o",
            "program",
            "--native-input",
            "object-file",
            "--diagnostic-format",
            "json",
        ])
        .expect("the following option should remain an independent option");
        let LaceSubcommand::Compile(command) = command.command;

        assert_eq!(command.native_input, [OsString::from("object-file")]);
        assert_eq!(command.diagnostic_format, DiagnosticFormat::JSON);
        assert_eq!(
            parse_native_input_arguments(&command.native_input, Path::new("/invocation"))
                .expect_err("the incomplete value should fail during typed translation"),
            "native input must use `KIND=VALUE`"
        );
    }

    #[cfg(unix)]
    #[test]
    fn native_input_translation_preserves_non_utf8_payload_bytes() {
        use std::os::unix::ffi::{OsStrExt, OsStringExt};

        let mut encoded = b"object-file=raw-".to_vec();
        encoded.extend([0xff, b'.', b'o']);
        let input = OsString::from_vec(encoded);
        let native_inputs = parse_native_input_arguments(&[input], Path::new("/invocation"))
            .expect("a raw OS path payload should not require Unicode");
        let [lace_driver::NativeLinkInput::ObjectFile(path)] = native_inputs.as_slice() else {
            panic!("the tagged value should remain an object-file input");
        };

        assert_eq!(path.spelling().as_os_str().as_bytes(), b"raw-\xff.o");
        assert_eq!(path.resolution_base(), Path::new("/invocation"));
    }

    #[test]
    fn compile_accepts_multiple_source_file_inputs() {
        let command = LaceCommand::try_parse_from([
            "lace",
            "compile",
            "a.lace",
            "b.lace",
            "c.lace",
            "--environment-profile",
            "minimal-host-test",
            "--emit",
            "hir",
        ])
        .expect("compile command should parse multiple inputs");
        let LaceSubcommand::Compile(command) = command.command;

        assert_eq!(
            command.inputs,
            vec![
                PathBuf::from("a.lace"),
                PathBuf::from("b.lace"),
                PathBuf::from("c.lace")
            ]
        );
    }

    #[test]
    fn environment_profile_arguments_map_exactly_to_driver_profiles() {
        assert_eq!(
            lace_driver::EnvironmentProfile::from(EnvironmentProfileArgument::MinimalHostTest),
            lace_driver::EnvironmentProfile::MinimalHostTest
        );
        assert_eq!(
            lace_driver::EnvironmentProfile::from(EnvironmentProfileArgument::HostedNativeTest),
            lace_driver::EnvironmentProfile::HostedNativeTest
        );
    }
}
