//! Command parsing and compilation dispatch for the `lace` executable.
//!
//! Clap owns failures that occur while interpreting arguments. Once a compile
//! command has been parsed, this module translates its options into a driver
//! request, writes successful artifacts, and delegates every later failure to
//! the selected diagnostic renderer. That separation keeps command policy here
//! without flattening compiler diagnostics into presentation strings.

use std::ffi::OsString;
use std::fs;
use std::io::{self, Write};
use std::path::Path;
use std::path::PathBuf;
use std::process::ExitCode;

use clap::{Args, Parser, Subcommand, ValueEnum};
use lace_driver::{CompileFailureClass, CompileFailureDomain};

use crate::diagnostics::{report_compile_failure, report_unlocated_failure, DiagnosticFormat};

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

    /// Compiler stage or artifact to emit.
    #[arg(long, value_enum, required = true, value_name = "KIND")]
    emit: EmitKind,

    /// Write output to the given path.
    #[arg(short = 'o', long, value_name = "PATH")]
    output: Option<PathBuf>,

    /// Diagnostic output format.
    #[arg(long, value_enum, default_value = "human", value_name = "FORMAT")]
    diagnostic_format: DiagnosticFormat,
}

impl CompileCommand {
    fn execute(self) -> ExitCode {
        let CompileCommand {
            inputs,
            emit,
            output,
            diagnostic_format,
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

        let driver_options = match emit {
            EmitKind::Executable => match output.as_ref() {
                Some(output_path) => lace_driver::CompileOptions::new(emit.into())
                    .with_output_path(output_path.clone()),
                None => lace_driver::CompileOptions::new(emit.into()),
            },
            EmitKind::HIR | EmitKind::LIR | EmitKind::LLVMIR | EmitKind::Object => {
                lace_driver::CompileOptions::new(emit.into())
            }
        };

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
        let error = LaceCommand::try_parse_from(["lace", "compile", "input.lace"])
            .expect_err("compile command should require an explicit emit kind");

        assert_eq!(
            error.kind(),
            clap::error::ErrorKind::MissingRequiredArgument
        );
        assert!(error.to_string().contains("--emit <KIND>"));
    }

    #[test]
    fn compile_accepts_emit_and_defaults_to_human_diagnostics() {
        let command =
            LaceCommand::try_parse_from(["lace", "compile", "input.lace", "--emit", "hir"])
                .expect("compile command should parse");
        let LaceSubcommand::Compile(command) = command.command;

        assert_eq!(command.inputs, vec![PathBuf::from("input.lace")]);
        assert_eq!(command.emit, EmitKind::HIR);
        assert_eq!(command.output, None);
        assert_eq!(command.diagnostic_format, DiagnosticFormat::Human);
    }

    #[test]
    fn compile_accepts_output_emit_and_diagnostic_options() {
        let command = LaceCommand::try_parse_from([
            "lace",
            "compile",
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
    fn compile_accepts_multiple_source_file_inputs() {
        let command = LaceCommand::try_parse_from([
            "lace", "compile", "a.lace", "b.lace", "c.lace", "--emit", "hir",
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
}
