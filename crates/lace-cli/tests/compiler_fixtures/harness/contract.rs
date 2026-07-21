//! Parsed and validated contracts for one compiler fixture scenario.
//!
//! Fixture comments form a deliberately small declarative language. Parsing
//! must reject ambiguous combinations before orchestration starts; otherwise a
//! typo can silently weaken the evidence supplied by an end-to-end test. This
//! module therefore owns directive grammar, source provenance, profile
//! authorization, and the explicit input/output/termination expectations for
//! every command.
//!
//! The published [`FixtureContract`] contains only validated states. A private
//! builder accepts the order-dependent stream directives and converts them into
//! explicit command-I/O variants once the whole source has been seen. The
//! parent harness consumes those contracts and maps them to operating-system
//! process requests; this module does not launch processes or inspect observed
//! output.

const HOSTED_NATIVE_PROFILE: &str = "hosted-native-test";

/// The validated, ordered contract declared by a fixture source file.
#[derive(Debug)]
pub(super) struct FixtureContract {
    profile: Option<FixtureProfile>,
    runs: Vec<RunContract>,
}

impl FixtureContract {
    /// Parses the fixture language and rejects every incomplete combination.
    pub(super) fn parse(source: &str) -> Result<Self, String> {
        let mut profile = None;
        let mut pending_runs = Vec::new();

        for (line_index, line) in source.lines().enumerate() {
            let line_number = line_index + 1;
            let comment = line.trim_start();

            if let Some(value) = comment.strip_prefix("// PROFILE:") {
                if profile.is_some() {
                    return Err(format!(
                        "line {line_number}: fixture declares more than one PROFILE"
                    ));
                }
                profile = Some(FixtureProfile::parse(line_number, value.trim())?);
            } else if let Some(value) = comment.strip_prefix("// RUN:") {
                pending_runs.push(RunContractBuilder::parse(line_number, value.trim())?);
            } else if let Some(value) = comment.strip_prefix("// STDIN:") {
                attach_stream(
                    &mut pending_runs,
                    line_number,
                    StreamKind::Input,
                    value.trim(),
                )?;
            } else if let Some(value) = comment.strip_prefix("// STDOUT:") {
                attach_stream(
                    &mut pending_runs,
                    line_number,
                    StreamKind::Output,
                    value.trim(),
                )?;
            } else if let Some(value) = comment.strip_prefix("// STDERR:") {
                attach_stream(
                    &mut pending_runs,
                    line_number,
                    StreamKind::Error,
                    value.trim(),
                )?;
            }
        }

        if pending_runs.is_empty() {
            return Err("fixture has no RUN directives".to_string());
        }

        let runs = pending_runs
            .into_iter()
            .map(RunContractBuilder::finish)
            .collect::<Result<Vec<_>, _>>()?;
        let contract = Self { profile, runs };
        contract.validate_profile()?;
        Ok(contract)
    }

    /// Returns commands in their source-declared execution order.
    pub(super) fn runs(&self) -> &[RunContract] {
        &self.runs
    }

    fn validate_profile(&self) -> Result<(), String> {
        let needs_hosted_native = self
            .runs
            .iter()
            .any(RunContract::requires_hosted_native_profile);

        if needs_hosted_native && self.profile != Some(FixtureProfile::HostedNativeTest) {
            return Err(format!(
                "fixture emits or invokes a native artifact but does not declare \
                 `// PROFILE: {HOSTED_NATIVE_PROFILE}`"
            ));
        }

        Ok(())
    }
}

/// One validated source-level process assertion before path substitution.
#[derive(Debug)]
pub(super) struct RunContract {
    origin: RunOrigin,
    command: CommandTemplate,
    expected_termination: ExpectedTermination,
    io: CommandIO,
}

impl RunContract {
    pub(super) fn origin(&self) -> &RunOrigin {
        &self.origin
    }

    pub(super) fn command(&self) -> &CommandTemplate {
        &self.command
    }

    pub(super) fn expected_termination(&self) -> ExpectedTermination {
        self.expected_termination
    }

    /// Returns the command's complete validated standard-stream contract.
    pub(super) fn command_io(&self) -> &CommandIO {
        &self.io
    }

    fn requires_hosted_native_profile(&self) -> bool {
        self.command.program == CommandWord::Substitution(Substitution::Artifact)
            || self
                .command
                .words()
                .any(|word| word.literal() == Some("--emit=executable"))
            || self
                .command
                .words()
                .zip(self.command.words().skip(1))
                .any(|(left, right)| {
                    left.literal() == Some("--emit") && right.literal() == Some("executable")
                })
    }
}

/// Stable source identity for one `RUN` directive.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct RunOrigin {
    source_line: usize,
    original: String,
}

impl RunOrigin {
    pub(super) fn source_line(&self) -> usize {
        self.source_line
    }

    pub(super) fn original(&self) -> &str {
        &self.original
    }
}

/// A command whose substitutions remain typed until orchestration.
#[derive(Debug, Eq, PartialEq)]
pub(super) struct CommandTemplate {
    program: CommandWord,
    arguments: Box<[CommandWord]>,
}

impl CommandTemplate {
    pub(super) fn program(&self) -> &CommandWord {
        &self.program
    }

    pub(super) fn arguments(&self) -> &[CommandWord] {
        &self.arguments
    }

    fn words(&self) -> impl Iterator<Item = &CommandWord> {
        std::iter::once(&self.program).chain(self.arguments.iter())
    }
}

/// One literal or repository-defined whole-argument substitution.
#[derive(Debug, Eq, PartialEq)]
pub(super) enum CommandWord {
    Literal(String),
    Substitution(Substitution),
}

impl CommandWord {
    fn literal(&self) -> Option<&str> {
        match self {
            Self::Literal(text) => Some(text),
            Self::Substitution(_) => None,
        }
    }
}

/// Typed substitutions accepted by the fixture contract language.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Substitution {
    LaceExecutable,
    FixtureSource,
    TemporaryDirectory,
    Artifact,
}

/// All standard-stream behavior for one command.
///
/// Keeping input and output in one value makes the process request a direct
/// interpretation of a validated contract instead of a collection of booleans
/// whose combinations need to be re-validated during execution.
// Repository terminology consistently spells the initialism as “I/O,” so the
// type retains both capital letters despite Rust's mixed-case acronym lint.
#[allow(clippy::upper_case_acronyms)]
#[derive(Debug, Eq, PartialEq)]
pub(super) struct CommandIO {
    input: StandardInput,
    output: OutputExpectation,
}

impl CommandIO {
    pub(super) fn input(&self) -> &StandardInput {
        &self.input
    }

    pub(super) fn output(&self) -> &OutputExpectation {
        &self.output
    }
}

/// The complete input supplied to a command, or deterministic immediate EOF.
#[derive(Debug, Eq, PartialEq)]
pub(super) enum StandardInput {
    EndOfFile,
    Exact(Vec<u8>),
}

impl StandardInput {
    pub(super) fn exact_bytes(&self) -> Option<&[u8]> {
        match self {
            Self::EndOfFile => None,
            Self::Exact(bytes) => Some(bytes),
        }
    }
}

/// The one authoritative interpretation of a command's output streams.
#[derive(Debug, Eq, PartialEq)]
pub(super) enum OutputExpectation {
    /// Capture output only as failure evidence.
    Unchecked { routing: OutputRouting },
    /// Apply structural FileCheck declarations to the routed output capture.
    FileCheck { routing: OutputRouting },
    /// Compare both separated streams byte for byte.
    Exact(ExactSeparatedOutput),
}

impl OutputExpectation {
    pub(super) fn routing(&self) -> OutputRouting {
        match self {
            Self::Unchecked { routing } | Self::FileCheck { routing } => *routing,
            Self::Exact(_) => OutputRouting::Separate,
        }
    }

    pub(super) fn exact_output(&self) -> Option<&ExactSeparatedOutput> {
        match self {
            Self::Exact(output) => Some(output),
            Self::Unchecked { .. } | Self::FileCheck { .. } => None,
        }
    }

    pub(super) fn uses_filecheck(&self) -> bool {
        matches!(self, Self::FileCheck { .. })
    }
}

/// Exhaustive byte contracts for independently captured output streams.
#[derive(Debug, Eq, PartialEq)]
pub(super) struct ExactSeparatedOutput {
    stdout: Vec<u8>,
    stderr: Vec<u8>,
}

impl ExactSeparatedOutput {
    #[cfg(test)]
    pub(super) fn new(stdout: Vec<u8>, stderr: Vec<u8>) -> Self {
        Self { stdout, stderr }
    }

    pub(super) fn stdout(&self) -> &[u8] {
        &self.stdout
    }

    pub(super) fn stderr(&self) -> &[u8] {
        &self.stderr
    }
}

/// Whether stderr remains independent or joins the stdout capture.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum OutputRouting {
    Separate,
    MergeStderrIntoStdout,
}

/// Exact outcome classes keep source rejection, runtime traps, and exits disjoint.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum ExpectedTermination {
    ExitCode(u8),
    SourceRejection,
    /// A generated program stopped through a host-observed trap mechanism.
    ///
    /// The exact signal is target-specific and therefore is not part of the
    /// Lace contract. Timeouts, normal nonzero exits, and harness failures are
    /// intentionally separate outcomes.
    RuntimeTrap,
}

/// Profiles make host dependencies explicit without silently skipping tests.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FixtureProfile {
    HostedNativeTest,
}

impl FixtureProfile {
    fn parse(line_number: usize, value: &str) -> Result<Self, String> {
        match value {
            HOSTED_NATIVE_PROFILE => Ok(Self::HostedNativeTest),
            "" => Err(format!("line {line_number}: PROFILE has no value")),
            _ => Err(format!(
                "line {line_number}: unsupported fixture profile `{value}`"
            )),
        }
    }
}

/// Accumulates order-dependent directives before publishing a valid run.
struct RunContractBuilder {
    source_line: usize,
    original: String,
    command: CommandTemplate,
    expected_termination: ExpectedTermination,
    base_output: OutputExpectation,
    standard_input: Option<Vec<u8>>,
    standard_output: Option<Vec<u8>>,
    standard_error: Option<Vec<u8>>,
}

impl RunContractBuilder {
    fn parse(source_line: usize, text: &str) -> Result<Self, String> {
        if text.is_empty() {
            return Err(format!("line {source_line}: RUN has no command"));
        }

        let (producer, uses_filecheck) = split_filecheck_suffix(source_line, text)?;
        let (producer, expected_termination) = parse_expectation(source_line, producer)?;
        let (producer, routing) = parse_output_routing(producer);
        let words = shell_words::split(producer)
            .map_err(|error| format!("line {source_line}: RUN arguments are malformed: {error}"))?;

        if words.is_empty() {
            return Err(format!("line {source_line}: RUN has no command"));
        }
        let command = parse_command(source_line, words)?;

        if expected_termination == ExpectedTermination::SourceRejection
            && command.program != CommandWord::Substitution(Substitution::LaceExecutable)
        {
            return Err(format!(
                "line {source_line}: `not` is reserved for expected Lace source rejection"
            ));
        }
        if expected_termination == ExpectedTermination::SourceRejection && !uses_filecheck {
            return Err(format!(
                "line {source_line}: expected source rejection must check its diagnostic"
            ));
        }
        if expected_termination == ExpectedTermination::RuntimeTrap
            && command.program != CommandWord::Substitution(Substitution::Artifact)
        {
            return Err(format!(
                "line {source_line}: `trap` is reserved for a generated `%{{artifact}}`"
            ));
        }

        let base_output = if uses_filecheck {
            OutputExpectation::FileCheck { routing }
        } else {
            OutputExpectation::Unchecked { routing }
        };
        Ok(Self {
            source_line,
            original: text.to_string(),
            command,
            expected_termination,
            base_output,
            standard_input: None,
            standard_output: None,
            standard_error: None,
        })
    }

    fn set_stream(
        &mut self,
        source_line: usize,
        kind: StreamKind,
        text: &str,
    ) -> Result<(), String> {
        if kind != StreamKind::Input && self.base_output.routing() != OutputRouting::Separate {
            return Err(format!(
                "line {source_line}: {} cannot inspect a RUN whose stderr is merged with stdout",
                kind.directive_name()
            ));
        }
        if kind != StreamKind::Input && self.base_output.uses_filecheck() {
            return Err(format!(
                "line {source_line}: {} cannot be combined with the RUN FileCheck suffix",
                kind.directive_name()
            ));
        }

        let bytes = parse_stream_text(source_line, kind, text)?;
        let slot = match kind {
            StreamKind::Input => &mut self.standard_input,
            StreamKind::Output => &mut self.standard_output,
            StreamKind::Error => &mut self.standard_error,
        };
        if slot.is_some() {
            return Err(format!(
                "line {source_line}: RUN has more than one {} directive",
                kind.directive_name()
            ));
        }
        *slot = Some(bytes);
        Ok(())
    }

    fn finish(self) -> Result<RunContract, String> {
        let output = match (self.standard_output, self.standard_error) {
            (None, None) => self.base_output,
            (Some(stdout), Some(stderr)) => {
                OutputExpectation::Exact(ExactSeparatedOutput { stdout, stderr })
            }
            (Some(_), None) => {
                return Err(format!(
                    "line {}: exact output contract also requires the missing STDERR directive",
                    self.source_line
                ));
            }
            (None, Some(_)) => {
                return Err(format!(
                    "line {}: exact output contract also requires the missing STDOUT directive",
                    self.source_line
                ));
            }
        };
        let input = self
            .standard_input
            .map_or(StandardInput::EndOfFile, StandardInput::Exact);

        Ok(RunContract {
            origin: RunOrigin {
                source_line: self.source_line,
                original: self.original,
            },
            command: self.command,
            expected_termination: self.expected_termination,
            io: CommandIO { input, output },
        })
    }
}

/// One stream directive accepted by the source grammar.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum StreamKind {
    Input,
    Output,
    Error,
}

impl StreamKind {
    fn directive_name(self) -> &'static str {
        match self {
            Self::Input => "STDIN",
            Self::Output => "STDOUT",
            Self::Error => "STDERR",
        }
    }
}

fn attach_stream(
    pending_runs: &mut [RunContractBuilder],
    source_line: usize,
    kind: StreamKind,
    text: &str,
) -> Result<(), String> {
    let run = pending_runs.last_mut().ok_or_else(|| {
        format!(
            "line {source_line}: {} must follow a RUN directive",
            kind.directive_name()
        )
    })?;
    run.set_stream(source_line, kind, text)
}

/// Decodes one exact stream value from a JSON string literal.
fn parse_stream_text(source_line: usize, kind: StreamKind, text: &str) -> Result<Vec<u8>, String> {
    if text.is_empty() {
        return Err(format!(
            "line {source_line}: {} requires a JSON string literal",
            kind.directive_name()
        ));
    }

    let value = serde_json::from_str::<String>(text).map_err(|error| {
        format!(
            "line {source_line}: {} is not a valid JSON string literal: {error}",
            kind.directive_name()
        )
    })?;
    Ok(value.into_bytes())
}

fn split_filecheck_suffix(source_line: usize, text: &str) -> Result<(&str, bool), String> {
    let pipe_count = text.bytes().filter(|byte| *byte == b'|').count();
    if pipe_count == 0 {
        return Ok((text.trim(), false));
    }
    if pipe_count > 1 {
        return Err(format!(
            "line {source_line}: RUN supports only one final FileCheck pipe"
        ));
    }

    let (producer, checker) = text
        .rsplit_once('|')
        .expect("one pipe was counted in RUN directive");
    let checker = checker.trim();
    if checker != "%{filecheck} %s" {
        return Err(format!(
            "line {source_line}: unsupported fixture checker `{checker}`; expected \
             `%{{filecheck}} %s`"
        ));
    }

    Ok((producer.trim(), true))
}

fn parse_expectation(
    source_line: usize,
    producer: &str,
) -> Result<(&str, ExpectedTermination), String> {
    if let Some(command) = producer.strip_prefix("not ") {
        if command.trim().is_empty() {
            return Err(format!("line {source_line}: `not` has no command"));
        }
        return Ok((command.trim(), ExpectedTermination::SourceRejection));
    }

    if let Some(expectation) = producer.strip_prefix("exit ") {
        let Some((status, command)) = expectation.split_once(" -- ") else {
            return Err(format!(
                "line {source_line}: exit expectation must be `exit N -- <command>`"
            ));
        };
        let status = status.parse::<u8>().map_err(|_| {
            format!("line {source_line}: exit status `{status}` is not between 0 and 255")
        })?;
        if command.trim().is_empty() {
            return Err(format!(
                "line {source_line}: exit expectation has no command"
            ));
        }
        return Ok((command.trim(), ExpectedTermination::ExitCode(status)));
    }

    if let Some(expectation) = producer.strip_prefix("trap ") {
        if expectation == "--" {
            return Err(format!(
                "line {source_line}: trap expectation has no command"
            ));
        }
        let Some(command) = expectation.strip_prefix("-- ") else {
            return Err(format!(
                "line {source_line}: trap expectation must be `trap -- <command>`"
            ));
        };
        if command.trim().is_empty() {
            return Err(format!(
                "line {source_line}: trap expectation has no command"
            ));
        }
        return Ok((command.trim(), ExpectedTermination::RuntimeTrap));
    }

    Ok((producer.trim(), ExpectedTermination::ExitCode(0)))
}

fn parse_output_routing(producer: &str) -> (&str, OutputRouting) {
    let Some(command) = producer.strip_suffix(" 2>&1") else {
        return (producer.trim(), OutputRouting::Separate);
    };

    (command.trim_end(), OutputRouting::MergeStderrIntoStdout)
}

fn parse_command(source_line: usize, words: Vec<String>) -> Result<CommandTemplate, String> {
    let mut words = words
        .into_iter()
        .map(|word| parse_command_word(source_line, word))
        .collect::<Result<Vec<_>, _>>()?;
    let arguments = words.split_off(1).into_boxed_slice();
    let program = words
        .pop()
        .expect("caller established that the command has at least one word");
    Ok(CommandTemplate { program, arguments })
}

fn parse_command_word(source_line: usize, word: String) -> Result<CommandWord, String> {
    let substitution = match word.as_str() {
        "%{lace}" => Some(Substitution::LaceExecutable),
        "%s" => Some(Substitution::FixtureSource),
        "%{tmp}" => Some(Substitution::TemporaryDirectory),
        "%{artifact}" => Some(Substitution::Artifact),
        _ => None,
    };
    if let Some(substitution) = substitution {
        return Ok(CommandWord::Substitution(substitution));
    }

    if word.starts_with("%{") && word.ends_with('}') {
        return Err(format!(
            "line {source_line}: unsupported substitution `{word}`"
        ));
    }
    if word.contains("%{") || word.contains("%s") {
        return Err(format!(
            "line {source_line}: substitutions must occupy a complete argument: `{word}`"
        ));
    }
    if word.chars().any(|character| "$`|;&<>".contains(character)) {
        return Err(format!(
            "line {source_line}: unsupported shell syntax in argument `{word}`"
        ));
    }

    Ok(CommandWord::Literal(word))
}

#[cfg(test)]
#[path = "contract/tests.rs"]
mod tests;
