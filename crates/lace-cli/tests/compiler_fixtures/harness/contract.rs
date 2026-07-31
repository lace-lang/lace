//! Parsed and validated contracts for one compiler fixture scenario.
//!
//! Fixture comments form a deliberately small declarative language. Parsing
//! must reject ambiguous combinations before orchestration starts; otherwise a
//! typo can silently weaken the evidence supplied by an end-to-end test. This
//! module therefore owns directive grammar, source provenance, profile, typed
//! target applicability, capability requirements, explicit linker selection,
//! and every command's input, output, and outcome expectations.
//!
//! The published [`FixtureContract`] contains only validated states. A private
//! builder accepts the order-dependent stream directives and converts them into
//! explicit command-I/O variants once the whole source has been seen. The
//! fixture-wide `PROFILE` becomes the driver's typed identity, and validation
//! requires every Lace compile RUN to consume it through the public CLI's
//! separated option and `%{profile}` value. No RUN may introduce a second
//! profile authority through literal command text.
//!
//! The parent harness consumes those contracts and maps them to operating-system
//! process requests; this module does not launch processes or inspect observed
//! output.

use lace_driver::EnvironmentProfile;

/// The validated, ordered contract declared by a fixture source file.
#[derive(Debug)]
pub(super) struct FixtureContract {
    profile: EnvironmentProfile,
    applicability: Option<FixtureApplicability>,
    requirements: Vec<FixtureRequirement>,
    linker_selection: Option<FixtureLinker>,
    runs: Vec<RunContract>,
}

impl FixtureContract {
    /// Parses the fixture language and rejects every incomplete combination.
    pub(super) fn parse(source: &str) -> Result<Self, String> {
        let mut profile = None;
        let mut applicability = None;
        let mut requirements = Vec::new();
        let mut linker_selection = None;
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
                profile = Some(parse_fixture_profile(line_number, value.trim())?);
            } else if let Some(value) = comment.strip_prefix("// APPLIES:") {
                if applicability.is_some() {
                    return Err(format!(
                        "line {line_number}: fixture declares more than one APPLIES"
                    ));
                }
                applicability = Some(FixtureApplicability::parse(line_number, value.trim())?);
            } else if let Some(value) = comment.strip_prefix("// REQUIRES:") {
                let requirement = FixtureRequirement::parse(line_number, value.trim())?;
                if requirements.contains(&requirement) {
                    return Err(format!(
                        "line {line_number}: fixture declares requirement `{}` more than once",
                        requirement.name()
                    ));
                }
                requirements.push(requirement);
            } else if let Some(value) = comment.strip_prefix("// LINKER:") {
                if linker_selection.is_some() {
                    return Err(format!(
                        "line {line_number}: fixture declares more than one LINKER"
                    ));
                }
                linker_selection = Some(FixtureLinker::parse(line_number, value.trim())?);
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
        let profile = profile.ok_or_else(|| {
            format!(
                "fixture does not declare a PROFILE; expected `// PROFILE: {}` or \
                 `// PROFILE: {}`",
                EnvironmentProfile::MinimalHostTest.name(),
                EnvironmentProfile::HostedNativeTest.name()
            )
        })?;

        let runs = pending_runs
            .into_iter()
            .map(RunContractBuilder::finish)
            .collect::<Result<Vec<_>, _>>()?;
        let contract = Self {
            profile,
            applicability,
            requirements,
            linker_selection,
            runs,
        };
        contract.validate_environment_profile_contract()?;
        contract.validate_requirements()?;
        Ok(contract)
    }

    /// Returns the compiler environment profile selected by this fixture.
    ///
    /// Every Lace compile command consumes this one identity through the typed
    /// `%{profile}` substitution, so an individual RUN cannot silently select
    /// a different environment.
    ///
    pub(super) fn profile(&self) -> EnvironmentProfile {
        self.profile
    }

    /// Returns the selected-target predicate that bounds this proof, if any.
    ///
    /// Applicability describes whether the fixture's claim has meaning for the
    /// selected target. It is deliberately separate from hard requirements:
    /// an applicable fixture still fails when a declared tool or resource is
    /// missing.
    pub(super) fn applicability(&self) -> Option<FixtureApplicability> {
        self.applicability
    }

    /// Returns hard capabilities this fixture requires from its execution host.
    ///
    /// Requirements are retained in declaration order. The orchestration layer
    /// must fail an unavailable requirement; it must never silently skip the
    /// fixture and thereby discard its proof obligation.
    pub(super) fn requirements(&self) -> &[FixtureRequirement] {
        &self.requirements
    }

    /// Returns the fixture's explicit linker override, when one was declared.
    pub(super) fn linker_selection(&self) -> Option<FixtureLinker> {
        self.linker_selection
    }

    /// Returns whether any command consumes the repository-owned C sidecar.
    pub(super) fn uses_c_sidecar(&self) -> bool {
        self.uses_substitution(Substitution::CSource)
    }

    /// Returns commands in their source-declared execution order.
    pub(super) fn runs(&self) -> &[RunContract] {
        &self.runs
    }

    /// Checks profile propagation and native-executable capability as one contract.
    ///
    fn validate_environment_profile_contract(&self) -> Result<(), String> {
        for run in &self.runs {
            run.validate_environment_profile_selection()?;
        }

        let needs_hosted_native = self
            .runs
            .iter()
            .any(RunContract::requires_hosted_native_profile);

        if needs_hosted_native && self.profile != EnvironmentProfile::HostedNativeTest {
            return Err(format!(
                "fixture emits or invokes a native artifact but does not declare \
                 `// PROFILE: {}`",
                EnvironmentProfile::HostedNativeTest.name()
            ));
        }

        Ok(())
    }

    /// Checks cross-directive capability contracts after every command is known.
    fn validate_requirements(&self) -> Result<(), String> {
        if let Some(applicability) = self.applicability {
            self.require(
                FixtureRequirement::Target(FixtureTarget::Host),
                &format!("APPLIES `{}`", applicability.name()),
            )?;
        }

        if let Some(linker) = self.linker_selection {
            self.require(
                FixtureRequirement::Target(FixtureTarget::Host),
                &format!("LINKER `{}`", linker.name()),
            )?;
            if linker == FixtureLinker::HostCCompiler {
                self.require(
                    FixtureRequirement::Tool(FixtureTool::CCompiler),
                    &format!("LINKER `{}`", linker.name()),
                )?;
            }
            if !self
                .runs
                .iter()
                .any(RunContract::requests_lace_executable_link)
            {
                return Err(format!(
                    "LINKER `{}` requires a Lace executable-link RUN",
                    linker.name()
                ));
            }
        }

        for substitution in [
            Substitution::CCompiler,
            Substitution::CSource,
            Substitution::AuxiliaryObject,
            Substitution::AuxiliaryObjectInput,
            Substitution::MissingAuxiliaryObjectInput,
        ] {
            if !self.uses_substitution(substitution) {
                continue;
            }
            self.require(
                FixtureRequirement::Target(FixtureTarget::Host),
                &format!("substitution `{}`", substitution.spelling()),
            )?;
            if matches!(
                substitution,
                Substitution::CCompiler | Substitution::CSource
            ) {
                self.require(
                    FixtureRequirement::Tool(FixtureTool::CCompiler),
                    &format!("substitution `{}`", substitution.spelling()),
                )?;
            }
        }

        Ok(())
    }

    fn require(&self, requirement: FixtureRequirement, owner: &str) -> Result<(), String> {
        if self.requirements.contains(&requirement) {
            return Ok(());
        }
        Err(format!(
            "{owner} requires `// REQUIRES: {}`",
            requirement.name()
        ))
    }

    fn uses_substitution(&self, substitution: Substitution) -> bool {
        self.runs.iter().any(|run| {
            run.command
                .words()
                .any(|word| word.substitution() == Some(substitution))
        })
    }
}

/// One principled predicate that determines whether a proof applies.
///
/// Each predicate names a capability published by the selected target model;
/// the fixture harness never re-implements platform-name or ABI heuristics.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum FixtureApplicability {
    /// The selected host target publishes an audited POSIX ABI.
    TargetHasPosixAbi,
}

impl FixtureApplicability {
    fn parse(line_number: usize, value: &str) -> Result<Self, String> {
        match value {
            "target-has-posix-abi" => Ok(Self::TargetHasPosixAbi),
            "" => Err(format!("line {line_number}: APPLIES has no value")),
            _ => Err(format!(
                "line {line_number}: unsupported fixture applicability `{value}`"
            )),
        }
    }

    pub(super) const fn name(self) -> &'static str {
        match self {
            Self::TargetHasPosixAbi => "target-has-posix-abi",
        }
    }
}

/// One hard capability named by a fixture contract.
///
/// Requirements describe whether a proof can be executed; they do not describe
/// expected output and are never interpreted as permission to skip a fixture.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum FixtureRequirement {
    /// The artifact and every auxiliary native input use one selected target.
    Target(FixtureTarget),
    /// A host tool must be available for an explicit fixture command.
    Tool(FixtureTool),
}

impl FixtureRequirement {
    fn parse(line_number: usize, value: &str) -> Result<Self, String> {
        match value {
            "target=host" => Ok(Self::Target(FixtureTarget::Host)),
            "tool=c-compiler" => Ok(Self::Tool(FixtureTool::CCompiler)),
            "" => Err(format!("line {line_number}: REQUIRES has no value")),
            _ => Err(format!(
                "line {line_number}: unsupported fixture requirement `{value}`"
            )),
        }
    }

    const fn name(self) -> &'static str {
        match self {
            Self::Target(FixtureTarget::Host) => "target=host",
            Self::Tool(FixtureTool::CCompiler) => "tool=c-compiler",
        }
    }
}

/// Target capability currently understood by executable fixtures.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum FixtureTarget {
    /// The same host target selected by the prototype compiler invocation.
    Host,
}

/// External tool capability currently understood by executable fixtures.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum FixtureTool {
    /// A C compiler that can produce an object for [`FixtureTarget::Host`].
    CCompiler,
}

/// Explicit compiler-driver selection for Lace executable-link commands.
///
/// Absence leaves the command's ordinary environment unchanged. Both explicit
/// choices are fixture mechanisms: `Unavailable` requests a deterministic
/// missing-tool path rather than claiming that a real host capability exists.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum FixtureLinker {
    /// Use the same configured host C compiler that builds the sidecar object.
    HostCCompiler,
    /// Select the sandbox's deliberately nonexistent linker path.
    Unavailable,
}

impl FixtureLinker {
    fn parse(line_number: usize, value: &str) -> Result<Self, String> {
        match value {
            "host-c-compiler" => Ok(Self::HostCCompiler),
            "unavailable" => Ok(Self::Unavailable),
            "" => Err(format!("line {line_number}: LINKER has no value")),
            _ => Err(format!(
                "line {line_number}: unsupported fixture linker `{value}`"
            )),
        }
    }

    const fn name(self) -> &'static str {
        match self {
            Self::HostCCompiler => "host-c-compiler",
            Self::Unavailable => "unavailable",
        }
    }
}

/// One validated source-level process assertion before path substitution.
#[derive(Debug)]
pub(super) struct RunContract {
    origin: RunOrigin,
    command: CommandTemplate,
    expected_outcome: ExpectedOutcome,
    io: CommandIO,
}

impl RunContract {
    pub(super) fn origin(&self) -> &RunOrigin {
        &self.origin
    }

    pub(super) fn command(&self) -> &CommandTemplate {
        &self.command
    }

    /// Returns the semantic outcome this command must produce.
    pub(super) fn expected_outcome(&self) -> ExpectedOutcome {
        self.expected_outcome
    }

    /// Returns the command's complete validated standard-stream contract.
    pub(super) fn command_io(&self) -> &CommandIO {
        &self.io
    }

    /// Returns the physical stream consumed by FileCheck, when requested.
    pub(super) fn filecheck_input(&self) -> Option<FileCheckInput> {
        self.io.output().filecheck_input()
    }

    /// Returns whether this template syntactically requests a Lace executable link.
    ///
    /// This is a contract predicate, not an observed pipeline result: later
    /// compiler validation can still reject the invocation before linking.
    pub(super) fn requests_lace_executable_link(&self) -> bool {
        self.is_lace_compile()
            && (self
                .command
                .arguments
                .iter()
                .any(|word| word.literal() == Some("--emit=executable"))
                || self
                    .command
                    .arguments
                    .iter()
                    .zip(self.command.arguments.iter().skip(1))
                    .any(|(left, right)| {
                        left.literal() == Some("--emit") && right.literal() == Some("executable")
                    }))
    }

    fn requires_hosted_native_profile(&self) -> bool {
        self.command.program == CommandWord::Substitution(Substitution::Artifact)
            || self.requests_lace_executable_link()
    }

    /// Checks that a Lace compile command consumes the fixture-wide profile.
    ///
    /// The fixture language accepts only the public CLI's separated option and
    /// typed value. Literal and equals-style spellings would create a second
    /// profile authority inside one scenario, so validation rejects them even
    /// when their text happens to match the `PROFILE` directive. The pair must
    /// also precede the CLI's `--` end-of-options marker; after that boundary,
    /// option-like words are positional source inputs rather than selections.
    ///
    fn validate_environment_profile_selection(&self) -> Result<(), String> {
        let profile_substitution_positions = self
            .command
            .arguments
            .iter()
            .enumerate()
            .filter_map(|(index, word)| {
                (word.substitution() == Some(Substitution::EnvironmentProfile)).then_some(index)
            })
            .collect::<Vec<_>>();

        if !self.is_lace_compile() {
            let profile_is_program =
                self.command.program.substitution() == Some(Substitution::EnvironmentProfile);
            if !profile_is_program && profile_substitution_positions.is_empty() {
                return Ok(());
            }
            return Err(format!(
                "RUN at source line {}: substitution `%{{profile}}` is reserved for a Lace \
                 compile profile value",
                self.origin.source_line()
            ));
        }

        let end_of_options_position = self
            .command
            .arguments
            .iter()
            .position(|word| word.literal() == Some("--"));
        if let Some(position) = end_of_options_position {
            let selection_follows_end_of_options = self
                .command
                .arguments
                .iter()
                .skip(position + 1)
                .any(CommandWord::is_environment_profile_option);
            if selection_follows_end_of_options {
                return Err(format!(
                    "RUN at source line {} must place `--environment-profile %{{profile}}` \
                     before the `--` end-of-options marker",
                    self.origin.source_line()
                ));
            }
        }

        let selection_positions = self
            .command
            .arguments
            .iter()
            .take(end_of_options_position.unwrap_or(self.command.arguments.len()))
            .enumerate()
            .filter_map(|(index, word)| word.is_environment_profile_option().then_some(index))
            .collect::<Vec<_>>();

        let [selection_position] = selection_positions.as_slice() else {
            if selection_positions.len() > 1 {
                return Err(format!(
                    "RUN at source line {} declares `--environment-profile` more than once",
                    self.origin.source_line()
                ));
            }
            return Err(format!(
                "RUN at source line {} must select its fixture PROFILE with \
                 `--environment-profile %{{profile}}`",
                self.origin.source_line()
            ));
        };

        let selection_word = &self.command.arguments[*selection_position];
        let value_position = selection_position + 1;
        let selection_uses_typed_value = selection_word.literal() == Some("--environment-profile")
            && self
                .command
                .arguments
                .get(value_position)
                .and_then(CommandWord::substitution)
                == Some(Substitution::EnvironmentProfile);
        if !selection_uses_typed_value {
            return Err(format!(
                "RUN at source line {} must use `%{{profile}}` as the value of \
                 `--environment-profile`",
                self.origin.source_line()
            ));
        }

        if profile_substitution_positions.as_slice() != [value_position] {
            return Err(format!(
                "RUN at source line {}: substitution `%{{profile}}` is reserved for a Lace \
                 compile profile value",
                self.origin.source_line()
            ));
        }

        Ok(())
    }

    fn is_lace_compile(&self) -> bool {
        self.command.program == CommandWord::Substitution(Substitution::LaceExecutable)
            && self
                .command
                .arguments
                .first()
                .and_then(CommandWord::literal)
                == Some("compile")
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

    fn substitution(&self) -> Option<Substitution> {
        match self {
            Self::Substitution(substitution) => Some(*substitution),
            Self::Literal(_) => None,
        }
    }

    /// Returns whether this word has a CLI environment-profile option spelling.
    fn is_environment_profile_option(&self) -> bool {
        self.literal().is_some_and(|literal| {
            literal == "--environment-profile" || literal.starts_with("--environment-profile=")
        })
    }
}

/// Typed substitutions accepted by the fixture contract language.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Substitution {
    LaceExecutable,
    /// The fixture-wide compiler environment profile name.
    EnvironmentProfile,
    FixtureSource,
    TemporaryDirectory,
    Artifact,
    /// The host C compiler selected by fixture orchestration.
    CCompiler,
    /// The repository-owned C source adjacent to the Lace fixture.
    CSource,
    /// The sandbox path produced by compiling the C sidecar.
    AuxiliaryObject,
    /// A complete `object-file=PATH` CLI value for [`Self::AuxiliaryObject`].
    AuxiliaryObjectInput,
    /// A complete `object-file=PATH` CLI value whose sandbox path stays absent.
    MissingAuxiliaryObjectInput,
}

impl Substitution {
    const fn spelling(self) -> &'static str {
        match self {
            Self::LaceExecutable => "%{lace}",
            Self::EnvironmentProfile => "%{profile}",
            Self::FixtureSource => "%s",
            Self::TemporaryDirectory => "%{tmp}",
            Self::Artifact => "%{artifact}",
            Self::CCompiler => "%{c-compiler}",
            Self::CSource => "%{c-source}",
            Self::AuxiliaryObject => "%{aux-object}",
            Self::AuxiliaryObjectInput => "%{aux-object-input}",
            Self::MissingAuxiliaryObjectInput => "%{missing-aux-object-input}",
        }
    }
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
    /// Apply structural FileCheck declarations to one explicit physical input.
    FileCheck { input: FileCheckInput },
    /// Compare both separated streams byte for byte.
    Exact(ExactSeparatedOutput),
}

impl OutputExpectation {
    pub(super) fn routing(&self) -> OutputRouting {
        match self {
            Self::Unchecked { routing } => *routing,
            Self::FileCheck { input } => input.output_routing(),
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

    /// Returns the selected FileCheck input without deriving it from routing.
    pub(super) fn filecheck_input(&self) -> Option<FileCheckInput> {
        match self {
            Self::FileCheck { input } => Some(*input),
            Self::Unchecked { .. } | Self::Exact(_) => None,
        }
    }
}

/// Physical capture that supplies bytes to a fixture's FileCheck assertions.
///
/// Keeping the JSON-stderr case distinct prevents the orchestration layer from
/// selecting stdout merely because stderr was not merged. It also leaves the
/// established stdout and merged-stream checker contracts unchanged.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum FileCheckInput {
    /// Independently captured standard output.
    StandardOutput,
    /// One physical capture containing standard output and standard error.
    MergedStandardOutputAndError,
    /// Independently captured standard error containing one JSON diagnostic.
    JsonStandardError,
}

impl FileCheckInput {
    const fn output_routing(self) -> OutputRouting {
        match self {
            Self::StandardOutput | Self::JsonStandardError => OutputRouting::Separate,
            Self::MergedStandardOutputAndError => OutputRouting::MergeStderrIntoStdout,
        }
    }

    /// Returns a physical-stream label for FileCheck input diagnostics.
    pub(super) const fn file_name_suffix(self) -> &'static str {
        match self {
            Self::StandardOutput => "stdout",
            Self::MergedStandardOutputAndError => "stdout-and-stderr",
            Self::JsonStandardError => "stderr",
        }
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

/// Semantic command outcomes kept distinct even when two share an exit status.
///
/// Source rejection and another compiler failure both require a normal status
/// of one, but fixtures name them separately so their intent is not inferred
/// from process termination alone. The verification layer combines this value
/// with an observed termination after the command has run.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum ExpectedOutcome {
    /// An ordinary process result with one exact unsigned status.
    NormalExit(u8),
    /// The Lace compiler rejected invalid or unsupported source.
    SourceRejection,
    /// The Lace compiler failed outside source rejection, such as while linking.
    CompilerFailure,
    /// A generated program stopped through a host-observed trap mechanism.
    ///
    /// The exact signal is target-specific and therefore is not part of the
    /// Lace contract. Timeouts, normal nonzero exits, and harness failures are
    /// intentionally separate outcomes.
    RuntimeTrap,
}

/// Parses one fixture profile from the driver's stable environment vocabulary.
///
fn parse_fixture_profile(line_number: usize, value: &str) -> Result<EnvironmentProfile, String> {
    if value == EnvironmentProfile::MinimalHostTest.name() {
        return Ok(EnvironmentProfile::MinimalHostTest);
    }
    if value == EnvironmentProfile::HostedNativeTest.name() {
        return Ok(EnvironmentProfile::HostedNativeTest);
    }
    if value.is_empty() {
        return Err(format!("line {line_number}: PROFILE has no value"));
    }
    Err(format!(
        "line {line_number}: unsupported fixture profile `{value}`"
    ))
}

/// Accumulates order-dependent directives before publishing a valid run.
struct RunContractBuilder {
    source_line: usize,
    original: String,
    command: CommandTemplate,
    expected_outcome: ExpectedOutcome,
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

        let (producer, checker) = split_filecheck_suffix(source_line, text)?;
        let (producer, expected_outcome) = parse_expected_outcome(source_line, producer)?;
        let (producer, routing) = parse_output_routing(producer);
        let words = shell_words::split(producer)
            .map_err(|error| format!("line {source_line}: RUN arguments are malformed: {error}"))?;

        if words.is_empty() {
            return Err(format!("line {source_line}: RUN has no command"));
        }
        let command = parse_command(source_line, words)?;

        if expected_outcome == ExpectedOutcome::SourceRejection
            && command.program != CommandWord::Substitution(Substitution::LaceExecutable)
        {
            return Err(format!(
                "line {source_line}: `not` is reserved for expected Lace source rejection"
            ));
        }
        if expected_outcome == ExpectedOutcome::SourceRejection && checker.is_none() {
            return Err(format!(
                "line {source_line}: expected source rejection must check its diagnostic"
            ));
        }
        if expected_outcome == ExpectedOutcome::CompilerFailure
            && command.program != CommandWord::Substitution(Substitution::LaceExecutable)
        {
            return Err(format!(
                "line {source_line}: `compiler-failure` is reserved for a Lace compiler invocation"
            ));
        }
        if expected_outcome == ExpectedOutcome::CompilerFailure && checker.is_none() {
            return Err(format!(
                "line {source_line}: expected compiler failure must check its diagnostic"
            ));
        }
        if expected_outcome == ExpectedOutcome::RuntimeTrap
            && command.program != CommandWord::Substitution(Substitution::Artifact)
        {
            return Err(format!(
                "line {source_line}: `trap` is reserved for a generated `%{{artifact}}`"
            ));
        }

        let base_output = match checker {
            Some(FileCheckSuffix::Standard) => OutputExpectation::FileCheck {
                input: match routing {
                    OutputRouting::Separate => FileCheckInput::StandardOutput,
                    OutputRouting::MergeStderrIntoStdout => {
                        FileCheckInput::MergedStandardOutputAndError
                    }
                },
            },
            Some(FileCheckSuffix::JsonStandardError) => {
                if routing != OutputRouting::Separate {
                    return Err(format!(
                        "line {source_line}: `%{{filecheck-json-stderr}}` requires separate stdout and stderr"
                    ));
                }
                OutputExpectation::FileCheck {
                    input: FileCheckInput::JsonStandardError,
                }
            }
            None => OutputExpectation::Unchecked { routing },
        };
        Ok(Self {
            source_line,
            original: text.to_string(),
            command,
            expected_outcome,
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
            expected_outcome: self.expected_outcome,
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

/// Checker spelling before output routing determines its physical capture.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum FileCheckSuffix {
    Standard,
    JsonStandardError,
}

fn split_filecheck_suffix(
    source_line: usize,
    text: &str,
) -> Result<(&str, Option<FileCheckSuffix>), String> {
    let pipe_count = text.bytes().filter(|byte| *byte == b'|').count();
    if pipe_count == 0 {
        return Ok((text.trim(), None));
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
    let checker = match checker {
        "%{filecheck} %s" => FileCheckSuffix::Standard,
        "%{filecheck-json-stderr} %s" => FileCheckSuffix::JsonStandardError,
        _ => {
            return Err(format!(
                "line {source_line}: unsupported fixture checker `{checker}`; expected \
             `%{{filecheck}} %s` or `%{{filecheck-json-stderr}} %s`"
            ))
        }
    };

    Ok((producer.trim(), Some(checker)))
}

fn parse_expected_outcome(
    source_line: usize,
    producer: &str,
) -> Result<(&str, ExpectedOutcome), String> {
    if let Some(command) = producer.strip_prefix("not ") {
        if command.trim().is_empty() {
            return Err(format!("line {source_line}: `not` has no command"));
        }
        return Ok((command.trim(), ExpectedOutcome::SourceRejection));
    }

    if producer == "compiler-failure" || producer.starts_with("compiler-failure ") {
        let Some(command) = producer.strip_prefix("compiler-failure -- ") else {
            if producer == "compiler-failure --" {
                return Err(format!(
                    "line {source_line}: compiler-failure expectation has no command"
                ));
            }
            return Err(format!(
                "line {source_line}: compiler-failure expectation must be \
                 `compiler-failure -- <command>`"
            ));
        };
        if command.trim().is_empty() {
            return Err(format!(
                "line {source_line}: compiler-failure expectation has no command"
            ));
        }
        return Ok((command.trim(), ExpectedOutcome::CompilerFailure));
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
        return Ok((command.trim(), ExpectedOutcome::NormalExit(status)));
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
        return Ok((command.trim(), ExpectedOutcome::RuntimeTrap));
    }

    Ok((producer.trim(), ExpectedOutcome::NormalExit(0)))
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
        "%{profile}" => Some(Substitution::EnvironmentProfile),
        "%s" => Some(Substitution::FixtureSource),
        "%{tmp}" => Some(Substitution::TemporaryDirectory),
        "%{artifact}" => Some(Substitution::Artifact),
        "%{c-compiler}" => Some(Substitution::CCompiler),
        "%{c-source}" => Some(Substitution::CSource),
        "%{aux-object}" => Some(Substitution::AuxiliaryObject),
        "%{aux-object-input}" => Some(Substitution::AuxiliaryObjectInput),
        "%{missing-aux-object-input}" => Some(Substitution::MissingAuxiliaryObjectInput),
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
