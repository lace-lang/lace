//! Source construction shared by in-crate and exported LIR test fixtures.
//!
//! The `cfg-test-support` feature compiles some fixture builders as ordinary
//! dependency code for backend contracts, so this module uses only the same
//! optional front-end dependencies as that feature. The fixture owns kernel
//! and user syntax parsed through one source manager, but deliberately performs
//! no semantic checking: every caller must pass its typed kernel input at the
//! checker operation that grants authority.

use lace_literate::TokenRange;
#[cfg(test)]
use lace_sema::{
    check_semantic_program, CheckedProgram, EnvironmentModuleRole, EnvironmentModuleSyntaxInput,
    KnownEnvironmentModule, LogicalModuleSyntaxInput, ModuleSyntaxInput, ParsedScrapSyntaxInput,
    PreludeSyntaxInput, SemanticProgramCheckError, SemanticProgramInput, EMBEDDED_PRELUDE_SOURCE,
    EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_sema::{KernelSyntaxInput, EMBEDDED_KERNEL_SOURCE, EMBEDDED_KERNEL_SOURCE_NAME};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

/// One plain module paired with the standard kernel in a shared source domain.
pub(crate) struct StandardKernelModule {
    _sources: SourceManager,
    kernel: ModuleSyntax,
    module: ModuleSyntax,
}

impl StandardKernelModule {
    /// Parses the kernel first and an ordinary module second.
    pub(crate) fn parse(source_name: &str, text: &str) -> Self {
        let mut sources = SourceManager::new();
        let kernel = parse_plain_module(
            &mut sources,
            EMBEDDED_KERNEL_SOURCE_NAME,
            EMBEDDED_KERNEL_SOURCE,
        );
        let module = parse_plain_module(&mut sources, source_name, text);

        Self {
            _sources: sources,
            kernel,
            module,
        }
    }

    /// Returns the authority-bearing input a caller must pass explicitly.
    pub(crate) fn kernel_input(&self) -> KernelSyntaxInput<'_> {
        KernelSyntaxInput::new(&self.kernel)
    }

    /// Returns the ordinary module paired with the kernel.
    pub(crate) fn module(&self) -> &ModuleSyntax {
        &self.module
    }
}

/// One ordinary module checked with the standard kernel, prelude, and Core.
///
/// Structural compiler vocabulary is authority-bearing environment input, not
/// ordinary test source. White-box LIR fixtures that use `Array` therefore need
/// the same layered construction as the driver rather than copying the
/// declaration or relying on spelling. This owner keeps every parsed component
/// alive and exposes one operation that assembles their borrowed syntax views.
#[cfg(test)]
pub(crate) struct StandardCoreModule {
    _sources: SourceManager,
    kernel: ModuleSyntax,
    prelude: ModuleSyntax,
    core: ModuleSyntax,
    module: ModuleSyntax,
}

#[cfg(test)]
impl StandardCoreModule {
    const CORE_SOURCE: &'static str = include_str!("../../../stdlib/core.lace");

    /// Parses dependencies in authority order and the ordinary module last.
    pub(crate) fn parse(source_name: &str, text: &str) -> Self {
        let mut sources = SourceManager::new();
        let kernel = parse_plain_module(
            &mut sources,
            EMBEDDED_KERNEL_SOURCE_NAME,
            EMBEDDED_KERNEL_SOURCE,
        );
        let prelude = parse_plain_module(
            &mut sources,
            EMBEDDED_PRELUDE_SOURCE_NAME,
            EMBEDDED_PRELUDE_SOURCE,
        );
        let core = parse_plain_module(&mut sources, "<lace-core>", Self::CORE_SOURCE);
        let module = parse_plain_module(&mut sources, source_name, text);

        Self {
            _sources: sources,
            kernel,
            prelude,
            core,
            module,
        }
    }

    /// Checks the module with authenticated Core automatically in scope.
    pub(crate) fn check(&self) -> Result<CheckedProgram, SemanticProgramCheckError> {
        let core_chunks = [ModuleSyntaxInput::new(0, &self.core)];
        let primary_chunks = [ModuleSyntaxInput::new(0, &self.module)];
        let environment_modules = [EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::Core,
            LogicalModuleSyntaxInput::new("Core", &core_chunks),
        )];
        let known = [KnownEnvironmentModule::new(
            EnvironmentModuleRole::Core,
            "Core",
        )];
        let available = [EnvironmentModuleRole::Core];
        check_semantic_program(
            KernelSyntaxInput::new(&self.kernel),
            SemanticProgramInput::new(
                Some(PreludeSyntaxInput::new(&self.prelude)),
                &environment_modules,
                LogicalModuleSyntaxInput::new("application", &primary_chunks),
                ParsedScrapSyntaxInput::empty(),
            )
            .with_known_environment_modules(&known)
            .with_available_environment_modules(&available)
            .with_automatic_environment_imports(&available),
        )
    }
}

/// One ordinary module checked with the standard Core and C environments.
///
/// Region-bearing foreign calls are impossible to construct honestly from an
/// isolated LIR record: semantic authority comes from the activated C
/// component and exact Core Array/Byte identities. Corruption tests therefore
/// begin with this complete source-to-LIR path, then mutate only the one sealed
/// fact whose rejection they intend to exercise.
#[cfg(test)]
pub(crate) struct StandardCoreAndCModule {
    _sources: SourceManager,
    kernel: ModuleSyntax,
    prelude: ModuleSyntax,
    core: ModuleSyntax,
    c: ModuleSyntax,
    module: ModuleSyntax,
}

#[cfg(test)]
impl StandardCoreAndCModule {
    const CORE_SOURCE: &'static str = include_str!("../../../stdlib/core.lace");
    const C_SOURCE: &'static str = include_str!("../../../stdlib/c.lace");

    /// Parses each authority-bearing component before the ordinary module.
    pub(crate) fn parse(source_name: &str, text: &str) -> Self {
        let mut sources = SourceManager::new();
        let kernel = parse_plain_module(
            &mut sources,
            EMBEDDED_KERNEL_SOURCE_NAME,
            EMBEDDED_KERNEL_SOURCE,
        );
        let prelude = parse_plain_module(
            &mut sources,
            EMBEDDED_PRELUDE_SOURCE_NAME,
            EMBEDDED_PRELUDE_SOURCE,
        );
        let core = parse_plain_module(&mut sources, "<lace-core>", Self::CORE_SOURCE);
        let c = parse_plain_module(&mut sources, "<lace-c>", Self::C_SOURCE);
        let module = parse_plain_module(&mut sources, source_name, text);

        Self {
            _sources: sources,
            kernel,
            prelude,
            core,
            c,
            module,
        }
    }

    /// Checks the module for the host with Core automatic and C explicit.
    pub(crate) fn check(&self) -> Result<CheckedProgram, SemanticProgramCheckError> {
        let core_chunks = [ModuleSyntaxInput::new(0, &self.core)];
        let c_chunks = [ModuleSyntaxInput::new(0, &self.c)];
        let primary_chunks = [ModuleSyntaxInput::new(0, &self.module)];
        let environment_modules = [
            EnvironmentModuleSyntaxInput::new(
                EnvironmentModuleRole::Core,
                LogicalModuleSyntaxInput::new("Core", &core_chunks),
            ),
            EnvironmentModuleSyntaxInput::new(
                EnvironmentModuleRole::C,
                LogicalModuleSyntaxInput::new("C", &c_chunks),
            ),
        ];
        let known = [
            KnownEnvironmentModule::new(EnvironmentModuleRole::Core, "Core"),
            KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C"),
        ];
        let available = [EnvironmentModuleRole::Core, EnvironmentModuleRole::C];
        check_semantic_program(
            KernelSyntaxInput::new(&self.kernel),
            SemanticProgramInput::new_for_target(
                lace_target::resolve_target(lace_target::Target::Host),
                Some(PreludeSyntaxInput::new(&self.prelude)),
                &environment_modules,
                LogicalModuleSyntaxInput::new("application", &primary_chunks),
                ParsedScrapSyntaxInput::empty(),
            )
            .with_known_environment_modules(&known)
            .with_available_environment_modules(&available)
            .with_automatic_environment_imports(&[EnvironmentModuleRole::Core]),
        )
    }
}

/// Registers and parses one plain module in a caller-owned source domain.
///
pub(crate) fn parse_plain_module(
    sources: &mut SourceManager,
    source_name: &str,
    text: &str,
) -> ModuleSyntax {
    let source_id = sources.add_source(source_name, text);
    let source = sources
        .source(source_id)
        .expect("a newly registered LIR test source should exist");
    let span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the complete LIR test source should form one span");
    let lexed = lace_lex::lex_code_block(source, span).expect("LIR test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    assert!(
        chunks.scrap_definitions().is_empty(),
        "a plain LIR test component must not define literate scraps"
    );
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("LIR test source should parse")
}
