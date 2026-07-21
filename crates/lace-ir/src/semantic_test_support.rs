//! Source construction shared by in-crate and exported LIR test fixtures.
//!
//! The `cfg-test-support` feature compiles some fixture builders as ordinary
//! dependency code for backend contracts, so this module uses only the same
//! optional front-end dependencies as that feature. The fixture owns kernel
//! and user syntax parsed through one source manager, but deliberately performs
//! no semantic checking: every caller must pass its typed kernel input at the
//! checker operation that grants authority.

use lace_literate::TokenRange;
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
