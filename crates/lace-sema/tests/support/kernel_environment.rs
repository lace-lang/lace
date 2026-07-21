//! Shared compiler-kernel source construction for semantic integration tests.
//!
//! Semantic checking accepts a trusted kernel syntax input, but source identity
//! remains local to the `SourceManager` that parsed it. These fixtures keep the
//! manager, standard kernel, and ordinary module together while leaving the
//! semantic call itself at each test site. A test therefore selects
//! `KernelSyntaxInput` explicitly instead of inheriting a hidden checker
//! default.

// Each integration-test crate compiles this shared module independently and
// uses only the fixture shape appropriate to that test. Keep the complete API
// available without reporting the deliberately unused shapes in every crate.
#![allow(
    dead_code,
    reason = "integration targets select different explicit kernel fixture shapes"
)]

use std::ops::Deref;

use lace_frontend_test_support::{parse_plain_module, ParsedPlainModule};
use lace_sema::{KernelSyntaxInput, EMBEDDED_KERNEL_SOURCE, EMBEDDED_KERNEL_SOURCE_NAME};
use lace_source::SourceManager;
use lace_syntax::ModuleSyntax;

/// Parses the standard compiler kernel into a caller-owned source domain.
///
/// Callers that also parse a prelude, multiple modules, or literate scraps use
/// this operation before registering those sources. The returned owned product
/// must remain alive through semantic checking because `KernelSyntaxInput`
/// borrows its module CST.
///
pub fn parse_standard_kernel(sources: &mut SourceManager) -> ParsedPlainModule {
    parse_plain_module(sources, EMBEDDED_KERNEL_SOURCE_NAME, EMBEDDED_KERNEL_SOURCE)
        .expect("the embedded compiler kernel should parse")
}

/// A caller-owned source manager whose first registered source is the kernel.
///
/// Literate, multi-module, and prelude fixtures use this lower-level owner when
/// their user source cannot be represented by [`StandardKernelModule`]. The
/// environment exposes both its manager and explicit kernel input, but never
/// invokes semantic analysis itself.
///
#[derive(Debug)]
pub struct StandardKernelEnvironment {
    sources: SourceManager,
    kernel: ParsedPlainModule,
}

impl StandardKernelEnvironment {
    /// Creates one source domain and registers the standard kernel first.
    ///
    pub fn new() -> Self {
        let mut sources = SourceManager::new();
        let kernel = parse_standard_kernel(&mut sources);
        Self { sources, kernel }
    }

    /// Returns the explicitly trusted kernel input for semantic checking.
    ///
    pub fn kernel_input(&self) -> KernelSyntaxInput<'_> {
        KernelSyntaxInput::new(self.kernel.module())
    }

    /// Returns the source manager for reading already registered sources.
    ///
    pub fn sources(&self) -> &SourceManager {
        &self.sources
    }

    /// Returns the source manager for registering another component.
    ///
    pub fn sources_mut(&mut self) -> &mut SourceManager {
        &mut self.sources
    }
}

/// One ordinary module parsed after the standard kernel in a shared manager.
///
/// The fixture owns front-end products rather than calling semantic analysis.
/// This keeps the authority-bearing argument visible at every checker call and
/// lets tests continue to inspect concrete module syntax directly.
///
#[derive(Debug)]
pub struct StandardKernelModule {
    environment: StandardKernelEnvironment,
    module: ParsedPlainModule,
}

impl StandardKernelModule {
    /// Parses one ordinary module after the standard embedded kernel.
    ///
    pub fn parse(source_name: impl Into<String>, source_text: impl Into<String>) -> Self {
        let mut environment = StandardKernelEnvironment::new();
        let module = parse_plain_module(environment.sources_mut(), source_name, source_text)
            .expect("the semantic contract source should parse as a plain module");

        Self {
            environment,
            module,
        }
    }

    /// Returns the explicitly trusted kernel input for semantic checking.
    ///
    pub fn kernel_input(&self) -> KernelSyntaxInput<'_> {
        self.environment.kernel_input()
    }

    /// Returns the ordinary parsed module paired with the kernel.
    ///
    pub fn module(&self) -> &ModuleSyntax {
        self.module.module()
    }
}

impl Deref for StandardKernelModule {
    type Target = ModuleSyntax;

    fn deref(&self) -> &Self::Target {
        self.module()
    }
}
