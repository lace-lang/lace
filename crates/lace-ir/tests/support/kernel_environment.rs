//! Shared construction of the standard kernel source for IR contracts.
//!
//! Semantic checking trusts an explicitly typed kernel input, not a filename.
//! Keeping parsing here still leaves every checker call responsible for
//! selecting that input while ensuring the kernel and user modules receive
//! identities from the same caller-owned source manager.

// Each integration-test crate compiles this shared module independently and
// uses only the fixture shape appropriate to that test. Keep the complete API
// available without reporting deliberately unused shapes in every crate.
#![allow(
    dead_code,
    reason = "integration targets select different explicit kernel fixture shapes"
)]

use std::ops::Deref;

use lace_frontend_test_support::{parse_plain_module, ParsedPlainModule};
use lace_sema::{KernelSyntaxInput, EMBEDDED_KERNEL_SOURCE, EMBEDDED_KERNEL_SOURCE_NAME};
use lace_source::SourceManager;
use lace_syntax::ModuleSyntax;

/// Registers and parses the standard kernel in the caller's source domain.
///
pub fn parse_standard_kernel(sources: &mut SourceManager) -> ParsedPlainModule {
    parse_plain_module(sources, EMBEDDED_KERNEL_SOURCE_NAME, EMBEDDED_KERNEL_SOURCE)
        .expect("the checked-in standard kernel should parse")
}

/// One ordinary module parsed after the standard kernel in a shared manager.
///
/// The fixture performs no semantic checking. Every test helper still passes
/// [`KernelSyntaxInput`] at the exact checker call that trusts this component.
///
pub struct StandardKernelModule {
    _sources: SourceManager,
    kernel: ParsedPlainModule,
    module: ParsedPlainModule,
}

impl StandardKernelModule {
    /// Parses one ordinary IR contract module after the standard kernel.
    ///
    pub fn parse(source_name: impl Into<String>, source_text: impl Into<String>) -> Self {
        let mut sources = SourceManager::new();
        let kernel = parse_standard_kernel(&mut sources);
        let module = parse_plain_module(&mut sources, source_name, source_text)
            .expect("the IR contract source should parse as a plain module");

        Self {
            _sources: sources,
            kernel,
            module,
        }
    }

    /// Returns the explicitly trusted kernel input for semantic checking.
    ///
    pub fn kernel_input(&self) -> KernelSyntaxInput<'_> {
        KernelSyntaxInput::new(self.kernel.module())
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
