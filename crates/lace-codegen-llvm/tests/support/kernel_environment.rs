//! Shared construction of the standard kernel source for LLVM contracts.
//!
//! Semantic checking trusts an explicitly typed kernel input, not a filename.
//! Keeping parsing here still leaves every checker call responsible for
//! selecting that input while ensuring the kernel and user modules receive
//! identities from the same caller-owned source manager.

use lace_frontend_test_support::{parse_plain_module, ParsedPlainModule};
use lace_sema::{EMBEDDED_KERNEL_SOURCE, EMBEDDED_KERNEL_SOURCE_NAME};
use lace_source::SourceManager;

/// Registers and parses the standard kernel in the caller's source domain.
///
pub fn parse_standard_kernel(sources: &mut SourceManager) -> ParsedPlainModule {
    parse_plain_module(sources, EMBEDDED_KERNEL_SOURCE_NAME, EMBEDDED_KERNEL_SOURCE)
        .expect("the checked-in standard kernel should parse")
}
