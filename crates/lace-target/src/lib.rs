//! Compiler-neutral target identity for Lace.
//!
//! # Problem and boundary
//!
//! Compiler requests, semantic analysis, intermediate representations, and
//! backends need to agree on which compilation target was selected without
//! making LLVM the owner of that identity. [`Target`] is that small shared
//! vocabulary. It names a target contract that later stages can carry and
//! compare before any particular backend has resolved machine details.
//!
//! Target identity is not a set of resolved ABI facts. This crate does not
//! provide target triples, CPU names or features, pointer widths, integer
//! layouts, calling conventions, data layouts, object formats, or runtime and
//! platform dependencies. A target-information layer may derive the
//! compiler-neutral facts that earlier checking requires, while each backend
//! separately adapts the identity and those facts to its private target-machine
//! representation. In particular, the LLVM backend remains responsible for
//! mapping [`Target::Host`] to LLVM's host triple, CPU, features, and data
//! layout.
//!
//! # Ownership and dependency direction
//!
//! This leaf crate owns only the stable target identity and its reader-facing
//! name. It has no dependencies. Drivers select a target; semantic analysis,
//! Lace IR, diagnostics, and backends may consume the same identity. Those
//! clients must not attach competing ABI meaning to [`Target::name`] or treat
//! the enum's current lack of fields as resolved machine information.
//!
//! # Reading order
//!
//! [`Target`] and [`Target::name`] are the complete public contract. Follow a
//! selected value into the driver or a backend adapter to understand how a
//! particular compilation resolves and uses it.
//!

/// Compiler-neutral identity of a selected Lace compilation target.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Target {
    /// The machine and ABI environment running this compiler process.
    ///
    Host,
}

impl Target {
    /// Returns the stable Lace-level name of this target identity.
    ///
    /// The name identifies the selected contract. It does not encode a target
    /// triple, CPU, feature set, data layout, or calling convention.
    ///
    pub const fn name(self) -> &'static str {
        match self {
            Self::Host => "host",
        }
    }
}
