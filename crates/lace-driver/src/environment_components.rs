//! Physical catalog and activation seam for compiler-distributed modules.
//!
//! Environment profiles own source-facing policy: which roles are known,
//! available, and automatically imported. This module owns the separate
//! question of how an activated exact role obtains ordinary Lace source. The
//! loader accepts only activation roles; it cannot accidentally register every
//! component merely because a profile knows its name or makes it available.
//!
//! Automatic policy and valid explicit imports supply activation roots. Imports
//! in each newly activated component may extend that demand to a deterministic
//! fixed point. The orchestration remains outside this physical catalog so
//! component lookup cannot observe availability or manufacture visibility.

use lace_sema::{EnvironmentModuleRole, KnownEnvironmentModule};

/// Physical source descriptor for one compiler-distributed ordinary module.
///
/// The exact environment role is the stable identity shared with semantic
/// input. Module spelling, virtual source name, and bytes live beside that role
/// so profile catalogs, source registration, and logical-module construction
/// cannot drift through independent match statements.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct CompilerEnvironmentModuleSource {
    role: EnvironmentModuleRole,
    module_name: &'static str,
    virtual_source_name: &'static str,
    source: &'static str,
}

impl CompilerEnvironmentModuleSource {
    /// Returns the exact role assigned to structured semantic input.
    pub(crate) const fn role(self) -> EnvironmentModuleRole {
        self.role
    }

    /// Returns the source-facing whole-module spelling.
    pub(crate) const fn module_name(self) -> &'static str {
        self.module_name
    }

    /// Returns the diagnostic name registered in the request source manager.
    pub(crate) const fn virtual_source_name(self) -> &'static str {
        self.virtual_source_name
    }

    /// Returns the ordinary Lace source distributed by the compiler.
    pub(crate) const fn source(self) -> &'static str {
        self.source
    }

    /// Projects the physical descriptor into the semantic known-name catalog.
    pub(crate) fn known_module(self) -> KnownEnvironmentModule {
        KnownEnvironmentModule::new(self.role, self.module_name)
    }

    /// Replaces only source bytes for private activation/failure contracts.
    #[cfg(test)]
    pub(crate) const fn with_test_source(self, source: &'static str) -> Self {
        Self { source, ..self }
    }
}

const CORE: CompilerEnvironmentModuleSource = CompilerEnvironmentModuleSource {
    role: EnvironmentModuleRole::Core,
    module_name: "Core",
    virtual_source_name: "<lace-core>",
    source: include_str!("../../../stdlib/core.lace"),
};

const UTF8: CompilerEnvironmentModuleSource = CompilerEnvironmentModuleSource {
    role: EnvironmentModuleRole::UTF8,
    module_name: "UTF8",
    virtual_source_name: "<lace-utf8>",
    source: include_str!("../../../stdlib/utf8.lace"),
};

const C: CompilerEnvironmentModuleSource = CompilerEnvironmentModuleSource {
    role: EnvironmentModuleRole::C,
    module_name: "C",
    virtual_source_name: "<lace-c>",
    source: include_str!("../../../stdlib/c.lace"),
};

const POSIX: CompilerEnvironmentModuleSource = CompilerEnvironmentModuleSource {
    role: EnvironmentModuleRole::POSIX,
    module_name: "POSIX",
    virtual_source_name: "<lace-posix>",
    source: include_str!("../../../stdlib/posix.lace"),
};

const COMPONENT_CATALOG: &[CompilerEnvironmentModuleSource] = &[CORE, UTF8, C, POSIX];

/// Returns the physical component catalog in stable role order.
pub(crate) const fn compiler_environment_component_catalog(
) -> &'static [CompilerEnvironmentModuleSource] {
    COMPONENT_CATALOG
}

/// Returns the complete source-facing catalog backed by compiler components.
pub(crate) fn known_environment_modules() -> Vec<KnownEnvironmentModule> {
    COMPONENT_CATALOG
        .iter()
        .copied()
        .map(CompilerEnvironmentModuleSource::known_module)
        .collect()
}

/// Resolves one exact activation role to its physical source descriptor.
///
/// A demanded role without a descriptor is an internal integration error.
/// Availability is intentionally absent from this API and cannot cause eager
/// loading; the resolved environment must authorize the demand first.
pub(crate) fn component_for_role(
    catalog: &[CompilerEnvironmentModuleSource],
    role: EnvironmentModuleRole,
) -> CompilerEnvironmentModuleSource {
    catalog
        .iter()
        .copied()
        .find(|component| component.role == role)
        .unwrap_or_else(|| {
            panic!(
                "activated environment role `{}` has no compiler-distributed source",
                role.stable_name()
            )
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::environment::EnvironmentProfile;
    use lace_target::Target;

    #[test]
    fn catalog_lookup_is_exact_and_independent_of_profile_availability() {
        let target_description = lace_target::resolve_target(Target::Host);
        let resolved = EnvironmentProfile::MinimalHostTest
            .resolve_for_target_description(&target_description)
            .expect("the minimal test profile should admit the host target");
        assert_eq!(
            resolved.available_module_roles(),
            &[EnvironmentModuleRole::Core, EnvironmentModuleRole::UTF8],
            "the component is independently available before activation demand",
        );
        assert_eq!(
            component_for_role(COMPONENT_CATALOG, EnvironmentModuleRole::Core),
            CORE,
        );
        assert_eq!(
            component_for_role(COMPONENT_CATALOG, EnvironmentModuleRole::UTF8),
            UTF8,
        );
        assert_eq!(
            component_for_role(COMPONENT_CATALOG, EnvironmentModuleRole::C),
            C,
        );
        assert_eq!(
            component_for_role(COMPONENT_CATALOG, EnvironmentModuleRole::POSIX),
            POSIX,
        );
        assert!(
            !resolved
                .available_module_roles()
                .contains(&EnvironmentModuleRole::C),
            "physical catalog membership must not imply minimal-profile availability",
        );
    }
}
