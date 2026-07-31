//! Physical catalog and activation seam for compiler-distributed modules.
//!
//! Environment profiles own source-facing policy: which roles are known,
//! available, and automatically imported. This module owns the separate
//! question of how an activated exact role obtains ordinary Lace source. Each
//! catalog entry names one public interface source and may name one private
//! implementation source; both are physical contributions to the same logical
//! module. The loader accepts only activation roles, so catalog knowledge alone
//! cannot register either part.
//!
//! Automatic policy and valid explicit imports supply activation roots. Imports
//! in each newly activated component may extend that demand to a deterministic
//! fixed point. The orchestration remains outside this physical catalog so
//! component lookup cannot observe availability or manufacture visibility.

use lace_sema::{EnvironmentModuleRole, KnownEnvironmentModule};

/// Explicit physical source inventory for one compiler-distributed module.
///
/// The exact environment role is the stable identity shared with semantic
/// input. The public interface source, optional private implementation source,
/// module spelling, and role live together so source registration, publication
/// policy, and logical-module construction cannot drift through independent
/// match statements. These typed fields, never filenames, assign part roles.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct CompilerEnvironmentModuleSources {
    role: EnvironmentModuleRole,
    module_name: &'static str,
    public_interface_virtual_source_name: &'static str,
    public_interface_source: &'static str,
    private_implementation: Option<CompilerEnvironmentPrivateSource>,
}

/// One explicitly cataloged implementation-only contribution.
///
/// The catalog, rather than a filename convention, grants this role. Keeping
/// the virtual source and bytes together makes diagnostics truthful while the
/// enclosing component remains the sole owner of logical module identity.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct CompilerEnvironmentPrivateSource {
    virtual_source_name: &'static str,
    source: &'static str,
}

impl CompilerEnvironmentPrivateSource {
    /// Returns the diagnostic name registered when the component is activated.
    pub(crate) const fn virtual_source_name(self) -> &'static str {
        self.virtual_source_name
    }

    /// Returns ordinary Lace bytes contributed to the owning logical module.
    pub(crate) const fn source(self) -> &'static str {
        self.source
    }
}

impl CompilerEnvironmentModuleSources {
    /// Returns the exact role assigned to structured semantic input.
    pub(crate) const fn role(self) -> EnvironmentModuleRole {
        self.role
    }

    /// Returns the source-facing whole-module spelling.
    pub(crate) const fn module_name(self) -> &'static str {
        self.module_name
    }

    /// Returns the public interface's diagnostic source name.
    pub(crate) const fn public_interface_virtual_source_name(self) -> &'static str {
        self.public_interface_virtual_source_name
    }

    /// Returns ordinary Lace bytes forming the exported interface vocabulary.
    pub(crate) const fn public_interface_source(self) -> &'static str {
        self.public_interface_source
    }

    /// Returns the optional implementation-only source selected with this role.
    pub(crate) const fn private_implementation(self) -> Option<CompilerEnvironmentPrivateSource> {
        self.private_implementation
    }

    /// Projects the physical descriptor into the semantic known-name catalog.
    pub(crate) fn known_module(self) -> KnownEnvironmentModule {
        KnownEnvironmentModule::new(self.role, self.module_name)
    }

    /// Replaces only public interface bytes for activation/failure contracts.
    #[cfg(test)]
    pub(crate) const fn with_test_public_interface_source(self, source: &'static str) -> Self {
        Self {
            public_interface_source: source,
            ..self
        }
    }

    /// Replaces the optional implementation part without changing module policy.
    #[cfg(test)]
    pub(crate) const fn with_test_private_implementation_source(
        self,
        virtual_source_name: &'static str,
        source: &'static str,
    ) -> Self {
        Self {
            private_implementation: Some(CompilerEnvironmentPrivateSource {
                virtual_source_name,
                source,
            }),
            ..self
        }
    }
}

const CORE: CompilerEnvironmentModuleSources = CompilerEnvironmentModuleSources {
    role: EnvironmentModuleRole::Core,
    module_name: "Core",
    public_interface_virtual_source_name: "<lace-core>",
    public_interface_source: include_str!("../../../stdlib/core.lace"),
    private_implementation: None,
};

const UTF8: CompilerEnvironmentModuleSources = CompilerEnvironmentModuleSources {
    role: EnvironmentModuleRole::UTF8,
    module_name: "UTF8",
    public_interface_virtual_source_name: "<lace-utf8>",
    public_interface_source: include_str!("../../../stdlib/utf8.lace"),
    private_implementation: None,
};

const C: CompilerEnvironmentModuleSources = CompilerEnvironmentModuleSources {
    role: EnvironmentModuleRole::C,
    module_name: "C",
    public_interface_virtual_source_name: "<lace-c>",
    public_interface_source: include_str!("../../../stdlib/c.lace"),
    private_implementation: None,
};

const POSIX: CompilerEnvironmentModuleSources = CompilerEnvironmentModuleSources {
    role: EnvironmentModuleRole::POSIX,
    module_name: "POSIX",
    public_interface_virtual_source_name: "<lace-posix>",
    public_interface_source: include_str!("../../../stdlib/posix.lace"),
    private_implementation: Some(CompilerEnvironmentPrivateSource {
        virtual_source_name: "<lace-posix-implementation>",
        source: include_str!("../../../stdlib/posix-implementation.lace"),
    }),
};

const COMPONENT_CATALOG: &[CompilerEnvironmentModuleSources] = &[CORE, UTF8, C, POSIX];

/// Returns the physical component catalog in stable role order.
pub(crate) const fn compiler_environment_component_catalog(
) -> &'static [CompilerEnvironmentModuleSources] {
    COMPONENT_CATALOG
}

/// Returns the complete source-facing catalog backed by compiler components.
pub(crate) fn known_environment_modules() -> Vec<KnownEnvironmentModule> {
    COMPONENT_CATALOG
        .iter()
        .copied()
        .map(CompilerEnvironmentModuleSources::known_module)
        .collect()
}

/// Resolves one exact activation role to its physical source descriptor.
///
/// A demanded role without a descriptor is an internal integration error.
/// Availability is intentionally absent from this API and cannot cause eager
/// loading; the resolved environment must authorize the demand first.
pub(crate) fn component_for_role(
    catalog: &[CompilerEnvironmentModuleSources],
    role: EnvironmentModuleRole,
) -> CompilerEnvironmentModuleSources {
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
