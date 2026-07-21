//! Physical catalog and activation seam for compiler-distributed modules.
//!
//! Environment profiles own source-facing policy: which roles are known,
//! available, and automatically imported. This module owns the separate
//! question of how an activated exact role obtains ordinary Lace source. The
//! loader accepts only activation roles; it cannot accidentally register every
//! component merely because a profile knows its name or makes it available.
//!
//! The current initial activation set consists only of automatic-import roots.
//! Explicit source imports and transitive component imports do not yet add
//! roots; their eventual discovery can feed the same role-keyed seam.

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
}

const TEST_CORE: CompilerEnvironmentModuleSource = CompilerEnvironmentModuleSource {
    role: EnvironmentModuleRole::TestCore,
    module_name: "TestCore",
    virtual_source_name: "<lace-test-core>",
    source: include_str!("../../../stdlib/test-core.lace"),
};

const COMPONENT_CATALOG: &[CompilerEnvironmentModuleSource] = &[TEST_CORE];

/// Returns the complete source-facing catalog backed by compiler components.
pub(crate) fn known_environment_modules() -> Vec<KnownEnvironmentModule> {
    COMPONENT_CATALOG
        .iter()
        .copied()
        .map(CompilerEnvironmentModuleSource::known_module)
        .collect()
}

/// Resolves exact activation roots to physical sources in first-demand order.
///
/// Repeated roots identify one activated component. A demanded role without a
/// physical descriptor is an internal integration error, even if the semantic
/// catalog recognizes that role's name. Reserved roles such as C or POSIX
/// therefore cannot become activation roots until their sources enter this
/// catalog. Availability is intentionally absent from this API and cannot
/// cause eager loading.
pub(crate) fn components_for_activation_roles(
    roles: &[EnvironmentModuleRole],
) -> Vec<CompilerEnvironmentModuleSource> {
    let mut components: Vec<CompilerEnvironmentModuleSource> = Vec::with_capacity(roles.len());
    for role in roles {
        if components.iter().any(|component| component.role == *role) {
            continue;
        }
        let component = COMPONENT_CATALOG
            .iter()
            .copied()
            .find(|component| component.role == *role)
            .unwrap_or_else(|| {
                panic!(
                    "activated environment role `{}` has no compiler-distributed source",
                    role.stable_name()
                )
            });
        components.push(component);
    }
    components
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::environment::EnvironmentProfile;
    use lace_target::Target;

    #[test]
    fn only_exact_activation_roots_select_physical_components() {
        let resolved = EnvironmentProfile::MinimalHostTest
            .resolve_for_target(Target::Host)
            .expect("the minimal test profile should admit the host target");
        assert_eq!(
            resolved.available_module_roles(),
            &[EnvironmentModuleRole::TestCore],
            "the component is independently available before activation demand",
        );
        assert!(
            components_for_activation_roles(&[]).is_empty(),
            "availability alone must not select physical source",
        );

        let selected = components_for_activation_roles(&[
            EnvironmentModuleRole::TestCore,
            EnvironmentModuleRole::TestCore,
        ]);
        assert_eq!(selected, [TEST_CORE]);
    }
}
