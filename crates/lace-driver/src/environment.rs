//! Resolves an explicit environment profile into build dependencies.
//!
//! A Lace compilation target and its environment answer different questions.
//! The target identifies the machine and ABI contract for generated code. An
//! **environment profile** selects which compiler-supplied source components,
//! runtime providers, host facilities, and native inputs a build may use. The
//! driver requires both choices so requesting an executable cannot silently
//! turn a language-only compilation into a hosted one.
//!
//! Resolution first checks that the profile admits the independently resolved
//! target description, then records each dependency axis separately. C and
//! POSIX module availability comes from ABI capabilities in that description
//! rather than from the profile name alone. For the hosted test
//! profile it also resolves the compiler-driver executable exactly once,
//! preserving an explicit argument dialect beside the provider identity.
//! Kernel bootstrap, ordinary prelude loading, module availability, automatic
//! imports, runtime contracts, provider selections, executable linking, and
//! profile native inputs do not imply one another. Both test profiles know,
//! make available, and automatically import the `Core` and `UTF8` namespaces.
//! Core's generic `Result` declaration remains source metadata until a reachable
//! use demands a closed application. Authenticated `Core.Array` and `Core.Byte`
//! are the narrow exceptions to ordinary namespace-only visibility: automatic
//! Core policy projects those exact existing bindings as bare `Array` and
//! `Byte` without flattening any adjacent declaration. `UTF8.CodeUnit` is an
//! ordinary source alias for that same Byte identity.
//! When the target description publishes their ABI capabilities, the hosted
//! profile additionally makes the C and POSIX source shells available. It also
//! selects an executable-link provider; neither difference makes those optional
//! modules automatic. Both profiles leave runtime-contract, runtime-provider,
//! and native-input inventories empty.

use std::env;
use std::error::Error;
use std::ffi::OsString;
use std::fmt;
use std::path::PathBuf;

use lace_link::{CompilerDriverFlavor, CompilerDriverSelection, NativeLinkInput};
use lace_sema::{EnvironmentModuleRole, KnownEnvironmentModule};
use lace_target::{Target, TargetDescription};

use crate::environment_components::known_environment_modules;

/// Process-environment override understood by the hosted test profile.
const HOSTED_LINKER_OVERRIDE: &str = "LACE_LINKER";

/// Explicit build-environment contract selected for one compilation.
///
/// These identities are deliberately test-scoped. `minimal-host-test` names
/// language compilation without a hosted executable provider, while
/// `hosted-native-test` opts into the compiler-driver startup policy audited by
/// the prototype's native executable tests.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum EnvironmentProfile {
    /// Host-targeted language facilities without executable-link capability.
    ///
    MinimalHostTest,
    /// Host-targeted language facilities plus hosted executable linking.
    ///
    HostedNativeTest,
}

impl EnvironmentProfile {
    /// Returns the stable kebab-case profile name used by build clients.
    ///
    pub const fn name(self) -> &'static str {
        match self {
            Self::MinimalHostTest => "minimal-host-test",
            Self::HostedNativeTest => "hosted-native-test",
        }
    }

    /// Returns the compilation targets admitted by this profile.
    ///
    /// Target selection remains a separate request decision. This inventory is
    /// compatibility evidence, not a profile-owned target default.
    ///
    pub const fn admitted_targets(self) -> &'static [Target] {
        const HOST_TARGETS: &[Target] = &[Target::Host];

        match self {
            Self::MinimalHostTest | Self::HostedNativeTest => HOST_TARGETS,
        }
    }

    /// Resolves this profile for an independently selected compilation target.
    ///
    /// Resolution rejects an incompatible target instead of replacing it with
    /// a profile default. The returned environment repeats the accepted target
    /// as checked evidence while [`crate::CompileOptions`] remains the source
    /// of the target choice.
    ///
    pub fn resolve_for_target_description(
        self,
        target_description: &TargetDescription,
    ) -> Result<ResolvedEnvironment, EnvironmentProfileTargetError> {
        // Compatibility is a one-way check against the request's target. A
        // profile never substitutes a preferred target when this check fails.
        //
        if !self
            .admitted_targets()
            .contains(&target_description.target())
        {
            return Err(EnvironmentProfileTargetError {
                profile: self,
                selected_target: target_description.target(),
            });
        }

        Ok(self
            .resolve_compatible_target(target_description, || env::var_os(HOSTED_LINKER_OVERRIDE)))
    }

    /// Resolves the independent dependency axes after target compatibility.
    ///
    /// The one-shot reader makes process-state ownership testable without
    /// mutating global environment. Only the hosted profile invokes it; the
    /// minimal profile constructs no tool selection at all.
    fn resolve_compatible_target(
        self,
        target_description: &TargetDescription,
        read_hosted_linker_override: impl FnOnce() -> Option<OsString>,
    ) -> ResolvedEnvironment {
        let executable_link_provider_selection = match self {
            Self::MinimalHostTest => None,
            Self::HostedNativeTest => Some(ExecutableLinkProviderSelection::new(
                ExecutableLinkProvider::HostedCompilerDriver,
                hosted_compiler_driver_selection(read_hosted_linker_override()),
            )),
        };

        let available_module_roles = self.get_available_module_roles_for_capabilities(
            target_description.c_abi().is_some(),
            target_description.posix_abi().is_some(),
        );

        ResolvedEnvironment {
            profile: self,
            target_description: *target_description,
            kernel_component: KernelEnvironmentComponent::LaceKernel,
            prelude_component: PreludeEnvironmentComponent::OrdinaryLacePrelude,
            known_environment_modules: known_environment_modules(),
            available_module_roles,
            automatically_imported_module_roles: vec![
                EnvironmentModuleRole::Core,
                EnvironmentModuleRole::UTF8,
            ],
            required_runtime_contracts: Vec::new(),
            runtime_provider_selections: Vec::new(),
            executable_link_provider_selection,
            profile_prefix_native_inputs: Vec::new(),
            profile_suffix_native_inputs: Vec::new(),
        }
    }

    /// Gets source-module availability from profile and target policy.
    ///
    /// Core and UTF8 vocabulary is target-independent. The hosted profile
    /// permits C and POSIX modules only when the target description supplies
    /// the facts that semantic checking will later use for their declarations.
    fn get_available_module_roles_for_capabilities(
        self,
        has_c_abi: bool,
        has_posix_abi: bool,
    ) -> Vec<EnvironmentModuleRole> {
        let mut available = vec![EnvironmentModuleRole::Core, EnvironmentModuleRole::UTF8];
        if self != Self::HostedNativeTest {
            return available;
        }
        if has_c_abi {
            available.push(EnvironmentModuleRole::C);
        }
        if has_posix_abi {
            available.push(EnvironmentModuleRole::POSIX);
        }
        available
    }
}

/// Chooses the hosted compiler driver without inspecting or validating the
/// filesystem.
///
/// An explicitly present override is preserved exactly, including an empty or
/// non-Unicode operating-system string. Absence alone selects `cc`. Tool
/// availability remains a link-execution concern so native-input preflight can
/// still report the earliest portable request failure before process spawn.
fn hosted_compiler_driver_selection(
    hosted_linker_override: Option<OsString>,
) -> CompilerDriverSelection {
    let executable_path = hosted_linker_override
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("cc"));
    CompilerDriverSelection::new(executable_path, CompilerDriverFlavor::GNUCompatible)
}

/// Compiler-distributed kernel component selected during environment resolution.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum KernelEnvironmentComponent {
    /// The Lace kernel whose declarations semantic bootstrap later authenticates.
    ///
    LaceKernel,
}

/// Ordinary prelude component selected during environment resolution.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PreludeEnvironmentComponent {
    /// The compiler-distributed Lace prelude checked after kernel bootstrap.
    ///
    OrdinaryLacePrelude,
}

/// Stable identity of a runtime service required by source semantics.
///
/// Neither initial test profile requires a runtime contract. This inventory is
/// separate from provider selection because semantic requirements and concrete
/// implementations are distinct evidence even when resolution eventually
/// relates them.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum RuntimeContract {}

/// Selection of a concrete provider for one language runtime contract.
///
/// Neither initial test profile selects a runtime provider. The uninhabited
/// vocabulary makes that absence explicit without reducing provider selection
/// to a Boolean that could not later identify a contract and implementation.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RuntimeProviderSelection {}

/// Provider that can turn a generated object into an executable artifact.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExecutableLinkProvider {
    /// A host compiler driver supplies its ordinary startup and system defaults.
    ///
    HostedCompilerDriver,
}

impl ExecutableLinkProvider {
    /// Returns the stable kebab-case provider name used by diagnostics.
    pub const fn name(self) -> &'static str {
        match self {
            Self::HostedCompilerDriver => "hosted-compiler-driver",
        }
    }
}

/// Resolved provider identity together with its concrete compiler driver.
///
/// The identity explains which environment contract authorized linking; the
/// compiler-driver selection records the executable and argument dialect that
/// implement that contract for this build. Grouping them prevents the driver
/// from retaining a provider while silently reconstructing a different tool.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExecutableLinkProviderSelection {
    provider: ExecutableLinkProvider,
    compiler_driver_selection: CompilerDriverSelection,
}

impl ExecutableLinkProviderSelection {
    fn new(
        provider: ExecutableLinkProvider,
        compiler_driver_selection: CompilerDriverSelection,
    ) -> Self {
        Self {
            provider,
            compiler_driver_selection,
        }
    }

    /// Returns the environment provider that authorized executable linking.
    pub const fn provider(&self) -> ExecutableLinkProvider {
        self.provider
    }

    /// Returns the exact compiler driver selected for low-level execution.
    pub const fn compiler_driver_selection(&self) -> &CompilerDriverSelection {
        &self.compiler_driver_selection
    }
}

/// Fully resolved environment dependencies for one target-compatible build.
///
/// Every accessor corresponds to one independent environment axis. Empty
/// inventories mean that the selected profile contributes no dependency on
/// that axis; they do not inherit facilities from another axis.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResolvedEnvironment {
    profile: EnvironmentProfile,
    target_description: TargetDescription,
    kernel_component: KernelEnvironmentComponent,
    prelude_component: PreludeEnvironmentComponent,
    known_environment_modules: Vec<KnownEnvironmentModule>,
    available_module_roles: Vec<EnvironmentModuleRole>,
    automatically_imported_module_roles: Vec<EnvironmentModuleRole>,
    required_runtime_contracts: Vec<RuntimeContract>,
    runtime_provider_selections: Vec<RuntimeProviderSelection>,
    executable_link_provider_selection: Option<ExecutableLinkProviderSelection>,
    profile_prefix_native_inputs: Vec<NativeLinkInput>,
    profile_suffix_native_inputs: Vec<NativeLinkInput>,
}

impl ResolvedEnvironment {
    /// Returns the profile whose contract produced these dependencies.
    ///
    pub const fn profile(&self) -> EnvironmentProfile {
        self.profile
    }

    /// Returns the independently selected target accepted by this profile.
    ///
    pub const fn target(&self) -> Target {
        self.target_description.target()
    }

    /// Returns the resolved target evidence accepted by this environment.
    ///
    /// Semantic checking consumes this exact description, making the target
    /// identity and ABI capability decision part of one immutable contract.
    ///
    pub const fn target_description(&self) -> TargetDescription {
        self.target_description
    }

    /// Returns the kernel component supplied to semantic bootstrap.
    ///
    pub const fn kernel_component(&self) -> KernelEnvironmentComponent {
        self.kernel_component
    }

    /// Returns the ordinary Lace prelude loaded after kernel bootstrap.
    ///
    pub const fn prelude_component(&self) -> PreludeEnvironmentComponent {
        self.prelude_component
    }

    /// Returns the complete source-facing catalog of known environment modules.
    ///
    /// Catalog membership does not imply availability, activation, or automatic
    /// import under this profile. Each of those remains an independent axis.
    pub fn known_environment_modules(&self) -> &[KnownEnvironmentModule] {
        &self.known_environment_modules
    }

    /// Returns optional module roles available for explicit or automatic import.
    ///
    /// A role is profile policy, not a checked [`lace_sema::ModuleID`]. Source
    /// activation and semantic module identity remain separate later steps.
    pub fn available_module_roles(&self) -> &[EnvironmentModuleRole] {
        &self.available_module_roles
    }

    /// Resolves one source spelling only when this profile makes it available.
    ///
    /// This is activation eligibility, not import validation. Unknown and
    /// known-but-unavailable names both return `None` so semantic checking can
    /// later issue the precise source diagnostic while constructing edges.
    pub(crate) fn available_module_role_named(
        &self,
        module_name: &str,
    ) -> Option<EnvironmentModuleRole> {
        let known = self
            .known_environment_modules
            .iter()
            .find(|known| known.name().as_str() == module_name)?;
        self.available_module_roles
            .contains(&known.role())
            .then_some(known.role())
    }

    /// Returns module roles made visible without a source import declaration.
    ///
    /// Every returned role must also occur in [`Self::available_module_roles`].
    ///
    pub fn automatically_imported_module_roles(&self) -> &[EnvironmentModuleRole] {
        &self.automatically_imported_module_roles
    }

    /// Returns runtime contracts required to implement source semantics.
    ///
    pub fn required_runtime_contracts(&self) -> &[RuntimeContract] {
        &self.required_runtime_contracts
    }

    /// Returns concrete providers selected for language runtime contracts.
    ///
    pub fn runtime_provider_selections(&self) -> &[RuntimeProviderSelection] {
        &self.runtime_provider_selections
    }

    /// Returns the resolved executable provider and tool, if this profile has one.
    pub const fn executable_link_provider_selection(
        &self,
    ) -> Option<&ExecutableLinkProviderSelection> {
        self.executable_link_provider_selection.as_ref()
    }

    /// Returns profile-owned native inputs placed before artifact inputs.
    ///
    pub fn profile_prefix_native_inputs(&self) -> &[NativeLinkInput] {
        &self.profile_prefix_native_inputs
    }

    /// Returns profile-owned native inputs placed after artifact inputs.
    ///
    pub fn profile_suffix_native_inputs(&self) -> &[NativeLinkInput] {
        &self.profile_suffix_native_inputs
    }
}

/// Profile capability required by a requested compiler operation.
///
/// The capability identity lets request validation report what is absent
/// without guessing from a profile name or reducing all environment failures
/// to one unsupported flag.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EnvironmentCapability {
    /// A provider capable of producing an executable from an emitted object.
    ///
    ExecutableLinkProvider,
}

impl EnvironmentCapability {
    /// Returns the stable kebab-case capability name used by diagnostics.
    ///
    pub const fn name(self) -> &'static str {
        match self {
            Self::ExecutableLinkProvider => "executable-link-provider",
        }
    }
}

/// Failure to resolve a profile for the independently selected target.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EnvironmentProfileTargetError {
    profile: EnvironmentProfile,
    selected_target: Target,
}

impl EnvironmentProfileTargetError {
    /// Returns the profile whose target compatibility check failed.
    ///
    pub const fn profile(&self) -> EnvironmentProfile {
        self.profile
    }

    /// Returns the target selected by the compile request.
    ///
    pub const fn selected_target(&self) -> Target {
        self.selected_target
    }

    /// Returns the targets admitted by the profile.
    ///
    pub const fn admitted_targets(&self) -> &'static [Target] {
        self.profile.admitted_targets()
    }
}

impl fmt::Display for EnvironmentProfileTargetError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "environment profile `{}` does not admit selected target `{}`",
            self.profile.name(),
            self.selected_target.name()
        )
    }
}

impl Error for EnvironmentProfileTargetError {}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hosted_tool_selection_distinguishes_an_absent_override_from_empty_text() {
        let fallback = hosted_compiler_driver_selection(None);
        let empty = hosted_compiler_driver_selection(Some(OsString::new()));

        assert_eq!(fallback.executable_path(), PathBuf::from("cc"));
        assert_eq!(empty.executable_path(), PathBuf::new());
        assert_eq!(fallback.flavor(), CompilerDriverFlavor::GNUCompatible);
        assert_eq!(empty.flavor(), CompilerDriverFlavor::GNUCompatible);
    }

    #[test]
    fn minimal_resolution_does_not_read_a_hosted_tool_override() {
        let target_description = lace_target::resolve_target(Target::Host);
        let resolved = EnvironmentProfile::MinimalHostTest
            .resolve_compatible_target(&target_description, || {
                panic!("the minimal profile must not inspect a hosted tool override")
            });

        assert!(resolved.executable_link_provider_selection().is_none());
    }

    #[test]
    fn hosted_resolution_retains_the_exact_override_in_its_provider_selection() {
        let target_description = lace_target::resolve_target(Target::Host);
        let resolved = EnvironmentProfile::HostedNativeTest
            .resolve_compatible_target(&target_description, || {
                Some(OsString::from("custom-host-cc"))
            });
        let executable_provider = resolved
            .executable_link_provider_selection()
            .expect("the hosted profile should select an executable provider");

        assert_eq!(
            executable_provider.provider(),
            ExecutableLinkProvider::HostedCompilerDriver
        );
        assert_eq!(
            executable_provider
                .compiler_driver_selection()
                .executable_path(),
            PathBuf::from("custom-host-cc")
        );
        assert_eq!(
            executable_provider.compiler_driver_selection().flavor(),
            CompilerDriverFlavor::GNUCompatible
        );
    }

    #[test]
    fn hosted_module_availability_requires_each_target_abi_capability() {
        assert_eq!(
            EnvironmentProfile::HostedNativeTest
                .get_available_module_roles_for_capabilities(false, false),
            [EnvironmentModuleRole::Core, EnvironmentModuleRole::UTF8]
        );
        assert_eq!(
            EnvironmentProfile::HostedNativeTest
                .get_available_module_roles_for_capabilities(true, false),
            [
                EnvironmentModuleRole::Core,
                EnvironmentModuleRole::UTF8,
                EnvironmentModuleRole::C,
            ]
        );
        assert_eq!(
            EnvironmentProfile::HostedNativeTest
                .get_available_module_roles_for_capabilities(false, true),
            [
                EnvironmentModuleRole::Core,
                EnvironmentModuleRole::UTF8,
                EnvironmentModuleRole::POSIX,
            ]
        );
    }

    #[cfg(unix)]
    #[test]
    fn hosted_tool_selection_preserves_non_utf8_executable_bytes() {
        use std::os::unix::ffi::{OsStrExt, OsStringExt};

        let written = OsString::from_vec(vec![b'c', b'c', 0xff]);
        let resolved = hosted_compiler_driver_selection(Some(written));

        assert_eq!(
            resolved.executable_path().as_os_str().as_bytes(),
            &[b'c', b'c', 0xff]
        );
    }
}
