//! Resolves an explicit environment profile into build dependencies.
//!
//! A Lace compilation target and its environment answer different questions.
//! The target identifies the machine and ABI contract for generated code. An
//! **environment profile** selects which compiler-supplied source components,
//! runtime providers, host facilities, and native inputs a build may use. The
//! driver requires both choices so requesting an executable cannot silently
//! turn a language-only compilation into a hosted one.
//!
//! Resolution first checks that the profile admits the independently selected
//! target, then records each dependency axis separately. Kernel bootstrap,
//! ordinary prelude loading, module availability, automatic imports, runtime
//! contracts, provider selections, executable linking, and profile native
//! inputs do not imply one another. The initial profiles intentionally leave
//! the module, automatic-import, runtime-contract, runtime-provider, and native-
//! input inventories empty. The typed axes remain able to express those
//! dependencies when an environment actually contributes them.

use std::error::Error;
use std::fmt;

use lace_link::NativeLinkInput;
use lace_target::Target;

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
    pub fn resolve_for_target(
        self,
        target: Target,
    ) -> Result<ResolvedEnvironment, EnvironmentProfileTargetError> {
        // Compatibility is a one-way check against the request's target. A
        // profile never substitutes a preferred target when this check fails.
        //
        if !self.admitted_targets().contains(&target) {
            return Err(EnvironmentProfileTargetError {
                profile: self,
                selected_target: target,
            });
        }

        let executable_link_provider = match self {
            Self::MinimalHostTest => None,
            Self::HostedNativeTest => Some(ExecutableLinkProvider::HostedCompilerDriver),
        };

        Ok(ResolvedEnvironment {
            profile: self,
            target,
            kernel_component: KernelEnvironmentComponent::LaceKernel,
            prelude_component: PreludeEnvironmentComponent::OrdinaryLacePrelude,
            available_modules: Vec::new(),
            automatically_imported_modules: Vec::new(),
            required_runtime_contracts: Vec::new(),
            runtime_provider_selections: Vec::new(),
            executable_link_provider,
            profile_prefix_native_inputs: Vec::new(),
            profile_suffix_native_inputs: Vec::new(),
        })
    }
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

/// Stable identity of an optional module contributed by an environment.
///
/// The initial profile resolver contributes no optional modules. Keeping this
/// inventory typed and uninhabited prevents a future module from being modeled
/// as an ad-hoc string or as a side effect of selecting hosted linking.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum EnvironmentModule {}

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

/// Fully resolved environment dependencies for one target-compatible build.
///
/// Every accessor corresponds to one independent environment axis. Empty
/// inventories mean that the selected profile contributes no dependency on
/// that axis; they do not inherit facilities from another axis.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResolvedEnvironment {
    profile: EnvironmentProfile,
    target: Target,
    kernel_component: KernelEnvironmentComponent,
    prelude_component: PreludeEnvironmentComponent,
    available_modules: Vec<EnvironmentModule>,
    automatically_imported_modules: Vec<EnvironmentModule>,
    required_runtime_contracts: Vec<RuntimeContract>,
    runtime_provider_selections: Vec<RuntimeProviderSelection>,
    executable_link_provider: Option<ExecutableLinkProvider>,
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
        self.target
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

    /// Returns optional modules available for explicit or automatic import.
    ///
    pub fn available_modules(&self) -> &[EnvironmentModule] {
        &self.available_modules
    }

    /// Returns modules made visible without a source import declaration.
    ///
    /// Every returned identity must also occur in [`Self::available_modules`].
    ///
    pub fn automatically_imported_modules(&self) -> &[EnvironmentModule] {
        &self.automatically_imported_modules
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

    /// Returns the provider selected for executable linking, if any.
    ///
    pub const fn executable_link_provider(&self) -> Option<ExecutableLinkProvider> {
        self.executable_link_provider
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
