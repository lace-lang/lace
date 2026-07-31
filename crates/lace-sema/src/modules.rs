//! Logical module inputs, identity, provenance, and checked membership.
//!
//! # Problem and boundary
//!
//! A semantic module is a namespace and future dependency-graph node, while a
//! source file or literate code block is only a physical chunk contributing
//! declarations to that namespace. Treating chunks as modules would make name
//! lookup, operator metadata, HIR presentation, and lowering depend on parser
//! boundaries. This module owns the vocabulary that keeps those layers apart.
//!
//! Environment selection adds four related but non-interchangeable axes. The
//! known catalog maps exact compiler roles to source-facing names. Availability
//! selects the known roles admitted by one profile. Activation supplies syntax
//! for an available role. Automatic import requests primary-source visibility
//! for an available, activated role. No policy axis is itself a [`ModuleID`];
//! semantic resolution turns successful source and automatic requests into
//! exact checked edges.
//!
//! Provider-sensitive semantics form a second, explicit relation over those
//! modules. Each ordinary module owns one [`ModuleProviderClosure`] that names
//! the modules allowed to contribute operators, conformances, and implicit
//! conversions. A [`ProviderVisibilityContext`] couples that closure to the
//! exact lexical scope of a use site; ordinary name lookup remains owned by the
//! declaration index rather than being reconstructed from provider modules.
//!
//! # Construction and invariants
//!
//! [`SemanticProgramInput`] carries the request's resolved target description,
//! borrows parser-owned chunks, and validates trusted integration structure
//! before source checking. A checker then allocates one
//! dense, owner-qualified [`ModuleID`] per admitted logical module, creates its
//! root declaration scope, and aggregates every chunk into module-owned HIR.
//! An activated environment module may supply explicit public-interface and
//! private-implementation parts. They are checked as one module, but only
//! public bindings enter its exported inventory; one physical [`SourceID`]
//! cannot claim both roles. The declaration index applies that same exported
//! projection while cross-module lookup is still being checked, before the
//! final [`CheckedModule`] exists.
//! Indexed imports resolve through catalog, availability, and activation before
//! [`CheckedModuleImportGraph`] canonicalizes exact endpoints and provenance.
//! The layout and graph then build each ordinary owner's transitive provider
//! closure. Constructing a visibility context
//! deliberately consults both [`DeclarationIndex`] and the closure store: the
//! former authenticates the lexical scope's module owner, while the latter
//! supplies that owner's checked closure. This dependency prevents clients
//! from forging a mismatched scope/closure pair without moving lexical lookup
//! policy into this module layer.
//! Only a diagnostic-free check publishes [`CheckedModuleInventory`]; malformed
//! Lace source and invalid driver integration remain distinct failure domains.
//!
//! # Reading order
//!
//! Read the syntax-input bundles and their validation errors first.
//! [`SemanticModuleLayout`] is the private bridge that preallocates identities
//! before declaration scopes can record their owners; the provider-closure
//! store and visibility context follow it. Names and environment roles then
//! lead into the checked module and inventory output.

use std::collections::{HashMap, HashSet};
use std::error::Error;
use std::fmt;

use lace_source::{SourceID, Span};
use lace_syntax::{DeclarationSyntax, ImportDeclarationSyntax, ModuleSyntax};
use lace_target::{resolve_target, Target, TargetDescription};

use crate::{
    DeclRef, DeclarationIndex, HIRModule, ModuleID, ModuleProviderClosureID,
    ParsedScrapSyntaxInput, PreludeSyntaxInput, ScopeID, SemanticError, SemanticProgramID,
    SourceSyntaxOrigin,
};

/// A parsed source chunk with its document-local code-block index.
///
/// This is a physical contribution to a logical module, not a namespace of its
/// own. Several inputs may therefore be checked into one [`CheckedModule`].
#[derive(Clone, Copy, Debug)]
pub struct ModuleSyntaxInput<'syntax> {
    code_block_index: usize,
    module: &'syntax ModuleSyntax,
}

impl<'syntax> ModuleSyntaxInput<'syntax> {
    /// Creates a semantic checker input for one parsed source chunk.
    pub fn new(code_block_index: usize, module: &'syntax ModuleSyntax) -> Self {
        Self {
            code_block_index,
            module,
        }
    }

    /// Returns the document-local code-block index for this source chunk.
    pub fn code_block_index(self) -> usize {
        self.code_block_index
    }

    /// Returns the parsed module grammar root contributed by this chunk.
    pub fn module(self) -> &'syntax ModuleSyntax {
        self.module
    }
}

/// Parsed source chunks contributing to one logical module namespace.
#[derive(Clone, Debug)]
pub struct LogicalModuleSyntaxInput<'syntax> {
    name: ModuleName,
    chunks: &'syntax [ModuleSyntaxInput<'syntax>],
}

impl<'syntax> LogicalModuleSyntaxInput<'syntax> {
    /// Groups physical syntax chunks under one logical module spelling.
    pub fn new(name: impl Into<Box<str>>, chunks: &'syntax [ModuleSyntaxInput<'syntax>]) -> Self {
        Self {
            name: ModuleName::new(name),
            chunks,
        }
    }

    /// Returns the presentation spelling; semantic identity is allocated later.
    pub fn name(&self) -> &ModuleName {
        &self.name
    }

    /// Returns physical contributions in supplied presentation order.
    pub fn chunks(&self) -> &'syntax [ModuleSyntaxInput<'syntax>] {
        self.chunks
    }
}

/// Discovers parsed import declarations effective at one logical module root.
///
/// This operation deliberately stops before environment resolution: it does
/// not classify a spelling as known, available, or activated, and it does not
/// allocate a checked edge. The driver uses the returned syntax occurrences as
/// component-loading demands, while semantic analysis later repeats the full
/// catalog and placement judgment when constructing the import graph.
///
/// Direct declarations and declaration scraps expanded at module scope are
/// effective. An implementation body is a nested declaration scope, so neither
/// its direct contents nor scraps expanded there can create a module demand.
/// Reusing [`ParsedScrapSyntaxInput::declaration_reference`] keeps discovery on
/// the same exact reference coordinates as semantic indexing.
pub fn discover_effective_module_imports<'syntax>(
    module: &LogicalModuleSyntaxInput<'syntax>,
    scraps: ParsedScrapSyntaxInput<'syntax>,
) -> Vec<&'syntax ImportDeclarationSyntax> {
    let mut imports = Vec::new();
    for chunk in module.chunks() {
        collect_effective_module_imports(
            chunk.code_block_index(),
            chunk.module().declarations(),
            scraps,
            &mut imports,
        );
    }
    imports
}

/// Expands only declaration scraps whose reference is already at module scope.
fn collect_effective_module_imports<'syntax>(
    code_block_index: usize,
    declarations: &'syntax [DeclarationSyntax],
    scraps: ParsedScrapSyntaxInput<'syntax>,
    imports: &mut Vec<&'syntax ImportDeclarationSyntax>,
) {
    for declaration in declarations {
        match declaration {
            DeclarationSyntax::Import(import) => imports.push(import),
            DeclarationSyntax::ScrapReference(reference) => {
                let Some(parsed) = scraps.declaration_reference(code_block_index, reference) else {
                    continue;
                };
                for definition in parsed.definition_modules() {
                    collect_effective_module_imports(
                        definition.code_block_index(),
                        definition.body().declarations(),
                        scraps,
                        imports,
                    );
                }
            }
            DeclarationSyntax::Alias(_)
            | DeclarationSyntax::Enum(_)
            | DeclarationSyntax::Function(_)
            | DeclarationSyntax::Foreign(_)
            | DeclarationSyntax::Interface(_)
            | DeclarationSyntax::Implementation(_)
            | DeclarationSyntax::Operator(_)
            | DeclarationSyntax::PrecedenceGroup(_)
            | DeclarationSyntax::Struct(_)
            | DeclarationSyntax::Kernel(_)
            | DeclarationSyntax::CoreType(_)
            | DeclarationSyntax::CoreFunction(_)
            | DeclarationSyntax::TargetFacility(_) => {}
        }
    }
}

/// One compiler-selected environment component and its parsed Lace syntax.
///
/// Environment components are plain logical modules in the current boundary:
/// they carry no resolved literate scrap inventory. A scrap reference in their
/// syntax is therefore rejected as unresolved and must never consume the
/// primary module's document-local scrap definitions.
#[derive(Clone, Debug)]
pub struct EnvironmentModuleSyntaxInput<'syntax> {
    role: EnvironmentModuleRole,
    module: LogicalModuleSyntaxInput<'syntax>,
    private_implementation_chunks: &'syntax [ModuleSyntaxInput<'syntax>],
}

impl<'syntax> EnvironmentModuleSyntaxInput<'syntax> {
    /// Associates ordinary Lace syntax with one compiler-selected environment role.
    pub fn new(role: EnvironmentModuleRole, module: LogicalModuleSyntaxInput<'syntax>) -> Self {
        Self {
            role,
            module,
            private_implementation_chunks: &[],
        }
    }

    /// Adds explicitly cataloged implementation-only source to the same module.
    ///
    /// The private chunks share the module's internal declaration scope, but
    /// never enter its exported declaration inventory. Keeping the role in the
    /// typed input avoids inferring language visibility from a virtual filename.
    pub fn with_private_implementation_chunks(
        mut self,
        chunks: &'syntax [ModuleSyntaxInput<'syntax>],
    ) -> Self {
        self.private_implementation_chunks = chunks;
        self
    }

    /// Returns the exact compiler-selected environment role.
    pub fn role(&self) -> EnvironmentModuleRole {
        self.role
    }

    /// Returns the logical module syntax assigned to the role.
    pub fn module(&self) -> &LogicalModuleSyntaxInput<'syntax> {
        &self.module
    }

    /// Returns the implementation-only contributions in catalog order.
    pub fn private_implementation_chunks(&self) -> &[ModuleSyntaxInput<'syntax>] {
        self.private_implementation_chunks
    }
}

/// The visibility role of one physical environment-module contribution.
///
/// This role is source provenance as well as publication policy. Public and
/// private parts share a logical module and internal namespace; only public
/// declarations may enter cross-module lookup or an export inventory.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EnvironmentModuleSourcePartRole {
    /// A declaration that is part of the component's client-facing vocabulary.
    PublicInterface,
    /// A declaration available only while checking the owning component.
    PrivateImplementation,
}

/// Structured component inventory for one atomic semantic check.
///
/// Activated environment modules carry source syntax. Known, available, and
/// automatically imported roles are explicit profile axes with validated subset
/// relationships: activated roles must be available, automatic roles must also
/// be activated, every available role must be known, and target-dependent
/// available roles must have matching facts in `target_description`.
/// [`Self::validate`] checks those integration invariants without inspecting
/// Lace source.
#[derive(Clone, Debug)]
pub struct SemanticProgramInput<'syntax> {
    target_description: TargetDescription,
    prelude: Option<PreludeSyntaxInput<'syntax>>,
    environment_modules: &'syntax [EnvironmentModuleSyntaxInput<'syntax>],
    known_environment_modules: &'syntax [KnownEnvironmentModule],
    available_environment_modules: &'syntax [EnvironmentModuleRole],
    automatic_environment_imports: &'syntax [EnvironmentModuleRole],
    primary: LogicalModuleSyntaxInput<'syntax>,
    primary_scraps: ParsedScrapSyntaxInput<'syntax>,
}

impl<'syntax> SemanticProgramInput<'syntax> {
    /// Creates a host-targeted compatibility input with no auto-imports.
    ///
    /// Focused semantic tests and tools historically construct inputs without
    /// a surrounding build request. This seam resolves the host description
    /// for those clients. Production orchestration must instead call
    /// [`Self::new_for_target`] with its already resolved request evidence.
    ///
    pub fn new(
        prelude: Option<PreludeSyntaxInput<'syntax>>,
        environment_modules: &'syntax [EnvironmentModuleSyntaxInput<'syntax>],
        primary: LogicalModuleSyntaxInput<'syntax>,
        primary_scraps: ParsedScrapSyntaxInput<'syntax>,
    ) -> Self {
        Self::new_for_target(
            resolve_target(Target::Host),
            prelude,
            environment_modules,
            primary,
            primary_scraps,
        )
    }

    /// Creates a target-aware semantic input with no environment auto-imports.
    ///
    /// `target_description` must be the one resolved for the surrounding build
    /// request. Keeping it in this structured input prevents semantic checking
    /// from inspecting the compiler host or reconstructing ABI facts.
    ///
    pub fn new_for_target(
        target_description: TargetDescription,
        prelude: Option<PreludeSyntaxInput<'syntax>>,
        environment_modules: &'syntax [EnvironmentModuleSyntaxInput<'syntax>],
        primary: LogicalModuleSyntaxInput<'syntax>,
        primary_scraps: ParsedScrapSyntaxInput<'syntax>,
    ) -> Self {
        Self {
            target_description,
            prelude,
            environment_modules,
            known_environment_modules: &[],
            available_environment_modules: &[],
            automatic_environment_imports: &[],
            primary,
            primary_scraps,
        }
    }

    /// Returns the resolved target evidence for this semantic program.
    ///
    pub fn target_description(&self) -> TargetDescription {
        self.target_description
    }

    /// Retains the complete known environment catalog for later import lookup.
    pub fn with_known_environment_modules(
        mut self,
        modules: &'syntax [KnownEnvironmentModule],
    ) -> Self {
        self.known_environment_modules = modules;
        self
    }

    /// Retains the selected profile's source-free module availability.
    pub fn with_available_environment_modules(
        mut self,
        roles: &'syntax [EnvironmentModuleRole],
    ) -> Self {
        self.available_environment_modules = roles;
        self
    }

    /// Requests primary-source auto-import policy for checked edge resolution.
    pub fn with_automatic_environment_imports(
        mut self,
        roles: &'syntax [EnvironmentModuleRole],
    ) -> Self {
        self.automatic_environment_imports = roles;
        self
    }

    /// Returns the ordinary prelude dependency, when one was supplied.
    pub fn prelude(&self) -> Option<PreludeSyntaxInput<'syntax>> {
        self.prelude
    }

    /// Returns environment modules whose syntax is activated for this check.
    pub fn environment_modules(&self) -> &[EnvironmentModuleSyntaxInput<'syntax>] {
        self.environment_modules
    }

    /// Returns known components, including those unavailable in this profile.
    pub fn known_environment_modules(&self) -> &[KnownEnvironmentModule] {
        self.known_environment_modules
    }

    /// Returns source-free availability selected by the environment profile.
    pub fn available_environment_modules(&self) -> &[EnvironmentModuleRole] {
        self.available_environment_modules
    }

    /// Returns automatic-import policy requested by the environment.
    ///
    /// Every role must be known, available, and activated so semantic checking
    /// can bind the policy to one exact module identity.
    pub fn automatic_environment_imports(&self) -> &[EnvironmentModuleRole] {
        self.automatic_environment_imports
    }

    /// Returns the logical source module requested as the presentation root.
    pub fn primary(&self) -> &LogicalModuleSyntaxInput<'syntax> {
        &self.primary
    }

    /// Returns document-local literate references belonging to primary source.
    pub fn primary_scraps(&self) -> ParsedScrapSyntaxInput<'syntax> {
        self.primary_scraps
    }

    /// Validates compiler-integration structure without inspecting Lace source.
    pub fn validate(&self) -> Result<(), SemanticProgramInputError> {
        let mut activated = HashSet::new();
        for module in self.environment_modules {
            if !activated.insert(module.role()) {
                return Err(SemanticProgramInputError::DuplicateActivatedRole {
                    role: module.role(),
                });
            }
        }

        // Source identity is the stable physical coordinate carried into every
        // diagnostic and deferred declaration validator. Letting one identity
        // claim both publication roles would make provenance-dependent lookup
        // ambiguous and would otherwise fail later as an internal assertion.
        let mut source_parts =
            HashMap::<SourceID, (EnvironmentModuleRole, EnvironmentModuleSourcePartRole)>::new();
        for module in self.environment_modules {
            let parts = module
                .module()
                .chunks()
                .iter()
                .map(|chunk| (chunk, EnvironmentModuleSourcePartRole::PublicInterface))
                .chain(module.private_implementation_chunks().iter().map(|chunk| {
                    (
                        chunk,
                        EnvironmentModuleSourcePartRole::PrivateImplementation,
                    )
                }));
            for (chunk, part_role) in parts {
                let source = chunk.module().span().source_id();
                if let Some((first_module_role, first_part_role)) =
                    source_parts.get(&source).copied()
                {
                    if first_part_role != part_role {
                        let (public_role, private_role) = match (first_part_role, part_role) {
                            (
                                EnvironmentModuleSourcePartRole::PublicInterface,
                                EnvironmentModuleSourcePartRole::PrivateImplementation,
                            ) => (first_module_role, module.role()),
                            (
                                EnvironmentModuleSourcePartRole::PrivateImplementation,
                                EnvironmentModuleSourcePartRole::PublicInterface,
                            ) => (module.role(), first_module_role),
                            _ => unreachable!("distinct source roles were already established"),
                        };
                        return Err(
                            SemanticProgramInputError::ConflictingEnvironmentSourcePartRoles {
                                source,
                                public_role,
                                private_role,
                            },
                        );
                    }
                } else {
                    source_parts.insert(source, (module.role(), part_role));
                }
            }
        }
        let mut known_roles = HashSet::new();
        let mut known_names = HashMap::<&str, EnvironmentModuleRole>::new();
        for module in self.known_environment_modules {
            if !known_roles.insert(module.role()) {
                return Err(SemanticProgramInputError::DuplicateKnownRole {
                    role: module.role(),
                });
            }
            if let Some(first_role) = known_names.insert(module.name().as_str(), module.role()) {
                return Err(SemanticProgramInputError::DuplicateKnownName {
                    name: module.name().as_str().to_owned(),
                    first_role,
                    duplicate_role: module.role(),
                });
            }
        }

        let mut available = HashSet::new();
        for role in self.available_environment_modules {
            if !available.insert(*role) {
                return Err(SemanticProgramInputError::DuplicateAvailableRole { role: *role });
            }
            if !known_roles.contains(role) {
                return Err(SemanticProgramInputError::AvailableRoleUnknown { role: *role });
            }
            validate_available_role_target_capability(
                TargetEnvironmentCapabilities::from_description(self.target_description),
                *role,
                self.target_description.configuration(),
            )?;
        }

        for module in self.environment_modules {
            if !available.contains(&module.role()) {
                return Err(SemanticProgramInputError::ActivatedRoleUnavailable {
                    role: module.role(),
                });
            }
            let known = self
                .known_environment_modules
                .iter()
                .find(|known| known.role() == module.role())
                .expect("an available environment role has a known catalog entry");
            if known.name() != module.module().name() {
                return Err(SemanticProgramInputError::ActivatedNameMismatch {
                    role: module.role(),
                    known_name: known.name().clone(),
                    activated_name: module.module().name().clone(),
                });
            }
        }
        for module in self.environment_modules {
            if module.module().chunks().is_empty() {
                return Err(
                    SemanticProgramInputError::ActivatedEnvironmentRoleHasNoSourceChunk {
                        role: module.role(),
                    },
                );
            }
        }

        let mut automatic = HashSet::new();
        for role in self.automatic_environment_imports {
            if !automatic.insert(*role) {
                return Err(SemanticProgramInputError::DuplicateAutomaticImportRole {
                    role: *role,
                });
            }
            if !available.contains(role) {
                return Err(SemanticProgramInputError::AutomaticImportRoleUnavailable {
                    role: *role,
                });
            }
        }
        for role in self.automatic_environment_imports {
            if !activated.contains(role) {
                return Err(SemanticProgramInputError::AutomaticImportRoleNotActivated {
                    role: *role,
                });
            }
        }
        Ok(())
    }
}

/// Target capabilities relevant to environment-module policy.
///
/// This private projection gives policy code and unit tests a small input while
/// leaving [`TargetDescription`] as the only public, non-forgeable source of
/// target evidence.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct TargetEnvironmentCapabilities {
    c_abi: bool,
    posix_abi: bool,
}

impl TargetEnvironmentCapabilities {
    fn from_description(target: TargetDescription) -> Self {
        Self {
            c_abi: target.c_abi().is_some(),
            posix_abi: target.posix_abi().is_some(),
        }
    }

    const fn provides(self, role: EnvironmentModuleRole) -> bool {
        match role {
            EnvironmentModuleRole::Core | EnvironmentModuleRole::UTF8 => true,
            EnvironmentModuleRole::C => self.c_abi,
            EnvironmentModuleRole::POSIX => self.posix_abi,
        }
    }
}

fn validate_available_role_target_capability(
    capabilities: TargetEnvironmentCapabilities,
    role: EnvironmentModuleRole,
    target_configuration: lace_target::TargetConfiguration,
) -> Result<(), SemanticProgramInputError> {
    if capabilities.provides(role) {
        Ok(())
    } else {
        Err(
            SemanticProgramInputError::AvailableRoleMissingTargetCapability {
                role,
                target_configuration,
            },
        )
    }
}

/// Source-facing explanation for a known module blocked by target capability.
pub(crate) struct MissingTargetCapabilityDiagnostic {
    pub(crate) message: String,
    pub(crate) primary_label: String,
}

/// Finds a target-caused unavailability diagnostic, if capability is absent.
pub(crate) fn find_missing_target_capability_diagnostic(
    target: TargetDescription,
    known: &KnownEnvironmentModule,
) -> Option<MissingTargetCapabilityDiagnostic> {
    find_missing_target_capability_diagnostic_for_capabilities(
        TargetEnvironmentCapabilities::from_description(target),
        target.configuration(),
        known,
    )
}

fn find_missing_target_capability_diagnostic_for_capabilities(
    capabilities: TargetEnvironmentCapabilities,
    target_configuration: lace_target::TargetConfiguration,
    known: &KnownEnvironmentModule,
) -> Option<MissingTargetCapabilityDiagnostic> {
    if capabilities.provides(known.role()) {
        return None;
    }

    let required_abi = match known.role() {
        EnvironmentModuleRole::C => "C ABI",
        EnvironmentModuleRole::POSIX => "POSIX ABI",
        EnvironmentModuleRole::Core | EnvironmentModuleRole::UTF8 => return None,
    };

    Some(MissingTargetCapabilityDiagnostic {
        message: format!(
            "module `{}` is unavailable for target configuration `{target_configuration}`",
            known.name().as_str(),
        ),
        primary_label: format!(
            "the selected target does not provide the {required_abi} facts required by this module"
        ),
    })
}

#[cfg(test)]
mod target_capability_tests {
    use super::*;

    const UNAUDITED_CONFIGURATION: lace_target::TargetConfiguration =
        lace_target::TargetConfiguration::OtherHost {
            architecture: "x86_64",
            operating_system: "linux",
            abi_environment_class: lace_target::TargetABIEnvironmentClass::GNU,
            abi_class: lace_target::TargetABIClass::X32,
            pointer_bit_width: 32,
        };
    const NO_FOREIGN_ABIS: TargetEnvironmentCapabilities = TargetEnvironmentCapabilities {
        c_abi: false,
        posix_abi: false,
    };

    #[test]
    fn target_capabilities_reject_inconsistent_available_roles() {
        assert!(validate_available_role_target_capability(
            NO_FOREIGN_ABIS,
            EnvironmentModuleRole::Core,
            UNAUDITED_CONFIGURATION,
        )
        .is_ok());

        for role in [EnvironmentModuleRole::C, EnvironmentModuleRole::POSIX] {
            assert_eq!(
                validate_available_role_target_capability(
                    NO_FOREIGN_ABIS,
                    role,
                    UNAUDITED_CONFIGURATION,
                ),
                Err(
                    SemanticProgramInputError::AvailableRoleMissingTargetCapability {
                        role,
                        target_configuration: UNAUDITED_CONFIGURATION,
                    }
                )
            );
        }
    }

    #[test]
    fn unavailable_foreign_module_diagnostic_names_the_missing_target_facts() {
        let known = KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C");
        let diagnostic = find_missing_target_capability_diagnostic_for_capabilities(
            NO_FOREIGN_ABIS,
            UNAUDITED_CONFIGURATION,
            &known,
        )
        .expect("an unavailable C ABI should have a target-focused explanation");

        assert_eq!(
            diagnostic.message,
            "module `C` is unavailable for target configuration `x86_64-linux-gnu (ABI x32, 32-bit pointers)`"
        );
        assert_eq!(
            diagnostic.primary_label,
            "the selected target does not provide the C ABI facts required by this module"
        );
    }
}

/// Structural failure in compiler-supplied semantic program components.
///
/// These errors describe invalid integration state, not invalid Lace source,
/// and therefore never manufacture a source diagnostic.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SemanticProgramInputError {
    /// More than one syntax component claims the same activated role.
    DuplicateActivatedRole { role: EnvironmentModuleRole },
    /// An activated component has no parsed source coordinate to authenticate.
    ActivatedEnvironmentRoleHasNoSourceChunk { role: EnvironmentModuleRole },
    /// One physical source was assigned both interface and implementation roles.
    ConflictingEnvironmentSourcePartRoles {
        source: SourceID,
        public_role: EnvironmentModuleRole,
        private_role: EnvironmentModuleRole,
    },
    /// More than one known-catalog entry claims the same role.
    DuplicateKnownRole { role: EnvironmentModuleRole },
    /// One source-facing module name identifies two different known roles.
    DuplicateKnownName {
        name: String,
        first_role: EnvironmentModuleRole,
        duplicate_role: EnvironmentModuleRole,
    },
    /// The available-role inventory repeats one role.
    DuplicateAvailableRole { role: EnvironmentModuleRole },
    /// An available role has no entry in the complete known catalog.
    AvailableRoleUnknown { role: EnvironmentModuleRole },
    /// An available role requires ABI facts absent from the selected target.
    AvailableRoleMissingTargetCapability {
        role: EnvironmentModuleRole,
        target_configuration: lace_target::TargetConfiguration,
    },
    /// The automatic-import inventory repeats one role.
    DuplicateAutomaticImportRole { role: EnvironmentModuleRole },
    /// Activated syntax names a role unavailable under the selected profile.
    ActivatedRoleUnavailable { role: EnvironmentModuleRole },
    /// Automatic-import policy names a role unavailable under the selected profile.
    AutomaticImportRoleUnavailable { role: EnvironmentModuleRole },
    /// Automatic-import policy has no activated module identity to target.
    AutomaticImportRoleNotActivated { role: EnvironmentModuleRole },
    /// Activated syntax uses a spelling different from its known catalog entry.
    ActivatedNameMismatch {
        role: EnvironmentModuleRole,
        known_name: ModuleName,
        activated_name: ModuleName,
    },
}

impl fmt::Display for SemanticProgramInputError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::DuplicateActivatedRole { role } => write!(
                formatter,
                "environment role `{}` is activated more than once",
                role.stable_name(),
            ),
            Self::ActivatedEnvironmentRoleHasNoSourceChunk { role } => write!(
                formatter,
                "activated environment role `{}` has no parsed source chunk",
                role.stable_name(),
            ),
            Self::ConflictingEnvironmentSourcePartRoles {
                source,
                public_role,
                private_role,
            } => write!(
                formatter,
                "environment source #{} is both public interface source for `{}` and private implementation source for `{}`",
                source.index(),
                public_role.stable_name(),
                private_role.stable_name(),
            ),
            Self::DuplicateKnownRole { role } => write!(
                formatter,
                "environment role `{}` appears more than once in the known catalog",
                role.stable_name(),
            ),
            Self::DuplicateKnownName { name, .. } => write!(
                formatter,
                "environment module name `{name}` identifies more than one role",
            ),
            Self::DuplicateAvailableRole { role } => write!(
                formatter,
                "environment role `{}` is available more than once",
                role.stable_name(),
            ),
            Self::AvailableRoleUnknown { role } => write!(
                formatter,
                "available environment role `{}` is absent from the known catalog",
                role.stable_name(),
            ),
            Self::AvailableRoleMissingTargetCapability {
                role,
                target_configuration,
            } => write!(
                formatter,
                "environment role `{}` is unavailable for target configuration `{target_configuration}`",
                role.stable_name(),
            ),
            Self::DuplicateAutomaticImportRole { role } => write!(
                formatter,
                "environment role `{}` is automatically imported more than once",
                role.stable_name(),
            ),
            Self::ActivatedRoleUnavailable { role } => write!(
                formatter,
                "activated environment role `{}` is not available",
                role.stable_name(),
            ),
            Self::AutomaticImportRoleUnavailable { role } => write!(
                formatter,
                "automatically imported environment role `{}` is not available",
                role.stable_name(),
            ),
            Self::AutomaticImportRoleNotActivated { role } => write!(
                formatter,
                "automatically imported environment role `{}` is not activated",
                role.stable_name(),
            ),
            Self::ActivatedNameMismatch {
                role,
                known_name,
                activated_name,
            } => write!(
                formatter,
                "activated environment role `{}` uses module name `{}` instead of known name `{}`",
                role.stable_name(),
                activated_name.as_str(),
                known_name.as_str(),
            ),
        }
    }
}

impl Error for SemanticProgramInputError {}

/// Failure of the structured semantic-program checking boundary.
#[derive(Debug)]
pub enum SemanticProgramCheckError {
    /// Trusted integration input violated its typed inventory contract.
    InvalidInput(SemanticProgramInputError),
    /// Kernel, prelude, environment, or primary Lace source was invalid.
    Semantic(SemanticError),
}

impl fmt::Display for SemanticProgramCheckError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidInput(error) => {
                write!(formatter, "invalid semantic program input: {error}")
            }
            Self::Semantic(error) => error.fmt(formatter),
        }
    }
}

impl Error for SemanticProgramCheckError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::InvalidInput(error) => Some(error),
            Self::Semantic(error) => Some(error),
        }
    }
}

/// Preallocated identities for every module admitted to one checker.
///
/// Identity allocation precedes scope construction so a root scope can record
/// its semantic owner at the instant it is created.
#[derive(Clone, Debug)]
pub(crate) struct SemanticModuleLayout {
    pub(crate) program: SemanticProgramID,
    pub(crate) kernel: ModuleID,
    pub(crate) prelude: Option<ModuleID>,
    pub(crate) environment: Vec<(EnvironmentModuleRole, ModuleID)>,
    pub(crate) primary: ModuleID,
}

impl SemanticModuleLayout {
    pub(crate) fn new(
        program: SemanticProgramID,
        has_prelude: bool,
        environment_roles: impl IntoIterator<Item = EnvironmentModuleRole>,
    ) -> Self {
        let kernel = ModuleID::new(program, 0);
        let mut next_index = 1;
        let prelude = has_prelude.then(|| {
            let id = ModuleID::new(program, next_index);
            next_index += 1;
            id
        });
        let environment = environment_roles
            .into_iter()
            .map(|role| {
                let id = ModuleID::new(program, next_index);
                next_index += 1;
                (role, id)
            })
            .collect();
        let primary = ModuleID::new(program, next_index);

        Self {
            program,
            kernel,
            prelude,
            environment,
            primary,
        }
    }

    pub(crate) fn module_count(&self) -> usize {
        self.primary.index() + 1
    }

    pub(crate) fn environment_id(&self, role: EnvironmentModuleRole) -> Option<ModuleID> {
        self.environment
            .iter()
            .find_map(|(candidate, id)| (*candidate == role).then_some(*id))
    }
}

/// One source or environment-policy contribution to a checked import edge.
///
/// Provenance explains why an edge exists without becoming its identity. Two
/// written declarations and automatic policy may all contribute to the same
/// exact importer/target pair.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CheckedModuleImportProvenance {
    /// A source import retained with both declaration and name coordinates.
    Explicit {
        origin: SourceSyntaxOrigin,
        module_name_span: Span,
    },
    /// Primary-source visibility requested by one compiler environment role.
    Automatic { role: EnvironmentModuleRole },
}

/// One canonical direct module-namespace edge.
///
/// The target name is presentation and direct-namespace lookup data. Exact
/// `ModuleID` endpoints remain the semantic identity; provider reachability may
/// cross this edge transitively without turning the target's own imports into
/// namespace reexports.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedModuleImportEdge {
    importer: ModuleID,
    imported: ModuleID,
    module_name: ModuleName,
    provenances: Vec<CheckedModuleImportProvenance>,
}

impl CheckedModuleImportEdge {
    /// Returns the logical module whose namespace contains this import.
    pub fn importer(&self) -> ModuleID {
        self.importer
    }

    /// Returns the exact imported logical module.
    pub fn imported(&self) -> ModuleID {
        self.imported
    }

    /// Returns the canonical source-facing target name.
    pub fn module_name(&self) -> &ModuleName {
        &self.module_name
    }

    /// Returns every distinct reason this canonical edge exists.
    pub fn provenances(&self) -> &[CheckedModuleImportProvenance] {
        &self.provenances
    }
}

/// One already-resolved contribution used to assemble the public graph.
pub(crate) struct ResolvedModuleImportContribution {
    pub(crate) importer: ModuleID,
    pub(crate) imported: ModuleID,
    pub(crate) module_name: ModuleName,
    pub(crate) provenance: CheckedModuleImportProvenance,
}

/// Program-owned direct module imports, canonicalized by exact endpoints.
///
/// This graph owns module namespace visibility. It deliberately does not add
/// imported declarations to lexical scopes and does not expose transitive
/// targets through [`Self::visible_module`]. The adjacent provider-closure
/// store is the only consumer that computes a transitive relation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedModuleImportGraph {
    program: SemanticProgramID,
    edges: Vec<CheckedModuleImportEdge>,
    edge_by_endpoints: HashMap<(ModuleID, ModuleID), usize>,
    edges_by_importer: HashMap<ModuleID, Vec<usize>>,
    visible_by_name: HashMap<ModuleID, HashMap<String, ModuleID>>,
}

impl CheckedModuleImportGraph {
    pub(crate) fn from_contributions(
        program: SemanticProgramID,
        contributions: impl IntoIterator<Item = ResolvedModuleImportContribution>,
    ) -> Self {
        let mut graph = Self::empty(program);

        for contribution in contributions {
            assert!(
                contribution.importer.belongs_to(program)
                    && contribution.imported.belongs_to(program),
                "checked import endpoints must share the graph owner",
            );
            let endpoints = (contribution.importer, contribution.imported);
            if let Some(index) = graph.edge_by_endpoints.get(&endpoints).copied() {
                let edge = &mut graph.edges[index];
                assert_eq!(
                    edge.module_name, contribution.module_name,
                    "one imported identity must retain one canonical module name",
                );
                if !edge.provenances.contains(&contribution.provenance) {
                    edge.provenances.push(contribution.provenance);
                }
                continue;
            }

            let index = graph.edges.len();
            assert!(
                graph
                    .visible_by_name
                    .entry(contribution.importer)
                    .or_default()
                    .insert(
                        contribution.module_name.as_str().to_owned(),
                        contribution.imported,
                    )
                    .is_none(),
                "one module namespace name must select at most one exact target",
            );
            graph.edge_by_endpoints.insert(endpoints, index);
            graph
                .edges_by_importer
                .entry(contribution.importer)
                .or_default()
                .push(index);
            graph.edges.push(CheckedModuleImportEdge {
                importer: contribution.importer,
                imported: contribution.imported,
                module_name: contribution.module_name,
                provenances: vec![contribution.provenance],
            });
        }

        graph
    }

    pub(crate) fn empty(program: SemanticProgramID) -> Self {
        Self {
            program,
            edges: Vec::new(),
            edge_by_endpoints: HashMap::new(),
            edges_by_importer: HashMap::new(),
            visible_by_name: HashMap::new(),
        }
    }

    /// Returns one canonical edge by exact endpoints.
    pub fn edge(&self, importer: ModuleID, imported: ModuleID) -> Option<&CheckedModuleImportEdge> {
        (importer.belongs_to(self.program) && imported.belongs_to(self.program))
            .then(|| self.edge_by_endpoints.get(&(importer, imported)))
            .flatten()
            .map(|index| &self.edges[*index])
    }

    /// Iterates direct imports of one exact owner in contribution order.
    pub fn direct_imports(
        &self,
        importer: ModuleID,
    ) -> impl Iterator<Item = &CheckedModuleImportEdge> {
        self.edges_by_importer
            .get(&importer)
            .into_iter()
            .flatten()
            .map(|index| &self.edges[*index])
    }

    /// Resolves one direct module namespace without following reexport paths.
    pub fn visible_module(&self, importer: ModuleID, name: &str) -> Option<ModuleID> {
        importer
            .belongs_to(self.program)
            .then(|| {
                self.visible_by_name
                    .get(&importer)
                    .and_then(|visible| visible.get(name))
                    .copied()
            })
            .flatten()
    }

    /// Iterates every canonical direct edge in deterministic contribution order.
    pub fn iter(&self) -> impl ExactSizeIterator<Item = &CheckedModuleImportEdge> {
        self.edges.iter()
    }
}

/// Modules allowed to contribute provider-sensitive semantics to one owner.
///
/// A closure is distinct from both lexical scope ancestry and physical source
/// providers. Its modules contribute non-lexical facilities such as operator
/// metadata, operator callables, conformances, and implicit conversions. The
/// import-free base contains only the optional prelude and owner. Checked direct
/// import edges extend it transitively without changing ordinary lexical lookup.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModuleProviderClosure {
    id: ModuleProviderClosureID,
    owner: ModuleID,
    provider_modules: Box<[ModuleID]>,
}

impl ModuleProviderClosure {
    /// Returns this closure's owner-qualified semantic identity.
    pub fn id(&self) -> ModuleProviderClosureID {
        self.id
    }

    /// Returns the logical module whose use sites select this closure.
    pub fn owner(&self) -> ModuleID {
        self.owner
    }

    /// Returns visible provider modules in deterministic presentation order.
    ///
    /// Order is presentation data only. It cannot rank candidates, resolve a
    /// duplicate, or imply lexical shadowing.
    pub fn provider_modules(&self) -> &[ModuleID] {
        &self.provider_modules
    }
}

/// Immutable provider-closure inventory for one semantic-program revision.
///
/// The store is the single owner of module-level provider visibility. Operator,
/// conformance, and conversion subsystems may project their own indexed facts
/// through these closures, but none may independently reconstruct base or
/// transitive import policy.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModuleProviderClosureStore {
    program: SemanticProgramID,
    closures: Vec<ModuleProviderClosure>,
    closure_by_owner: HashMap<ModuleID, ModuleProviderClosureID>,
}

impl ModuleProviderClosureStore {
    /// Builds import-free closures before indexed source can resolve edges.
    pub(crate) fn from_layout(layout: &SemanticModuleLayout) -> Self {
        Self::from_imports(layout, &CheckedModuleImportGraph::empty(layout.program))
    }

    /// Builds every transitive provider closure from checked direct imports.
    ///
    /// Dense module identity determines presentation order only. Candidate
    /// ranking remains forbidden, while a visited set makes cycles and diamonds
    /// contribute each reachable provider exactly once.
    pub(crate) fn from_imports(
        layout: &SemanticModuleLayout,
        imports: &CheckedModuleImportGraph,
    ) -> Self {
        assert_eq!(
            imports.program, layout.program,
            "provider closures and checked imports must share one owner",
        );
        let mut closures = Vec::new();
        let mut closure_by_owner = HashMap::new();
        let owners = layout
            .prelude
            .into_iter()
            .chain(layout.environment.iter().map(|(_, module)| *module))
            .chain(std::iter::once(layout.primary));

        for owner in owners {
            let mut reachable = HashSet::new();
            collect_transitive_imports(imports, owner, &mut reachable);
            reachable.remove(&layout.kernel);
            reachable.remove(&owner);
            if let Some(prelude) = layout.prelude {
                reachable.remove(&prelude);
            }
            let mut imported = reachable.into_iter().collect::<Vec<_>>();
            imported.sort_unstable_by_key(|module| module.index());

            let mut provider_modules = Vec::with_capacity(imported.len() + 2);
            if let Some(prelude) = layout.prelude {
                provider_modules.push(prelude);
            }
            provider_modules.extend(imported);
            if Some(owner) != layout.prelude {
                provider_modules.push(owner);
            }
            let id = ModuleProviderClosureID::new(layout.program, closures.len());
            closures.push(ModuleProviderClosure {
                id,
                owner,
                provider_modules: provider_modules.into_boxed_slice(),
            });
            assert!(
                closure_by_owner.insert(owner, id).is_none(),
                "one logical module must own exactly one provider closure",
            );
        }

        let store = Self {
            program: layout.program,
            closures,
            closure_by_owner,
        };
        store.assert_invariants(layout, imports);
        store
    }

    /// Resolves an owner-qualified provider-closure identity.
    pub fn closure(&self, id: ModuleProviderClosureID) -> Option<&ModuleProviderClosure> {
        id.belongs_to(self.program)
            .then(|| self.closures.get(id.index()))
            .flatten()
    }

    /// Returns the provider closure selected by one logical module.
    pub fn closure_for_module(&self, module: ModuleID) -> Option<&ModuleProviderClosure> {
        module
            .belongs_to(self.program)
            .then(|| self.closure_by_owner.get(&module))
            .flatten()
            .and_then(|closure| self.closure(*closure))
    }

    /// Returns every provider closure in deterministic owner order.
    pub fn iter(&self) -> impl ExactSizeIterator<Item = &ModuleProviderClosure> {
        self.closures.iter()
    }

    /// Derives checked provider visibility from an exact lexical scope owner.
    ///
    /// This is the only constructor for [`ProviderVisibilityContext`]. Looking
    /// up both facts together makes a mismatched scope/closure pair impossible
    /// for clients to manufacture.
    pub(crate) fn visibility_context(
        &self,
        declarations: &DeclarationIndex,
        lexical_scope: ScopeID,
    ) -> Option<ProviderVisibilityContext> {
        let module = declarations.scope(lexical_scope)?.owning_module();
        let closure = self.closure_for_module(module)?;
        Some(ProviderVisibilityContext {
            lexical_scope,
            module_closure: closure.id,
        })
    }

    fn assert_invariants(&self, layout: &SemanticModuleLayout, imports: &CheckedModuleImportGraph) {
        assert!(
            self.closures.iter().enumerate().all(|(index, closure)| {
                closure.id.belongs_to(self.program)
                    && closure.id.index() == index
                    && closure.owner.belongs_to(self.program)
                    && closure
                        .provider_modules
                        .iter()
                        .all(|module| module.belongs_to(self.program) && *module != layout.kernel)
                    && closure
                        .provider_modules
                        .iter()
                        .filter(|module| **module == closure.owner)
                        .count()
                        == 1
                    && closure
                        .provider_modules
                        .iter()
                        .copied()
                        .collect::<HashSet<_>>()
                        .len()
                        == closure.provider_modules.len()
            }),
            "provider closures must be dense, owner-qualified, kernel-free, and duplicate-free",
        );
        assert_eq!(
            self.closure_by_owner.len(),
            self.closures.len(),
            "provider closure ownership must be bijective",
        );
        assert!(
            self.closures.iter().all(|closure| {
                let mut expected = HashSet::new();
                collect_transitive_imports(imports, closure.owner, &mut expected);
                expected.remove(&layout.kernel);
                expected.insert(closure.owner);
                if let Some(prelude) = layout.prelude {
                    expected.insert(prelude);
                }
                self.closure_by_owner.get(&closure.owner) == Some(&closure.id)
                    && expected.len() == closure.provider_modules.len()
                    && closure
                        .provider_modules
                        .iter()
                        .all(|module| expected.contains(module))
            }),
            "provider closures must contain exactly prelude, transitive imports, and owner",
        );
    }
}

fn collect_transitive_imports(
    imports: &CheckedModuleImportGraph,
    module: ModuleID,
    reachable: &mut HashSet<ModuleID>,
) {
    for edge in imports.direct_imports(module) {
        if reachable.insert(edge.imported()) {
            collect_transitive_imports(imports, edge.imported(), reachable);
        }
    }
}

/// Checked lexical and module-provider visibility for one semantic use site.
///
/// Lexical scope remains necessary for nested declarations and local generic
/// evidence. The module closure separately identifies non-lexical provider
/// contributions. Values are created only by checked scope lookup through
/// [`ModuleProviderClosureStore`].
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ProviderVisibilityContext {
    lexical_scope: ScopeID,
    module_closure: ModuleProviderClosureID,
}

impl ProviderVisibilityContext {
    /// Returns the innermost lexical scope visible to the requesting use site.
    pub fn lexical_scope(self) -> ScopeID {
        self.lexical_scope
    }

    /// Returns the exact module-provider closure visible at this use site.
    pub fn module_closure(self) -> ModuleProviderClosureID {
        self.module_closure
    }
}

/// Stable logical spelling used to present a module to diagnostics and tools.
///
/// Spelling is not module identity. Import resolution matches it against the
/// environment catalog and retains it on an exact checked edge; qualified
/// lookup then consumes the resolved [`ModuleID`] rather than matching the
/// spelling again.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct ModuleName(Box<str>);

impl ModuleName {
    /// Copies one logical module spelling into program-owned storage.
    pub fn new(name: impl Into<Box<str>>) -> Self {
        Self(name.into())
    }

    /// Returns the source-facing spelling without conferring identity.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

/// Compiler-selected role of an environment module.
///
/// `Core` and `UTF8` identify target-independent ordinary language vocabulary
/// and are automatic in both compiler test profiles. C and POSIX identify
/// explicit-import component shells made conditionally available by the hosted
/// test profile when its selected target supplies the corresponding ABI facts.
/// Their source declarations remain ordinary except where a separately
/// authenticated compiler-owned role, such as Core's structural Array claim,
/// grants one narrowly specified semantic privilege.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum EnvironmentModuleRole {
    /// Exact role of the compiler-distributed ordinary Core module.
    Core,
    /// Exact role of the compiler-distributed UTF8 namespace.
    UTF8,
    /// Exact role of the compiler-distributed C interoperability module.
    C,
    /// Exact role of the compiler-distributed POSIX platform module.
    POSIX,
}

impl EnvironmentModuleRole {
    /// Returns the stable lowercase key used for internal encoding and linkage.
    ///
    /// This compiler-controlled discriminator may enter persistent IR and
    /// nominal linkage names. It is not the source module spelling; user-facing
    /// import diagnostics must use the [`ModuleName`] retained in the catalog.
    pub const fn stable_name(self) -> &'static str {
        match self {
            Self::Core => "core",
            Self::UTF8 => "utf8",
            Self::C => "c",
            Self::POSIX => "posix",
        }
    }

    /// Returns the architecture class independently of this exact role.
    pub const fn kind(self) -> EnvironmentModuleKind {
        match self {
            Self::Core => EnvironmentModuleKind::Core,
            Self::UTF8 => EnvironmentModuleKind::Core,
            Self::C => EnvironmentModuleKind::Foreign,
            Self::POSIX => EnvironmentModuleKind::Platform,
        }
    }
}

/// Architecture class of a compiler-known environment module.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum EnvironmentModuleKind {
    /// Compiler-distributed language facilities independent of foreign or OS APIs.
    Core,
    /// Unsafe or low-level interoperability with a foreign-language ABI.
    Foreign,
    /// Facilities whose contracts are selected by an operating-system platform.
    Platform,
}

/// Typed catalog entry for a known environment module not necessarily selected.
///
/// Import resolution consumes this catalog to distinguish a known-but-
/// unavailable component from an unknown spelling without pretending either
/// one has an activated semantic identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct KnownEnvironmentModule {
    role: EnvironmentModuleRole,
    name: ModuleName,
}

impl KnownEnvironmentModule {
    /// Records one role and its source-facing module spelling.
    pub fn new(role: EnvironmentModuleRole, name: impl Into<Box<str>>) -> Self {
        Self {
            role,
            name: ModuleName::new(name),
        }
    }

    /// Returns the stable environment role.
    pub fn role(&self) -> EnvironmentModuleRole {
        self.role
    }

    /// Returns this catalog entry's architecture class.
    pub fn kind(&self) -> EnvironmentModuleKind {
        self.role.kind()
    }

    /// Returns the spelling future import resolution will match.
    pub fn name(&self) -> &ModuleName {
        &self.name
    }
}

/// Describes why a logical module participates in one semantic program.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CheckedModuleProvenance {
    /// Irreducible declarations authenticated by the compiler kernel gate.
    Kernel,
    /// Ordinary Lace declarations supplied as the compiler prelude.
    Prelude,
    /// A compiler-selected environment component with one exact role.
    Environment(EnvironmentModuleRole),
    /// The source module requested as this compilation's presentation root.
    PrimarySource,
}

/// One physical syntax contribution to a logical module.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ModuleSourceChunk {
    code_block_index: usize,
    span: Span,
    environment_part_role: Option<EnvironmentModuleSourcePartRole>,
}

impl ModuleSourceChunk {
    pub(crate) fn new(code_block_index: usize, span: Span) -> Self {
        Self {
            code_block_index,
            span,
            environment_part_role: None,
        }
    }

    pub(crate) fn environment_part(
        code_block_index: usize,
        span: Span,
        role: EnvironmentModuleSourcePartRole,
    ) -> Self {
        Self {
            code_block_index,
            span,
            environment_part_role: Some(role),
        }
    }

    /// Returns the source-document-local code-block index.
    pub fn code_block_index(self) -> usize {
        self.code_block_index
    }

    /// Returns the exact physical source extent of this contribution.
    pub fn span(self) -> Span {
        self.span
    }

    /// Returns the explicit component-part role for environment source.
    pub fn part_role(self) -> Option<EnvironmentModuleSourcePartRole> {
        self.environment_part_role
    }
}

/// Atomically checked facts and HIR membership for one logical module.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedModule {
    id: ModuleID,
    name: ModuleName,
    provenance: CheckedModuleProvenance,
    declaration_scope: ScopeID,
    source_chunks: Box<[ModuleSourceChunk]>,
    exported_declarations: Box<[DeclRef]>,
    hir: Option<HIRModule>,
}

impl CheckedModule {
    pub(crate) fn new(
        id: ModuleID,
        name: ModuleName,
        provenance: CheckedModuleProvenance,
        declaration_scope: ScopeID,
        source_chunks: Box<[ModuleSourceChunk]>,
        exported_declarations: Box<[DeclRef]>,
        hir: Option<HIRModule>,
    ) -> Self {
        Self {
            id,
            name,
            provenance,
            declaration_scope,
            source_chunks,
            exported_declarations,
            hir,
        }
    }

    /// Returns this module's owner-qualified semantic identity.
    pub fn id(&self) -> ModuleID {
        self.id
    }

    /// Returns this module's presentation spelling.
    pub fn name(&self) -> &ModuleName {
        &self.name
    }

    /// Returns the typed source role by which this module entered the program.
    pub fn provenance(&self) -> CheckedModuleProvenance {
        self.provenance
    }

    /// Returns the root declaration scope owned by this module.
    pub fn declaration_scope(&self) -> ScopeID {
        self.declaration_scope
    }

    /// Returns physical syntax contributions in supplied presentation order.
    pub fn source_chunks(&self) -> &[ModuleSourceChunk] {
        &self.source_chunks
    }

    /// Returns declarations admitted to cross-module member lookup.
    ///
    /// This inventory is formed after source indexing, before publication of
    /// the checked program. Private implementation declarations are absent,
    /// rather than retained with a flag that every client would need to honor.
    pub fn exported_declarations(&self) -> &[DeclRef] {
        &self.exported_declarations
    }

    /// Returns this module's checked HIR membership, when it has ordinary HIR.
    ///
    /// Kernel declarations use their dedicated trusted registry instead of
    /// pretending to be ordinary Lace HIR, so the kernel module returns `None`.
    pub fn hir(&self) -> Option<&HIRModule> {
        self.hir.as_ref()
    }
}

/// Dense same-program inventory of every logical module admitted to checking.
#[derive(Debug, Eq, PartialEq)]
pub struct CheckedModuleInventory {
    program: SemanticProgramID,
    modules: Vec<CheckedModule>,
    kernel: ModuleID,
    prelude: Option<ModuleID>,
    environment: HashMap<EnvironmentModuleRole, ModuleID>,
    primary: ModuleID,
    module_imports: CheckedModuleImportGraph,
    provider_closures: ModuleProviderClosureStore,
    known_environment_modules: Box<[KnownEnvironmentModule]>,
    available_environment_modules: Box<[EnvironmentModuleRole]>,
    automatic_environment_imports: Box<[EnvironmentModuleRole]>,
}

impl CheckedModuleInventory {
    #[allow(
        clippy::too_many_arguments,
        reason = "construction seals the independently validated module-ownership and environment-policy axes"
    )]
    pub(crate) fn new(
        program: SemanticProgramID,
        modules: Vec<CheckedModule>,
        kernel: ModuleID,
        prelude: Option<ModuleID>,
        environment: HashMap<EnvironmentModuleRole, ModuleID>,
        primary: ModuleID,
        module_imports: CheckedModuleImportGraph,
        provider_closures: ModuleProviderClosureStore,
        known_environment_modules: Box<[KnownEnvironmentModule]>,
        available_environment_modules: Box<[EnvironmentModuleRole]>,
        automatic_environment_imports: Box<[EnvironmentModuleRole]>,
    ) -> Self {
        assert!(
            modules
                .iter()
                .enumerate()
                .all(|(index, module)| module.id.belongs_to(program) && module.id.index() == index),
            "checked modules must form a dense same-program arena",
        );
        assert!(
            kernel.belongs_to(program)
                && primary.belongs_to(program)
                && prelude.is_none_or(|module| module.belongs_to(program))
                && environment
                    .values()
                    .all(|module| module.belongs_to(program)),
            "every distinguished module role must belong to the inventory owner",
        );
        assert!(
            [Some(kernel), Some(primary), prelude]
                .into_iter()
                .flatten()
                .chain(environment.values().copied())
                .all(|module| module.index() < modules.len()),
            "every distinguished module handle must resolve inside the dense arena",
        );
        let mut distinguished = HashSet::from([kernel, primary]);
        assert!(
            prelude.is_none_or(|module| distinguished.insert(module))
                && environment
                    .values()
                    .all(|module| distinguished.insert(*module)),
            "distinguished module roles must resolve to distinct identities",
        );
        assert_eq!(
            modules[kernel.index()].provenance,
            CheckedModuleProvenance::Kernel,
            "the kernel handle must resolve to kernel provenance",
        );
        assert_eq!(
            modules[primary.index()].provenance,
            CheckedModuleProvenance::PrimarySource,
            "the primary handle must resolve to primary-source provenance",
        );
        if let Some(prelude) = prelude {
            assert_eq!(
                modules[prelude.index()].provenance,
                CheckedModuleProvenance::Prelude,
                "the prelude handle must resolve to prelude provenance",
            );
        }
        for (role, module) in &environment {
            assert_eq!(
                modules[module.index()].provenance,
                CheckedModuleProvenance::Environment(*role),
                "each environment handle must resolve to its exact role provenance",
            );
        }
        assert_eq!(
            environment.len(),
            modules
                .iter()
                .filter(|module| matches!(
                    module.provenance,
                    CheckedModuleProvenance::Environment(_)
                ))
                .count(),
            "the environment role map must be bijective with environment module records",
        );
        for module in &modules {
            match module.provenance {
                CheckedModuleProvenance::Kernel => {
                    assert_eq!(
                        module.id, kernel,
                        "exactly the kernel handle may claim kernel provenance",
                    );
                    assert!(
                        module.hir.is_none(),
                        "kernel declarations use their authenticated registry instead of ordinary HIR",
                    );
                }
                CheckedModuleProvenance::Prelude => {
                    assert_eq!(
                        Some(module.id),
                        prelude,
                        "only the prelude handle may claim prelude provenance",
                    );
                    assert_eq!(module.hir.as_ref().map(HIRModule::module), Some(module.id));
                }
                CheckedModuleProvenance::Environment(role) => {
                    assert_eq!(
                        environment.get(&role),
                        Some(&module.id),
                        "each environment record must be claimed by its exact role map entry",
                    );
                    assert_eq!(module.hir.as_ref().map(HIRModule::module), Some(module.id));
                }
                CheckedModuleProvenance::PrimarySource => {
                    assert_eq!(
                        module.id, primary,
                        "exactly the primary handle may claim primary provenance",
                    );
                    assert_eq!(module.hir.as_ref().map(HIRModule::module), Some(module.id));
                }
            }
        }
        assert_eq!(
            module_imports.program, program,
            "the checked import graph must share the inventory owner",
        );
        assert!(module_imports.iter().all(|edge| {
            edge.importer != kernel
                && edge.imported != kernel
                && edge.importer.index() < modules.len()
                && edge.imported.index() < modules.len()
                && modules[edge.imported.index()].name == edge.module_name
        }), "checked imports must join ordinary inventory members under the target's canonical name");
        assert!(
            automatic_environment_imports.iter().all(|role| {
                let target = environment
                    .get(role)
                    .expect("every automatic-import role has an activated module");
                module_imports.edge(primary, *target).is_some_and(|edge| {
                    edge.provenances()
                        .contains(&CheckedModuleImportProvenance::Automatic { role: *role })
                })
            }),
            "every retained automatic-import policy must have one effective primary edge",
        );
        assert_eq!(
            provider_closures.program, program,
            "the provider-closure store must share the checked inventory owner",
        );
        assert!(
            provider_closures.closure_for_module(kernel).is_none(),
            "the authenticated kernel cannot acquire ordinary provider visibility",
        );
        assert!(
            modules
                .iter()
                .filter(|module| module.id != kernel)
                .all(|module| provider_closures.closure_for_module(module.id).is_some()),
            "every ordinary checked module must own one provider closure",
        );
        assert_eq!(
            provider_closures.iter().len(),
            modules.len() - 1,
            "provider closure ownership must be bijective with ordinary modules",
        );

        Self {
            program,
            modules,
            kernel,
            prelude,
            environment,
            primary,
            module_imports,
            provider_closures,
            known_environment_modules,
            available_environment_modules,
            automatic_environment_imports,
        }
    }

    /// Returns the semantic-program revision that owns this inventory.
    pub(crate) fn program(&self) -> SemanticProgramID {
        self.program
    }

    /// Resolves an owner-qualified module identity.
    pub fn module(&self, id: ModuleID) -> Option<&CheckedModule> {
        id.belongs_to(self.program)
            .then(|| self.modules.get(id.index()))
            .flatten()
    }

    /// Returns every admitted module in dense identity order.
    pub fn iter(&self) -> impl ExactSizeIterator<Item = &CheckedModule> {
        self.modules.iter()
    }

    pub(crate) fn kernel_id(&self) -> ModuleID {
        self.kernel
    }

    pub(crate) fn prelude_id(&self) -> Option<ModuleID> {
        self.prelude
    }

    pub(crate) fn environment_id(&self, role: EnvironmentModuleRole) -> Option<ModuleID> {
        self.environment.get(&role).copied()
    }

    pub(crate) fn primary_id(&self) -> ModuleID {
        self.primary
    }

    /// Returns the immutable module-provider closure inventory.
    pub fn provider_closures(&self) -> &ModuleProviderClosureStore {
        &self.provider_closures
    }

    /// Returns canonical direct module imports and their complete provenance.
    pub fn module_imports(&self) -> &CheckedModuleImportGraph {
        &self.module_imports
    }

    /// Returns known environment components, including unavailable ones.
    pub fn known_environment_modules(&self) -> &[KnownEnvironmentModule] {
        &self.known_environment_modules
    }

    /// Returns modules the selected profile makes available for activation.
    ///
    /// Availability is source-free and does not imply that syntax was loaded,
    /// checked, or imported into any module.
    pub fn available_environment_modules(&self) -> &[EnvironmentModuleRole] {
        &self.available_environment_modules
    }

    /// Returns auto-import roles admitted to this successful inventory.
    ///
    /// Policy applies to the primary source module in this one-primary-module
    /// prototype. Compiler-distributed modules state their own dependencies.
    pub fn automatic_environment_imports(&self) -> &[EnvironmentModuleRole] {
        &self.automatic_environment_imports
    }
}
