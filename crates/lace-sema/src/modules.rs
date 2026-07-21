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
//! for an available role. Automatic import requests visibility for an available
//! role; until import edges are implemented, non-empty policy is rejected rather
//! than silently published as effective. No axis is a [`ModuleID`].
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
//! [`SemanticProgramInput`] borrows parser-owned chunks and validates trusted
//! integration structure before source checking. A checker then allocates one
//! dense, owner-qualified [`ModuleID`] per admitted logical module, creates its
//! root declaration scope, and aggregates every chunk into module-owned HIR.
//! The layout also builds the import-free provider closure for each ordinary
//! owner from its prelude and owner module. Constructing a visibility context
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

use lace_source::Span;
use lace_syntax::ModuleSyntax;

use crate::{
    DeclarationIndex, HIRModule, ModuleID, ModuleProviderClosureID, ParsedScrapSyntaxInput,
    PreludeSyntaxInput, ScopeID, SemanticError, SemanticProgramID,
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
}

impl<'syntax> EnvironmentModuleSyntaxInput<'syntax> {
    /// Associates ordinary Lace syntax with one compiler-selected environment role.
    pub fn new(role: EnvironmentModuleRole, module: LogicalModuleSyntaxInput<'syntax>) -> Self {
        Self { role, module }
    }

    /// Returns the exact compiler-selected environment role.
    pub fn role(&self) -> EnvironmentModuleRole {
        self.role
    }

    /// Returns the logical module syntax assigned to the role.
    pub fn module(&self) -> &LogicalModuleSyntaxInput<'syntax> {
        &self.module
    }
}

/// Structured component inventory for one atomic semantic check.
///
/// Activated environment modules carry source syntax. Known, available, and
/// automatically imported roles are explicit profile axes with validated subset
/// relationships: activated and automatic roles must be available, and every
/// available role must be known. [`Self::validate`] checks those integration
/// invariants without inspecting Lace source.
#[derive(Clone, Debug)]
pub struct SemanticProgramInput<'syntax> {
    prelude: Option<PreludeSyntaxInput<'syntax>>,
    environment_modules: &'syntax [EnvironmentModuleSyntaxInput<'syntax>],
    known_environment_modules: &'syntax [KnownEnvironmentModule],
    available_environment_modules: &'syntax [EnvironmentModuleRole],
    automatic_environment_imports: &'syntax [EnvironmentModuleRole],
    primary: LogicalModuleSyntaxInput<'syntax>,
    primary_scraps: ParsedScrapSyntaxInput<'syntax>,
}

impl<'syntax> SemanticProgramInput<'syntax> {
    /// Creates a semantic input with no requested environment auto-imports.
    pub fn new(
        prelude: Option<PreludeSyntaxInput<'syntax>>,
        environment_modules: &'syntax [EnvironmentModuleSyntaxInput<'syntax>],
        primary: LogicalModuleSyntaxInput<'syntax>,
        primary_scraps: ParsedScrapSyntaxInput<'syntax>,
    ) -> Self {
        Self {
            prelude,
            environment_modules,
            known_environment_modules: &[],
            available_environment_modules: &[],
            automatic_environment_imports: &[],
            primary,
            primary_scraps,
        }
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

    /// Requests environment auto-import policy for validation.
    ///
    /// The policy remains a distinct input axis, but a non-empty request is
    /// rejected until semantic checking can construct the promised visibility
    /// edges. It is never accepted and then silently ignored.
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
    /// Structural validation can inspect this request, but semantic checking
    /// rejects every non-empty policy until checked visibility edges exist.
    /// Consequently, the corresponding accessor on a successfully published
    /// [`CheckedModuleInventory`] currently returns an empty slice.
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
        Ok(())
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
    /// The automatic-import inventory repeats one role.
    DuplicateAutomaticImportRole { role: EnvironmentModuleRole },
    /// Activated syntax names a role unavailable under the selected profile.
    ActivatedRoleUnavailable { role: EnvironmentModuleRole },
    /// Automatic-import policy names a role unavailable under the selected profile.
    AutomaticImportRoleUnavailable { role: EnvironmentModuleRole },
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
    /// Valid automatic-import policy requires unsupported visibility edges.
    UnsupportedAutomaticImport { role: EnvironmentModuleRole },
    /// Kernel, prelude, environment, or primary Lace source was invalid.
    Semantic(SemanticError),
}

impl fmt::Display for SemanticProgramCheckError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidInput(error) => {
                write!(formatter, "invalid semantic program input: {error}")
            }
            Self::UnsupportedAutomaticImport { role } => write!(
                formatter,
                "automatic import of environment role `{}` is not implemented",
                role.stable_name(),
            ),
            Self::Semantic(error) => error.fmt(formatter),
        }
    }
}

impl Error for SemanticProgramCheckError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::InvalidInput(error) => Some(error),
            Self::UnsupportedAutomaticImport { .. } => None,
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

/// Modules allowed to contribute provider-sensitive semantics to one owner.
///
/// A closure is distinct from both lexical scope ancestry and physical source
/// providers. Its modules contribute non-lexical facilities such as operator
/// metadata, operator callables, conformances, and implicit conversions. The
/// current base closure contains only the optional prelude and the owner; the
/// follow-on import increment may extend this same representation with checked
/// transitive import edges.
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

    /// Returns visible provider modules in deterministic dependency order.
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
/// through these closures, but none may reconstruct prelude-plus-owner policy
/// independently.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModuleProviderClosureStore {
    program: SemanticProgramID,
    closures: Vec<ModuleProviderClosure>,
    closure_by_owner: HashMap<ModuleID, ModuleProviderClosureID>,
}

impl ModuleProviderClosureStore {
    /// Builds the import-free base closures admitted by one module layout.
    pub(crate) fn from_layout(layout: &SemanticModuleLayout) -> Self {
        let mut closures = Vec::new();
        let mut closure_by_owner = HashMap::new();
        let owners = layout
            .prelude
            .into_iter()
            .chain(layout.environment.iter().map(|(_, module)| *module))
            .chain(std::iter::once(layout.primary));

        for owner in owners {
            let mut provider_modules = Vec::with_capacity(2);
            if let Some(prelude) = layout.prelude {
                provider_modules.push(prelude);
            }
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
        store.assert_base_invariants(layout);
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

    fn assert_base_invariants(&self, layout: &SemanticModuleLayout) {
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
                let has_expected_providers = match layout.prelude {
                    Some(prelude) if prelude == closure.owner => {
                        closure.provider_modules.as_ref() == [prelude]
                    }
                    Some(prelude) => closure.provider_modules.as_ref() == [prelude, closure.owner],
                    None => closure.provider_modules.as_ref() == [closure.owner],
                };
                self.closure_by_owner.get(&closure.owner) == Some(&closure.id)
                    && has_expected_providers
            }),
            "base provider closures must contain exactly prelude plus owner",
        );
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
/// Spelling is not module identity and does not currently perform qualified
/// lookup. Import resolution will consume it in the follow-on module-graph
/// increment; semantic APIs use [`ModuleID`] meanwhile.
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
/// These role names reserve typed identities for structured semantic inputs;
/// this increment deliberately does not install C or POSIX source components
/// into any environment profile.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum EnvironmentModuleRole {
    /// Exact role of the planned compiler-distributed test core component.
    TestCore,
    /// Reserved identity for a future C interoperability module.
    C,
    /// Reserved identity for a future POSIX interoperability module.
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
            Self::TestCore => "test-core",
            Self::C => "c",
            Self::POSIX => "posix",
        }
    }

    /// Returns the architecture class independently of this exact role.
    pub const fn kind(self) -> EnvironmentModuleKind {
        match self {
            Self::TestCore => EnvironmentModuleKind::Core,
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
/// Import resolution is intentionally deferred. Retaining this catalog lets
/// that later phase distinguish a known-but-unavailable component from an
/// unknown module spelling without pretending the component is present.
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
}

impl ModuleSourceChunk {
    pub(crate) fn new(code_block_index: usize, span: Span) -> Self {
        Self {
            code_block_index,
            span,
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
}

/// Atomically checked facts and HIR membership for one logical module.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedModule {
    id: ModuleID,
    name: ModuleName,
    provenance: CheckedModuleProvenance,
    declaration_scope: ScopeID,
    source_chunks: Box<[ModuleSourceChunk]>,
    hir: Option<HIRModule>,
}

impl CheckedModule {
    pub(crate) fn new(
        id: ModuleID,
        name: ModuleName,
        provenance: CheckedModuleProvenance,
        declaration_scope: ScopeID,
        source_chunks: Box<[ModuleSourceChunk]>,
        hir: Option<HIRModule>,
    ) -> Self {
        Self {
            id,
            name,
            provenance,
            declaration_scope,
            source_chunks,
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
            provider_closures,
            known_environment_modules,
            available_environment_modules,
            automatic_environment_imports,
        }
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
    /// This is currently always empty because semantic checking rejects every
    /// non-empty request until it can construct the promised visibility edges.
    pub fn automatic_environment_imports(&self) -> &[EnvironmentModuleRole] {
        &self.automatic_environment_imports
    }
}
