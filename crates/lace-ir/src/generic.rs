//! Program-owned generic LIR.
//!
//! This module defines the representation on which generic lowering and
//! monomorphization will meet.  It intentionally does not share semantic IDs:
//! once a fact crosses into LIR, its identity and lifetime belong to the LIR
//! program.  Likewise, this layer preserves generic binders, substitutions,
//! compile-time terms, and conformance evidence instead of prematurely
//! translating them into backend symbols.
//!
//! Function bodies are typed control-flow graphs. Blocks have stable identities
//! owned by their exact function, while presentation order and optional display
//! names remain non-semantic. Branches pass ordered incoming operands to typed
//! block parameters: ordinary edges carry existing SSA values, while exact
//! enum-switch edges may produce logical payload slots. Later phases therefore
//! preserve value merging and pattern bindings without selecting memory layout.
//!
//! Direct `inout` parameters retain their transfer mode alongside the ordinary
//! entry SSA value. Their current place versions participate in joins and loop
//! carriers exactly like mutable locals. A function with any such parameter
//! returns one hidden structural tuple containing its logical result followed
//! by final `inout` values in source-parameter order; callers project that
//! outcome and rebuild prepared places only after normal return. This internal
//! state-threading convention promises neither an address nor a pointer ABI.
//!
//! Function types remain structural compile-time terms at this boundary. That
//! preserves their ordered, label- and passing-mode-sensitive identity through
//! specialization without claiming that executable function values, indirect
//! calls, or a native function-value ABI are available.
//! Structural product types use the same recursive term model without
//! acquiring declaration identities. Tuples retain their ordered logical
//! elements, while fixed Arrays retain one count term and one element type
//! rather than expanding `N` copies of that type. Their executable operations
//! retain logical operands, ordinals, the distinction between evaluating a
//! count base and merely designating a place, and reusable checked-index SSA
//! provenance for element reads and functional writeback. Generic LIR selects
//! no physical product layout: a symbolic Array count remains available for
//! specialization, and later phases decide whether a closed shape needs
//! storage at all.
//! Authenticated Core leaves follow the same logical-only rule. `Core.Byte`
//! crosses as one closed target-independent scalar without acquiring a target
//! carrier identity or C ABI meaning. `Core.String` remains distinct from both
//! scalars and pointers: its literal instruction owns exact immutable UTF-8
//! bytes and an explicit code-unit count, while count and code-unit
//! observations preserve the checked operand order and complete bounds
//! evidence. Calls, CFG parameters, and aggregate members transport that same
//! logical value without selecting a descriptor layout, exposing storage
//! identity, appending a terminator, or granting a foreign projection.
//! Call-scoped C byte regions deliberately avoid both the runtime type and
//! ordinary-call vocabularies. A dedicated foreign-call argument joins one
//! discriminated source descriptor with its start/count operands and the
//! identity of one earlier dominating same-source bounds check. Read-only
//! sources retain either a complete `Array<N, Byte>` value or a length-bearing
//! String value; mutable sources retain only a whole Array value and its
//! normal-return writeback. When Array `N` is rigid, bounds evidence retains
//! each literal independently so specialization can reject an impossible
//! closed instantiation. String instead always carries the descriptor-count
//! runtime obligation unless its literal extent discharged the check already.
//! This shape preserves source evaluation order without publishing a pointer,
//! aliased place, or capability value through locals, branches, ordinary calls,
//! or results.
//! Target-owned type identities follow the same metadata/runtime split.
//! Generic LIR preserves carriers and recursive `C.Ptr<T>` applications as
//! structural compile-time terms, while the authenticated declarations that
//! give those terms meaning live in separate, inert program inventories. A
//! symbolic runtime type may therefore close to a target-owned type without
//! losing its selected-target context. The later monomorphic seal admits the
//! initial C and POSIX integer identities together with opaque raw and
//! recursively typed pointer values, while retaining that exact target
//! description as the sole authority for their eventual ABI layout.
//!
//! Foreign functions require two identities at this boundary. Their ordinary
//! binding and declaration identities preserve the Lace callable selected by
//! semantic checking. A separate foreign-declaration identity owns the exact
//! symbol and ABI contract that later lowering needs. Keeping the two layers
//! joined, but distinct, prevents a compatible shared native symbol from
//! merging two logically different Lace declarations. The foreign inventory
//! remains inert until an executable call refers to one of its entries: it
//! supplies no function template, body, root, or native dependency by itself.
//!
//! Nominal structs follow the opposite identity rule: their arena identity, not
//! their field shape, determines type equality. Complete ordered definitions
//! retain logical field types and mutability. Generic LIR represents nominal
//! construction, field projection, and functional field update explicitly.
//! Updates produce rebuilt aggregate SSA values rather than implying mutable
//! storage; specialization and physical layout remain later-phase decisions.
//! Nominal enums likewise retain complete ordered cases and ordered payload
//! products under owner-qualified identities. A direct definition records its
//! exact source-ordered possible-case subset; a generic template records every
//! case as a conservative upper bound while preserving rigid payload types.
//! Construction and switching carry exact applied enum types, so publication
//! can instantiate those payload equations and refine availability at each SSA
//! occurrence. Construction retains exact slot/value pairs without selecting
//! a tag value, width, or payload storage. Exhaustive selection is an explicit
//! logical switch whose case groups form a complete disjoint partition of the
//! exact occurrence's possible cases. Payload-binding patterns stop at this
//! boundary until Generic LIR can represent extracted values. Empty nominal
//! enums instead support an evidence-bearing unreachable terminator, so
//! lowering never fabricates a value or destination for an impossible path.
//! Unconditional failure has a separate evidence shape. The authenticated
//! kernel trap remains an ordinary nullary call with a `Unit` result, followed
//! immediately by a dedicated `Trap` terminator. Keeping that terminator apart
//! from evidence-bearing empty-enum `Unreachable` prevents this layer from
//! inventing an uninhabited meaning for `Unit` while still making the absence
//! of a successor explicit.
//!
//! Program assembly is crate-private. Consumers receive immutable handles and
//! resolve them through [`GenericLIRProgram`], which makes ownership checks a
//! routine part of every lookup. A separate unpublished CFG builder represents
//! incomplete blocks; the program seal proves ownership, reachability, edge
//! typing, and dominance before any complete graph escapes.
//!

use std::collections::HashSet;
use std::sync::atomic::{AtomicU64, Ordering};

use lace_sema::{EnvironmentModuleRole, EnvironmentModuleSourcePartRole, ForeignByteRegionKind};
use lace_source::Span;
use lace_target::{
    ABIIntegerLayout, ForeignCallingConvention, LaceIntegerLayout, TargetDescription,
};

use crate::{
    GenericLIREnumCase, GenericLIREnumCaseID, GenericLIREnumDefinition, GenericLIREnumID,
    GenericLIREnumPayloadInitializer, GenericLIREnumPayloadSlot, GenericLIREnumPayloadSlotID,
    GenericLIRFieldID, GenericLIRStoredField, GenericLIRStructDefinition,
    GenericLIRStructFieldInitializer, GenericLIRStructID, LIRForeignABICompatibilitySignature,
    LIRForeignABILoweringSignature, LIRForeignABIParameterProjection, LIRForeignABIParameterSlot,
    LIRForeignABIResult, LIRForeignABIValueType, LIRForeignSymbolContract, LIRForeignSymbolName,
};

static NEXT_GENERIC_LIR_PROGRAM_ID: AtomicU64 = AtomicU64::new(1);

/// The logical transfer contract of one Lace-defined function parameter.
///
/// Generic, type-specialized, and monomorphic LIR retain this distinction even
/// though both cases cross each phase boundary as ordinary SSA values. `Inout`
/// identifies a caller value whose final callee version must be returned through
/// the hidden function outcome and written back to the prepared caller place.
/// It does not imply an address, pointer ABI, or aliasing permission.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum LIRParameterPassingMode {
    /// Transfers one ordinary value with no caller writeback.
    Value,
    /// Threads one synchronous exclusive place value through the call.
    Inout,
}

impl LIRParameterPassingMode {
    /// Returns the source-facing prefix that distinguishes this transfer mode.
    ///
    pub const fn source_prefix(self) -> &'static str {
        match self {
            Self::Value => "",
            Self::Inout => "inout ",
        }
    }
}

/// Compile-time effects that constrain how a callable may be invoked.
///
/// Effects remain part of callable and function-type identity below checked
/// HIR, but they never become an SSA value or native ABI operand. Keeping this
/// small value independent of semantic arenas lets validation and
/// specialization audit the contract without reaching back into type checking.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct LIRCallableEffects {
    requires_unsafe_authorization: bool,
}

impl LIRCallableEffects {
    /// Effects for an ordinary call that requires no explicit authorization.
    pub const SAFE: Self = Self {
        requires_unsafe_authorization: false,
    };

    /// Effects for a call that requires an exact source-level `unsafe` marker.
    pub const UNSAFE: Self = Self {
        requires_unsafe_authorization: true,
    };

    /// Reports whether an exact call must carry explicit unsafe authorization.
    pub const fn requires_unsafe_authorization(self) -> bool {
        self.requires_unsafe_authorization
    }
}

/// Source authorization retained for one already-resolved direct call.
///
/// The marker span is validation and diagnostic evidence. It is not an
/// executable operand and must not affect calling convention or runtime type.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LIRCallAuthorization {
    /// The call was written without an unsafe marker.
    Unmarked,
    /// The call was authorized by one exact source-level `unsafe` marker.
    ExplicitUnsafe {
        /// Source extent of the contextual marker.
        marker_span: Span,
    },
}

impl LIRCallAuthorization {
    /// Returns the explicit marker span, if source authorized this call.
    pub const fn marker_span(self) -> Option<Span> {
        match self {
            Self::Unmarked => None,
            Self::ExplicitUnsafe { marker_span } => Some(marker_span),
        }
    }

    /// Reports whether source explicitly authorized an unsafe call.
    pub const fn is_explicit(self) -> bool {
        matches!(self, Self::ExplicitUnsafe { .. })
    }
}

/// Identifies the arena that owns every handle in one generic LIR program.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct GenericLIRProgramID(u64);

macro_rules! define_arena_id {
    ($(#[$attribute:meta])* $name:ident) => {
        $(#[$attribute])*
        #[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
        pub struct $name {
            owner: GenericLIRProgramID,
            index: usize,
        }

        impl $name {
            pub(crate) const fn new(owner: GenericLIRProgramID, index: usize) -> Self {
                Self { owner, index }
            }

            /// Returns the stable arena index within the owning program.
            pub const fn index(self) -> usize {
                self.index
            }
        }
    };
}

define_arena_id!(
    /// Identifies a source module represented in generic LIR.
    GenericLIRModuleID
);
define_arena_id!(
    /// Identifies one authenticated target-carrier declaration retained as metadata.
    GenericLIRTargetCarrierDeclarationID
);
define_arena_id!(
    /// Identifies one authenticated target-pointer-constructor declaration retained as metadata.
    GenericLIRTargetPointerConstructorDeclarationID
);
define_arena_id!(
    /// Identifies one authenticated compiler-operation declaration retained as metadata.
    GenericLIRCompilerOperationDeclarationID
);
define_arena_id!(
    /// Identifies one checked foreign-function declaration retained as metadata.
    GenericLIRForeignFunctionDeclarationID
);
define_arena_id!(
    /// Identifies one logical named or anonymous declaration binding.
    GenericLIRBindingID
);
define_arena_id!(
    /// Identifies one exact declaration-content layer.
    GenericLIRDeclarationID
);
define_arena_id!(
    /// Identifies one generic function template.
    GenericLIRFunctionID
);
define_arena_id!(
    /// Identifies a generic wrapper around an inner declaration.
    GenericLIRGenericID
);
define_arena_id!(
    /// Identifies one compile-time parameter introduced by a generic wrapper.
    GenericLIRBinderID
);
define_arena_id!(
    /// Identifies a constraint imposed on a generic binder.
    GenericLIRConformanceRequirementID
);
define_arena_id!(
    /// Identifies a callable requirement declared by a protocol constructor.
    GenericLIRProtocolRequirementID
);
define_arena_id!(
    /// Identifies a structural compile-time term.
    GenericLIRCompileTimeTermID
);
define_arena_id!(
    /// Identifies an immutable chain of generic arguments and evidence.
    GenericLIRSubstitutionEnvironmentID
);
define_arena_id!(
    /// Identifies a protocol constructor before it is applied to a subject.
    GenericLIRProtocolConstructorID
);
define_arena_id!(
    /// Identifies a protocol proposition applied to a particular subject.
    GenericLIRProtocolPropositionID
);
define_arena_id!(
    /// Identifies complete evidence for one protocol proposition.
    GenericLIRConformanceWitnessID
);
define_arena_id!(
    /// Identifies one plain or conformance implementation body.
    GenericLIRImplementationID
);

/// Identifies a runtime SSA value within one generic function template.
///
/// The function handle transitively carries the program owner, while `index`
/// is unique among parameters, block parameters, and instruction results in
/// that function.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct GenericLIRValueID {
    function: GenericLIRFunctionID,
    index: usize,
}

impl GenericLIRValueID {
    pub(crate) const fn new(function: GenericLIRFunctionID, index: usize) -> Self {
        Self { function, index }
    }

    /// Returns the template in which this value is defined.
    pub const fn function(self) -> GenericLIRFunctionID {
        self.function
    }

    /// Returns the value's stable index within its template.
    pub const fn index(self) -> usize {
        self.index
    }
}

/// Identifies one basic block within an exact generic function template.
///
/// The allocation index is stable for the lifetime of the function and does
/// not depend on the block's position in a presentation vector. Branches use
/// this identity; an optional display name is only diagnostic metadata.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct GenericLIRBlockID {
    function: GenericLIRFunctionID,
    index: usize,
}

impl GenericLIRBlockID {
    pub(crate) const fn new(function: GenericLIRFunctionID, index: usize) -> Self {
        Self { function, index }
    }

    /// Returns the function template that owns this block.
    pub const fn function(self) -> GenericLIRFunctionID {
        self.function
    }

    /// Returns the block's stable allocation index within its function.
    pub const fn index(self) -> usize {
        self.index
    }
}

/// The self-contained generic representation of one checked Lace program.
///
/// Every cross-reference is an owner-qualified ID.  A resolver returns `None`
/// both for an out-of-range index and for a handle from another program.
#[derive(Debug)]
pub struct GenericLIRProgram {
    id: GenericLIRProgramID,
    target_description: TargetDescription,
    empty_environment: GenericLIRSubstitutionEnvironmentID,
    target_carrier_declarations: Vec<GenericLIRTargetCarrierDeclaration>,
    target_pointer_constructor_declarations: Vec<GenericLIRTargetPointerConstructorDeclaration>,
    compiler_operation_declarations: Vec<GenericLIRCompilerOperationDeclaration>,
    foreign_function_declarations: Vec<GenericLIRForeignFunctionDeclaration>,
    modules: Vec<GenericLIRModule>,
    bindings: Vec<GenericLIRBinding>,
    declarations: Vec<GenericLIRDeclaration>,
    enum_definitions: Vec<GenericLIREnumDefinition>,
    struct_definitions: Vec<GenericLIRStructDefinition>,
    functions: Vec<GenericLIRFunction>,
    generics: Vec<GenericLIRGeneric>,
    binders: Vec<GenericLIRBinder>,
    conformance_requirements: Vec<GenericLIRConformanceRequirement>,
    protocol_requirements: Vec<GenericLIRProtocolRequirement>,
    terms: Vec<GenericLIRCompileTimeTerm>,
    environments: Vec<GenericLIRSubstitutionEnvironment>,
    protocol_constructors: Vec<GenericLIRProtocolConstructor>,
    protocol_propositions: Vec<GenericLIRProtocolProposition>,
    conformance_witnesses: Vec<GenericLIRConformanceWitness>,
    implementations: Vec<GenericLIRImplementation>,
}

/// Arena contents passed across the crate-private construction boundary.
#[derive(Debug)]
pub(crate) struct GenericLIRProgramParts {
    pub(crate) target_description: TargetDescription,
    pub(crate) empty_environment: GenericLIRSubstitutionEnvironmentID,
    pub(crate) target_carrier_declarations: Vec<GenericLIRTargetCarrierDeclaration>,
    pub(crate) target_pointer_constructor_declarations:
        Vec<GenericLIRTargetPointerConstructorDeclaration>,
    pub(crate) compiler_operation_declarations: Vec<GenericLIRCompilerOperationDeclaration>,
    pub(crate) foreign_function_declarations: Vec<GenericLIRForeignFunctionDeclaration>,
    pub(crate) modules: Vec<GenericLIRModule>,
    pub(crate) bindings: Vec<GenericLIRBinding>,
    pub(crate) declarations: Vec<GenericLIRDeclaration>,
    pub(crate) enum_definitions: Vec<GenericLIREnumDefinition>,
    pub(crate) struct_definitions: Vec<GenericLIRStructDefinition>,
    pub(crate) functions: Vec<GenericLIRFunction>,
    pub(crate) generics: Vec<GenericLIRGeneric>,
    pub(crate) binders: Vec<GenericLIRBinder>,
    pub(crate) conformance_requirements: Vec<GenericLIRConformanceRequirement>,
    pub(crate) protocol_requirements: Vec<GenericLIRProtocolRequirement>,
    pub(crate) terms: Vec<GenericLIRCompileTimeTerm>,
    pub(crate) environments: Vec<GenericLIRSubstitutionEnvironment>,
    pub(crate) protocol_constructors: Vec<GenericLIRProtocolConstructor>,
    pub(crate) protocol_propositions: Vec<GenericLIRProtocolProposition>,
    pub(crate) conformance_witnesses: Vec<GenericLIRConformanceWitness>,
    pub(crate) implementations: Vec<GenericLIRImplementation>,
}

impl GenericLIRProgram {
    /// Allocates a fresh owner for a crate-private builder.
    pub(crate) fn fresh_id() -> GenericLIRProgramID {
        let id = NEXT_GENERIC_LIR_PROGRAM_ID
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |next| {
                next.checked_add(1)
            })
            .expect("generic LIR program identity space exhausted");

        GenericLIRProgramID(id)
    }

    /// Seals already validated arena contents into a read-only program.
    pub(crate) fn from_parts(id: GenericLIRProgramID, parts: GenericLIRProgramParts) -> Self {
        let program = Self {
            id,
            target_description: parts.target_description,
            empty_environment: parts.empty_environment,
            target_carrier_declarations: parts.target_carrier_declarations,
            target_pointer_constructor_declarations: parts.target_pointer_constructor_declarations,
            compiler_operation_declarations: parts.compiler_operation_declarations,
            foreign_function_declarations: parts.foreign_function_declarations,
            modules: parts.modules,
            bindings: parts.bindings,
            declarations: parts.declarations,
            enum_definitions: parts.enum_definitions,
            struct_definitions: parts.struct_definitions,
            functions: parts.functions,
            generics: parts.generics,
            binders: parts.binders,
            conformance_requirements: parts.conformance_requirements,
            protocol_requirements: parts.protocol_requirements,
            terms: parts.terms,
            environments: parts.environments,
            protocol_constructors: parts.protocol_constructors,
            protocol_propositions: parts.protocol_propositions,
            conformance_witnesses: parts.conformance_witnesses,
            implementations: parts.implementations,
        };

        program.assert_structural_invariants();
        program
    }

    /// Appends one validated source environment for planner white-box tests.
    ///
    /// Surface Lace cannot yet invoke a generic declaration nested in another
    /// generic declaration, so ordinary lowering contracts cannot construct a
    /// two-frame call occurrence. Keeping this hook test-only lets the planner
    /// exercise parent-frame closure without widening the production builder.
    #[cfg(test)]
    pub(crate) fn append_test_environment(
        &mut self,
        kind: GenericLIRSubstitutionEnvironmentKind,
    ) -> GenericLIRSubstitutionEnvironmentID {
        let id = GenericLIRSubstitutionEnvironmentID::new(self.id, self.environments.len());
        self.environments
            .push(GenericLIRSubstitutionEnvironment { id, kind });
        self.assert_structural_invariants();
        id
    }

    /// Replaces one function body for generic-CFG white-box contracts.
    ///
    /// This test-only hook lets malformed-CFG and specialized-construction
    /// contracts publish a builder-produced body through the same whole-program
    /// invariant seal without exposing mutation in production APIs.
    #[cfg(any(test, feature = "cfg-test-support"))]
    pub(crate) fn replace_test_function(&mut self, function: GenericLIRFunction) {
        let index = function.id().index();
        assert_eq!(
            self.functions
                .get(index)
                .expect("a replacement function belongs to this program")
                .id(),
            function.id(),
            "a replacement function preserves its exact program-owned identity"
        );
        self.functions[index] = function;
        self.assert_structural_invariants();
    }

    /// Replaces one function without repeating the Generic-LIR publication seal.
    ///
    /// Phase-boundary white-box tests use this narrower escape hatch to
    /// permute representation presentation that the current publisher
    /// canonicalizes, then prove a downstream phase still resolves stable
    /// identities rather than vector positions. The replacement must preserve
    /// every identity and semantic edge; malformed-IR contracts use the
    /// ordinary validating hook above.
    #[cfg(test)]
    pub(crate) fn replace_test_function_presentation(&mut self, function: GenericLIRFunction) {
        let index = function.id().index();
        assert_eq!(
            self.functions
                .get(index)
                .expect("a presentation replacement belongs to this program")
                .id(),
            function.id(),
            "a presentation replacement preserves its exact program-owned identity",
        );
        self.functions[index] = function;
    }

    /// Replaces one selected witness target and repeats the publication seal.
    ///
    /// The requirement identity, position, proposition, and conformance
    /// implementation remain untouched. This test-only hook therefore exposes
    /// exactly the ownership axis needed to prove that a phase-owned external
    /// callable cannot be transplanted from another generic-LIR program.
    #[cfg(test)]
    pub(crate) fn replace_test_witness_requirement_implementation(
        &mut self,
        witness: GenericLIRConformanceWitnessID,
        requirement_ordinal: usize,
        implementation: GenericLIRRequirementImplementationReference,
    ) {
        assert_eq!(
            witness.owner, self.id,
            "a replacement witness belongs to this program",
        );
        let mapping = self
            .conformance_witnesses
            .get_mut(witness.index())
            .and_then(|witness| witness.requirements.get_mut(requirement_ordinal))
            .expect("a replacement names an existing witness requirement");
        mapping.implementation = implementation;
        self.assert_structural_invariants();
    }

    /// Replaces one nominal definition without resealing it for validator tests.
    ///
    /// Malformed-definition contracts need to present deliberately inconsistent
    /// owner, ordinal, type, and containment facts to the publication validator.
    /// Production construction cannot bypass [`Self::from_parts`]; keeping this
    /// unchecked hook test-only preserves that boundary.
    ///
    #[cfg(test)]
    pub(crate) fn replace_test_struct_definition(
        &mut self,
        definition: GenericLIRStructDefinition,
    ) {
        let index = definition.id().index();
        assert_eq!(
            self.struct_definitions
                .get(index)
                .expect("a replacement struct belongs to this program")
                .id(),
            definition.id(),
            "a replacement struct preserves its exact program-owned identity"
        );
        self.struct_definitions[index] = definition;
    }

    /// Replaces one enum definition without resealing it for validator tests.
    ///
    /// The production builder publishes enum identity, canonical type, and
    /// complete case inventory atomically. This test-only hook exposes exactly
    /// that redundant record so adversarial contracts can prove the
    /// publication validator independently recomputes each relationship.
    #[cfg(test)]
    pub(crate) fn replace_test_enum_definition(&mut self, definition: GenericLIREnumDefinition) {
        let index = definition.id().index();
        assert_eq!(
            self.enum_definitions
                .get(index)
                .expect("a replacement enum belongs to this program")
                .id(),
            definition.id(),
            "a replacement enum preserves its exact program-owned identity",
        );
        self.enum_definitions[index] = definition;
    }

    /// Replaces one structural term without resealing it for validator tests.
    ///
    /// Generic-template authentication is deliberately redundant with term
    /// interning: a declaration wrapper, binder order, arity, and classifier
    /// must all agree before a nominal template can be published. This
    /// test-only hook corrupts one term axis at a time so mutation contracts can
    /// prove the publication validator does not merely trust canonical IDs.
    ///
    #[cfg(test)]
    pub(crate) fn replace_test_term(&mut self, term: GenericLIRCompileTimeTerm) {
        let index = term.id().index();
        assert_eq!(
            self.terms
                .get(index)
                .expect("a replacement term belongs to this program")
                .id(),
            term.id(),
            "a replacement term preserves its exact program-owned identity",
        );
        self.terms[index] = term;
    }

    /// Replaces one foreign metadata record and repeats the publication seal.
    ///
    /// Production construction cannot mutate a published program. This hook
    /// lets white-box tests corrupt one independently checked axis at a time and
    /// prove that the whole-program invariants reject it.
    #[cfg(test)]
    fn replace_test_foreign_function_declaration(
        &mut self,
        declaration: GenericLIRForeignFunctionDeclaration,
    ) {
        let index = declaration.id().index();
        assert_eq!(
            self.foreign_function_declarations
                .get(index)
                .expect("a replacement foreign declaration belongs to this program")
                .id(),
            declaration.id(),
            "a replacement preserves its exact foreign declaration identity",
        );
        self.foreign_function_declarations[index] = declaration;
        self.assert_structural_invariants();
    }

    /// Checks the cross-arena facts that make substitution and evidence
    /// consumption deterministic for every later phase.
    ///
    /// These assertions guard a compiler-owned construction boundary. Invalid
    /// state here is a lowering bug, not a source-language error, and must not
    /// be published as an apparently successful generic LIR program.
    fn assert_structural_invariants(&self) {
        self.assert_arena_identity_invariants();
        self.assert_target_metadata_invariants();
        self.assert_foreign_function_declaration_invariants();

        let empty_environments = self
            .environments
            .iter()
            .filter(|environment| {
                matches!(
                    environment.kind(),
                    GenericLIRSubstitutionEnvironmentKind::Empty
                )
            })
            .count();
        assert_eq!(
            empty_environments, 1,
            "generic LIR has exactly one empty substitution environment"
        );
        assert!(matches!(
            self.environment(self.empty_environment)
                .expect("the empty substitution environment belongs to its program")
                .kind(),
            GenericLIRSubstitutionEnvironmentKind::Empty
        ));

        let mut top_level_bindings = HashSet::new();
        let mut presented_enums = HashSet::new();
        let mut presented_structs = HashSet::new();
        for module in &self.modules {
            for enumeration in module.enums() {
                self.enum_definition(*enumeration)
                    .expect("module enums belong to their generic LIR program");
                assert!(
                    presented_enums.insert(*enumeration),
                    "one enum appears at most once in module presentation membership"
                );
            }
            for structure in module.structs() {
                self.struct_definition(*structure)
                    .expect("module structs belong to their generic LIR program");
                assert!(
                    presented_structs.insert(*structure),
                    "one struct appears at most once in module presentation membership"
                );
            }
            for binding in module.bindings() {
                self.binding(*binding)
                    .expect("module bindings belong to their generic LIR program");
                assert!(
                    top_level_bindings.insert(*binding),
                    "one binding appears at most once in module presentation order"
                );
            }
        }

        for binding in &self.bindings {
            self.assert_binding_invariants(binding);
        }
        for declaration in &self.declarations {
            self.assert_declaration_invariants(declaration);
        }
        crate::generic_validation::assert_enum_definitions_are_well_formed(self);
        crate::generic_validation::assert_struct_definitions_are_well_formed(self);
        for generic in &self.generics {
            self.assert_generic_invariants(generic);
        }
        for binder in &self.binders {
            self.assert_binder_invariants(binder);
        }
        for requirement in &self.conformance_requirements {
            self.assert_conformance_requirement_invariants(requirement);
        }
        for constructor in &self.protocol_constructors {
            self.assert_protocol_constructor_invariants(constructor);
        }
        for requirement in &self.protocol_requirements {
            self.assert_protocol_requirement_invariants(requirement);
        }
        for implementation in &self.implementations {
            self.assert_implementation_invariants(implementation);
        }

        let mut canonical_environments = HashSet::new();
        for environment in &self.environments {
            assert!(
                canonical_environments.insert(environment.kind()),
                "equal substitution environments must share one identity"
            );
            self.assert_environment_invariants(environment);
        }

        let mut canonical_terms = HashSet::new();
        for term in &self.terms {
            assert!(
                canonical_terms.insert((term.type_descriptor(), term.kind())),
                "equal compile-time terms must share one identity"
            );
            self.assert_term_references(term);
        }
        self.assert_term_graph_is_acyclic();

        let mut canonical_propositions = HashSet::new();
        for proposition in &self.protocol_propositions {
            assert!(
                canonical_propositions.insert((proposition.constructor(), proposition.arguments())),
                "equal protocol propositions must share one identity"
            );
            self.assert_proposition_invariants(proposition);
        }

        let mut canonical_witnesses = HashSet::new();
        for witness in &self.conformance_witnesses {
            assert!(
                canonical_witnesses.insert((
                    witness.proposition(),
                    witness.implementation(),
                    witness.requirements(),
                )),
                "equal conformance witnesses must share one identity"
            );
            self.assert_witness_invariants(witness);
        }

        for function in &self.functions {
            crate::generic_validation::assert_function_is_well_formed(self, function);
        }
    }

    fn assert_arena_identity_invariants(&self) {
        macro_rules! assert_arena_ids {
            ($arena:expr, $id:ident, $name:literal) => {
                for (index, record) in $arena.iter().enumerate() {
                    assert_eq!(
                        record.id(),
                        $id::new(self.id, index),
                        concat!($name, " identity matches its owner and arena slot")
                    );
                }
            };
        }

        assert_arena_ids!(self.modules, GenericLIRModuleID, "module");
        assert_arena_ids!(
            self.target_carrier_declarations,
            GenericLIRTargetCarrierDeclarationID,
            "target carrier"
        );
        assert_arena_ids!(
            self.target_pointer_constructor_declarations,
            GenericLIRTargetPointerConstructorDeclarationID,
            "target pointer constructor"
        );
        assert_arena_ids!(
            self.compiler_operation_declarations,
            GenericLIRCompilerOperationDeclarationID,
            "compiler operation"
        );
        assert_arena_ids!(
            self.foreign_function_declarations,
            GenericLIRForeignFunctionDeclarationID,
            "foreign function declaration"
        );
        assert_arena_ids!(self.bindings, GenericLIRBindingID, "binding");
        assert_arena_ids!(self.declarations, GenericLIRDeclarationID, "declaration");
        assert_arena_ids!(self.enum_definitions, GenericLIREnumID, "enum definition");
        assert_arena_ids!(
            self.struct_definitions,
            GenericLIRStructID,
            "struct definition"
        );
        assert_arena_ids!(self.functions, GenericLIRFunctionID, "function");
        assert_arena_ids!(self.generics, GenericLIRGenericID, "generic");
        assert_arena_ids!(self.binders, GenericLIRBinderID, "binder");
        assert_arena_ids!(
            self.conformance_requirements,
            GenericLIRConformanceRequirementID,
            "conformance requirement"
        );
        assert_arena_ids!(
            self.protocol_requirements,
            GenericLIRProtocolRequirementID,
            "protocol requirement"
        );
        assert_arena_ids!(self.terms, GenericLIRCompileTimeTermID, "compile-time term");
        assert_arena_ids!(
            self.environments,
            GenericLIRSubstitutionEnvironmentID,
            "substitution environment"
        );
        assert_arena_ids!(
            self.protocol_constructors,
            GenericLIRProtocolConstructorID,
            "protocol constructor"
        );
        assert_arena_ids!(
            self.protocol_propositions,
            GenericLIRProtocolPropositionID,
            "protocol proposition"
        );
        assert_arena_ids!(
            self.conformance_witnesses,
            GenericLIRConformanceWitnessID,
            "conformance witness"
        );
        assert_arena_ids!(
            self.implementations,
            GenericLIRImplementationID,
            "implementation"
        );
    }

    /// Proves that inert target metadata is complete enough to authenticate
    /// every structural reference without entering executable inventories.
    fn assert_target_metadata_invariants(&self) {
        let contains_span = |outer: Span, inner: Span| {
            outer.source_id() == inner.source_id()
                && outer.start() <= inner.start()
                && inner.end() <= outer.end()
        };
        let is_builtin = |type_: GenericLIRType, expected: GenericLIRBuiltinType| {
            matches!(
                self.term(type_.term())
                    .expect("validated target metadata types resolve in-program")
                    .kind(),
                GenericLIRCompileTimeTermKind::Concrete(
                    GenericLIRConcreteValue::BuiltinType(actual)
                ) if *actual == expected
            )
        };
        let is_carrier = |type_: GenericLIRType, expected: GenericLIRTargetCarrier| {
            matches!(
                self.term(type_.term())
                    .expect("validated target metadata types resolve in-program")
                    .kind(),
                GenericLIRCompileTimeTermKind::Concrete(
                    GenericLIRConcreteValue::TargetCarrierType(actual)
                ) if *actual == expected
            )
        };

        let mut carriers = HashSet::new();
        for declaration in &self.target_carrier_declarations {
            assert!(
                carriers.insert(declaration.carrier()),
                "one target carrier appears at most once in generic LIR",
            );
            assert_eq!(
                declaration.environment_module_role(),
                declaration.carrier().environment_module_role(),
                "target carrier metadata retains its authenticated environment owner",
            );
            assert!(
                contains_span(declaration.declaration_span(), declaration.name_span()),
                "a target carrier declaration contains its written name",
            );
            self.term(declaration.declared_type().term())
                .expect("target carrier declared types belong to their generic LIR program");
            assert!(matches!(
                self.term(declaration.declared_type().term())
                    .expect("a target carrier declared type resolves")
                    .kind(),
                GenericLIRCompileTimeTermKind::Concrete(
                    GenericLIRConcreteValue::TargetCarrierType(carrier)
                ) if *carrier == declaration.carrier()
            ));
        }

        let mut pointer_kinds = HashSet::new();
        for declaration in &self.target_pointer_constructor_declarations {
            assert!(
                pointer_kinds.insert(declaration.kind()),
                "one target pointer constructor kind appears at most once in generic LIR",
            );
            assert_eq!(
                declaration.environment_module_role(),
                declaration.kind().environment_module_role(),
                "target pointer metadata retains its authenticated environment owner",
            );
            assert!(
                contains_span(declaration.declaration_span(), declaration.name_span()),
                "a target pointer declaration contains its written name",
            );
            assert!(
                contains_span(declaration.declaration_span(), declaration.parameter_span()),
                "a target pointer declaration contains its written binder",
            );
            if let Some(annotation_span) = declaration.annotation_span() {
                assert!(
                    contains_span(declaration.declaration_span(), annotation_span),
                    "a target pointer declaration contains its classifier annotation",
                );
            }
            self.term(declaration.parameter_type().term())
                .expect("target pointer binder classifiers belong to their generic LIR program");
            assert!(
                is_builtin(declaration.parameter_type(), GenericLIRBuiltinType::Type),
                "the copied C.Ptr binder classifier is exactly Type",
            );
        }

        let mut operation_kinds = HashSet::new();
        for declaration in &self.compiler_operation_declarations {
            assert!(
                operation_kinds.insert(declaration.kind()),
                "one compiler operation kind appears at most once in generic LIR",
            );
            assert_eq!(
                declaration.environment_module_role(),
                declaration.kind().environment_module_role(),
                "compiler operation metadata retains its authenticated environment owner",
            );
            assert!(
                contains_span(declaration.declaration_span(), declaration.name_span()),
                "a compiler operation declaration contains its written name",
            );
            assert!(
                contains_span(declaration.declaration_span(), declaration.signature_span()),
                "a compiler operation declaration contains its callable signature",
            );
            for parameter in declaration.parameters() {
                self.term(parameter.type_().term())
                    .expect("compiler operation parameter types belong to generic LIR");
            }
            self.term(declaration.result_type().term())
                .expect("compiler operation result types belong to generic LIR");
            match declaration.kind() {
                GenericLIRCompilerOperationKind::Target(GenericLIRTargetOperationKind::CEqual) => {
                    assert!(declaration.scalar_outcome().is_none());
                    assert!(declaration.scalar_range().is_none());
                    let [left, right] = declaration.parameters() else {
                        panic!("the copied C.equal signature has exactly two parameters")
                    };
                    assert_eq!(left.external_label(), Some("left"));
                    assert_eq!(right.external_label(), Some("right"));
                    assert!(is_carrier(left.type_(), GenericLIRTargetCarrier::CInt));
                    assert!(is_carrier(right.type_(), GenericLIRTargetCarrier::CInt));
                    assert_eq!(declaration.effects(), LIRCallableEffects::SAFE);
                    assert!(is_builtin(
                        declaration.result_type(),
                        GenericLIRBuiltinType::Bool,
                    ));
                }
                GenericLIRCompilerOperationKind::ScalarBoundary(kind) => {
                    self.assert_scalar_boundary_operation_invariants(declaration, kind);
                }
            }
        }

        // Target-facility completeness and compiler-operation-family
        // completeness are deliberately independent. Core and POSIX compiler
        // operations must not activate C merely because all three kinds share
        // one closed lowering representation.
        let has_c_target_operation = operation_kinds.contains(
            &GenericLIRCompilerOperationKind::Target(GenericLIRTargetOperationKind::CEqual),
        );
        let has_c_metadata = carriers
            .iter()
            .any(|carrier| carrier.environment_module_role() == EnvironmentModuleRole::C)
            || !self.target_pointer_constructor_declarations.is_empty()
            || has_c_target_operation;
        assert_eq!(
            carriers.contains(&GenericLIRTargetCarrier::CInt),
            has_c_metadata,
            "the C metadata component contains C.Int exactly when activated",
        );
        assert_eq!(
            carriers.contains(&GenericLIRTargetCarrier::CSize),
            has_c_metadata,
            "the C metadata component contains C.Size exactly when activated",
        );
        assert_eq!(
            carriers.contains(&GenericLIRTargetCarrier::CRawPointer),
            has_c_metadata,
            "the C metadata component contains C.RawPtr exactly when activated",
        );
        assert_eq!(
            self.target_pointer_constructor_declarations.len(),
            usize::from(has_c_metadata),
            "the C metadata component contains exactly one C.Ptr constructor",
        );
        assert_eq!(
            usize::from(has_c_target_operation),
            usize::from(has_c_metadata),
            "the C metadata component contains exactly one C.equal operation",
        );
        assert!(
            !has_c_metadata || self.target_description.c_abi().is_some(),
            "activated C target metadata requires retained C ABI support",
        );

        let scalar_operation_count = |owner| {
            self.compiler_operation_declarations
                .iter()
                .filter(|operation| {
                    matches!(
                        operation.kind(),
                        GenericLIRCompilerOperationKind::ScalarBoundary(_)
                    ) && operation.environment_module_role() == owner
                })
                .count()
        };
        let core_scalar_count = scalar_operation_count(EnvironmentModuleRole::Core);
        assert!(
            matches!(core_scalar_count, 0 | 3),
            "the optional Core scalar-boundary family is complete or absent",
        );
        let c_scalar_count = scalar_operation_count(EnvironmentModuleRole::C);
        assert!(
            matches!(c_scalar_count, 0 | 4),
            "the optional C scalar-boundary family is complete or absent",
        );
        assert!(
            c_scalar_count == 0 || has_c_metadata,
            "C scalar boundaries retain their complete authenticated target component",
        );

        let has_posix_metadata = carriers.contains(&GenericLIRTargetCarrier::POSIXSSize);
        let posix_scalar_count = scalar_operation_count(EnvironmentModuleRole::POSIX);
        assert!(
            matches!(posix_scalar_count, 0 | 2),
            "the optional POSIX scalar-boundary family is complete or absent",
        );
        assert!(
            posix_scalar_count == 0 || has_posix_metadata,
            "POSIX scalar boundaries retain their authenticated target carrier",
        );
        assert!(
            !has_posix_metadata || self.target_description.posix_abi().is_some(),
            "activated POSIX target metadata requires retained POSIX ABI support",
        );
    }

    /// Proves one scalar operation's closed identity, signature, ranges, and outcomes.
    ///
    /// LLVM integer types are signless and can coincide across distinct source
    /// identities. This validation therefore joins every copied fact back to
    /// the operation's closed matrix and the program's selected target before
    /// native lowering is allowed to inspect it.
    fn assert_scalar_boundary_operation_invariants(
        &self,
        declaration: &GenericLIRCompilerOperationDeclaration,
        kind: GenericLIRScalarBoundaryOperation,
    ) {
        assert_eq!(
            declaration.environment_module_role(),
            kind.environment_module_role(),
            "a scalar boundary retains the environment owner selected by its identity",
        );
        let [parameter] = declaration.parameters() else {
            panic!("a scalar boundary retains exactly one source value")
        };
        assert!(
            parameter.external_label().is_none(),
            "the standard scalar-boundary operations are positional",
        );
        assert_eq!(declaration.effects(), LIRCallableEffects::SAFE);

        let expected_range = kind.expected_range(self.target_description);
        let actual_range = declaration
            .scalar_range()
            .expect("every scalar boundary retains its logical domains");
        assert_eq!(
            actual_range, expected_range,
            "scalar range evidence is derived from exact operation identity and selected target",
        );
        assert!(
            self.scalar_domain_matches_type(actual_range.source(), parameter.type_()),
            "a scalar boundary parameter has the exact logical source-domain type",
        );

        if kind == GenericLIRScalarBoundaryOperation::CoreInt32FromByte {
            assert!(declaration.scalar_outcome().is_none());
            assert!(
                self.scalar_domain_matches_type(
                    actual_range.destination(),
                    declaration.result_type(),
                ),
                "total Core.int32 returns its exact destination-domain type",
            );
            return;
        }

        let evidence = declaration
            .scalar_outcome()
            .expect("every checked scalar boundary retains exact outcome constructors");
        self.assert_scalar_boundary_outcome_invariants(
            declaration.result_type(),
            actual_range.destination(),
            evidence,
        );
    }

    /// Reports whether one generic-LIR type denotes one exact scalar domain.
    fn scalar_domain_matches_type(
        &self,
        domain: GenericLIRScalarIntegerDomain,
        type_: GenericLIRType,
    ) -> bool {
        let term = self
            .term(type_.term())
            .expect("scalar-boundary signature types belong to generic LIR");
        match (domain, term.kind()) {
            (
                GenericLIRScalarIntegerDomain::Byte,
                GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::CoreScalarType(
                    GenericLIRCoreScalar::Byte,
                )),
            )
            | (
                GenericLIRScalarIntegerDomain::Int32,
                GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(
                    GenericLIRBuiltinType::Int32,
                )),
            )
            | (
                GenericLIRScalarIntegerDomain::LaceInt(_),
                GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(
                    GenericLIRBuiltinType::Int,
                )),
            ) => true,
            (
                GenericLIRScalarIntegerDomain::Target {
                    carrier: expected, ..
                },
                GenericLIRCompileTimeTermKind::Concrete(
                    GenericLIRConcreteValue::TargetCarrierType(actual),
                ),
            ) => expected == *actual,
            _ => false,
        }
    }

    /// Proves exact Result application and payload agreement for a checked boundary.
    fn assert_scalar_boundary_outcome_invariants(
        &self,
        result_type: GenericLIRType,
        destination: GenericLIRScalarIntegerDomain,
        evidence: GenericLIRScalarBoundaryOutcomeEvidence,
    ) {
        let result = self
            .enum_definition(evidence.result_enum())
            .expect("scalar outcome Result identity belongs to generic LIR");
        let error = self
            .enum_definition(evidence.integer_conversion_error_enum())
            .expect("scalar outcome error identity belongs to generic LIR");
        let term = self
            .term(result_type.term())
            .expect("a checked scalar result type belongs to generic LIR");
        let GenericLIRCompileTimeTermKind::Specialization {
            declaration,
            arguments,
        } = term.kind()
        else {
            panic!("a checked scalar boundary returns an exact Result application")
        };
        let generic = self
            .declaration(declaration.declaration())
            .and_then(|declaration| match declaration.kind() {
                GenericLIRDeclarationKind::Generic(generic) => self.generic(generic),
                _ => None,
            })
            .expect("the scalar Result application names its generic wrapper");
        assert_eq!(
            generic.inner_declaration(),
            result.declaration(),
            "the scalar Result application uses the authenticated exact enum",
        );
        let [success_type, error_type] = arguments.as_slice() else {
            panic!("the scalar Result application has exactly Value and Error arguments")
        };
        let success_type = GenericLIRType::new(*success_type);
        assert!(
            self.scalar_domain_matches_type(destination, success_type),
            "the Result Success argument is the scalar destination-domain type",
        );
        assert_eq!(
            *error_type,
            error.type_().term(),
            "the Result Failure argument is the authenticated conversion-error type",
        );

        let success_case = result
            .case(evidence.success_case())
            .expect("scalar Success evidence resolves in the exact Result");
        let failure_case = result
            .case(evidence.failure_case())
            .expect("scalar Failure evidence resolves in the exact Result");
        assert_eq!(
            success_case.name(),
            "Success",
            "scalar Success evidence names the exact authenticated case",
        );
        assert_eq!(
            failure_case.name(),
            "Failure",
            "scalar Failure evidence names the exact authenticated case",
        );
        assert_ne!(success_case.id(), failure_case.id());
        assert_eq!(result.cases().len(), 2);
        let [success_payload] = success_case.payload() else {
            panic!("scalar Success has exactly one payload")
        };
        let [failure_payload] = failure_case.payload() else {
            panic!("scalar Failure has exactly one payload")
        };
        assert_eq!(success_payload.id(), evidence.success_payload());
        assert_eq!(failure_payload.id(), evidence.failure_payload());
        assert!(success_payload.external_label().is_none());
        assert!(failure_payload.external_label().is_none());

        let below = error
            .case(evidence.below_minimum_case())
            .expect("BelowMinimum evidence resolves in the exact error enum");
        let above = error
            .case(evidence.above_maximum_case())
            .expect("AboveMaximum evidence resolves in the exact error enum");
        assert_eq!(
            below.name(),
            "BelowMinimum",
            "below-minimum evidence names the exact authenticated case",
        );
        assert_eq!(
            above.name(),
            "AboveMaximum",
            "above-maximum evidence names the exact authenticated case",
        );
        assert_ne!(below.id(), above.id());
        assert_eq!(error.cases().len(), 2);
        assert!(below.payload().is_empty());
        assert!(above.payload().is_empty());
    }

    /// Proves that foreign metadata preserves both logical declaration identity
    /// and the independently checked external-symbol contract.
    fn assert_foreign_function_declaration_invariants(&self) {
        let mut first_contract_by_symbol =
            std::collections::HashMap::<&[u8], &LIRForeignSymbolContract>::new();

        for foreign in &self.foreign_function_declarations {
            self.assert_foreign_function_declaration_invariant(foreign);

            let contract = foreign.linkage().symbol_contract();
            let symbol = contract.symbol().as_bytes();
            if let Some(first) = first_contract_by_symbol.get(symbol) {
                assert_eq!(
                    *first, contract,
                    "equal exact foreign symbols retain one compatible checked contract",
                );
            } else {
                first_contract_by_symbol.insert(symbol, contract);
            }
        }
    }

    /// Checks one declaration without reopening semantic lookup or ABI admission.
    fn assert_foreign_function_declaration_invariant(
        &self,
        foreign: &GenericLIRForeignFunctionDeclaration,
    ) {
        let declaration = self
            .declaration(foreign.declaration())
            .expect("a foreign record's Lace declaration belongs to its generic LIR program");
        assert_eq!(
            declaration.kind(),
            GenericLIRDeclarationKind::ForeignFunction(foreign.id()),
            "a foreign record and its Lace declaration point to one another",
        );
        let binding = self
            .binding(declaration.binding())
            .expect("a foreign Lace declaration retains its named binding");
        assert_eq!(
            binding.outermost_content(),
            foreign.declaration(),
            "a foreign function is its named binding's direct outermost content",
        );
        assert!(
            declaration.outer_content().is_none(),
            "the initial nongeneric foreign function has no enclosing content layer",
        );
        assert!(
            self.modules
                .iter()
                .all(|module| !module.bindings().contains(&binding.id())),
            "inert foreign bindings do not enter executable module presentation",
        );
        let GenericLIRBindingName::Named {
            written_span: Some(name_span),
            ..
        } = binding.name()
        else {
            panic!("a foreign function retains its written Lace name")
        };
        assert_eq!(*name_span, foreign.name_span());
        match binding.origin() {
            GenericLIRBindingOrigin::PrimarySource { declaration_span }
            | GenericLIRBindingOrigin::Environment {
                declaration_span, ..
            } => assert_eq!(declaration_span, foreign.declaration_span()),
            GenericLIRBindingOrigin::Prelude { .. }
            | GenericLIRBindingOrigin::Synthesized { .. }
            | GenericLIRBindingOrigin::Kernel { .. } => {
                panic!("foreign functions originate only in primary or environment source")
            }
        }

        assert_foreign_source_spans(foreign);
        assert_eq!(
            foreign.signature().effects(),
            LIRCallableEffects::UNSAFE,
            "the initial foreign surface always requires unsafe authorization",
        );
        assert_eq!(
            foreign.parameters().len(),
            foreign.signature().parameters().len(),
            "foreign source metadata parallels the canonical logical signature",
        );
        for (ordinal, (source, logical)) in foreign
            .parameters()
            .iter()
            .zip(foreign.signature().parameters())
            .enumerate()
        {
            assert_eq!(source.logical_ordinal(), ordinal);
            assert_eq!(source.external_label(), logical.external_label());
            assert_eq!(source.type_(), logical.type_());
            if let Some(type_) = logical.type_().value_type() {
                self.term(type_.term())
                    .expect("foreign logical value parameter types belong to generic LIR");
            }
        }
        self.term(foreign.signature().result_type().term())
            .expect("a foreign logical result type belongs to generic LIR");

        let contract = foreign.linkage().symbol_contract();
        assert_eq!(
            contract.target_description(),
            self.target_description,
            "foreign declarations retain the program's exact selected target",
        );
        assert!(
            !contract.symbol().as_bytes().is_empty()
                && !contract.symbol().as_bytes().contains(&0)
                && std::str::from_utf8(contract.symbol().as_bytes()).is_ok(),
            "checked foreign symbols remain nonempty NUL-free UTF-8 bytes",
        );
        assert!(
            self.target_description
                .supported_foreign_calling_conventions()
                .contains(&contract.calling_convention()),
            "foreign declarations retain a target-supported calling convention",
        );
        assert!(
            self.target_description.c_abi().is_some(),
            "the initial foreign declaration contract requires audited C ABI facts",
        );

        assert_foreign_abi_projection(self, foreign);
    }

    fn assert_binding_invariants(&self, binding: &GenericLIRBinding) {
        let outermost = self
            .declaration(binding.outermost_content())
            .expect("binding outermost contents belong to their generic LIR program");
        assert_eq!(
            outermost.binding(),
            binding.id(),
            "a binding's outermost content belongs to that binding"
        );
        assert!(
            outermost.outer_content().is_none(),
            "a binding's outermost content has no enclosing content layer"
        );

        if let GenericLIRBindingOrigin::Synthesized { parent, .. } = binding.origin() {
            self.binding(parent)
                .expect("synthesized binding parents belong to their generic LIR program");
            assert_ne!(
                parent,
                binding.id(),
                "a synthesized binding cannot be its own parent"
            );
        }
    }

    fn assert_declaration_invariants(&self, declaration: &GenericLIRDeclaration) {
        let binding = self
            .binding(declaration.binding())
            .expect("declaration bindings belong to their generic LIR program");

        let mut visited = HashSet::new();
        let mut cursor = declaration.id();
        loop {
            assert!(
                visited.insert(cursor),
                "declaration outer-content chains are acyclic"
            );
            let current = self
                .declaration(cursor)
                .expect("outer declaration contents belong to their generic LIR program");
            assert_eq!(
                current.binding(),
                declaration.binding(),
                "all content layers of one declaration share one binding"
            );
            let Some(outer) = current.outer_content() else {
                assert_eq!(
                    cursor,
                    binding.outermost_content(),
                    "every content layer reaches its binding's outermost content"
                );
                break;
            };
            cursor = outer;
        }

        match declaration.kind() {
            GenericLIRDeclarationKind::Alias
            | GenericLIRDeclarationKind::BuiltinType(_)
            | GenericLIRDeclarationKind::KernelIntrinsic(_) => {}
            GenericLIRDeclarationKind::Struct(id) => {
                let definition = self
                    .struct_definition(id)
                    .expect("struct content resolves its generic LIR definition");
                assert_eq!(definition.declaration(), declaration.id());
            }
            GenericLIRDeclarationKind::Enum(id) => {
                let definition = self
                    .enum_definition(id)
                    .expect("enum content resolves its generic LIR definition");
                assert_eq!(definition.declaration(), declaration.id());
            }
            GenericLIRDeclarationKind::Function(id) => {
                let function = self
                    .function(id)
                    .expect("function content resolves its generic LIR function");
                assert_eq!(function.declaration(), declaration.id());
            }
            GenericLIRDeclarationKind::ForeignFunction(id) => {
                let foreign = self
                    .foreign_function_declaration(id)
                    .expect("foreign content resolves its generic LIR metadata");
                assert_eq!(foreign.declaration(), declaration.id());
            }
            GenericLIRDeclarationKind::FunctionParameter {
                function,
                ordinal,
                opaque_type_parameter,
            } => {
                let function_declaration = self
                    .declaration(function)
                    .expect("function-parameter owners belong to their generic LIR program");
                let GenericLIRDeclarationKind::Function(function_id) = function_declaration.kind()
                else {
                    panic!("a function parameter's owner is function content")
                };
                let function = self
                    .function(function_id)
                    .expect("function-parameter owner content resolves its function");
                assert_eq!(
                    function
                        .parameters()
                        .get(ordinal)
                        .map(|parameter| parameter.declaration()),
                    Some(declaration.id()),
                    "function parameters preserve declaration ordinal"
                );
                if let Some(binding) = opaque_type_parameter {
                    self.binding(binding).expect(
                        "opaque function-parameter type bindings belong to their generic LIR program",
                    );
                }
            }
            GenericLIRDeclarationKind::Generic(id) => {
                let generic = self
                    .generic(id)
                    .expect("generic content resolves its generic LIR wrapper");
                assert_eq!(generic.declaration(), declaration.id());
            }
            GenericLIRDeclarationKind::GenericParameter(id) => {
                let binder = self
                    .binder(id)
                    .expect("generic-parameter content resolves its binder");
                assert_eq!(binder.declaration(), declaration.id());
            }
            GenericLIRDeclarationKind::Protocol(id) => {
                let constructor = self
                    .protocol_constructor(id)
                    .expect("protocol content resolves its constructor");
                assert_eq!(constructor.declaration(), declaration.id());
            }
            GenericLIRDeclarationKind::FunctionRequirement(id) => {
                let requirement = self
                    .protocol_requirement(id)
                    .expect("function-requirement content resolves its requirement");
                assert_eq!(requirement.declaration(), declaration.id());
            }
            GenericLIRDeclarationKind::FunctionRequirementParameter {
                requirement,
                ordinal,
            } => {
                let requirement_declaration = self.declaration(requirement).expect(
                    "function-requirement parameter owners belong to their generic LIR program",
                );
                let GenericLIRDeclarationKind::FunctionRequirement(requirement_id) =
                    requirement_declaration.kind()
                else {
                    panic!("a function-requirement parameter's owner is requirement content")
                };
                let requirement = self
                    .protocol_requirement(requirement_id)
                    .expect("function-requirement owner content resolves its requirement");
                assert_eq!(
                    requirement.parameters().get(ordinal).copied(),
                    Some(declaration.id()),
                    "function-requirement parameters preserve declaration ordinal"
                );
            }
            GenericLIRDeclarationKind::Implementation(id) => {
                let implementation = self
                    .implementation(id)
                    .expect("implementation content resolves its implementation body");
                assert_eq!(implementation.declaration(), declaration.id());
            }
        }
    }

    fn assert_generic_invariants(&self, generic: &GenericLIRGeneric) {
        let declaration = self
            .declaration(generic.declaration())
            .expect("generic wrapper declarations belong to their generic LIR program");
        assert_eq!(
            declaration.kind(),
            GenericLIRDeclarationKind::Generic(generic.id())
        );
        let inner = self
            .declaration(generic.inner_declaration())
            .expect("generic inner declarations belong to their generic LIR program");
        assert_eq!(
            inner.outer_content(),
            Some(generic.declaration()),
            "a generic's inner declaration names that generic as its outer content"
        );

        let mut binders = HashSet::new();
        let mut written = 0;
        for binder in generic.binders() {
            assert!(
                binders.insert(*binder),
                "a generic telescope has unique binders"
            );
            let binder = self
                .binder(*binder)
                .expect("generic binders belong to their generic LIR program");
            assert_eq!(binder.generic(), generic.id());
            if matches!(binder.presentation(), GenericLIRBinderPresentation::Written) {
                written += 1;
            }
        }
        assert_eq!(
            generic.written_parameter_count(),
            written,
            "a generic's written-parameter count matches binder presentation"
        );

        let mut requirements = HashSet::new();
        for requirement in generic.requirements() {
            assert!(
                requirements.insert(*requirement),
                "a generic telescope has unique conformance requirements"
            );
            let requirement = self
                .conformance_requirement(*requirement)
                .expect("generic requirements belong to their generic LIR program");
            assert_eq!(requirement.generic(), generic.id());
        }
    }

    fn assert_binder_invariants(&self, binder: &GenericLIRBinder) {
        let declaration = self
            .declaration(binder.declaration())
            .expect("binder declarations belong to their generic LIR program");
        assert_eq!(
            declaration.kind(),
            GenericLIRDeclarationKind::GenericParameter(binder.id())
        );
        let generic = self
            .generic(binder.generic())
            .expect("binder owners belong to their generic LIR program");
        assert!(generic.binders().contains(&binder.id()));
        self.term(binder.parameter_type().term())
            .expect("binder types belong to their generic LIR program");
    }

    fn assert_conformance_requirement_invariants(
        &self,
        requirement: &GenericLIRConformanceRequirement,
    ) {
        let generic = self
            .generic(requirement.generic())
            .expect("conformance-requirement owners belong to their generic LIR program");
        assert!(generic.requirements().contains(&requirement.id()));
        self.protocol_proposition(requirement.proposition())
            .expect("conformance-requirement propositions belong to their generic LIR program");
    }

    fn assert_protocol_constructor_invariants(&self, constructor: &GenericLIRProtocolConstructor) {
        let declaration = self
            .declaration(constructor.declaration())
            .expect("protocol declarations belong to their generic LIR program");
        assert_eq!(
            declaration.kind(),
            GenericLIRDeclarationKind::Protocol(constructor.id())
        );
        let generic = self.protocol_generic(constructor);
        let this = self
            .binder(constructor.this_parameter())
            .expect("protocol This binders belong to their generic LIR program");
        assert_eq!(this.generic(), generic.id());
        assert!(matches!(
            this.presentation(),
            GenericLIRBinderPresentation::InterfaceThis
        ));

        let mut requirements = HashSet::new();
        for requirement in constructor.requirements() {
            assert!(
                requirements.insert(*requirement),
                "a protocol constructor has unique callable requirements"
            );
            let requirement = self
                .protocol_requirement(*requirement)
                .expect("protocol requirements belong to their generic LIR program");
            assert_eq!(requirement.protocol(), constructor.id());
        }
    }

    fn protocol_generic(&self, constructor: &GenericLIRProtocolConstructor) -> &GenericLIRGeneric {
        let declaration = self
            .declaration(constructor.declaration())
            .expect("protocol declarations belong to their generic LIR program");
        let outer = declaration
            .outer_content()
            .expect("protocol content has an enclosing generic telescope");
        let outer = self
            .declaration(outer)
            .expect("protocol generic content belongs to its generic LIR program");
        let GenericLIRDeclarationKind::Generic(generic) = outer.kind() else {
            panic!("protocol content is immediately enclosed by generic content")
        };
        let generic = self
            .generic(generic)
            .expect("protocol generic content resolves its wrapper");
        assert_eq!(generic.inner_declaration(), constructor.declaration());
        generic
    }

    fn assert_protocol_requirement_invariants(&self, requirement: &GenericLIRProtocolRequirement) {
        let exposed = self
            .declaration(requirement.exposed_declaration())
            .expect("exposed protocol requirements belong to their generic LIR program");
        let declaration = self
            .declaration(requirement.declaration())
            .expect("protocol-requirement declarations belong to their generic LIR program");
        assert_eq!(
            declaration.kind(),
            GenericLIRDeclarationKind::FunctionRequirement(requirement.id())
        );
        assert!(
            self.declaration_is_content_of(declaration.id(), exposed.id()),
            "a requirement's callable content belongs to its exposed declaration"
        );
        let constructor = self
            .protocol_constructor(requirement.protocol())
            .expect("protocol-requirement owners belong to their generic LIR program");
        assert!(constructor.requirements().contains(&requirement.id()));

        let mut parameters = HashSet::new();
        for (ordinal, parameter) in requirement.parameters().iter().enumerate() {
            assert!(
                parameters.insert(*parameter),
                "a protocol requirement has unique parameter declarations"
            );
            let parameter = self
                .declaration(*parameter)
                .expect("protocol-requirement parameters belong to their generic LIR program");
            assert_eq!(
                parameter.kind(),
                GenericLIRDeclarationKind::FunctionRequirementParameter {
                    requirement: requirement.declaration(),
                    ordinal,
                }
            );
        }
    }

    fn assert_implementation_invariants(&self, implementation: &GenericLIRImplementation) {
        let declaration = self
            .declaration(implementation.declaration())
            .expect("implementation declarations belong to their generic LIR program");
        assert_eq!(
            declaration.kind(),
            GenericLIRDeclarationKind::Implementation(implementation.id())
        );
        let mut members = HashSet::new();
        for member in implementation.direct_members() {
            self.declaration(*member)
                .expect("implementation members belong to their generic LIR program");
            assert!(
                members.insert(*member),
                "an implementation lists each direct member exactly once"
            );
        }
    }

    fn assert_term_references(&self, term: &GenericLIRCompileTimeTerm) {
        if let GenericLIRCompileTimeTermType::Known(type_) = term.type_descriptor() {
            self.term(type_.term())
                .expect("compile-time term types belong to their generic LIR program");
        }

        match term.kind() {
            GenericLIRCompileTimeTermKind::Concrete(value) => match value {
                GenericLIRConcreteValue::SignedInteger {
                    type_,
                    bit_width,
                    value,
                } => {
                    let integer_type = self.term(type_.term()).expect(
                        "concrete signed-integer types belong to their generic LIR program",
                    );
                    assert_eq!(
                        term.type_descriptor(),
                        GenericLIRCompileTimeTermType::Known(*type_),
                        "a concrete signed integer's logical type and type descriptor agree",
                    );
                    match integer_type.kind() {
                        GenericLIRCompileTimeTermKind::Concrete(
                            GenericLIRConcreteValue::BuiltinType(GenericLIRBuiltinType::Int32),
                        ) => {
                            assert_eq!(
                                *bit_width, 32,
                                "an Int32 compile-time value has exactly 32 signed bits",
                            );
                            assert!(
                                i32::try_from(*value).is_ok(),
                                "an Int32 compile-time value fits its signed logical type",
                            );
                        }
                        GenericLIRCompileTimeTermKind::Concrete(
                            GenericLIRConcreteValue::BuiltinType(GenericLIRBuiltinType::Int),
                        ) => {
                            let int_layout = self
                                .target_description
                                .lace_data_layout()
                                .expect("generic LIR for Lace Int has selected-target data layout")
                                .int();
                            assert_eq!(
                                *bit_width,
                                int_layout.bit_width(),
                                "an Int compile-time value has the selected target's exact width",
                            );
                            assert!(
                                int_layout.contains_i128(*value),
                                "an Int compile-time value fits the selected target's signed range",
                            );
                        }
                        _ => panic!(
                            "a concrete signed integer has exactly the Int or Int32 logical type"
                        ),
                    }
                }
                GenericLIRConcreteValue::ProtocolConstructor(constructor) => {
                    self.protocol_constructor(*constructor).expect(
                        "concrete protocol constructors belong to their generic LIR program",
                    );
                }
                GenericLIRConcreteValue::ProtocolProposition(proposition) => {
                    self.protocol_proposition(*proposition).expect(
                        "concrete protocol propositions belong to their generic LIR program",
                    );
                }
                GenericLIRConcreteValue::ConformanceWitness(witness) => {
                    self.conformance_witness(*witness).expect(
                        "concrete conformance witnesses belong to their generic LIR program",
                    );
                }
                GenericLIRConcreteValue::NominalStructType(structure) => {
                    self.struct_definition(*structure)
                        .expect("nominal struct types belong to their generic LIR program");
                }
                GenericLIRConcreteValue::NominalEnumType(enumeration) => {
                    self.enum_definition(*enumeration)
                        .expect("nominal enum types belong to their generic LIR program");
                }
                GenericLIRConcreteValue::BuiltinType(_)
                | GenericLIRConcreteValue::CoreScalarType(_)
                | GenericLIRConcreteValue::CoreStringType
                | GenericLIRConcreteValue::TargetCarrierType(_)
                | GenericLIRConcreteValue::Universe(_) => {}
            },
            GenericLIRCompileTimeTermKind::Binder(reference) => {
                self.binder(reference.binder())
                    .expect("binder terms belong to their generic LIR program");
                self.environment(reference.environment())
                    .expect("binder-term environments belong to their generic LIR program");
            }
            GenericLIRCompileTimeTermKind::TupleType { elements } => {
                assert!(
                    !elements.is_empty(),
                    "Unit is the only generic-LIR representation of the empty tuple type"
                );
                for element in elements {
                    self.term(element.term())
                        .expect("tuple element types belong to their generic LIR program");
                }
            }
            GenericLIRCompileTimeTermKind::ArrayType { count, element } => {
                let count = self
                    .term(*count)
                    .expect("Array counts belong to their generic LIR program");
                let GenericLIRCompileTimeTermType::Known(count_type) = count.type_descriptor()
                else {
                    panic!("an Array count has a known runtime Int type")
                };
                assert!(matches!(
                    self.term(count_type.term())
                        .expect("an Array count type belongs to its generic LIR program")
                        .kind(),
                    GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(
                        GenericLIRBuiltinType::Int
                    ))
                ));
                self.term(element.term())
                    .expect("Array element types belong to their generic LIR program");
            }
            GenericLIRCompileTimeTermKind::TargetPointerType {
                constructor,
                pointee,
            } => {
                self.target_pointer_constructor_declaration(*constructor)
                    .expect("target pointer terms name same-program authenticated constructors");
                self.term(pointee.term())
                    .expect("target pointer pointees belong to their generic LIR program");
            }
            GenericLIRCompileTimeTermKind::IntrinsicApplication { arguments, .. } => {
                for argument in arguments {
                    self.term(*argument).expect(
                        "compile-time intrinsic arguments belong to their generic LIR program",
                    );
                }
            }
            GenericLIRCompileTimeTermKind::FunctionType {
                parameters,
                result_type,
                ..
            } => {
                for parameter in parameters {
                    self.term(parameter.type_().term())
                        .expect("function-type parameters belong to their generic LIR program");
                }
                self.term(result_type.term())
                    .expect("function-type results belong to their generic LIR program");
            }
            GenericLIRCompileTimeTermKind::Specialization {
                declaration,
                arguments,
            } => {
                self.declaration(declaration.declaration())
                    .expect("specialized declarations belong to their generic LIR program");
                self.environment(declaration.environment()).expect(
                    "specialized declaration environments belong to their generic LIR program",
                );
                for argument in arguments {
                    self.term(*argument)
                        .expect("specialization arguments belong to their generic LIR program");
                }
            }
        }
    }

    fn assert_term_graph_is_acyclic(&self) {
        // Structural terms form a DAG. Type descriptors are edges too: a term
        // cannot acquire a finite representation by using itself as its type.
        let mut states = vec![0_u8; self.terms.len()];
        for term in &self.terms {
            self.assert_term_is_acyclic(term.id(), &mut states);
        }
    }

    fn assert_term_is_acyclic(&self, id: GenericLIRCompileTimeTermID, states: &mut [u8]) {
        let term = self
            .term(id)
            .expect("term graph edges belong to their generic LIR program");
        match states[id.index()] {
            2 => return,
            1 => panic!("compile-time structural term graphs are acyclic"),
            _ => states[id.index()] = 1,
        }

        if let GenericLIRCompileTimeTermType::Known(type_) = term.type_descriptor() {
            self.assert_term_is_acyclic(type_.term(), states);
        }
        match term.kind() {
            GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::SignedInteger {
                type_,
                ..
            }) => self.assert_term_is_acyclic(type_.term(), states),
            GenericLIRCompileTimeTermKind::TargetPointerType { pointee, .. } => {
                self.assert_term_is_acyclic(pointee.term(), states)
            }
            GenericLIRCompileTimeTermKind::TupleType { elements } => {
                for element in elements {
                    self.assert_term_is_acyclic(element.term(), states);
                }
            }
            GenericLIRCompileTimeTermKind::ArrayType { count, element } => {
                self.assert_term_is_acyclic(*count, states);
                self.assert_term_is_acyclic(element.term(), states);
            }
            GenericLIRCompileTimeTermKind::IntrinsicApplication { arguments, .. }
            | GenericLIRCompileTimeTermKind::Specialization { arguments, .. } => {
                for argument in arguments {
                    self.assert_term_is_acyclic(*argument, states);
                }
            }
            GenericLIRCompileTimeTermKind::FunctionType {
                parameters,
                result_type,
                ..
            } => {
                for parameter in parameters {
                    self.assert_term_is_acyclic(parameter.type_().term(), states);
                }
                self.assert_term_is_acyclic(result_type.term(), states);
            }
            GenericLIRCompileTimeTermKind::Concrete(_)
            | GenericLIRCompileTimeTermKind::Binder(_) => {}
        }

        states[id.index()] = 2;
    }

    fn assert_proposition_invariants(&self, proposition: &GenericLIRProtocolProposition) {
        let constructor = self
            .protocol_constructor(proposition.constructor())
            .expect("protocol propositions' constructors belong to their generic LIR program");
        assert_eq!(
            proposition.arguments().len(),
            self.protocol_generic(constructor).binders().len(),
            "a protocol proposition supplies one argument per constructor binder"
        );
        for argument in proposition.arguments() {
            self.term(*argument)
                .expect("protocol proposition arguments belong to their generic LIR program");
        }
    }

    fn assert_environment_invariants(&self, environment: &GenericLIRSubstitutionEnvironment) {
        let GenericLIRSubstitutionEnvironmentKind::Frame {
            parent,
            generic,
            arguments,
            evidence,
        } = environment.kind()
        else {
            return;
        };

        assert_eq!(
            generic.environment(),
            *parent,
            "a substitution frame's generic occurrence has its parent environment"
        );
        let generic = self
            .generic(generic.generic())
            .expect("a substitution frame's generic belongs to its program");
        assert_eq!(
            arguments.len(),
            generic.binders().len(),
            "a substitution frame supplies one argument per generic binder"
        );
        assert_eq!(
            evidence.len(),
            generic.requirements().len(),
            "a substitution frame supplies one evidence value per generic requirement"
        );
        for argument in arguments {
            self.term(*argument)
                .expect("substitution arguments belong to their generic LIR program");
        }
        for evidence in evidence {
            match evidence {
                GenericLIREvidence::Abstract(reference) => {
                    self.conformance_requirement(reference.requirement())
                        .expect("abstract evidence belongs to its generic LIR program");
                    self.environment(reference.environment())
                        .expect("abstract evidence environments belong to their program");
                }
                GenericLIREvidence::Concrete(witness) => {
                    self.conformance_witness(*witness)
                        .expect("concrete evidence belongs to its generic LIR program");
                }
            }
        }

        let mut visited = HashSet::new();
        let mut cursor = environment.id();
        loop {
            assert!(
                visited.insert(cursor),
                "substitution environment parent chains are acyclic"
            );
            let current = self
                .environment(cursor)
                .expect("substitution environment parents belong to their program");
            match current.kind() {
                GenericLIRSubstitutionEnvironmentKind::Empty => {
                    assert_eq!(cursor, self.empty_environment);
                    break;
                }
                GenericLIRSubstitutionEnvironmentKind::Frame { parent, .. } => cursor = *parent,
            }
        }
    }

    fn assert_witness_invariants(&self, witness: &GenericLIRConformanceWitness) {
        let proposition = self
            .protocol_proposition(witness.proposition())
            .expect("a conformance witness's proposition belongs to its program");
        let constructor = self
            .protocol_constructor(proposition.constructor())
            .expect("a witnessed proposition's constructor belongs to its program");
        assert_eq!(
            witness.requirements().len(),
            constructor.requirements().len(),
            "a conformance witness maps every protocol requirement exactly once"
        );

        let implementation = self
            .implementation(witness.implementation().implementation())
            .expect("a conformance witness's implementation belongs to its program");
        assert_eq!(
            implementation.kind(),
            GenericLIRImplementationKind::Conformance,
            "a conformance witness is backed by a conformance implementation"
        );
        self.environment(witness.implementation().environment())
            .expect("a conformance witness's implementation environment belongs to its program");

        for (mapping, requirement) in witness
            .requirements()
            .iter()
            .zip(constructor.requirements())
        {
            let requirement = self
                .protocol_requirement(*requirement)
                .expect("a protocol constructor's requirements belong to its program");
            assert_eq!(
                mapping.requirement().declaration(),
                requirement.exposed_declaration(),
                "witness mappings follow protocol requirement declaration order"
            );
            self.environment(mapping.requirement().environment())
                .expect("specialized requirement environments belong to their program");

            // Semantic checking has already selected this exact declaration
            // under the implementation's two-tier visibility rules. Generic
            // LIR proves only that the copied identity and any substitution
            // environment resolve in this program; re-deriving direct-member
            // or lexical-fallback provenance here would create a competing
            // conformance-selection algorithm.
            match mapping.implementation() {
                GenericLIRRequirementImplementationReference::Function(reference) => {
                    self.function(reference.template())
                        .expect("witness callables belong to their generic LIR program");
                    self.environment(reference.environment())
                        .expect("witness callable environments belong to their program");
                }
                GenericLIRRequirementImplementationReference::Generic(reference) => {
                    self.generic(reference.generic())
                        .expect("generic witnesses belong to their generic LIR program");
                    self.environment(reference.environment())
                        .expect("generic witness environments belong to their program");
                }
                GenericLIRRequirementImplementationReference::ForeignFunction(foreign) => {
                    self.foreign_function_declaration(foreign).expect(
                        "foreign requirement implementations belong to their generic LIR program",
                    );
                }
                GenericLIRRequirementImplementationReference::CompilerOperation(operation) => {
                    self.compiler_operation_declaration(operation).expect(
                        "compiler-operation requirement implementations belong to their generic LIR program",
                    );
                }
                GenericLIRRequirementImplementationReference::KernelIntrinsic(_) => {}
            }
        }
    }

    fn declaration_is_content_of(
        &self,
        declaration: GenericLIRDeclarationID,
        outermost: GenericLIRDeclarationID,
    ) -> bool {
        let mut cursor = declaration;
        loop {
            if cursor == outermost {
                return true;
            }
            let Some(outer) = self
                .declaration(cursor)
                .expect("declaration-content chains belong to their generic LIR program")
                .outer_content()
            else {
                return false;
            };
            cursor = outer;
        }
    }

    fn resolve<'arena, T>(
        &self,
        owner: GenericLIRProgramID,
        index: usize,
        arena: &'arena [T],
    ) -> Option<&'arena T> {
        (owner == self.id).then(|| arena.get(index)).flatten()
    }

    /// Returns the exact target description selected before semantic checking.
    ///
    /// Target-aware phases must consume this retained authority rather than
    /// resolve a second description or infer physical facts from carrier names.
    pub const fn target_description(&self) -> TargetDescription {
        self.target_description
    }

    /// Resolves a target-carrier metadata declaration owned by this program.
    pub fn target_carrier_declaration(
        &self,
        id: GenericLIRTargetCarrierDeclarationID,
    ) -> Option<&GenericLIRTargetCarrierDeclaration> {
        self.resolve(id.owner, id.index, &self.target_carrier_declarations)
    }

    /// Resolves a target-pointer-constructor metadata declaration owned by this program.
    pub fn target_pointer_constructor_declaration(
        &self,
        id: GenericLIRTargetPointerConstructorDeclarationID,
    ) -> Option<&GenericLIRTargetPointerConstructorDeclaration> {
        self.resolve(
            id.owner,
            id.index,
            &self.target_pointer_constructor_declarations,
        )
    }

    /// Resolves a compiler-operation metadata declaration owned by this program.
    pub fn compiler_operation_declaration(
        &self,
        id: GenericLIRCompilerOperationDeclarationID,
    ) -> Option<&GenericLIRCompilerOperationDeclaration> {
        self.resolve(id.owner, id.index, &self.compiler_operation_declarations)
    }

    /// Resolves a checked foreign-function declaration owned by this program.
    pub fn foreign_function_declaration(
        &self,
        id: GenericLIRForeignFunctionDeclarationID,
    ) -> Option<&GenericLIRForeignFunctionDeclaration> {
        self.resolve(id.owner, id.index, &self.foreign_function_declarations)
    }

    /// Resolves a module owned by this program.
    pub fn module(&self, id: GenericLIRModuleID) -> Option<&GenericLIRModule> {
        self.resolve(id.owner, id.index, &self.modules)
    }

    /// Resolves a logical binding owned by this program.
    pub fn binding(&self, id: GenericLIRBindingID) -> Option<&GenericLIRBinding> {
        self.resolve(id.owner, id.index, &self.bindings)
    }

    /// Resolves an exact declaration-content layer owned by this program.
    pub fn declaration(&self, id: GenericLIRDeclarationID) -> Option<&GenericLIRDeclaration> {
        self.resolve(id.owner, id.index, &self.declarations)
    }

    /// Resolves a nominal enum definition owned by this program.
    pub fn enum_definition(&self, id: GenericLIREnumID) -> Option<&GenericLIREnumDefinition> {
        self.resolve(id.owner, id.index(), &self.enum_definitions)
    }

    /// Resolves a case through its nominal owner and source ordinal.
    pub fn enum_case(&self, id: GenericLIREnumCaseID) -> Option<&GenericLIREnumCase> {
        self.enum_definition(id.enumeration())?.case(id)
    }

    /// Resolves one enum payload slot through its exact case and ordinal.
    pub fn enum_payload_slot(
        &self,
        id: GenericLIREnumPayloadSlotID,
    ) -> Option<&GenericLIREnumPayloadSlot> {
        self.enum_definition(id.case().enumeration())?
            .payload_slot(id)
    }

    /// Resolves a nominal struct definition owned by this program.
    ///
    pub fn struct_definition(&self, id: GenericLIRStructID) -> Option<&GenericLIRStructDefinition> {
        self.resolve(id.owner, id.index(), &self.struct_definitions)
    }

    /// Resolves a stored field through its nominal owner and exact ordinal.
    ///
    pub fn stored_field(&self, id: GenericLIRFieldID) -> Option<&GenericLIRStoredField> {
        self.struct_definition(id.structure())?.field(id)
    }

    /// Resolves a generic function template owned by this program.
    pub fn function(&self, id: GenericLIRFunctionID) -> Option<&GenericLIRFunction> {
        self.resolve(id.owner, id.index, &self.functions)
    }

    /// Resolves a generic wrapper owned by this program.
    pub fn generic(&self, id: GenericLIRGenericID) -> Option<&GenericLIRGeneric> {
        self.resolve(id.owner, id.index, &self.generics)
    }

    /// Resolves a generic binder owned by this program.
    pub fn binder(&self, id: GenericLIRBinderID) -> Option<&GenericLIRBinder> {
        self.resolve(id.owner, id.index, &self.binders)
    }

    /// Resolves a generic conformance requirement owned by this program.
    pub fn conformance_requirement(
        &self,
        id: GenericLIRConformanceRequirementID,
    ) -> Option<&GenericLIRConformanceRequirement> {
        self.resolve(id.owner, id.index, &self.conformance_requirements)
    }

    /// Resolves a callable protocol requirement owned by this program.
    pub fn protocol_requirement(
        &self,
        id: GenericLIRProtocolRequirementID,
    ) -> Option<&GenericLIRProtocolRequirement> {
        self.resolve(id.owner, id.index, &self.protocol_requirements)
    }

    /// Resolves a structural compile-time term owned by this program.
    pub fn term(&self, id: GenericLIRCompileTimeTermID) -> Option<&GenericLIRCompileTimeTerm> {
        self.resolve(id.owner, id.index, &self.terms)
    }

    /// Resolves a persistent substitution environment owned by this program.
    pub fn environment(
        &self,
        id: GenericLIRSubstitutionEnvironmentID,
    ) -> Option<&GenericLIRSubstitutionEnvironment> {
        self.resolve(id.owner, id.index, &self.environments)
    }

    /// Returns the unique substitution environment containing no frames.
    pub fn empty_environment(&self) -> GenericLIRSubstitutionEnvironmentID {
        self.empty_environment
    }

    /// Resolves a protocol constructor owned by this program.
    pub fn protocol_constructor(
        &self,
        id: GenericLIRProtocolConstructorID,
    ) -> Option<&GenericLIRProtocolConstructor> {
        self.resolve(id.owner, id.index, &self.protocol_constructors)
    }

    /// Resolves an applied protocol proposition owned by this program.
    pub fn protocol_proposition(
        &self,
        id: GenericLIRProtocolPropositionID,
    ) -> Option<&GenericLIRProtocolProposition> {
        self.resolve(id.owner, id.index, &self.protocol_propositions)
    }

    /// Resolves complete conformance evidence owned by this program.
    pub fn conformance_witness(
        &self,
        id: GenericLIRConformanceWitnessID,
    ) -> Option<&GenericLIRConformanceWitness> {
        self.resolve(id.owner, id.index, &self.conformance_witnesses)
    }

    /// Resolves a plain or conformance implementation owned by this program.
    pub fn implementation(
        &self,
        id: GenericLIRImplementationID,
    ) -> Option<&GenericLIRImplementation> {
        self.resolve(id.owner, id.index, &self.implementations)
    }

    /// Returns primary/output presentation modules in stable arena order.
    ///
    /// Prelude and environment HIR is retained through dependency bindings and
    /// definitions, not presented as output modules. The checked semantic module
    /// inventory remains the complete inventory of logical module membership.
    pub fn modules(&self) -> &[GenericLIRModule] {
        &self.modules
    }

    /// Returns authenticated target-carrier declarations in checked module/HIR kind-local order.
    pub fn target_carrier_declarations(&self) -> &[GenericLIRTargetCarrierDeclaration] {
        &self.target_carrier_declarations
    }

    /// Returns authenticated pointer-constructor declarations in checked module/HIR kind-local order.
    pub fn target_pointer_constructor_declarations(
        &self,
    ) -> &[GenericLIRTargetPointerConstructorDeclaration] {
        &self.target_pointer_constructor_declarations
    }

    /// Returns authenticated compiler-operation declarations in checked module/HIR kind-local order.
    pub fn compiler_operation_declarations(&self) -> &[GenericLIRCompilerOperationDeclaration] {
        &self.compiler_operation_declarations
    }

    /// Returns checked foreign functions in module-inventory and HIR declaration order.
    pub fn foreign_function_declarations(&self) -> &[GenericLIRForeignFunctionDeclaration] {
        &self.foreign_function_declarations
    }

    /// Returns all logical bindings in stable arena order.
    pub fn bindings(&self) -> &[GenericLIRBinding] {
        &self.bindings
    }

    /// Returns all declaration-content layers in stable arena order.
    pub fn declarations(&self) -> &[GenericLIRDeclaration] {
        &self.declarations
    }

    /// Returns all nominal enum definitions in stable arena order.
    pub fn enum_definitions(&self) -> &[GenericLIREnumDefinition] {
        &self.enum_definitions
    }

    /// Returns all nominal struct definitions in stable arena order.
    ///
    pub fn struct_definitions(&self) -> &[GenericLIRStructDefinition] {
        &self.struct_definitions
    }

    /// Returns all generic function templates in stable arena order.
    pub fn functions(&self) -> &[GenericLIRFunction] {
        &self.functions
    }
}

/// Checks the source-provenance nesting copied for one foreign declaration.
fn assert_foreign_source_spans(foreign: &GenericLIRForeignFunctionDeclaration) {
    let contains = |outer: Span, inner: Span| {
        outer.source_id() == inner.source_id()
            && outer.start() <= inner.start()
            && inner.end() <= outer.end()
    };
    let declaration_span = foreign.declaration_span();
    assert!(contains(declaration_span, foreign.name_span()));
    assert!(contains(declaration_span, foreign.signature_span()));
    assert!(contains(foreign.signature_span(), foreign.name_span()));
    assert!(contains(declaration_span, foreign.terminator_span()));
    assert!(contains(declaration_span, foreign.linkage().clause_span()));
    assert!(contains(
        foreign.linkage().clause_span(),
        foreign.linkage().calling_convention_span(),
    ));
    assert!(contains(
        foreign.linkage().clause_span(),
        foreign.linkage().symbol_span(),
    ));

    for parameter in foreign.parameters() {
        assert!(contains(foreign.signature_span(), parameter.span()));
        assert!(contains(parameter.span(), parameter.internal_name_span()));
        assert!(contains(parameter.span(), parameter.type_span()));
        assert_eq!(
            parameter.external_label().is_some(),
            parameter.external_label_span().is_some(),
            "foreign source metadata retains a label span exactly when a label was written",
        );
        if let Some(label_span) = parameter.external_label_span() {
            assert!(contains(parameter.span(), label_span));
        }
    }
}

/// Validates the relationship among logical, lowering, and compatibility views.
///
/// Semantic checking already decided ABI admissibility. The generic-LIR seal
/// nevertheless verifies its copied evidence so a lowering bug cannot publish
/// a mismatched logical ordinal or independently copied compatibility view.
fn assert_foreign_abi_projection(
    program: &GenericLIRProgram,
    foreign: &GenericLIRForeignFunctionDeclaration,
) {
    let logical = foreign.signature();
    let expected_slots = logical
        .parameters()
        .iter()
        .enumerate()
        .flat_map(|(ordinal, parameter)| match parameter.type_() {
            GenericLIRForeignParameterType::Value(type_) => {
                foreign_abi_value_type_for_logical_type(program, type_)
                    .map(|abi_type| {
                        vec![LIRForeignABIParameterSlot {
                            logical_parameter_ordinal: ordinal,
                            projection: LIRForeignABIParameterProjection::Direct,
                            abi_type,
                        }]
                    })
                    .unwrap_or_default()
            }
            GenericLIRForeignParameterType::ByteRegion(_) => {
                let c_abi = program
                    .target_description()
                    .c_abi()
                    .expect("a checked byte-region parameter requires C ABI facts");
                vec![
                    LIRForeignABIParameterSlot {
                        logical_parameter_ordinal: ordinal,
                        projection: LIRForeignABIParameterProjection::ByteRegionAddress,
                        abi_type: LIRForeignABIValueType::Pointer(c_abi.pointer()),
                    },
                    LIRForeignABIParameterSlot {
                        logical_parameter_ordinal: ordinal,
                        projection: LIRForeignABIParameterProjection::ByteRegionCount,
                        abi_type: LIRForeignABIValueType::Integer(c_abi.size()),
                    },
                ]
            }
        })
        .collect::<Vec<_>>();
    assert_eq!(
        foreign.abi_lowering_signature().parameters(),
        expected_slots,
        "foreign ABI lowering preserves every non-Unit logical parameter ordinal",
    );

    let expected_result = foreign_abi_value_type_for_logical_type(program, logical.result_type())
        .map_or(LIRForeignABIResult::Void, |abi_type| {
            LIRForeignABIResult::Direct(abi_type)
        });
    assert_eq!(foreign.abi_lowering_signature().result(), expected_result);

    let compatibility = foreign.abi_compatibility_signature();
    assert_eq!(
        compatibility.parameter_types(),
        expected_slots
            .iter()
            .map(|slot| slot.abi_type())
            .collect::<Vec<_>>(),
        "foreign ABI compatibility removes only logical ordinals",
    );
    assert_eq!(compatibility.result(), expected_result);
}

/// Returns the selected-target ABI value corresponding to one logical type.
///
/// `None` is the exact `Unit` case. Every other initial foreign-signature type
/// must be a target-owned carrier or recursive target pointer; encountering any
/// other term after successful semantic checking is a compiler invariant bug.
fn foreign_abi_value_type_for_logical_type(
    program: &GenericLIRProgram,
    type_: GenericLIRType,
) -> Option<LIRForeignABIValueType> {
    let target = program.target_description();
    let term = program
        .term(type_.term())
        .expect("a foreign logical type belongs to its generic LIR program");
    match term.kind() {
        GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(
            GenericLIRBuiltinType::Unit,
        )) => None,
        GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::TargetCarrierType(
            carrier,
        )) => match carrier {
            GenericLIRTargetCarrier::CInt => Some(LIRForeignABIValueType::Integer(
                target
                    .c_abi()
                    .expect("C.Int requires selected C ABI facts")
                    .int(),
            )),
            GenericLIRTargetCarrier::CSize => Some(LIRForeignABIValueType::Integer(
                target
                    .c_abi()
                    .expect("C.Size requires selected C ABI facts")
                    .size(),
            )),
            GenericLIRTargetCarrier::CRawPointer => Some(LIRForeignABIValueType::Pointer(
                target
                    .c_abi()
                    .expect("C.RawPtr requires selected C ABI facts")
                    .pointer(),
            )),
            GenericLIRTargetCarrier::POSIXSSize => Some(LIRForeignABIValueType::Integer(
                target
                    .posix_abi()
                    .expect("POSIX.SSize requires selected POSIX ABI facts")
                    .ssize(),
            )),
        },
        GenericLIRCompileTimeTermKind::TargetPointerType { .. } => {
            Some(LIRForeignABIValueType::Pointer(
                target
                    .c_abi()
                    .expect("C.Ptr requires selected C ABI facts")
                    .pointer(),
            ))
        }
        GenericLIRCompileTimeTermKind::TupleType { .. } => {
            panic!("checked foreign signatures exclude structural tuple types")
        }
        GenericLIRCompileTimeTermKind::ArrayType { .. } => {
            panic!("checked foreign signatures exclude fixed-array types")
        }
        _ => panic!("checked foreign signatures contain only Unit or target-owned object types"),
    }
}

/// One primary/output module with kind-local presentation membership.
///
/// Nominal structs and executable HIR declarations have separate stable lists
/// because semantic HIR does not retain a truthful cross-kind source order.
/// Dependency declarations may exist in the surrounding generic program but do
/// not enter these presentation lists. A module deliberately has no fabricated
/// display name; retained source and kind-specific declaration identities are
/// sufficient for deterministic dumps and diagnostics.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericLIRModule {
    pub(crate) id: GenericLIRModuleID,
    pub(crate) source_span: Option<Span>,
    pub(crate) enums: Vec<GenericLIREnumID>,
    pub(crate) structs: Vec<GenericLIRStructID>,
    pub(crate) bindings: Vec<GenericLIRBindingID>,
}

impl GenericLIRModule {
    /// Returns this module's owner-qualified identity.
    ///
    pub fn id(&self) -> GenericLIRModuleID {
        self.id
    }

    /// Returns the source range represented by this module when one exists.
    ///
    pub fn source_span(&self) -> Option<Span> {
        self.source_span
    }

    /// Returns nominal enums owned by this source module in kind-local order.
    pub fn enums(&self) -> &[GenericLIREnumID] {
        &self.enums
    }

    /// Returns nominal structs owned by this source module in kind-local order.
    ///
    /// This list is separate from executable declaration bindings because HIR
    /// does not retain a truthful cross-kind source order.
    ///
    pub fn structs(&self) -> &[GenericLIRStructID] {
        &self.structs
    }

    /// Returns executable declaration bindings in their retained HIR order.
    ///
    pub fn bindings(&self) -> &[GenericLIRBindingID] {
        &self.bindings
    }
}

/// Whether a logical declaration participates in lookup under a written name.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum GenericLIRBindingName {
    Named {
        text: String,
        written_span: Option<Span>,
    },
    Anonymous,
}

impl GenericLIRBindingName {
    pub fn text(&self) -> Option<&str> {
        match self {
            Self::Named { text, .. } => Some(text),
            Self::Anonymous => None,
        }
    }

    pub fn written_span(&self) -> Option<Span> {
        match self {
            Self::Named { written_span, .. } => *written_span,
            Self::Anonymous => None,
        }
    }
}

/// The compiler operation responsible for one synthesized binding.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GenericLIRSynthesizedBindingRole {
    InterfaceThisParameter,
    ArgumentPositionSomeTypeParameter { parameter_ordinal: usize },
}

/// Describes how a logical binding entered the generic LIR program.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GenericLIRBindingOrigin {
    /// A declaration owned by the primary source presentation module.
    PrimarySource { declaration_span: Span },
    /// A declaration supplied by the ordinary compiler prelude.
    Prelude { declaration_span: Span },
    /// A declaration supplied by one compiler-selected environment module.
    Environment {
        role: EnvironmentModuleRole,
        source_part_role: EnvironmentModuleSourcePartRole,
        declaration_span: Span,
    },
    /// A compiler-created binding whose parent and semantic role are explicit.
    Synthesized {
        parent: GenericLIRBindingID,
        role: GenericLIRSynthesizedBindingRole,
        diagnostic_anchor: Option<Span>,
    },
    /// A declaration bound from exact trusted compiler-kernel syntax.
    ///
    /// The Generic LIR binding is this phase's declaration identity. Its span
    /// preserves where that identity was authorized and remains independent of
    /// [`GenericLIRDeclarationKind::KernelIntrinsic`], which selects lowering
    /// behavior without rediscovering meaning from source text.
    Kernel { declaration_span: Span },
}

/// One logical declaration, distinct from each of its content layers.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericLIRBinding {
    pub(crate) id: GenericLIRBindingID,
    pub(crate) name: GenericLIRBindingName,
    pub(crate) origin: GenericLIRBindingOrigin,
    pub(crate) outermost_content: GenericLIRDeclarationID,
}

impl GenericLIRBinding {
    pub fn id(&self) -> GenericLIRBindingID {
        self.id
    }
    pub fn name(&self) -> &GenericLIRBindingName {
        &self.name
    }
    pub fn origin(&self) -> GenericLIRBindingOrigin {
        self.origin
    }
    pub fn outermost_content(&self) -> GenericLIRDeclarationID {
        self.outermost_content
    }
}

/// The semantic role of one exact declaration-content layer.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum GenericLIRDeclarationKind {
    Alias,
    /// A nominal sum definition with its separate enum-owned identity.
    Enum(GenericLIREnumID),
    /// A nominal product definition with its separate struct-owned identity.
    ///
    Struct(GenericLIRStructID),
    Function(GenericLIRFunctionID),
    /// A bodyless checked foreign callable with separate linkage metadata.
    ForeignFunction(GenericLIRForeignFunctionDeclarationID),
    FunctionParameter {
        function: GenericLIRDeclarationID,
        ordinal: usize,
        opaque_type_parameter: Option<GenericLIRBindingID>,
    },
    Generic(GenericLIRGenericID),
    GenericParameter(GenericLIRBinderID),
    Protocol(GenericLIRProtocolConstructorID),
    FunctionRequirement(GenericLIRProtocolRequirementID),
    FunctionRequirementParameter {
        requirement: GenericLIRDeclarationID,
        ordinal: usize,
    },
    Implementation(GenericLIRImplementationID),
    BuiltinType(GenericLIRBuiltinType),
    KernelIntrinsic(GenericLIRKernelIntrinsic),
}

/// Exact compiler-kernel callable identities preserved by backend-independent LIR.
///
/// Each identity owns its callable contract and stable presentation through
/// methods defined in the kernel-intrinsic boundary module. An identity may be
/// truthful here even while its executable lowering remains deliberately
/// narrower than its semantic contract.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum GenericLIRKernelIntrinsic {
    /// Converts an `Int32` value to the target-resolved runtime `Int` type.
    ///
    WidenInt32ToInt,
    /// Adds two `Int32` values and traps if their mathematical sum is out of range.
    CheckedAddInt32,
    /// Subtracts two `Int32` values and traps if their mathematical difference is out of range.
    CheckedSubtractInt32,
    /// Multiplies two `Int32` values and traps if their mathematical product is out of range.
    CheckedMultiplyInt32,
    /// Divides two `Int32` values toward zero.
    ///
    /// A zero divisor or the minimum-value/-1 overflow pair traps.
    CheckedDivideInt32,
    /// Computes signed `Int32` remainder with the dividend's sign.
    ///
    /// A zero divisor or the minimum-value/-1 overflow pair traps.
    CheckedRemainderInt32,
    /// Returns true exactly when the left `Int32` is less than the right one.
    ///
    /// Comparison uses signed mathematical ordering and cannot overflow.
    SignedLessThanInt32,
    /// Adds two target-resolved `Int` values and traps on signed overflow.
    CheckedAddInt,
    /// Subtracts two target-resolved `Int` values and traps on signed overflow.
    CheckedSubtractInt,
    /// Returns true exactly when the left target-resolved `Int` is less than the right one.
    ///
    /// Comparison uses signed mathematical ordering and cannot overflow.
    SignedLessThanInt,
    /// Terminates the current execution without a successor.
    Trap,
}

/// One exact declaration-content layer.
///
/// Wrapping and wrapped contents deliberately have distinct IDs even when
/// source presents them as one logical declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericLIRDeclaration {
    pub(crate) id: GenericLIRDeclarationID,
    pub(crate) binding: GenericLIRBindingID,
    pub(crate) outer_content: Option<GenericLIRDeclarationID>,
    pub(crate) kind: GenericLIRDeclarationKind,
}

impl GenericLIRDeclaration {
    pub fn id(&self) -> GenericLIRDeclarationID {
        self.id
    }
    pub fn binding(&self) -> GenericLIRBindingID {
        self.binding
    }
    pub fn outer_content(&self) -> Option<GenericLIRDeclarationID> {
        self.outer_content
    }
    pub fn kind(&self) -> GenericLIRDeclarationKind {
        self.kind
    }
}

/// A generic declaration layer surrounding one inner declaration layer.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericLIRGeneric {
    pub(crate) id: GenericLIRGenericID,
    pub(crate) declaration: GenericLIRDeclarationID,
    pub(crate) source_span: Option<Span>,
    pub(crate) binders: Vec<GenericLIRBinderID>,
    pub(crate) written_parameter_count: usize,
    pub(crate) requirements: Vec<GenericLIRConformanceRequirementID>,
    pub(crate) inner_declaration: GenericLIRDeclarationID,
}

impl GenericLIRGeneric {
    pub fn id(&self) -> GenericLIRGenericID {
        self.id
    }
    pub fn declaration(&self) -> GenericLIRDeclarationID {
        self.declaration
    }
    pub fn source_span(&self) -> Option<Span> {
        self.source_span
    }
    pub fn binders(&self) -> &[GenericLIRBinderID] {
        &self.binders
    }
    /// Returns the number of binders written explicitly in source.
    ///
    /// Written binders are a prefix for ordinary function and implementation
    /// generics. Protocol telescopes instead begin with synthesized `This`, so
    /// clients that need presentation order must inspect each binder's
    /// [`GenericLIRBinderPresentation`] rather than treating this count as a
    /// boundary index.
    pub fn written_parameter_count(&self) -> usize {
        self.written_parameter_count
    }
    pub fn requirements(&self) -> &[GenericLIRConformanceRequirementID] {
        &self.requirements
    }
    pub fn inner_declaration(&self) -> GenericLIRDeclarationID {
        self.inner_declaration
    }
}

/// Records how a generic binder was presented by the source language.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum GenericLIRBinderPresentation {
    Written,
    InterfaceThis,
    OpaqueFunctionParameter { parameter_ordinal: usize },
}

/// A typed compile-time parameter; type parameters are simply binders of `Type`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericLIRBinder {
    pub(crate) id: GenericLIRBinderID,
    pub(crate) declaration: GenericLIRDeclarationID,
    pub(crate) generic: GenericLIRGenericID,
    pub(crate) parameter_type: GenericLIRType,
    pub(crate) presentation: GenericLIRBinderPresentation,
}

impl GenericLIRBinder {
    pub fn id(&self) -> GenericLIRBinderID {
        self.id
    }
    pub fn declaration(&self) -> GenericLIRDeclarationID {
        self.declaration
    }
    pub fn generic(&self) -> GenericLIRGenericID {
        self.generic
    }
    pub fn parameter_type(&self) -> GenericLIRType {
        self.parameter_type
    }
    pub fn presentation(&self) -> &GenericLIRBinderPresentation {
        &self.presentation
    }
}

/// A type represented by a compile-time term rather than a second type universe.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct GenericLIRType(GenericLIRCompileTimeTermID);

impl GenericLIRType {
    pub(crate) const fn new(term: GenericLIRCompileTimeTermID) -> Self {
        Self(term)
    }
    pub const fn term(self) -> GenericLIRCompileTimeTermID {
        self.0
    }
}

/// The finite description of a compile-time term's type.
///
/// Ordinary terms point at an interned type term. A universe cannot contain an
/// eagerly stored pointer to every successor in its infinite tower, so its
/// type is synthesized from the retained level instead.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum GenericLIRCompileTimeTermType {
    Known(GenericLIRType),
    UniverseSuccessor(u32),
}

/// A structurally interned term retained for generic reasoning.
///
/// Construction must intern equal `(type_descriptor, kind)` pairs within one
/// program. Canonical identity lets frames and specialization consumers compare
/// terms without consulting semantic stores or rediscovering normalization.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct GenericLIRCompileTimeTerm {
    pub(crate) id: GenericLIRCompileTimeTermID,
    pub(crate) type_descriptor: GenericLIRCompileTimeTermType,
    pub(crate) kind: GenericLIRCompileTimeTermKind,
}

impl GenericLIRCompileTimeTerm {
    pub fn id(&self) -> GenericLIRCompileTimeTermID {
        self.id
    }
    pub fn type_descriptor(&self) -> GenericLIRCompileTimeTermType {
        self.type_descriptor
    }
    pub fn kind(&self) -> &GenericLIRCompileTimeTermKind {
        &self.kind
    }
}

/// One ordered parameter slot in a structural generic-LIR function type.
///
/// External labels and parameter types both contribute to function-type
/// identity. Internal declaration names are absent because they are not part
/// of the type and have no meaning at this IR boundary.
///
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct GenericLIRFunctionTypeParameter {
    pub(crate) external_label: Option<String>,
    pub(crate) passing_mode: LIRParameterPassingMode,
    pub(crate) type_: GenericLIRType,
}

impl GenericLIRFunctionTypeParameter {
    /// Returns the exact external label, or `None` for an unlabeled slot.
    ///
    pub fn external_label(&self) -> Option<&str> {
        self.external_label.as_deref()
    }

    /// Returns this slot's identity-bearing transfer contract.
    ///
    pub const fn passing_mode(&self) -> LIRParameterPassingMode {
        self.passing_mode
    }

    /// Returns the structural compile-time term denoting the parameter type.
    ///
    pub const fn type_(&self) -> GenericLIRType {
        self.type_
    }
}

/// Structural forms that can participate in canonical specialization keys.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum GenericLIRCompileTimeTermKind {
    Concrete(GenericLIRConcreteValue),
    Binder(GenericLIRBinderReference),
    /// A nonempty structural tuple type whose ordered children determine identity.
    ///
    /// Unit remains the concrete built-in type rather than an empty instance of
    /// this form. Keeping children as [`GenericLIRType`] values preserves rigid
    /// binders for ordinary generic specialization.
    TupleType {
        /// Ordered logical element types.
        elements: Vec<GenericLIRType>,
    },
    /// One compact fixed-array type with a compile-time count and element type.
    ///
    /// The `Int` count may retain a rigid binder until specialization. The
    /// element type occurs exactly once independent of that value; no lowering
    /// phase may expand this form into synthesized fields or repeated children.
    ArrayType {
        /// The normalized compile-time cardinality term.
        count: GenericLIRCompileTimeTermID,
        /// The one logical element type shared by every index.
        element: GenericLIRType,
    },
    /// A structural application of an authenticated target-pointer constructor.
    ///
    /// Unlike a concrete value, the recursive pointee may retain rigid binders
    /// that ordinary specialization must close. The constructor ID resolves
    /// through inert same-program metadata rather than semantic state.
    TargetPointerType {
        constructor: GenericLIRTargetPointerConstructorDeclarationID,
        pointee: GenericLIRType,
    },
    IntrinsicApplication {
        intrinsic: GenericLIRCompileTimeIntrinsic,
        arguments: Vec<GenericLIRCompileTimeTermID>,
    },
    /// A function type whose children remain available to generic substitution.
    ///
    FunctionType {
        /// Ordered parameter types with their exact optional external labels.
        ///
        parameters: Vec<GenericLIRFunctionTypeParameter>,
        /// Callable effects that participate in structural type identity.
        effects: LIRCallableEffects,
        /// The structural compile-time term denoting the function result type.
        ///
        result_type: GenericLIRType,
    },
    Specialization {
        declaration: GenericLIRDeclarationReference,
        arguments: Vec<GenericLIRCompileTimeTermID>,
    },
}

/// Closed values that require no compile-time evaluation environment.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum GenericLIRConcreteValue {
    SignedInteger {
        type_: GenericLIRType,
        bit_width: u16,
        value: i128,
    },
    BuiltinType(GenericLIRBuiltinType),
    /// One authenticated ordinary scalar from the Core environment.
    CoreScalarType(GenericLIRCoreScalar),
    /// The authenticated immutable `Core.String` runtime type.
    ///
    /// String is intentionally not a scalar: its logical value carries both
    /// an immutable UTF-8 storage identity and an explicit code-unit count.
    CoreStringType,
    /// The compile-time type value for one target-owned carrier identity.
    ///
    /// This logical identity deliberately contains no physical ABI layout.
    /// Generic LIR can transport values with this type, while monomorphic and
    /// native lowering remain responsible for deciding physical support.
    TargetCarrierType(GenericLIRTargetCarrier),
    /// The canonical compile-time value denoting one nominal runtime type.
    ///
    NominalStructType(GenericLIRStructID),
    /// The canonical compile-time value denoting one nominal enum type.
    NominalEnumType(GenericLIREnumID),
    Universe(u32),
    ProtocolConstructor(GenericLIRProtocolConstructorID),
    ProtocolProposition(GenericLIRProtocolPropositionID),
    ConformanceWitness(GenericLIRConformanceWitnessID),
}

/// Built-in types whose identity is intrinsic to the generic representation.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum GenericLIRBuiltinType {
    Bool,
    Int,
    Int32,
    Protocol,
    Type,
    Unit,
}

/// Closed ordinary scalar identities supplied by authenticated Core source.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum GenericLIRCoreScalar {
    Byte,
}

/// Exact immutable UTF-8 payload retained by a static String instruction.
///
/// The explicit count is part of the language value contract. It is repeated
/// here, rather than inferred by later consumers, so every phase preserves the
/// fact that String observation never scans for a terminator.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LIRStaticUTF8Value {
    pub(crate) utf8_code_units: Box<[u8]>,
    pub(crate) utf8_code_unit_count: usize,
}

impl LIRStaticUTF8Value {
    pub(crate) fn new(utf8_code_units: Box<[u8]>, utf8_code_unit_count: usize) -> Self {
        assert_eq!(
            utf8_code_units.len(),
            utf8_code_unit_count,
            "a static UTF-8 value's explicit count equals its payload extent",
        );
        Self {
            utf8_code_units,
            utf8_code_unit_count,
        }
    }

    /// Returns the exact immutable UTF-8 bytes, including embedded NUL.
    pub fn utf8_code_units(&self) -> &[u8] {
        &self.utf8_code_units
    }

    /// Returns the exact number of UTF-8 code units in the value.
    pub const fn utf8_code_unit_count(&self) -> usize {
        self.utf8_code_unit_count
    }
}

/// Complete bounds evidence for one String code-unit observation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LIRStringBoundsEvidence {
    /// A direct static String and direct integer constant prove one exact index.
    ///
    /// The String operand must be defined directly by `StringLiteral`, the
    /// index operand directly by `IntegerConstant`, this stored index must
    /// equal that integer exactly, and it must be less than the literal's
    /// explicit code-unit count. Generic and monomorphic validation
    /// reauthenticate all four facts before native lowering may omit a dynamic
    /// guard.
    KnownInBounds {
        /// The exact normalized nonnegative index proved by checking.
        index: usize,
    },
    /// Native lowering must guard `0 <= index < count` before addressing.
    RuntimeGuardRequired,
}

/// Target-carrier identities preserved without semantic-arena ownership.
///
/// ABI layout is intentionally absent. The selected target description remains
/// the sole authority for physical facts when later lowering gains support.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum GenericLIRTargetCarrier {
    CInt,
    CSize,
    CRawPointer,
    POSIXSSize,
}

impl GenericLIRTargetCarrier {
    /// Returns the authenticated environment role that owns this carrier.
    pub const fn environment_module_role(self) -> EnvironmentModuleRole {
        match self {
            Self::CInt | Self::CSize | Self::CRawPointer => EnvironmentModuleRole::C,
            Self::POSIXSSize => EnvironmentModuleRole::POSIX,
        }
    }

    /// Returns the unambiguous Lace spelling used by debug presentations.
    pub const fn qualified_name(self) -> &'static str {
        match self {
            Self::CInt => "C.Int",
            Self::CSize => "C.Size",
            Self::CRawPointer => "C.RawPtr",
            Self::POSIXSSize => "POSIX.SSize",
        }
    }
}

/// Closed compiler identity of an authenticated target-pointer constructor.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum GenericLIRTargetPointerConstructorKind {
    /// The C environment's typed object-pointer constructor `C.Ptr<T>`.
    CPtr,
}

impl GenericLIRTargetPointerConstructorKind {
    /// Returns the authenticated environment role that owns this constructor.
    pub const fn environment_module_role(self) -> EnvironmentModuleRole {
        match self {
            Self::CPtr => EnvironmentModuleRole::C,
        }
    }

    /// Returns the unambiguous Lace spelling used by debug presentations.
    pub const fn qualified_name(self) -> &'static str {
        match self {
            Self::CPtr => "C.Ptr",
        }
    }
}

/// Closed compiler identity of an authenticated bodyless operation.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum GenericLIRCompilerOperationKind {
    /// An operation authenticated by one selected target component.
    Target(GenericLIRTargetOperationKind),
    /// An explicit conversion between logically distinct integer scalar types.
    ScalarBoundary(GenericLIRScalarBoundaryOperation),
}

impl GenericLIRCompilerOperationKind {
    /// Returns the authenticated environment role that owns this operation.
    pub const fn environment_module_role(self) -> EnvironmentModuleRole {
        match self {
            Self::Target(operation) => operation.environment_module_role(),
            Self::ScalarBoundary(operation) => operation.environment_module_role(),
        }
    }

    /// Returns the unambiguous Lace spelling used by debug presentations.
    pub const fn qualified_name(self) -> &'static str {
        match self {
            Self::Target(operation) => operation.qualified_name(),
            Self::ScalarBoundary(operation) => operation.qualified_name(),
        }
    }
}

/// Closed target-family operation carried inside generic compiler-operation identity.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum GenericLIRTargetOperationKind {
    /// Equality over two values of the selected target's C `int` carrier.
    CEqual,
}

impl GenericLIRTargetOperationKind {
    /// Returns the authenticated environment role that owns this operation.
    pub const fn environment_module_role(self) -> EnvironmentModuleRole {
        match self {
            Self::CEqual => EnvironmentModuleRole::C,
        }
    }

    /// Returns the unambiguous Lace spelling used by debug presentations.
    pub const fn qualified_name(self) -> &'static str {
        match self {
            Self::CEqual => "C.equal",
        }
    }
}

/// Exact scalar crossing retained independently of source names.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum GenericLIRScalarBoundaryOperation {
    /// Total `Core.Byte` observation as `Int32`.
    CoreInt32FromByte,
    /// Checked `Core.Byte` construction from `Int32`.
    CoreByteFromInt32,
    /// Checked `Int32` construction from Lace `Int`.
    CoreInt32FromLaceInt,
    /// Checked `C.Int` construction from Lace `Int`.
    CIntFromLaceInt,
    /// Checked Lace `Int` construction from `C.Int`.
    CLaceIntFromCInt,
    /// Checked `C.Size` construction from Lace `Int`.
    CSizeFromLaceInt,
    /// Checked Lace `Int` construction from `C.Size`.
    CLaceIntFromCSize,
    /// Checked `POSIX.SSize` construction from Lace `Int`.
    POSIXSSizeFromLaceInt,
    /// Checked Lace `Int` construction from `POSIX.SSize`.
    POSIXLaceIntFromSSize,
}

impl GenericLIRScalarBoundaryOperation {
    /// Derives the one permitted range pair from operation identity and target facts.
    ///
    /// The operation identity chooses logical endpoints. The checked program's
    /// retained target description supplies any available layout facts.
    /// Generic LIR includes unused Core operations, so a logical Lace `Int`
    /// endpoint can be recorded before a runtime use requires its layout.
    pub(crate) fn expected_range(
        self,
        target: TargetDescription,
    ) -> GenericLIRScalarBoundaryRangeEvidence {
        let lace_int_layout = target
            .lace_data_layout()
            .map(lace_target::LaceDataLayout::int);
        self.expected_range_with_lace_int_layout(target, lace_int_layout)
    }

    // Keeping the ordinary Lace layout explicit here lets the absence case be
    // exercised without manufacturing a target description for another host.
    fn expected_range_with_lace_int_layout(
        self,
        target: TargetDescription,
        lace_int_layout: Option<LaceIntegerLayout>,
    ) -> GenericLIRScalarBoundaryRangeEvidence {
        let lace_int = GenericLIRScalarIntegerDomain::LaceInt(lace_int_layout);
        let carrier = |carrier| {
            let layout = match carrier {
                GenericLIRTargetCarrier::CInt => target
                    .c_abi()
                    .expect("C scalar boundaries require the selected C ABI")
                    .int(),
                GenericLIRTargetCarrier::CSize => target
                    .c_abi()
                    .expect("C scalar boundaries require the selected C ABI")
                    .size(),
                GenericLIRTargetCarrier::POSIXSSize => target
                    .posix_abi()
                    .expect("POSIX scalar boundaries require the selected POSIX ABI")
                    .ssize(),
                GenericLIRTargetCarrier::CRawPointer => {
                    unreachable!("scalar boundaries do not cross raw-pointer carriers")
                }
            };
            GenericLIRScalarIntegerDomain::Target { carrier, layout }
        };
        let (source, destination) = match self {
            Self::CoreInt32FromByte => (
                GenericLIRScalarIntegerDomain::Byte,
                GenericLIRScalarIntegerDomain::Int32,
            ),
            Self::CoreByteFromInt32 => (
                GenericLIRScalarIntegerDomain::Int32,
                GenericLIRScalarIntegerDomain::Byte,
            ),
            Self::CoreInt32FromLaceInt => (lace_int, GenericLIRScalarIntegerDomain::Int32),
            Self::CIntFromLaceInt => (lace_int, carrier(GenericLIRTargetCarrier::CInt)),
            Self::CLaceIntFromCInt => (carrier(GenericLIRTargetCarrier::CInt), lace_int),
            Self::CSizeFromLaceInt => (lace_int, carrier(GenericLIRTargetCarrier::CSize)),
            Self::CLaceIntFromCSize => (carrier(GenericLIRTargetCarrier::CSize), lace_int),
            Self::POSIXSSizeFromLaceInt => (lace_int, carrier(GenericLIRTargetCarrier::POSIXSSize)),
            Self::POSIXLaceIntFromSSize => (carrier(GenericLIRTargetCarrier::POSIXSSize), lace_int),
        };
        GenericLIRScalarBoundaryRangeEvidence {
            source,
            destination,
        }
    }
}

/// Exact nominal constructors used to materialize one checked conversion outcome.
///
/// These identities were authenticated from Core before HIR existed. Generic
/// lowering only rehomes them; it does not search for case names or assume
/// source ordinals from a separately reconstructed enum.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct GenericLIRScalarBoundaryOutcomeEvidence {
    pub(crate) result_enum: GenericLIREnumID,
    pub(crate) success_case: GenericLIREnumCaseID,
    pub(crate) success_payload: GenericLIREnumPayloadSlotID,
    pub(crate) failure_case: GenericLIREnumCaseID,
    pub(crate) failure_payload: GenericLIREnumPayloadSlotID,
    pub(crate) integer_conversion_error_enum: GenericLIREnumID,
    pub(crate) below_minimum_case: GenericLIREnumCaseID,
    pub(crate) above_maximum_case: GenericLIREnumCaseID,
}

/// A logical integer domain and its available selected-target layout facts.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum GenericLIRScalarIntegerDomain {
    /// Core's unsigned eight-bit scalar.
    Byte,
    /// The target-independent signed 32-bit scalar.
    Int32,
    /// Ordinary Lace `Int` with its layout when the selected target supplies one.
    LaceInt(Option<LaceIntegerLayout>),
    /// One selected target ABI integer carrier.
    Target {
        /// Logical target-carrier identity.
        carrier: GenericLIRTargetCarrier,
        /// Selected ABI range and alignment facts.
        layout: ABIIntegerLayout,
    },
}

/// Logical domains and available layouts for an authenticated boundary.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct GenericLIRScalarBoundaryRangeEvidence {
    pub(crate) source: GenericLIRScalarIntegerDomain,
    pub(crate) destination: GenericLIRScalarIntegerDomain,
}

impl GenericLIRScalarBoundaryRangeEvidence {
    /// Returns the logical source domain with its available layout facts.
    pub const fn source(self) -> GenericLIRScalarIntegerDomain {
        self.source
    }

    /// Returns the logical destination domain with its available layout facts.
    pub const fn destination(self) -> GenericLIRScalarIntegerDomain {
        self.destination
    }
}

impl GenericLIRScalarBoundaryOutcomeEvidence {
    /// Returns the exact closed `Core.Result` enum template.
    pub const fn result_enum(self) -> GenericLIREnumID {
        self.result_enum
    }

    /// Returns the exact `Success` case.
    pub const fn success_case(self) -> GenericLIREnumCaseID {
        self.success_case
    }

    /// Returns the destination-valued `Success` payload slot.
    pub const fn success_payload(self) -> GenericLIREnumPayloadSlotID {
        self.success_payload
    }

    /// Returns the exact `Failure` case.
    pub const fn failure_case(self) -> GenericLIREnumCaseID {
        self.failure_case
    }

    /// Returns the error-valued `Failure` payload slot.
    pub const fn failure_payload(self) -> GenericLIREnumPayloadSlotID {
        self.failure_payload
    }

    /// Returns the exact `Core.IntegerConversionError` enum.
    pub const fn integer_conversion_error_enum(self) -> GenericLIREnumID {
        self.integer_conversion_error_enum
    }

    /// Returns the exact below-minimum error case.
    pub const fn below_minimum_case(self) -> GenericLIREnumCaseID {
        self.below_minimum_case
    }

    /// Returns the exact above-maximum error case.
    pub const fn above_maximum_case(self) -> GenericLIREnumCaseID {
        self.above_maximum_case
    }
}

impl GenericLIRScalarBoundaryOperation {
    /// Returns the authenticated component that owns this operation.
    pub const fn environment_module_role(self) -> EnvironmentModuleRole {
        match self {
            Self::CoreInt32FromByte | Self::CoreByteFromInt32 | Self::CoreInt32FromLaceInt => {
                EnvironmentModuleRole::Core
            }
            Self::CIntFromLaceInt
            | Self::CLaceIntFromCInt
            | Self::CSizeFromLaceInt
            | Self::CLaceIntFromCSize => EnvironmentModuleRole::C,
            Self::POSIXSSizeFromLaceInt | Self::POSIXLaceIntFromSSize => {
                EnvironmentModuleRole::POSIX
            }
        }
    }

    /// Returns the unambiguous source-facing operation spelling.
    pub const fn qualified_name(self) -> &'static str {
        match self {
            Self::CoreInt32FromByte => "Core.int32",
            Self::CoreByteFromInt32 => "Core.byte",
            Self::CoreInt32FromLaceInt => "Core.checked_int32",
            Self::CIntFromLaceInt => "C.int",
            Self::CLaceIntFromCInt | Self::CLaceIntFromCSize => "C.lace_int",
            Self::CSizeFromLaceInt => "C.size",
            Self::POSIXSSizeFromLaceInt => "POSIX.ssize",
            Self::POSIXLaceIntFromSSize => "POSIX.lace_int",
        }
    }
}

/// Inert generic-LIR metadata for one authenticated target carrier.
///
/// The record deliberately contains no semantic declaration or module ID.
/// `environment_module_role` retains trusted ownership, while `declared_type`
/// points at the structural program-owned term used by signatures and values.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericLIRTargetCarrierDeclaration {
    pub(crate) id: GenericLIRTargetCarrierDeclarationID,
    pub(crate) environment_module_role: EnvironmentModuleRole,
    pub(crate) carrier: GenericLIRTargetCarrier,
    pub(crate) declaration_span: Span,
    pub(crate) name_span: Span,
    pub(crate) declared_type: GenericLIRType,
}

impl GenericLIRTargetCarrierDeclaration {
    /// Returns this declaration's identity in the owning generic-LIR program.
    pub const fn id(&self) -> GenericLIRTargetCarrierDeclarationID {
        self.id
    }

    /// Returns the authenticated environment role that supplied the declaration.
    pub const fn environment_module_role(&self) -> EnvironmentModuleRole {
        self.environment_module_role
    }

    /// Returns the closed compiler identity of the declared carrier.
    pub const fn carrier(&self) -> GenericLIRTargetCarrier {
        self.carrier
    }

    /// Returns the exact source extent of the authenticated declaration.
    pub const fn declaration_span(&self) -> Span {
        self.declaration_span
    }

    /// Returns the exact source span of the authenticated carrier name.
    pub const fn name_span(&self) -> Span {
        self.name_span
    }

    /// Returns the structural type value introduced by this declaration.
    pub const fn declared_type(&self) -> GenericLIRType {
        self.declared_type
    }
}

/// Inert generic-LIR metadata for one authenticated target-pointer constructor.
///
/// Binder presentation is retained because it belongs to the checked target
/// declaration contract. Pointer type terms refer to this record by ID rather
/// than copying its kind, so validation can prove that every application has
/// same-program authentication evidence.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericLIRTargetPointerConstructorDeclaration {
    pub(crate) id: GenericLIRTargetPointerConstructorDeclarationID,
    pub(crate) environment_module_role: EnvironmentModuleRole,
    pub(crate) kind: GenericLIRTargetPointerConstructorKind,
    pub(crate) declaration_span: Span,
    pub(crate) name_span: Span,
    pub(crate) parameter_name: String,
    pub(crate) parameter_span: Span,
    pub(crate) annotation_span: Option<Span>,
    pub(crate) parameter_type: GenericLIRType,
}

impl GenericLIRTargetPointerConstructorDeclaration {
    /// Returns this declaration's identity in the owning generic-LIR program.
    pub const fn id(&self) -> GenericLIRTargetPointerConstructorDeclarationID {
        self.id
    }

    /// Returns the authenticated environment role that supplied the declaration.
    pub const fn environment_module_role(&self) -> EnvironmentModuleRole {
        self.environment_module_role
    }

    /// Returns the closed compiler identity of the constructor.
    pub const fn kind(&self) -> GenericLIRTargetPointerConstructorKind {
        self.kind
    }

    /// Returns the exact source extent of the authenticated declaration.
    pub const fn declaration_span(&self) -> Span {
        self.declaration_span
    }

    /// Returns the exact source span of the authenticated declaration name.
    pub const fn name_span(&self) -> Span {
        self.name_span
    }

    /// Returns the written name of the constructor's sole type binder.
    pub fn parameter_name(&self) -> &str {
        &self.parameter_name
    }

    /// Returns the exact source span of the constructor's sole binder.
    pub const fn parameter_span(&self) -> Span {
        self.parameter_span
    }

    /// Returns the written classifier annotation span, if one was present.
    pub const fn annotation_span(&self) -> Option<Span> {
        self.annotation_span
    }

    /// Returns the effective classifier of the constructor's sole binder.
    pub const fn parameter_type(&self) -> GenericLIRType {
        self.parameter_type
    }
}

/// Generic-LIR metadata for one authenticated compiler-provided callable.
///
/// The logical signature is phase-owned and self-contained. A call instruction
/// may name this record directly, but the declaration itself never masquerades
/// as a function template or foreign symbol: it enters no module, root, body,
/// or native-symbol inventory.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericLIRCompilerOperationDeclaration {
    pub(crate) id: GenericLIRCompilerOperationDeclarationID,
    pub(crate) environment_module_role: EnvironmentModuleRole,
    pub(crate) kind: GenericLIRCompilerOperationKind,
    pub(crate) declaration_span: Span,
    pub(crate) name_span: Span,
    pub(crate) signature_span: Span,
    pub(crate) parameters: Vec<GenericLIRCompilerOperationParameter>,
    pub(crate) effects: LIRCallableEffects,
    pub(crate) result_type: GenericLIRType,
    pub(crate) scalar_outcome: Option<GenericLIRScalarBoundaryOutcomeEvidence>,
    pub(crate) scalar_range: Option<GenericLIRScalarBoundaryRangeEvidence>,
}

impl GenericLIRCompilerOperationDeclaration {
    /// Returns this declaration's identity in the owning generic-LIR program.
    pub const fn id(&self) -> GenericLIRCompilerOperationDeclarationID {
        self.id
    }

    /// Returns the authenticated environment role that supplied the declaration.
    pub const fn environment_module_role(&self) -> EnvironmentModuleRole {
        self.environment_module_role
    }

    /// Returns the closed compiler identity of the operation.
    pub const fn kind(&self) -> GenericLIRCompilerOperationKind {
        self.kind
    }

    /// Returns the exact source extent of the authenticated declaration.
    pub const fn declaration_span(&self) -> Span {
        self.declaration_span
    }

    /// Returns the exact source span of the authenticated operation name.
    pub const fn name_span(&self) -> Span {
        self.name_span
    }

    /// Returns the source extent of the written callable signature.
    pub const fn signature_span(&self) -> Span {
        self.signature_span
    }

    /// Returns logical parameter contracts in declaration order.
    pub fn parameters(&self) -> &[GenericLIRCompilerOperationParameter] {
        &self.parameters
    }

    /// Returns the logical invocation effects carried by the operation.
    pub const fn effects(&self) -> LIRCallableEffects {
        self.effects
    }

    /// Returns the structural logical result type of the operation.
    pub const fn result_type(&self) -> GenericLIRType {
        self.result_type
    }

    /// Returns exact constructors for a checked scalar conversion result.
    ///
    /// Only checked scalar boundaries carry this evidence. Total scalar
    /// observations and target-family operations return `None`.
    pub const fn scalar_outcome(&self) -> Option<GenericLIRScalarBoundaryOutcomeEvidence> {
        self.scalar_outcome
    }

    /// Returns the scalar boundary's logical domains and available layouts.
    ///
    /// Every scalar boundary, including a total observation, carries this
    /// evidence. Target-family operations return `None`.
    pub const fn scalar_range(&self) -> Option<GenericLIRScalarBoundaryRangeEvidence> {
        self.scalar_range
    }
}

/// One ordered logical parameter of an authenticated compiler operation.
///
/// External labels and structural types are callable identity. Internal source
/// parameter spellings do not participate in that identity, and no body exists
/// to consume them, so they are intentionally absent from this phase-owned
/// signature metadata.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericLIRCompilerOperationParameter {
    pub(crate) external_label: Option<String>,
    pub(crate) type_: GenericLIRType,
}

impl GenericLIRCompilerOperationParameter {
    /// Returns the exact external label required at a call site.
    pub fn external_label(&self) -> Option<&str> {
        self.external_label.as_deref()
    }

    /// Returns the structural logical type of this parameter.
    pub const fn type_(&self) -> GenericLIRType {
        self.type_
    }
}

/// Checked linkage contract together with its exact source provenance.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct GenericLIRForeignLinkage {
    pub(crate) symbol_contract: LIRForeignSymbolContract,
    pub(crate) clause_span: Span,
    pub(crate) calling_convention_span: Span,
    pub(crate) symbol_span: Span,
}

impl GenericLIRForeignLinkage {
    /// Returns the complete external-symbol compatibility contract.
    pub const fn symbol_contract(&self) -> &LIRForeignSymbolContract {
        &self.symbol_contract
    }

    /// Returns the exact decoded external symbol bytes.
    pub fn symbol(&self) -> &LIRForeignSymbolName {
        self.symbol_contract.symbol()
    }

    /// Returns the selected target evidence used to admit this linkage.
    pub const fn target_description(&self) -> TargetDescription {
        self.symbol_contract.target_description()
    }

    /// Returns the target-supported foreign calling convention.
    pub const fn calling_convention(&self) -> ForeignCallingConvention {
        self.symbol_contract.calling_convention()
    }

    /// Returns the complete source linkage-clause extent.
    pub const fn clause_span(&self) -> Span {
        self.clause_span
    }

    /// Returns the literal that selected the calling convention.
    pub const fn calling_convention_span(&self) -> Span {
        self.calling_convention_span
    }

    /// Returns the literal that supplied the external symbol.
    pub const fn symbol_span(&self) -> Span {
        self.symbol_span
    }
}

/// One ordered parameter in a foreign function's canonical logical signature.
///
/// Only the external label and checked structural type participate in callable
/// identity. Internal source names and their spans remain in the parallel
/// [`GenericLIRForeignFunctionParameter`] inventory.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct GenericLIRForeignFunctionSignatureParameter {
    pub(crate) external_label: Option<String>,
    pub(crate) type_: GenericLIRForeignParameterType,
}

impl GenericLIRForeignFunctionSignatureParameter {
    /// Returns the exact external label required at a call site.
    pub fn external_label(&self) -> Option<&str> {
        self.external_label.as_deref()
    }

    /// Returns the structural logical parameter type.
    pub const fn type_(&self) -> GenericLIRForeignParameterType {
        self.type_
    }
}

/// Logical parameter category of a checked foreign callable.
///
/// Byte regions are retained beside ordinary LIR values rather than being
/// smuggled into [`GenericLIRType`]. This makes it impossible for an ordinary
/// instruction, local, or return value to acquire capability type identity.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum GenericLIRForeignParameterType {
    /// One ordinary logical Lace value.
    Value(GenericLIRType),
    /// One non-first-class call-scoped byte-region operand.
    ByteRegion(ForeignByteRegionKind),
}

impl GenericLIRForeignParameterType {
    /// Returns the ordinary type term, or `None` for a region capability.
    pub const fn value_type(self) -> Option<GenericLIRType> {
        match self {
            Self::Value(type_) => Some(type_),
            Self::ByteRegion(_) => None,
        }
    }
}

/// Canonical logical callable signature of one foreign function.
///
/// This signature remains independent of both source parameter metadata and
/// target ABI normalization. In particular, every logical `Unit` parameter
/// remains present here even when it contributes no ABI slot.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct GenericLIRForeignFunctionSignature {
    pub(crate) parameters: Box<[GenericLIRForeignFunctionSignatureParameter]>,
    pub(crate) effects: LIRCallableEffects,
    pub(crate) result_type: GenericLIRType,
}

impl GenericLIRForeignFunctionSignature {
    /// Returns logical parameters in declaration order.
    pub fn parameters(&self) -> &[GenericLIRForeignFunctionSignatureParameter] {
        &self.parameters
    }

    /// Returns the checked callable effects.
    pub const fn effects(&self) -> LIRCallableEffects {
        self.effects
    }

    /// Returns the structural logical result type.
    pub const fn result_type(&self) -> GenericLIRType {
        self.result_type
    }
}

/// Source metadata for one logical foreign-function parameter.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericLIRForeignFunctionParameter {
    pub(crate) logical_ordinal: usize,
    pub(crate) external_label: Option<String>,
    pub(crate) internal_name: String,
    pub(crate) span: Span,
    pub(crate) external_label_span: Option<Span>,
    pub(crate) internal_name_span: Span,
    pub(crate) type_span: Span,
    pub(crate) type_: GenericLIRForeignParameterType,
}

impl GenericLIRForeignFunctionParameter {
    /// Returns this parameter's position in the logical signature.
    pub const fn logical_ordinal(&self) -> usize {
        self.logical_ordinal
    }

    /// Returns the external call label, including keyword-shaped labels.
    pub fn external_label(&self) -> Option<&str> {
        self.external_label.as_deref()
    }

    /// Returns the declaration-local binding spelling.
    pub fn internal_name(&self) -> &str {
        &self.internal_name
    }

    /// Returns the complete parameter source extent.
    pub const fn span(&self) -> Span {
        self.span
    }

    /// Returns the external label span when one was written.
    pub const fn external_label_span(&self) -> Option<Span> {
        self.external_label_span
    }

    /// Returns the internal parameter name span.
    pub const fn internal_name_span(&self) -> Span {
        self.internal_name_span
    }

    /// Returns the required type-annotation expression span.
    pub const fn type_span(&self) -> Span {
        self.type_span
    }

    /// Returns the canonical logical parameter type.
    pub const fn type_(&self) -> GenericLIRForeignParameterType {
        self.type_
    }
}

/// Inert generic-LIR metadata for one checked foreign function declaration.
///
/// `declaration` preserves the ordinary Lace name and declaration identity.
/// This record separately preserves source metadata, the canonical logical
/// signature, ordinal-bearing lowering evidence, and exact symbol contract.
/// It does not represent executable code until a later call instruction names
/// its dedicated foreign identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericLIRForeignFunctionDeclaration {
    pub(crate) id: GenericLIRForeignFunctionDeclarationID,
    pub(crate) declaration: GenericLIRDeclarationID,
    pub(crate) code_block_index: usize,
    pub(crate) declaration_span: Span,
    pub(crate) name_span: Span,
    pub(crate) signature_span: Span,
    pub(crate) terminator_span: Span,
    pub(crate) parameters: Box<[GenericLIRForeignFunctionParameter]>,
    pub(crate) signature: GenericLIRForeignFunctionSignature,
    pub(crate) linkage: GenericLIRForeignLinkage,
    pub(crate) abi_lowering_signature: LIRForeignABILoweringSignature,
}

impl GenericLIRForeignFunctionDeclaration {
    /// Returns this declaration's dedicated identity in the generic-LIR program.
    pub const fn id(&self) -> GenericLIRForeignFunctionDeclarationID {
        self.id
    }

    /// Returns the ordinary Lace declaration-content identity.
    pub const fn declaration(&self) -> GenericLIRDeclarationID {
        self.declaration
    }

    /// Returns the document-local code-block index containing the declaration.
    pub const fn code_block_index(&self) -> usize {
        self.code_block_index
    }

    /// Returns the complete foreign declaration source extent.
    pub const fn declaration_span(&self) -> Span {
        self.declaration_span
    }

    /// Returns the declared Lace name's source span.
    pub const fn name_span(&self) -> Span {
        self.name_span
    }

    /// Returns the logical callable signature's source extent.
    pub const fn signature_span(&self) -> Span {
        self.signature_span
    }

    /// Returns the required bodyless semicolon's source span.
    pub const fn terminator_span(&self) -> Span {
        self.terminator_span
    }

    /// Returns source metadata for every logical parameter, including `Unit`.
    pub fn parameters(&self) -> &[GenericLIRForeignFunctionParameter] {
        &self.parameters
    }

    /// Returns the canonical unnormalized Lace callable signature.
    pub const fn signature(&self) -> &GenericLIRForeignFunctionSignature {
        &self.signature
    }

    /// Returns exact linkage and source-literal evidence.
    pub const fn linkage(&self) -> &GenericLIRForeignLinkage {
        &self.linkage
    }

    /// Returns the ordinal-bearing ABI lowering view.
    pub const fn abi_lowering_signature(&self) -> &LIRForeignABILoweringSignature {
        &self.abi_lowering_signature
    }

    /// Returns the ordinal-free ABI compatibility view.
    pub const fn abi_compatibility_signature(&self) -> &LIRForeignABICompatibilitySignature {
        self.linkage.symbol_contract().compatibility_signature()
    }
}

/// Compile-time operations the first generic LIR can preserve structurally.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum GenericLIRCompileTimeIntrinsic {
    AddInteger,
}

/// A declaration together with the environment that applies its enclosing binders.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct GenericLIRDeclarationReference {
    declaration: GenericLIRDeclarationID,
    environment: GenericLIRSubstitutionEnvironmentID,
}

impl GenericLIRDeclarationReference {
    pub(crate) const fn new(
        declaration: GenericLIRDeclarationID,
        environment: GenericLIRSubstitutionEnvironmentID,
    ) -> Self {
        Self {
            declaration,
            environment,
        }
    }

    pub fn declaration(self) -> GenericLIRDeclarationID {
        self.declaration
    }
    pub fn environment(self) -> GenericLIRSubstitutionEnvironmentID {
        self.environment
    }
}

/// A generic wrapper together with substitutions for its enclosing context.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct GenericLIRGenericReference {
    generic: GenericLIRGenericID,
    environment: GenericLIRSubstitutionEnvironmentID,
}

impl GenericLIRGenericReference {
    pub(crate) const fn new(
        generic: GenericLIRGenericID,
        environment: GenericLIRSubstitutionEnvironmentID,
    ) -> Self {
        Self {
            generic,
            environment,
        }
    }

    pub fn generic(self) -> GenericLIRGenericID {
        self.generic
    }
    pub fn environment(self) -> GenericLIRSubstitutionEnvironmentID {
        self.environment
    }
}

/// One binder occurrence under the substitutions for its enclosing context.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct GenericLIRBinderReference {
    binder: GenericLIRBinderID,
    environment: GenericLIRSubstitutionEnvironmentID,
}

impl GenericLIRBinderReference {
    pub(crate) const fn new(
        binder: GenericLIRBinderID,
        environment: GenericLIRSubstitutionEnvironmentID,
    ) -> Self {
        Self {
            binder,
            environment,
        }
    }

    pub fn binder(self) -> GenericLIRBinderID {
        self.binder
    }
    pub fn environment(self) -> GenericLIRSubstitutionEnvironmentID {
        self.environment
    }
}

/// One abstract requirement occurrence under its enclosing substitutions.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct GenericLIRConformanceRequirementReference {
    requirement: GenericLIRConformanceRequirementID,
    environment: GenericLIRSubstitutionEnvironmentID,
}

impl GenericLIRConformanceRequirementReference {
    pub(crate) const fn new(
        requirement: GenericLIRConformanceRequirementID,
        environment: GenericLIRSubstitutionEnvironmentID,
    ) -> Self {
        Self {
            requirement,
            environment,
        }
    }

    pub fn requirement(self) -> GenericLIRConformanceRequirementID {
        self.requirement
    }
    pub fn environment(self) -> GenericLIRSubstitutionEnvironmentID {
        self.environment
    }
}

/// One implementation occurrence under its enclosing substitutions.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct GenericLIRImplementationReference {
    implementation: GenericLIRImplementationID,
    environment: GenericLIRSubstitutionEnvironmentID,
}

impl GenericLIRImplementationReference {
    pub(crate) const fn new(
        implementation: GenericLIRImplementationID,
        environment: GenericLIRSubstitutionEnvironmentID,
    ) -> Self {
        Self {
            implementation,
            environment,
        }
    }

    pub fn implementation(self) -> GenericLIRImplementationID {
        self.implementation
    }
    pub fn environment(self) -> GenericLIRSubstitutionEnvironmentID {
        self.environment
    }
}

/// A callable function application: template identity plus its substitutions.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct GenericLIRFunctionReference {
    template: GenericLIRFunctionID,
    environment: GenericLIRSubstitutionEnvironmentID,
}

impl GenericLIRFunctionReference {
    pub(crate) const fn new(
        template: GenericLIRFunctionID,
        environment: GenericLIRSubstitutionEnvironmentID,
    ) -> Self {
        Self {
            template,
            environment,
        }
    }

    pub fn template(self) -> GenericLIRFunctionID {
        self.template
    }
    pub fn environment(self) -> GenericLIRSubstitutionEnvironmentID {
        self.environment
    }
}

/// Any operation that generic LIR can invoke without semantic name lookup.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum GenericLIRCallableReference {
    /// One ordinary function template under its exact substitutions.
    Function(GenericLIRFunctionReference),
    /// One bodyless foreign declaration with separately retained ABI evidence.
    ForeignFunction(GenericLIRForeignFunctionDeclarationID),
    /// One authenticated compiler-provided operation with no external symbol.
    CompilerOperation(GenericLIRCompilerOperationDeclarationID),
    /// One irreducible compiler-kernel operation.
    KernelIntrinsic(GenericLIRKernelIntrinsic),
}

/// An exact callable declaration selected for one protocol requirement.
///
/// Runtime calls always identify an already-applied function template through
/// [`GenericLIRCallableReference`]. A protocol requirement may itself be
/// generic, however, in which case its witness table must retain the selected
/// generic wrapper so later specialization can apply the requirement's local
/// arguments parametrically. Bodyless foreign declarations and authenticated
/// compiler operations instead carry their closed, program-owned inventory
/// identities. Keeping all five cases distinct prevents an unspecialized
/// generic or an external callable from masquerading as a defined function.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum GenericLIRRequirementImplementationReference {
    Function(GenericLIRFunctionReference),
    Generic(GenericLIRGenericReference),
    ForeignFunction(GenericLIRForeignFunctionDeclarationID),
    CompilerOperation(GenericLIRCompilerOperationDeclarationID),
    KernelIntrinsic(GenericLIRKernelIntrinsic),
}

/// One structurally interned node in a persistent substitution chain.
///
/// A frame is the application of one generic occurrence to its complete
/// binder telescope. Its `generic.environment()` must equal its `parent`: both
/// designate the substitutions in force before this frame is applied. The
/// arguments correspond one-for-one, in order, with the referenced generic's
/// binders, and the evidence corresponds one-for-one, in order, with that
/// generic's conformance requirements. Every referenced value belongs to the
/// same program, and following `parent` links must terminate at the program's
/// unique empty environment.
///
/// A builder must reuse an existing ID for an equal parent/generic/argument/
/// evidence tuple. The empty environment likewise has the single identity
/// returned by [`GenericLIRProgram::empty_environment`]. These conditions make
/// the chain an unambiguous substitution telescope rather than two competing
/// encodings of an enclosing context.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct GenericLIRSubstitutionEnvironment {
    pub(crate) id: GenericLIRSubstitutionEnvironmentID,
    pub(crate) kind: GenericLIRSubstitutionEnvironmentKind,
}

impl GenericLIRSubstitutionEnvironment {
    pub fn id(&self) -> GenericLIRSubstitutionEnvironmentID {
        self.id
    }
    pub fn kind(&self) -> &GenericLIRSubstitutionEnvironmentKind {
        &self.kind
    }
}

/// Empty or frame-bearing forms of a persistent substitution environment.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum GenericLIRSubstitutionEnvironmentKind {
    Empty,
    Frame {
        parent: GenericLIRSubstitutionEnvironmentID,
        generic: GenericLIRGenericReference,
        arguments: Vec<GenericLIRCompileTimeTermID>,
        evidence: Vec<GenericLIREvidence>,
    },
}

/// Evidence supplied by an abstract requirement or a concrete conformance.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum GenericLIREvidence {
    Abstract(GenericLIRConformanceRequirementReference),
    Concrete(GenericLIRConformanceWitnessID),
}

/// A generic constraint asserting that a subject satisfies a proposition.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct GenericLIRConformanceRequirement {
    pub(crate) id: GenericLIRConformanceRequirementID,
    pub(crate) generic: GenericLIRGenericID,
    pub(crate) proposition: GenericLIRProtocolPropositionID,
    pub(crate) source_span: Option<Span>,
}

impl GenericLIRConformanceRequirement {
    pub fn id(&self) -> GenericLIRConformanceRequirementID {
        self.id
    }
    pub fn generic(&self) -> GenericLIRGenericID {
        self.generic
    }
    pub fn proposition(&self) -> GenericLIRProtocolPropositionID {
        self.proposition
    }
    pub fn source_span(&self) -> Option<Span> {
        self.source_span
    }
}

/// A protocol-like constructor whose implicit subject is its first argument.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericLIRProtocolConstructor {
    pub(crate) id: GenericLIRProtocolConstructorID,
    pub(crate) declaration: GenericLIRDeclarationID,
    pub(crate) this_parameter: GenericLIRBinderID,
    pub(crate) requirements: Vec<GenericLIRProtocolRequirementID>,
}

impl GenericLIRProtocolConstructor {
    pub fn id(&self) -> GenericLIRProtocolConstructorID {
        self.id
    }
    pub fn declaration(&self) -> GenericLIRDeclarationID {
        self.declaration
    }
    pub fn this_parameter(&self) -> GenericLIRBinderID {
        self.this_parameter
    }
    pub fn requirements(&self) -> &[GenericLIRProtocolRequirementID] {
        &self.requirements
    }
}

/// A callable operation required by a protocol constructor.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericLIRProtocolRequirement {
    pub(crate) id: GenericLIRProtocolRequirementID,
    pub(crate) exposed_declaration: GenericLIRDeclarationID,
    pub(crate) declaration: GenericLIRDeclarationID,
    pub(crate) protocol: GenericLIRProtocolConstructorID,
    pub(crate) parameters: Vec<GenericLIRDeclarationID>,
    pub(crate) source_span: Option<Span>,
}

impl GenericLIRProtocolRequirement {
    pub fn id(&self) -> GenericLIRProtocolRequirementID {
        self.id
    }
    /// Returns the declaration selected by protocol lookup and witness maps.
    ///
    /// For a generic requirement this is its outer generic wrapper; otherwise
    /// it is the callable requirement declaration itself.
    pub fn exposed_declaration(&self) -> GenericLIRDeclarationID {
        self.exposed_declaration
    }
    /// Returns the inner callable requirement content that owns parameters.
    pub fn declaration(&self) -> GenericLIRDeclarationID {
        self.declaration
    }
    pub fn protocol(&self) -> GenericLIRProtocolConstructorID {
        self.protocol
    }
    pub fn parameters(&self) -> &[GenericLIRDeclarationID] {
        &self.parameters
    }
    pub fn source_span(&self) -> Option<Span> {
        self.source_span
    }
}

/// A structurally interned protocol constructor application.
///
/// Equal constructor/argument pairs in one program must share an ID.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct GenericLIRProtocolProposition {
    pub(crate) id: GenericLIRProtocolPropositionID,
    pub(crate) constructor: GenericLIRProtocolConstructorID,
    pub(crate) arguments: Vec<GenericLIRCompileTimeTermID>,
}

impl GenericLIRProtocolProposition {
    pub fn id(&self) -> GenericLIRProtocolPropositionID {
        self.id
    }
    pub fn constructor(&self) -> GenericLIRProtocolConstructorID {
        self.constructor
    }
    pub fn arguments(&self) -> &[GenericLIRCompileTimeTermID] {
        &self.arguments
    }
}

/// One entry in a complete protocol witness table.
///
/// Its position is semantically significant: entry `i` satisfies requirement
/// `i` of the witnessed proposition's protocol constructor. The requirement
/// reference records that exact requirement under the witness occurrence's
/// substitutions, while the callable records the already-selected satisfying
/// declaration. It is never a name-based association.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct GenericLIRRequirementWitness {
    requirement: GenericLIRDeclarationReference,
    implementation: GenericLIRRequirementImplementationReference,
}

impl GenericLIRRequirementWitness {
    pub(crate) const fn new(
        requirement: GenericLIRDeclarationReference,
        implementation: GenericLIRRequirementImplementationReference,
    ) -> Self {
        Self {
            requirement,
            implementation,
        }
    }

    /// Returns the exact specialized requirement being satisfied.
    pub fn requirement(self) -> GenericLIRDeclarationReference {
        self.requirement
    }
    pub fn implementation(self) -> GenericLIRRequirementImplementationReference {
        self.implementation
    }
}

/// The source form represented by an implementation body.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum GenericLIRImplementationKind {
    Plain,
    Conformance,
}

/// A plain organizational body or a conformance implementation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericLIRImplementation {
    pub(crate) id: GenericLIRImplementationID,
    pub(crate) kind: GenericLIRImplementationKind,
    pub(crate) declaration: GenericLIRDeclarationID,
    pub(crate) direct_members: Vec<GenericLIRDeclarationID>,
}

impl GenericLIRImplementation {
    pub fn id(&self) -> GenericLIRImplementationID {
        self.id
    }
    pub fn kind(&self) -> GenericLIRImplementationKind {
        self.kind
    }
    /// Returns the unspecialized implementation content represented here.
    ///
    /// An occurrence's enclosing substitutions live in
    /// [`GenericLIRImplementationReference`], just as function templates and
    /// function references keep definition and application identity separate.
    pub fn declaration(&self) -> GenericLIRDeclarationID {
        self.declaration
    }
    pub fn direct_members(&self) -> &[GenericLIRDeclarationID] {
        &self.direct_members
    }
}

/// Complete, structurally interned evidence that a proposition holds.
///
/// `requirements` contains exactly one entry for every requirement of the
/// proposition's protocol constructor, in constructor declaration order. It
/// cannot omit, duplicate, or permute requirements. Each entry refers to the
/// corresponding specialized requirement and to the callable selected from the
/// represented implementation occurrence. Lowering records this complete table
/// explicitly, so monomorphization never needs to reopen semantic declarations
/// or repeat conformance lookup. Equal proposition/implementation/mapping
/// tuples in one program must share an ID.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct GenericLIRConformanceWitness {
    pub(crate) id: GenericLIRConformanceWitnessID,
    pub(crate) proposition: GenericLIRProtocolPropositionID,
    pub(crate) implementation: GenericLIRImplementationReference,
    pub(crate) requirements: Vec<GenericLIRRequirementWitness>,
}

impl GenericLIRConformanceWitness {
    pub fn id(&self) -> GenericLIRConformanceWitnessID {
        self.id
    }
    pub fn proposition(&self) -> GenericLIRProtocolPropositionID {
        self.proposition
    }
    pub fn implementation(&self) -> GenericLIRImplementationReference {
        self.implementation
    }
    pub fn requirements(&self) -> &[GenericLIRRequirementWitness] {
        &self.requirements
    }
}

/// A generic function template checked once under symbolic binders.
///
/// Its explicit entry ID and every block ID belong to this exact function. The
/// program publication seal requires all blocks reachable, every edge typed,
/// and every SSA use dominated by its definition; clients may therefore consume
/// `blocks` in any presentation order without changing control-flow meaning.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericLIRFunction {
    pub(crate) id: GenericLIRFunctionID,
    pub(crate) declaration: GenericLIRDeclarationID,
    pub(crate) source_span: Option<Span>,
    pub(crate) linkage_stem: String,
    pub(crate) effects: LIRCallableEffects,
    pub(crate) parameters: Vec<GenericLIRParameter>,
    pub(crate) logical_result_type: GenericLIRType,
    pub(crate) return_type: GenericLIRType,
    pub(crate) entry_block_id: GenericLIRBlockID,
    pub(crate) blocks: Vec<GenericLIRBlock>,
}

impl GenericLIRFunction {
    pub fn id(&self) -> GenericLIRFunctionID {
        self.id
    }
    pub fn declaration(&self) -> GenericLIRDeclarationID {
        self.declaration
    }
    pub fn source_span(&self) -> Option<Span> {
        self.source_span
    }
    /// Returns the deterministic target-safe base of this function's native symbol.
    ///
    /// A closed non-generic function can use this value directly. Specialized
    /// instances append their structural environment encoding, while the one
    /// validated program entry point alone retains the exact stem `main`.
    /// Source-facing diagnostics obtain the declaration spelling separately.
    pub fn linkage_stem(&self) -> &str {
        &self.linkage_stem
    }
    /// Returns the source callable effects retained for validation.
    pub const fn effects(&self) -> LIRCallableEffects {
        self.effects
    }
    pub fn parameters(&self) -> &[GenericLIRParameter] {
        &self.parameters
    }
    /// Returns the result type observed by Lace source.
    ///
    /// For a function with `inout` parameters, [`Self::return_type`] instead
    /// describes the hidden tuple returned between LIR functions.
    ///
    pub fn logical_result_type(&self) -> GenericLIRType {
        self.logical_result_type
    }
    /// Returns the internal outcome type transferred to a direct caller.
    ///
    /// This equals [`Self::logical_result_type`] when every parameter is
    /// value-passed. Otherwise it is the structural tuple containing the
    /// logical result followed by final `inout` parameter values.
    ///
    pub fn return_type(&self) -> GenericLIRType {
        self.return_type
    }
    /// Returns the exact block at which execution of this function begins.
    pub fn entry_block_id(&self) -> GenericLIRBlockID {
        self.entry_block_id
    }
    pub fn blocks(&self) -> &[GenericLIRBlock] {
        &self.blocks
    }
    /// Finds one exact block without interpreting its ID as presentation order.
    pub fn find_block(&self, id: GenericLIRBlockID) -> Option<&GenericLIRBlock> {
        self.blocks.iter().find(|block| block.id == id)
    }
}

/// A runtime parameter of a generic function template.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericLIRParameter {
    pub(crate) value: GenericLIRValueID,
    pub(crate) declaration: GenericLIRDeclarationID,
    pub(crate) passing_mode: LIRParameterPassingMode,
    pub(crate) type_: GenericLIRType,
}

impl GenericLIRParameter {
    pub fn value(&self) -> GenericLIRValueID {
        self.value
    }
    pub fn declaration(&self) -> GenericLIRDeclarationID {
        self.declaration
    }
    /// Returns whether this entry value is copied in or threaded back out.
    ///
    pub fn passing_mode(&self) -> LIRParameterPassingMode {
        self.passing_mode
    }
    pub fn type_(&self) -> GenericLIRType {
        self.type_
    }
}

/// One sealed basic block in a generic function template's control-flow graph.
///
/// Block parameters define ordered SSA values at block entry. Every predecessor
/// supplies one correspondingly typed argument through its branch destination.
/// The block ID, rather than presentation order or display name, is the target
/// of control-flow edges.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericLIRBlock {
    pub(crate) id: GenericLIRBlockID,
    pub(crate) display_name: Option<String>,
    pub(crate) source_span: Option<Span>,
    pub(crate) parameters: Vec<GenericLIRBlockParameter>,
    pub(crate) instructions: Vec<GenericLIRInstruction>,
    pub(crate) terminator: GenericLIRTerminator,
}

impl GenericLIRBlock {
    /// Returns this block's function-owned stable identity.
    pub fn id(&self) -> GenericLIRBlockID {
        self.id
    }
    /// Returns optional human-oriented metadata that never identifies a block.
    pub fn display_name(&self) -> Option<&str> {
        self.display_name.as_deref()
    }
    pub fn source_span(&self) -> Option<Span> {
        self.source_span
    }
    /// Returns the ordered SSA values supplied by every incoming edge.
    pub fn parameters(&self) -> &[GenericLIRBlockParameter] {
        &self.parameters
    }
    pub fn instructions(&self) -> &[GenericLIRInstruction] {
        &self.instructions
    }
    pub fn terminator(&self) -> &GenericLIRTerminator {
        &self.terminator
    }
}

/// One typed SSA definition introduced at the entry of a basic block.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericLIRBlockParameter {
    pub(crate) value: GenericLIRValueID,
    pub(crate) type_: GenericLIRType,
    pub(crate) source_span: Option<Span>,
}

impl GenericLIRBlockParameter {
    /// Returns the runtime value defined by this block parameter.
    pub fn value(&self) -> GenericLIRValueID {
        self.value
    }

    /// Returns the runtime type required of the corresponding edge argument.
    pub fn type_(&self) -> GenericLIRType {
        self.type_
    }

    /// Returns the source range that introduced this incoming value, when any.
    pub fn source_span(&self) -> Option<Span> {
        self.source_span
    }
}

/// A runtime instruction and the typed value it defines.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericLIRInstruction {
    pub(crate) result: GenericLIRValueID,
    pub(crate) result_type: GenericLIRType,
    pub(crate) source_span: Option<Span>,
    pub(crate) kind: GenericLIRInstructionKind,
}

impl GenericLIRInstruction {
    pub fn result(&self) -> GenericLIRValueID {
        self.result
    }
    pub fn result_type(&self) -> GenericLIRType {
        self.result_type
    }
    pub fn source_span(&self) -> Option<Span> {
        self.source_span
    }
    pub fn kind(&self) -> &GenericLIRInstructionKind {
        &self.kind
    }
}

/// The stage at which one fixed-Array index check discharges its obligation.
///
/// Generic LIR preserves semantic evidence instead of inferring it again from
/// operands. A known index needs no runtime guard, a runtime index has
/// a concrete count but no normalized source index, and a deferred check
/// retains at least one rigid term for specialization to resolve.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum GenericLIRArrayBoundsEvidence {
    /// Semantic checking proved `0 <= index < count`.
    KnownInBounds,
    /// A concrete count requires a dynamic check of the runtime index.
    RuntimeGuardRequired,
    /// A rigid count or normalized rigid index requires specialization.
    DeferredToSpecialization,
}

/// Bounds evidence retained by one call-scoped foreign byte region.
///
/// Unlike an Array element index, a region owns two runtime operands. A generic
/// Array retains literal bounds so specialization can reject an always-invalid
/// instantiation; a String never defers because its descriptor supplies the
/// runtime extent directly.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GenericLIRForeignByteRegionBoundsEvidence {
    /// Semantic checking proved both literal bounds against a concrete count.
    KnownInBounds {
        /// Exact nonnegative starting offset.
        start: i128,
        /// Exact nonnegative selected extent.
        count: i128,
    },
    /// At least one bound requires a check against a runtime-known extent.
    RuntimeGuardRequired,
    /// A generic Array count prevents the final bounds judgment.
    DeferredToSpecialization {
        /// Exact nonnegative literal start, or `None` for a runtime operand.
        start: Option<i128>,
        /// Exact nonnegative literal count, or `None` for a runtime operand.
        count: Option<i128>,
    },
}

/// One evaluated ordinary value that can back a non-first-class byte region.
///
/// The discriminant preserves both storage identity and access mode. Later
/// phases can therefore obtain an Array's compile-time count or a String
/// descriptor's runtime count without rediscovering a checked source type.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GenericLIRForeignByteRegionSource {
    /// One by-value fixed Byte Array exposed read-only.
    ReadOnlyArray {
        array_type: GenericLIRType,
        value: GenericLIRValueID,
    },
    /// One by-value length-bearing String exposed read-only.
    ReadOnlyString {
        string_type: GenericLIRType,
        value: GenericLIRValueID,
    },
    /// One fixed Byte Array whose complete value is republished after return.
    MutableArray {
        array_type: GenericLIRType,
        value: GenericLIRValueID,
    },
}

impl GenericLIRForeignByteRegionSource {
    /// Returns the native access mode authenticated for this source.
    pub const fn kind(self) -> ForeignByteRegionKind {
        match self {
            Self::ReadOnlyArray { .. } | Self::ReadOnlyString { .. } => {
                ForeignByteRegionKind::ReadOnly
            }
            Self::MutableArray { .. } => ForeignByteRegionKind::Mutable,
        }
    }

    /// Returns the already evaluated ordinary SSA source value.
    pub const fn value(self) -> GenericLIRValueID {
        match self {
            Self::ReadOnlyArray { value, .. }
            | Self::ReadOnlyString { value, .. }
            | Self::MutableArray { value, .. } => value,
        }
    }

    /// Returns the exact ordinary runtime source type.
    pub const fn source_type(self) -> GenericLIRType {
        match self {
            Self::ReadOnlyArray { array_type, .. } | Self::MutableArray { array_type, .. } => {
                array_type
            }
            Self::ReadOnlyString { string_type, .. } => string_type,
        }
    }

    /// Returns the fixed Array type when Array storage backs this source.
    pub const fn array_type(self) -> Option<GenericLIRType> {
        match self {
            Self::ReadOnlyArray { array_type, .. } | Self::MutableArray { array_type, .. } => {
                Some(array_type)
            }
            Self::ReadOnlyString { .. } => None,
        }
    }
}

/// One non-first-class argument of a direct foreign call.
///
/// `bounds_check` names an earlier dominating proof over the exact same source
/// descriptor. Neither this record nor the call instruction produces a
/// region-typed value, so a region cannot enter locals, branches, returns, or
/// ordinary calls.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct GenericLIRForeignByteRegionArgument {
    pub(crate) source: GenericLIRForeignByteRegionSource,
    pub(crate) start: GenericLIRValueID,
    pub(crate) count: GenericLIRValueID,
    pub(crate) bounds_check: GenericLIRValueID,
}

impl GenericLIRForeignByteRegionArgument {
    /// Returns whether this operand grants read-only or mutable native access.
    pub const fn kind(self) -> ForeignByteRegionKind {
        self.source.kind()
    }

    /// Returns the exact evaluated source descriptor.
    pub const fn source(self) -> GenericLIRForeignByteRegionSource {
        self.source
    }

    /// Returns the target-`Int` starting-offset operand.
    pub const fn start(self) -> GenericLIRValueID {
        self.start
    }

    /// Returns the target-`Int` selected-extent operand.
    pub const fn count(self) -> GenericLIRValueID {
        self.count
    }

    /// Returns the dominating same-source bounds-check result.
    pub const fn bounds_check(self) -> GenericLIRValueID {
        self.bounds_check
    }
}

/// One logical operand of a foreign call containing region capabilities.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GenericLIRForeignCallArgument {
    /// An ordinary by-value logical parameter.
    Value(GenericLIRValueID),
    /// A compiler-owned call-scoped byte-region operand.
    ByteRegion(GenericLIRForeignByteRegionArgument),
}

/// One checked index and replacement value in a functional Array update.
///
/// The checked index must be the result of a [`GenericLIRInstructionKind::CheckArrayIndex`]
/// for the Array updated by the containing instruction. Keeping that provenance
/// in SSA lets one checked index be reused for a preceding read and a later
/// writeback without reevaluating an operand or repeating a dynamic trap.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct GenericLIRArrayElementUpdate {
    pub(crate) checked_index: GenericLIRValueID,
    pub(crate) value: GenericLIRValueID,
}

impl GenericLIRArrayElementUpdate {
    /// Creates one typed replacement from an already checked Array index.
    pub(crate) const fn new(checked_index: GenericLIRValueID, value: GenericLIRValueID) -> Self {
        Self {
            checked_index,
            value,
        }
    }

    /// Returns the same-Array checked index that designates the replaced element.
    pub const fn checked_index(&self) -> GenericLIRValueID {
        self.checked_index
    }

    /// Returns the new logical element value.
    pub const fn value(&self) -> GenericLIRValueID {
        self.value
    }
}

/// Executable operations preserved before specialization.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum GenericLIRInstructionKind {
    /// Defines Lace's unique runtime value of the canonical `Unit` type.
    UnitConstant,
    /// Defines one of the two values of the canonical `Bool` type.
    BooleanConstant(bool),
    /// Defines a mathematical integer interpreted by its exact logical result type.
    IntegerConstant(i128),
    /// Defines one immutable length-bearing String from exact UTF-8 code units.
    StringLiteral(LIRStaticUTF8Value),
    /// Observes a String value's explicit UTF-8 code-unit count as Lace `Int`.
    StringCodeUnitCount { operand: GenericLIRValueID },
    /// Observes one exact UTF-8 code unit after complete bounds checking.
    StringCodeUnit {
        operand: GenericLIRValueID,
        index: GenericLIRValueID,
        bounds_evidence: LIRStringBoundsEvidence,
    },
    /// Produces one complete nonempty structural tuple after its operands.
    ///
    /// Elements retain source evaluation order. Their result type carries the
    /// corresponding structural element types, so no nominal constructor or
    /// field identity is needed.
    ConstructTuple {
        /// Ordered logical element values.
        elements: Vec<GenericLIRValueID>,
    },
    /// Produces one complete fixed-array value from source-ordered elements.
    ///
    /// The compact result type is the sole authority for cardinality and
    /// element type. This operation never invents fields or an address-backed
    /// representation.
    ConstructArray {
        /// Ordered logical element values.
        elements: Vec<GenericLIRValueID>,
    },
    /// Produces a fixed Array by copying one already-evaluated value.
    ///
    /// The count remains a compile-time term rather than an expanded operand
    /// list, preserving both symbolic generic identity and the source
    /// guarantee that the element executes once.
    RepeatArray {
        /// Sole evaluated value copied into every logical element place.
        element: GenericLIRValueID,
        /// Normalized count, definitionally equal to the result Array count.
        count: GenericLIRCompileTimeTermID,
    },
    /// Produces an Array type's compile-time cardinality as runtime `Int`.
    ///
    /// A value base is evaluated exactly once and retained to prove that
    /// ordering. A place base contributes no value because designating storage
    /// for `.count` must not load, copy, or move the aggregate.
    ArrayCount {
        /// The exact structural Array type whose cardinality is observed.
        array_type: GenericLIRType,
        /// The evaluated value base, or `None` for a place designation.
        evaluated_base: Option<GenericLIRValueID>,
    },
    /// Checks one evaluated target-`Int` index against an exact Array type.
    ///
    /// This operation is the sole owner of the bounds obligation. It returns
    /// the same logical index after proving it usable, either statically or
    /// through a runtime guard. Selection and update consume that result as
    /// provenance rather than carrying duplicate evidence.
    CheckArrayIndex {
        /// The target-`Int` index evaluated after place designation.
        index: GenericLIRValueID,
        /// The exact source range of the index operand.
        index_span: Span,
        /// The exact structural Array type against which `index` is checked.
        array_type: GenericLIRType,
        /// The normalized source index, when semantic evaluation found one.
        normalized_index: Option<GenericLIRCompileTimeTermID>,
        /// The retained semantic or specialization-time bounds obligation.
        bounds_evidence: GenericLIRArrayBoundsEvidence,
    },
    /// Proves one complete `[start, start + count)` region is within its source.
    ///
    /// The instruction appears immediately after source, start, and count
    /// evaluation. Its `Unit` result is opaque dominating evidence consumed by
    /// exactly one later [`Self::ForeignCall`]. Native runtime checking must use
    /// the overflow-safe predicate `start < 0 || count < 0 || start > N ||
    /// count > N - start`.
    CheckForeignByteRegionBounds {
        /// The already-evaluated source and its exact extent authority.
        source: GenericLIRForeignByteRegionSource,
        /// The already-evaluated target-`Int` starting offset.
        start: GenericLIRValueID,
        /// The already-evaluated target-`Int` selected extent.
        count: GenericLIRValueID,
        /// The semantic proof state retained for specialization.
        bounds_evidence: GenericLIRForeignByteRegionBoundsEvidence,
    },
    /// Selects one logical element through a same-Array checked index.
    ///
    /// The operation remains independent of physical storage. The checked
    /// index's defining instruction owns all bounds behavior, so a backend
    /// cannot accidentally guard a read differently from a later writeback.
    SelectArrayElement {
        /// The complete Array value available when selection occurs.
        base: GenericLIRValueID,
        /// The result of a same-Array `CheckArrayIndex`.
        checked_index: GenericLIRValueID,
        /// The exact structural Array type of `base`.
        array_type: GenericLIRType,
    },
    /// Produces a new Array with one or more logical elements replaced.
    ///
    /// This operation is functional: `base` remains unchanged. A batch groups
    /// writebacks under one root reconstruction. Multi-element batches require
    /// pairwise-distinct known indices; a single replacement may retain a
    /// runtime-checked index.
    UpdateArrayElements {
        /// The exact structural Array type of `base` and the result.
        array_type: GenericLIRType,
        /// The old Array whose other logical elements are preserved.
        base: GenericLIRValueID,
        /// Complete checked-index/value replacements.
        updates: Vec<GenericLIRArrayElementUpdate>,
    },
    /// Selects one logical element from an already-evaluated tuple value.
    ProjectTupleElement {
        /// The complete structural tuple value being projected.
        base: GenericLIRValueID,
        /// The selected zero-based logical element position.
        ordinal: usize,
    },
    /// Produces a new tuple value with one logical element replaced.
    ///
    /// This operation is functional: `base` remains unchanged, and `value`
    /// must have the exact type of the selected structural element.
    UpdateTupleElement {
        /// The old tuple whose other logical elements are preserved.
        base: GenericLIRValueID,
        /// The selected zero-based logical element position.
        ordinal: usize,
        /// The new logical value stored at `ordinal`.
        value: GenericLIRValueID,
    },
    /// Produces one complete nominal product from declaration-ordered fields.
    ///
    ConstructStruct {
        /// The exact nominal definition whose value is produced.
        ///
        structure: GenericLIRStructID,
        /// Complete field/value pairs in declaration and evaluation order.
        ///
        initializers: Vec<GenericLIRStructFieldInitializer>,
    },
    /// Produces one nominal enum case from its complete ordered payload.
    ///
    /// The case identity includes its nominal owner and flattened source
    /// ordinal. Initializers retain exact slot/value correspondence without
    /// choosing a physical tag or payload layout.
    ConstructEnumCase {
        /// The exact source case operation being applied.
        case: GenericLIREnumCaseID,
        /// Complete payload operands in declaration and evaluation order.
        initializers: Vec<GenericLIREnumPayloadInitializer>,
    },
    /// Selects one exact logical field from an aggregate SSA value.
    ProjectField {
        /// The already-evaluated aggregate value being projected.
        base: GenericLIRValueID,
        /// The owner-qualified nominal field selected from `base`.
        field: GenericLIRFieldID,
    },
    /// Produces a new aggregate value with one logical stored field replaced.
    ///
    /// This operation is functional: `base` remains unchanged, and the result
    /// has the exact nominal type owned by `field`. Source assignment lowers to
    /// one or more updates only after checking a writable place; the operation
    /// itself never implies address-backed storage or in-place mutation.
    UpdateField {
        /// The old aggregate whose unchanged fields are preserved in the result.
        base: GenericLIRValueID,
        /// The exact mutable nominal field replaced in the result.
        field: GenericLIRFieldID,
        /// The new logical value stored for `field`.
        value: GenericLIRValueID,
    },
    Call {
        callable: GenericLIRCallableReference,
        arguments: Vec<GenericLIRValueID>,
        /// Checked source authorization retained outside the runtime operands.
        authorization: LIRCallAuthorization,
    },
    /// Invokes a foreign symbol with at least one non-first-class byte region.
    ///
    /// Logical arguments remain in source order. The physical C adapter alone
    /// expands each region into address/count slots, spills representation-
    /// independent Arrays to contiguous bytes, and reloads mutable regions
    /// after normal return.
    ForeignCall {
        /// The exact direct foreign declaration selected by semantic checking.
        callable: GenericLIRCallableReference,
        /// Logical value and region operands in source parameter order.
        arguments: Vec<GenericLIRForeignCallArgument>,
        /// Checked source authorization retained outside runtime operands.
        authorization: LIRCallAuthorization,
    },
    /// Crosses explicitly from compile-time representation into runtime data.
    MaterializeCompileTimeTerm { term: GenericLIRCompileTimeTermID },
}

/// The sole source-anchored control-flow operation ending a generic LIR block.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericLIRTerminator {
    pub(crate) source_span: Option<Span>,
    pub(crate) kind: GenericLIRTerminatorKind,
}

impl GenericLIRTerminator {
    pub fn source_span(&self) -> Option<Span> {
        self.source_span
    }
    pub fn kind(&self) -> &GenericLIRTerminatorKind {
        &self.kind
    }
}

/// The control-flow operation carried by a generic LIR terminator.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum GenericLIRTerminatorKind {
    /// Transfers one value to the enclosing function's exit.
    Return(GenericLIRValueID),
    /// Transfers control and ordered incoming operands to one exact block.
    Branch(GenericLIRBranchDestination),
    /// Selects one of two distinct destinations from a canonical Bool value.
    ConditionalBranch {
        condition: GenericLIRValueID,
        true_destination: GenericLIRBranchDestination,
        false_destination: GenericLIRBranchDestination,
    },
    /// Selects one destination from a complete runtime-possible case inventory.
    ///
    /// Every group is nonempty, targets a distinct edge, and retains cases in
    /// canonical definition order. Groups are ordered by the ascending ordinal
    /// of their first case; their flattened cases need not be globally ordered.
    /// The groups together cover each runtime-possible case once, so one
    /// wildcard/default body appears as one group and one edge.
    SwitchEnum {
        /// The already-evaluated nominal enum value being selected.
        scrutinee: GenericLIRValueID,
        /// A complete disjoint partition of runtime-possible cases by destination.
        case_groups: Vec<GenericLIREnumSwitchCaseGroup>,
    },
    /// Ends an untargeted path after producing an uninhabited logical value.
    ///
    /// `source` is available at this terminator and has a statically
    /// uninhabited type. The terminator consumes no physical representation,
    /// produces no replacement value, and has no successor.
    Unreachable { source: GenericLIRValueID },
    /// Ends a path through one authenticated unconditional trap call.
    ///
    /// The preceding call instruction retains the exact kernel identity. This
    /// terminator records its independent noncontinuation contract without
    /// falsely claiming that the call's ordinary `Unit` result is uninhabited.
    Trap,
}

/// One nonempty set of logical enum cases selecting the same control-flow edge.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericLIREnumSwitchCaseGroup {
    pub(crate) cases: Vec<GenericLIREnumCaseID>,
    pub(crate) destination: GenericLIRBranchDestination,
}

impl GenericLIREnumSwitchCaseGroup {
    pub(crate) fn new(
        cases: Vec<GenericLIREnumCaseID>,
        destination: GenericLIRBranchDestination,
    ) -> Self {
        assert!(
            !cases.is_empty(),
            "an enum-switch case group selects at least one logical case"
        );
        Self { cases, destination }
    }

    /// Returns owner-qualified cases in canonical enum-definition order.
    pub fn cases(&self) -> &[GenericLIREnumCaseID] {
        &self.cases
    }

    /// Returns the edge selected when the scrutinee contains this case.
    pub fn destination(&self) -> &GenericLIRBranchDestination {
        &self.destination
    }
}

/// One control-flow edge and the ordered operands it supplies.
///
/// An **incoming operand** supplies one target block parameter. Ordinary
/// control flow carries an SSA value already available before the edge. An
/// enum switch may instead produce one payload slot while selecting its exact
/// case. Keeping these origins distinct lets LIR describe logical extraction
/// without inventing a standalone projection instruction or payload layout.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GenericLIRIncomingOperand {
    /// One SSA definition available before control traverses this edge.
    Value(GenericLIRValueID),
    /// One logical payload value produced by an exact-case enum-switch edge.
    Payload(GenericLIREnumPayloadSlotID),
}

/// One control-flow edge and the ordered operands it supplies.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericLIRBranchDestination {
    pub(crate) target: GenericLIRBlockID,
    pub(crate) incoming: Vec<GenericLIRIncomingOperand>,
}

impl GenericLIRBranchDestination {
    /// Creates an ordinary edge from existing SSA values.
    ///
    /// Payload-producing edges use [`Self::new_with_incoming`] so their
    /// distinct provenance remains explicit at the construction site.
    pub(crate) fn new(target: GenericLIRBlockID, arguments: Vec<GenericLIRValueID>) -> Self {
        Self {
            target,
            incoming: arguments
                .into_iter()
                .map(GenericLIRIncomingOperand::Value)
                .collect(),
        }
    }

    /// Creates an edge from an explicit ordered incoming-operand contract.
    pub(crate) fn new_with_incoming(
        target: GenericLIRBlockID,
        incoming: Vec<GenericLIRIncomingOperand>,
    ) -> Self {
        Self { target, incoming }
    }

    /// Returns the exact destination block of this edge.
    pub fn target(&self) -> GenericLIRBlockID {
        self.target
    }

    /// Returns the ordered operands paired with the target's parameters.
    pub fn incoming(&self) -> &[GenericLIRIncomingOperand] {
        &self.incoming
    }
}

#[cfg(test)]
mod foreign_declaration_publication_tests {
    use std::panic::{catch_unwind, AssertUnwindSafe};

    use lace_target::{resolve_target, ForeignCallingConvention, Target};

    use super::*;

    /// Builds two compatible logical identities for one exact external symbol.
    fn foreign_program() -> Option<GenericLIRProgram> {
        let target = resolve_target(Target::Host);
        if target.c_abi().is_none()
            || !target
                .supported_foreign_calling_conventions()
                .contains(&ForeignCallingConvention::C)
        {
            return None;
        }

        let fixture = crate::semantic_test_support::StandardKernelModule::parse(
            "foreign-publication-invariants.lace",
            "foreign(\"C\", symbol: \"shared_symbol\") unsafe func first(in value: Unit);\n\
             foreign(\"C\", symbol: \"shared_symbol\") unsafe func second(with other: Unit);\n\
             func main() -> Int32 { return 0 }\n",
        );
        let checked = lace_sema::check_module(fixture.kernel_input(), fixture.module())
            .expect("the foreign publication fixture should pass semantic checking");
        Some(
            crate::lower_checked_program(&checked)
                .expect("unused checked foreign metadata should lower generically"),
        )
    }

    #[test]
    fn publication_rejects_a_foreign_records_wrong_lace_declaration() {
        let Some(mut program) = foreign_program() else {
            return;
        };
        let [first, second] = program.foreign_function_declarations() else {
            panic!("the fixture should contain two foreign declarations")
        };
        let first_declaration = first.declaration();
        let mut malformed = second.clone();
        malformed.declaration = first_declaration;

        assert!(catch_unwind(AssertUnwindSafe(|| {
            program.replace_test_foreign_function_declaration(malformed);
        }))
        .is_err());
    }

    #[test]
    fn publication_rejects_an_abi_view_that_disagrees_with_logical_unit() {
        let Some(mut program) = foreign_program() else {
            return;
        };
        let pointer = program
            .target_description()
            .c_abi()
            .expect("the guarded host has C ABI facts")
            .pointer();
        let mut malformed = program.foreign_function_declarations()[0].clone();
        malformed
            .linkage
            .symbol_contract
            .compatibility_signature
            .parameter_types = vec![LIRForeignABIValueType::Pointer(pointer)].into_boxed_slice();

        assert!(catch_unwind(AssertUnwindSafe(|| {
            program.replace_test_foreign_function_declaration(malformed);
        }))
        .is_err());
    }

    #[test]
    fn publication_rejects_source_metadata_with_the_wrong_logical_ordinal() {
        let Some(mut program) = foreign_program() else {
            return;
        };
        let mut malformed = program.foreign_function_declarations()[0].clone();
        malformed.parameters[0].logical_ordinal = 1;

        assert!(catch_unwind(AssertUnwindSafe(|| {
            program.replace_test_foreign_function_declaration(malformed);
        }))
        .is_err());
    }

    #[test]
    fn publication_rejects_source_metadata_with_a_missing_external_label_span() {
        let Some(mut program) = foreign_program() else {
            return;
        };
        let mut malformed = program.foreign_function_declarations()[0].clone();
        malformed.parameters[0].external_label_span = None;

        assert!(catch_unwind(AssertUnwindSafe(|| {
            program.replace_test_foreign_function_declaration(malformed);
        }))
        .is_err());
    }

    #[test]
    fn publication_rejects_a_foreign_programs_declaration_identity() {
        let (Some(mut first), Some(second)) = (foreign_program(), foreign_program()) else {
            return;
        };
        let mut malformed = first.foreign_function_declarations()[0].clone();
        malformed.declaration = second.foreign_function_declarations()[0].declaration();

        assert!(catch_unwind(AssertUnwindSafe(|| {
            first.replace_test_foreign_function_declaration(malformed);
        }))
        .is_err());
    }
}

#[cfg(test)]
mod scalar_boundary_publication_tests {
    use lace_target::{resolve_target, IntegerSignedness, Target};

    use super::*;

    #[test]
    fn narrowing_retains_its_logical_source_without_a_selected_int_layout() {
        let range = GenericLIRScalarBoundaryOperation::CoreInt32FromLaceInt
            .expected_range_with_lace_int_layout(resolve_target(Target::Host), None);

        assert_eq!(range.source(), GenericLIRScalarIntegerDomain::LaceInt(None));
        assert_eq!(range.destination(), GenericLIRScalarIntegerDomain::Int32);
    }

    fn scalar_program() -> GenericLIRProgram {
        crate::external_callable_test_support::lower_scalar_program(
            "import C\nimport POSIX\nfunc main() -> Int32 { return 0 }\n",
        )
    }

    fn operation_index(
        program: &GenericLIRProgram,
        kind: GenericLIRScalarBoundaryOperation,
    ) -> usize {
        program
            .compiler_operation_declarations
            .iter()
            .position(|operation| {
                operation.kind() == GenericLIRCompilerOperationKind::ScalarBoundary(kind)
            })
            .expect("the standard scalar fixture retains every operation kind")
    }

    #[test]
    #[should_panic(
        expected = "scalar range evidence is derived from exact operation identity and selected target"
    )]
    fn publication_rejects_equal_width_signed_layout_substitution() {
        let mut program = scalar_program();
        let c_size = program
            .target_description()
            .c_abi()
            .expect("the host scalar fixture has C ABI facts")
            .size();
        let ssize = program
            .target_description()
            .posix_abi()
            .expect("the host scalar fixture has POSIX ABI facts")
            .ssize();
        assert_eq!(c_size.bit_width(), ssize.bit_width());
        assert_eq!(c_size.signedness(), IntegerSignedness::Unsigned);
        assert_eq!(ssize.signedness(), IntegerSignedness::Signed);

        let index = operation_index(
            &program,
            GenericLIRScalarBoundaryOperation::CSizeFromLaceInt,
        );
        let range = program.compiler_operation_declarations[index]
            .scalar_range
            .as_mut()
            .expect("C.size retains range evidence");
        let GenericLIRScalarIntegerDomain::Target { layout, .. } = &mut range.destination else {
            unreachable!("C.size has a target-owned destination")
        };
        *layout = ssize;

        program.assert_structural_invariants();
    }

    #[test]
    #[should_panic(
        expected = "a scalar boundary parameter has the exact logical source-domain type"
    )]
    fn publication_rejects_a_same_width_foreign_endpoint_identity() {
        let mut program = scalar_program();
        let ssize_index = operation_index(
            &program,
            GenericLIRScalarBoundaryOperation::POSIXLaceIntFromSSize,
        );
        let ssize_type = program.compiler_operation_declarations[ssize_index].parameters[0].type_;
        let c_size_index = operation_index(
            &program,
            GenericLIRScalarBoundaryOperation::CLaceIntFromCSize,
        );
        program.compiler_operation_declarations[c_size_index].parameters[0].type_ = ssize_type;

        program.assert_structural_invariants();
    }

    #[test]
    #[should_panic(expected = "the Result Success argument is the scalar destination-domain type")]
    fn publication_rejects_an_outcome_application_for_another_boundary() {
        let mut program = scalar_program();
        let c_int_index =
            operation_index(&program, GenericLIRScalarBoundaryOperation::CIntFromLaceInt);
        let c_int_result = program.compiler_operation_declarations[c_int_index].result_type;
        let byte_index = operation_index(
            &program,
            GenericLIRScalarBoundaryOperation::CoreByteFromInt32,
        );
        program.compiler_operation_declarations[byte_index].result_type = c_int_result;

        program.assert_structural_invariants();
    }

    #[test]
    #[should_panic(expected = "below-minimum evidence names the exact authenticated case")]
    fn publication_rejects_swapped_scalar_error_case_meanings() {
        let mut program = scalar_program();
        let index = operation_index(
            &program,
            GenericLIRScalarBoundaryOperation::CoreByteFromInt32,
        );
        let evidence = program.compiler_operation_declarations[index]
            .scalar_outcome
            .as_mut()
            .expect("Core.byte retains exact error-case evidence");
        std::mem::swap(
            &mut evidence.below_minimum_case,
            &mut evidence.above_maximum_case,
        );

        program.assert_structural_invariants();
    }

    #[test]
    #[should_panic(expected = "scalar Success evidence names the exact authenticated case")]
    fn publication_rejects_swapped_scalar_result_case_meanings() {
        let mut program = scalar_program();
        let index = operation_index(
            &program,
            GenericLIRScalarBoundaryOperation::CoreByteFromInt32,
        );
        let evidence = program.compiler_operation_declarations[index]
            .scalar_outcome
            .as_mut()
            .expect("Core.byte retains exact result-case evidence");
        std::mem::swap(&mut evidence.success_case, &mut evidence.failure_case);

        program.assert_structural_invariants();
    }
}

#[cfg(test)]
mod signed_integer_publication_tests {
    use super::*;

    /// Publishes both signed integer families with one concrete value each.
    ///
    /// The source values are intentionally ordinary specialization arguments:
    /// they exercise the same canonical term records consumed by runtime
    /// materialization instead of constructing a test-only IR graph.
    fn signed_integer_program() -> GenericLIRProgram {
        let fixture = crate::semantic_test_support::StandardKernelModule::parse(
            "signed-integer-publication-invariants.lace",
            "func int_value<N: Int>() -> Int { return N }\n\
             func use_int() -> Int { return int_value<-7>() }\n\
             func int32_value<N: Int32>() -> Int32 { return N }\n\
             func use_int32() -> Int32 { return int32_value<7>() }\n",
        );
        let checked = lace_sema::check_module(fixture.kernel_input(), fixture.module())
            .expect("the signed-integer publication fixture should pass semantic checking");
        crate::lower_checked_program(&checked)
            .expect("the signed-integer publication fixture should enter generic LIR")
    }

    fn signed_term(
        program: &GenericLIRProgram,
        expected_type: GenericLIRBuiltinType,
    ) -> GenericLIRCompileTimeTerm {
        program
            .terms
            .iter()
            .find(|term| {
                let GenericLIRCompileTimeTermKind::Concrete(
                    GenericLIRConcreteValue::SignedInteger { type_, .. },
                ) = term.kind()
                else {
                    return false;
                };
                matches!(
                    program
                        .term(type_.term())
                        .expect("a signed term's logical type should resolve")
                        .kind(),
                    GenericLIRCompileTimeTermKind::Concrete(
                        GenericLIRConcreteValue::BuiltinType(actual)
                    ) if *actual == expected_type
                )
            })
            .expect("the fixture should retain the requested signed term")
            .clone()
    }

    fn builtin_type(
        program: &GenericLIRProgram,
        expected: GenericLIRBuiltinType,
    ) -> GenericLIRType {
        GenericLIRType(
            program
                .terms
                .iter()
                .find(|term| {
                    matches!(
                        term.kind(),
                        GenericLIRCompileTimeTermKind::Concrete(
                            GenericLIRConcreteValue::BuiltinType(actual)
                        ) if *actual == expected
                    )
                })
                .expect("the fixture should retain the requested built-in type")
                .id(),
        )
    }

    #[test]
    #[should_panic(expected = "a concrete signed integer's logical type and type descriptor agree")]
    fn publication_rejects_a_signed_terms_disagreeing_type_descriptor() {
        let mut program = signed_integer_program();
        let mut malformed = signed_term(&program, GenericLIRBuiltinType::Int);
        malformed.type_descriptor = GenericLIRCompileTimeTermType::Known(builtin_type(
            &program,
            GenericLIRBuiltinType::Int32,
        ));
        program.replace_test_term(malformed);

        program.assert_structural_invariants();
    }

    #[test]
    #[should_panic(
        expected = "a concrete signed integer has exactly the Int or Int32 logical type"
    )]
    fn publication_rejects_a_signed_term_with_a_non_integer_logical_type() {
        let mut program = signed_integer_program();
        let mut malformed = signed_term(&program, GenericLIRBuiltinType::Int);
        let non_integer_type = builtin_type(&program, GenericLIRBuiltinType::Type);
        malformed.type_descriptor = GenericLIRCompileTimeTermType::Known(non_integer_type);
        let GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::SignedInteger {
            type_,
            ..
        }) = &mut malformed.kind
        else {
            unreachable!("the helper selected a concrete signed term")
        };
        *type_ = non_integer_type;
        program.replace_test_term(malformed);

        program.assert_structural_invariants();
    }

    #[test]
    #[should_panic(expected = "an Int compile-time value has the selected target's exact width")]
    fn publication_rejects_an_int_value_with_a_stale_width() {
        let mut program = signed_integer_program();
        let mut malformed = signed_term(&program, GenericLIRBuiltinType::Int);
        let selected_width = program
            .target_description()
            .lace_data_layout()
            .expect("the host test target has Lace data layout")
            .int()
            .bit_width();
        let GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::SignedInteger {
            bit_width,
            ..
        }) = &mut malformed.kind
        else {
            unreachable!("the helper selected a concrete signed term")
        };
        *bit_width = selected_width
            .checked_add(1)
            .expect("the audited host width leaves room for a stale-width probe");
        program.replace_test_term(malformed);

        program.assert_structural_invariants();
    }

    #[test]
    #[should_panic(expected = "an Int compile-time value fits the selected target's signed range")]
    fn publication_rejects_an_int_value_outside_the_target_range() {
        let mut program = signed_integer_program();
        let mut malformed = signed_term(&program, GenericLIRBuiltinType::Int);
        let GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::SignedInteger {
            value,
            ..
        }) = &mut malformed.kind
        else {
            unreachable!("the helper selected a concrete signed term")
        };
        let width = program
            .target_description()
            .lace_data_layout()
            .expect("the host test target has Lace data layout")
            .int()
            .bit_width();
        assert!(
            width < 128,
            "the fixture needs one representable i128 overflow probe"
        );
        *value = 1_i128 << (width - 1);
        program.replace_test_term(malformed);

        program.assert_structural_invariants();
    }

    #[test]
    #[should_panic(expected = "an Int32 compile-time value has exactly 32 signed bits")]
    fn publication_rejects_an_int32_value_with_a_stale_width() {
        let mut program = signed_integer_program();
        let mut malformed = signed_term(&program, GenericLIRBuiltinType::Int32);
        let GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::SignedInteger {
            bit_width,
            ..
        }) = &mut malformed.kind
        else {
            unreachable!("the helper selected a concrete signed term")
        };
        *bit_width = 64;
        program.replace_test_term(malformed);

        program.assert_structural_invariants();
    }

    #[test]
    #[should_panic(expected = "an Int32 compile-time value fits its signed logical type")]
    fn publication_rejects_an_int32_value_outside_its_fixed_range() {
        let mut program = signed_integer_program();
        let mut malformed = signed_term(&program, GenericLIRBuiltinType::Int32);
        let GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::SignedInteger {
            value,
            ..
        }) = &mut malformed.kind
        else {
            unreachable!("the helper selected a concrete signed term")
        };
        *value = i128::from(i32::MAX) + 1;
        program.replace_test_term(malformed);

        program.assert_structural_invariants();
    }
}
