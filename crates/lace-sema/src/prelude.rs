//! The checked Lace prelude and its compiler-known semantic roles.
//!
//! The prelude is ordinary Lace source, not a second collection of builtins.
//! The driver gives that source a stable virtual file and passes its parsed
//! module to semantic analysis as an explicit dependency. Semantic checking
//! then binds the few declarations needed to bootstrap later compiler
//! operations to exact program-owned identities. Downstream code consumes
//! this registry; it never treats a matching source spelling as authority.

mod standard_integer_operators;

pub use standard_integer_operators::{
    StandardInt32OperatorRoles, StandardIntOperatorRoles, StandardOperatorRole,
};

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_source::Span;
use lace_syntax::ModuleSyntax;

use crate::{
    DeclContentKind, DeclOrigin, DeclRef, ModuleID, NameLookup, ProtocolConstructorID, ScopeID,
    SemanticChecker, SynthesizedDeclRole,
};

/// Stable diagnostic filename assigned to the compiler's embedded Lace source.
pub const EMBEDDED_PRELUDE_SOURCE_NAME: &str = "<lace-prelude>";

/// Lace source compiled as the prototype's standard prelude dependency.
pub const EMBEDDED_PRELUDE_SOURCE: &str = include_str!("../../../stdlib/prelude.lace");

/// One parsed prelude module supplied explicitly to semantic analysis.
///
/// The embedded prelude is a single ordinary source file rather than a
/// literate document, so its document-local code-block index is always zero.
/// A distinct input type prevents a user module from accidentally receiving
/// prelude provenance merely because it was passed first.
#[derive(Clone, Copy, Debug)]
pub struct PreludeSyntaxInput<'syntax> {
    module: &'syntax ModuleSyntax,
}

impl<'syntax> PreludeSyntaxInput<'syntax> {
    /// Creates the explicit dependency input for one parsed prelude module.
    pub fn new(module: &'syntax ModuleSyntax) -> Self {
        Self { module }
    }

    /// Returns the dependency's parsed Lace module.
    pub fn module(self) -> &'syntax ModuleSyntax {
        self.module
    }

    /// Returns the dependency-local code-block index used by source provenance.
    pub fn code_block_index(self) -> usize {
        0
    }
}

/// Successfully checked prelude knowledge published as one atomic unit.
///
/// Kernel-only semantic test seams have no value of this type. The strict
/// production entry point either constructs the complete module identity and
/// compiler-role registry or rejects the program. Prelude HIR and provenance
/// live in the checked module inventory under this exact identity, so later
/// conversion code cannot observe a partially validated standard library.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedPrelude {
    declaration_scope: ScopeID,
    module_id: ModuleID,
    roles: CompilerPreludeRoles,
}

impl CheckedPrelude {
    pub(crate) fn new(
        declaration_scope: ScopeID,
        module_id: ModuleID,
        roles: CompilerPreludeRoles,
    ) -> Self {
        Self {
            declaration_scope,
            module_id,
            roles,
        }
    }

    /// Returns the lexical scope that owns prelude declarations.
    pub fn declaration_scope(&self) -> ScopeID {
        self.declaration_scope
    }

    /// Returns the exact identity of the prelude's checked module record.
    pub fn module_id(&self) -> ModuleID {
        self.module_id
    }

    /// Returns the validated semantic identities recognized by the compiler.
    pub fn roles(&self) -> &CompilerPreludeRoles {
        &self.roles
    }
}

/// Complete compiler-known identity registry derived from prelude source.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CompilerPreludeRoles {
    implicit_conversion: ImplicitConvertibilityRole,
    standard_int32_operators: StandardInt32OperatorRoles,
    standard_int_operators: StandardIntOperatorRoles,
}

impl CompilerPreludeRoles {
    pub(crate) fn new(
        implicit_conversion: ImplicitConvertibilityRole,
        standard_int32_operators: StandardInt32OperatorRoles,
        standard_int_operators: StandardIntOperatorRoles,
    ) -> Self {
        Self {
            implicit_conversion,
            standard_int32_operators,
            standard_int_operators,
        }
    }

    /// Returns the identities that define language-level implicit conversion.
    pub fn implicit_conversion(self) -> ImplicitConvertibilityRole {
        self.implicit_conversion
    }

    /// Returns the standard operator identities and `Int32` implementations.
    pub fn standard_int32_operators(self) -> StandardInt32OperatorRoles {
        self.standard_int32_operators
    }

    /// Returns the currently executable standard `Int` operator identities.
    pub fn standard_int_operators(self) -> StandardIntOperatorRoles {
        self.standard_int_operators
    }
}

/// Validated identities for `ImplicitlyConvertibleTo<Destination>`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ImplicitConvertibilityRole {
    constructor: ProtocolConstructorID,
    interface: DeclRef,
    this_parameter: DeclRef,
    destination_parameter: DeclRef,
    conversion_requirement: DeclRef,
}

impl ImplicitConvertibilityRole {
    pub(crate) fn new(
        constructor: ProtocolConstructorID,
        interface: DeclRef,
        this_parameter: DeclRef,
        destination_parameter: DeclRef,
        conversion_requirement: DeclRef,
    ) -> Self {
        Self {
            constructor,
            interface,
            this_parameter,
            destination_parameter,
            conversion_requirement,
        }
    }

    /// Returns the protocol constructor used to form conversion propositions.
    pub fn constructor(self) -> ProtocolConstructorID {
        self.constructor
    }

    /// Returns the generic interface declaration that owns the constructor.
    pub fn interface(self) -> DeclRef {
        self.interface
    }

    /// Returns the leading synthesized `This` parameter.
    pub fn this_parameter(self) -> DeclRef {
        self.this_parameter
    }

    /// Returns the written destination-type parameter.
    pub fn destination_parameter(self) -> DeclRef {
        self.destination_parameter
    }

    /// Returns the exact `convert_implicitly` callable requirement.
    pub fn conversion_requirement(self) -> DeclRef {
        self.conversion_requirement
    }
}

impl SemanticChecker<'_> {
    /// Validates and binds every compiler-known prelude role atomically.
    ///
    /// Bootstrap first validates the conversion interface and then the
    /// standard operator family. No [`CompilerPreludeRoles`] value is
    /// published unless both succeed. Each validator uses source spellings
    /// only to find candidates in the prelude or metadata provider; every fact
    /// published after this operation is identity based. In particular, a
    /// same-named declaration in the inward user scope cannot become compiler
    /// authority.
    pub(super) fn validate_compiler_prelude_roles(
        &mut self,
        prelude_span: Span,
    ) -> Option<CompilerPreludeRoles> {
        let interface = match self
            .declarations
            .lookup_direct(self.declarations.prelude_scope(), "ImplicitlyConvertibleTo")
        {
            NameLookup::Unique(candidate) => candidate.declaration(),
            NameLookup::NotFound => {
                self.emit_invalid_prelude_role(
                    prelude_span,
                    "prelude must declare this interface exactly once",
                );
                return None;
            }
            NameLookup::Overloaded(_) => {
                self.emit_invalid_prelude_role(
                    prelude_span,
                    "prelude declares this interface more than once",
                );
                return None;
            }
        };
        let interface_binding_id = self
            .declarations
            .content(interface.content())
            .expect("the prelude role content should resolve")
            .binding();
        let interface_binding = self
            .declarations
            .binding_for_reference(interface)
            .expect("prelude lookup should retain its binding");
        let interface_span = self
            .declarations
            .diagnostic_span_for_binding(interface_binding_id)
            .unwrap_or(prelude_span);
        if !matches!(interface_binding.origin(), DeclOrigin::Prelude(_)) {
            self.emit_invalid_prelude_role(
                interface_span,
                "conversion interface must originate in prelude source",
            );
            return None;
        }
        let Some(indexed_interface) = self
            .indexed_interfaces
            .iter()
            .find(|indexed| indexed.generic_content == interface.content())
            .cloned()
        else {
            self.emit_invalid_prelude_role(
                interface_span,
                "conversion role must be declared as an interface",
            );
            return None;
        };
        let signature = self.query_protocol_signature(None, indexed_interface.constructor);
        if signature.contains_error() {
            // The ordinary semantic query already owns the useful source
            // diagnostic. A second role-shape error would only be a cascade.
            return None;
        }

        let validation = (|| {
            let DeclContentKind::Generic(generic) = self
                .declarations
                .content(interface.content())
                .expect("the role lookup should resolve indexed content")
                .kind()
            else {
                return Err((interface_span, "conversion interface must be generic"));
            };
            if !matches!(
                self.declarations
                    .content(generic.inner_content())
                    .expect("generic interface content should resolve")
                    .kind(),
                DeclContentKind::Protocol(_)
            ) {
                return Err((interface_span, "conversion role must wrap protocol content"));
            }
            if indexed_interface.written_parameters.len() != 1 || signature.parameters().len() != 2
            {
                return Err((
                    interface_span,
                    "conversion interface must declare exactly one destination parameter",
                ));
            }

            let this = signature.parameters()[0];
            let destination = signature.parameters()[1];
            if this.binding() != indexed_interface.this_parameter
                || destination.binding() != indexed_interface.written_parameters[0]
            {
                return Err((
                    interface_span,
                    "conversion interface telescope must be `This, Destination`",
                ));
            }
            if this.declared_type() != self.types.type_classifier()
                || destination.declared_type() != self.types.type_classifier()
            {
                return Err((
                    interface_span,
                    "`This` and `Destination` must both be classified by `Type`",
                ));
            }

            let this_binding = self
                .declarations
                .binding(this.binding())
                .expect("the checked `This` parameter should resolve");
            let DeclOrigin::Synthesized(this_origin) = this_binding.origin() else {
                return Err((
                    interface_span,
                    "`This` must be synthesized by the interface",
                ));
            };
            if this_origin.role() != SynthesizedDeclRole::InterfaceThisParameter
                || this_origin.parent() != interface_binding_id
            {
                return Err((interface_span, "`This` has invalid interface provenance"));
            }

            let destination_binding = self
                .declarations
                .binding(destination.binding())
                .expect("the checked destination parameter should resolve");
            if !matches!(destination_binding.origin(), DeclOrigin::Prelude(_))
                || destination_binding.name().text() != Some("Destination")
            {
                return Err((
                    self.declarations
                        .diagnostic_span_for_binding(destination.binding())
                        .unwrap_or(interface_span),
                    "written parameter must be named `Destination`",
                ));
            }

            let [requirement] = signature.requirements() else {
                return Err((
                    interface_span,
                    "conversion interface must declare exactly one requirement",
                ));
            };
            if !requirement.contract().generic_parameters().is_empty() {
                return Err((
                    interface_span,
                    "conversion requirement must not introduce generic parameters",
                ));
            }
            let requirement_declaration = requirement.contract().exposed_declaration();
            let requirement_binding_id = self
                .declarations
                .content(requirement_declaration.content())
                .expect("the conversion requirement content should resolve")
                .binding();
            let requirement_binding = self
                .declarations
                .binding_for_reference(requirement_declaration)
                .expect("the checked conversion requirement should resolve");
            let requirement_span = self
                .declarations
                .diagnostic_span_for_binding(requirement_binding_id)
                .unwrap_or(interface_span);
            if !matches!(requirement_binding.origin(), DeclOrigin::Prelude(_))
                || requirement_binding.name().text() != Some("convert_implicitly")
            {
                return Err((
                    requirement_span,
                    "conversion requirement must be named `convert_implicitly`",
                ));
            }
            if !matches!(
                self.declarations
                    .content(requirement_declaration.content())
                    .expect("the conversion requirement content should resolve")
                    .kind(),
                DeclContentKind::FunctionRequirement(_)
            ) {
                return Err((
                    requirement_span,
                    "conversion requirement must be a nongeneric callable",
                ));
            }

            let indexed_requirement = self
                .indexed_requirements
                .iter()
                .find(|indexed| indexed.exposed_content == requirement_declaration.content())
                .expect("the protocol signature should retain requirement syntax");
            let source_parameters = indexed_requirement
                .syntax
                .signature()
                .parameters()
                .parameters();
            if source_parameters.len() != 1 || source_parameters[0].internal_name().text() != "this"
            {
                return Err((
                    indexed_requirement.syntax.signature().parameters().span(),
                    "conversion requirement must have exactly one `this` receiver",
                ));
            }
            // Ordinary `this` parameters may carry labels, but this compiler
            // role names the exact standard-prelude contract documented for
            // implicit conversions. Accepting a label here would publish a
            // different callable identity under the same compiler-known role.
            //
            if let Some(external_label) = source_parameters[0].external_label() {
                return Err((
                    external_label.span(),
                    "conversion requirement receiver must be unlabeled",
                ));
            }

            let callable = requirement.contract().signature();
            let expected_this_type = this
                .type_term()
                .expect("the validated `This` parameter should denote a type");
            if callable.parameters().len() != 1
                || callable.parameters()[0].checked_type() != expected_this_type
            {
                return Err((
                    source_parameters[0].span(),
                    "conversion receiver must have type `This`",
                ));
            }
            if callable.return_type()
                != destination
                    .type_term()
                    .expect("the validated destination parameter should denote a type")
            {
                let result_span = indexed_requirement
                    .syntax
                    .signature()
                    .return_type()
                    .map(|result| result.type_expression().span())
                    .unwrap_or(requirement_span);
                return Err((
                    result_span,
                    "conversion requirement must return `Destination`",
                ));
            }

            Ok(ImplicitConvertibilityRole::new(
                indexed_interface.constructor,
                interface,
                this.declaration(),
                destination.declaration(),
                requirement_declaration,
            ))
        })();

        match validation {
            Ok(implicit_conversion) => {
                let standard_int32_operators =
                    self.validate_standard_int32_operator_roles(prelude_span)?;
                let standard_int_operators = self.validate_standard_int_operator_roles(
                    prelude_span,
                    standard_int32_operators.multiplication_precedence(),
                    standard_int32_operators.addition_precedence(),
                    standard_int32_operators.comparison_precedence(),
                )?;
                Some(CompilerPreludeRoles::new(
                    implicit_conversion,
                    standard_int32_operators,
                    standard_int_operators,
                ))
            }
            Err((span, detail)) => {
                self.emit_invalid_prelude_role(span, detail);
                None
            }
        }
    }

    fn emit_invalid_prelude_role(&mut self, span: Span, detail: &'static str) {
        self.emit_invalid_named_prelude_role("ImplicitlyConvertibleTo", span, detail);
    }

    /// Emits the uniform diagnostic owned by one compiler-known prelude role.
    pub(super) fn emit_invalid_named_prelude_role(
        &mut self,
        role: &'static str,
        span: Span,
        detail: &'static str,
    ) {
        self.emit_diagnostic(Diagnostic::new(
            Severity::Error,
            format!("invalid prelude role `{role}`"),
            Label::new(span, detail),
        ));
    }
}
