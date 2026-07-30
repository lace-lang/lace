//! Canonical source-facing presentation of semantic nominal types.
//!
//! # Problem
//!
//! A nominal type's semantic identity comes from its declaration and canonical
//! specialization, but several checking paths historically supplied an
//! arbitrary display string when they first interned that identity. An applied
//! imported type could consequently render as either `Box<Int32>` or
//! `geometry.Box<Int32>` depending on which annotation, construction, or
//! inferred callable happened to demand it first.
//!
//! # Ownership and approach
//!
//! [`NominalTypePresentation`] is the sole semantic owner of that policy. It
//! joins an exact constructor declaration to its owning [`ModuleID`] and the
//! module's canonical checked name, then recursively presents canonical
//! compile-time arguments. Primary and prelude declarations retain their
//! ordinary unqualified vocabulary; declarations from imported environment
//! modules are qualified by the provider's canonical module name. The result
//! is an opaque [`CanonicalTypeName`] that a [`TypeStore`] may retain but
//! cannot manufacture from use-site spelling.
//!
//! This owner deliberately knows nothing about source aliases or the spelling
//! at a particular use. HIR keeps that provenance separately. It also treats
//! type-valued and value-valued generic arguments through one normal-form
//! vocabulary. Generic structs and enums, including nested applications and
//! typed integer arguments, therefore share one constructor path.

use std::collections::HashMap;

use crate::declarations::{EnumTypeSelection, StructTypeSelection};
use crate::{
    CheckedTypeTerm, CompileTimeIntrinsic, CompileTimeNormalForm, CompileTimeTerm, DeclContentKind,
    DeclRef, DeclarationIndex, EnumID, ModuleID, ModuleName, NeutralCompileTimeTerm,
    SemanticProgramID, StructID, TypeStore,
};

/// An opaque canonical spelling accepted by nominal type interning.
///
/// Only the semantic presenter constructs production values. Keeping the
/// wrapper distinct from `String` prevents an annotation or construction path
/// from accidentally passing through its written spelling.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CanonicalTypeName(Box<str>);

impl CanonicalTypeName {
    /// Returns the canonical spelling for diagnostics and debug presentation.
    pub(crate) fn as_str(&self) -> &str {
        &self.0
    }

    #[cfg(test)]
    pub(crate) fn for_test(name: impl Into<Box<str>>) -> Self {
        Self(name.into())
    }
}

/// Exact declaration identity of one nominal type constructor.
///
/// A constructor is distinct from an applied type. The declaration points to
/// the source binding that owns the constructor name; the kind-local identity
/// proves which nominal family that binding creates. Generic applications
/// retain the outer generic declaration, while direct structs and enums retain
/// their own declaration.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum NominalTypeConstructorIdentity {
    Struct {
        structure: StructID,
        declaration: DeclRef,
    },
    Enum {
        enumeration: EnumID,
        declaration: DeclRef,
    },
}

impl NominalTypeConstructorIdentity {
    fn for_struct(selection: &StructTypeSelection) -> Self {
        Self::Struct {
            structure: selection.structure(),
            declaration: selection
                .application()
                .map_or(selection.declaration(), |application| application.generic()),
        }
    }

    fn for_enum(selection: &EnumTypeSelection) -> Self {
        Self::Enum {
            enumeration: selection.enum_id(),
            declaration: selection
                .application()
                .map_or(selection.declaration(), |application| application.generic()),
        }
    }

    fn declaration(self) -> DeclRef {
        match self {
            Self::Struct { declaration, .. } | Self::Enum { declaration, .. } => declaration,
        }
    }
}

/// Program-owned policy and module vocabulary for canonical nominal names.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct NominalTypePresentation {
    program: SemanticProgramID,
    primary_module: ModuleID,
    prelude_module: Option<ModuleID>,
    module_names: HashMap<ModuleID, ModuleName>,
}

impl NominalTypePresentation {
    /// Creates an empty presenter for one preallocated module layout.
    ///
    /// Module names are registered from the validated semantic-program input
    /// before ordinary declaration indexing starts. Separating identity
    /// allocation from name registration mirrors the module inventory: IDs
    /// exist early enough to own scopes, while canonical names come from the
    /// complete logical inputs rather than from import aliases.
    pub(crate) fn new(
        program: SemanticProgramID,
        primary_module: ModuleID,
        prelude_module: Option<ModuleID>,
    ) -> Self {
        assert!(
            primary_module.belongs_to(program)
                && prelude_module.is_none_or(|module| module.belongs_to(program)),
            "nominal presentation modules must share the semantic owner",
        );
        Self {
            program,
            primary_module,
            prelude_module,
            module_names: HashMap::new(),
        }
    }

    /// Registers one exact module's canonical checked name.
    ///
    /// Re-registration is permitted only when assembly supplies the same
    /// identity/name pair. A conflicting name is an integration invariant
    /// violation, not a reason to retain whichever spelling arrived first.
    pub(crate) fn register_module(&mut self, module: ModuleID, name: ModuleName) {
        assert!(
            module.belongs_to(self.program),
            "a canonical module name must share the presentation owner",
        );
        match self.module_names.entry(module) {
            std::collections::hash_map::Entry::Occupied(existing) => assert_eq!(
                existing.get(),
                &name,
                "one semantic module identity cannot acquire two canonical names",
            ),
            std::collections::hash_map::Entry::Vacant(entry) => {
                entry.insert(name);
            }
        }
    }

    /// Presents one exact struct selection from its semantic constructor and arguments.
    pub(crate) fn struct_name(
        &self,
        types: &TypeStore,
        declarations: &DeclarationIndex,
        selection: &StructTypeSelection,
    ) -> CanonicalTypeName {
        let arguments = selection
            .application()
            .map_or(&[][..], |application| application.arguments());
        self.nominal_name(
            types,
            declarations,
            NominalTypeConstructorIdentity::for_struct(selection),
            arguments,
        )
    }

    /// Presents one exact enum selection through the shared nominal policy.
    pub(crate) fn enum_name(
        &self,
        types: &TypeStore,
        declarations: &DeclarationIndex,
        selection: &EnumTypeSelection,
    ) -> CanonicalTypeName {
        let arguments = selection
            .application()
            .map_or(&[][..], |application| application.arguments());
        self.nominal_name(
            types,
            declarations,
            NominalTypeConstructorIdentity::for_enum(selection),
            arguments,
        )
    }

    fn nominal_name(
        &self,
        types: &TypeStore,
        declarations: &DeclarationIndex,
        constructor: NominalTypeConstructorIdentity,
        arguments: &[CompileTimeNormalForm],
    ) -> CanonicalTypeName {
        self.assert_constructor_matches_declaration(declarations, constructor);
        let declaration = constructor.declaration();
        let binding = declarations
            .binding_for_reference(declaration)
            .expect("a canonical nominal constructor retains its source binding");
        let source_name = binding
            .name()
            .text()
            .expect("a source nominal constructor has a written name");
        let mut rendered = if binding.module() == self.primary_module
            || Some(binding.module()) == self.prelude_module
        {
            source_name.to_owned()
        } else {
            let module_name = self
                .module_names
                .get(&binding.module())
                .expect("every indexed nominal owner has a registered canonical module name");
            format!("{}.{source_name}", module_name.as_str())
        };
        if !arguments.is_empty() {
            rendered.push('<');
            rendered.push_str(
                &arguments
                    .iter()
                    .map(|argument| self.normal_form(types, declarations, argument))
                    .collect::<Vec<_>>()
                    .join(", "),
            );
            rendered.push('>');
        }
        CanonicalTypeName(rendered.into_boxed_str())
    }

    /// Presents a canonical compile-time value without consulting source syntax.
    fn normal_form(
        &self,
        types: &TypeStore,
        declarations: &DeclarationIndex,
        normal: &CompileTimeNormalForm,
    ) -> String {
        match normal {
            CompileTimeNormalForm::Concrete(value) => {
                if let Some(type_id) = value.as_type_value() {
                    return types
                        .display(CheckedTypeTerm::new(
                            CompileTimeTerm::Concrete(*value),
                            type_id,
                        ))
                        .to_string();
                }
                if let Some((_, _, value)) = value.as_signed_integer() {
                    return value.to_string();
                }
                panic!(
                    "nominal type arguments currently admit only concrete types and signed integers"
                );
            }
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(parameter)) => {
                declarations
                    .binding_for_reference(*parameter)
                    .and_then(|binding| binding.name().text())
                    .expect("a rigid nominal argument retains its exact binder")
                    .to_owned()
            }
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::Specialization {
                declaration,
                arguments,
            }) => {
                // A normalized type-valued specialization is not necessarily
                // nominal. In particular, Core.Array retains the same neutral
                // term shape while its canonical checked descriptor carries
                // structural identity. Prefer an already-registered semantic
                // type before interpreting the declaration as a source generic;
                // the nominal application currently being named is not yet
                // registered, while every nested argument necessarily is.
                //
                if let Some(checked_type) = types.project_type_normal_form(normal) {
                    return types.display(checked_type).to_string();
                }
                let constructor = self.constructor_from_generic(declarations, *declaration);
                self.nominal_name(types, declarations, constructor, arguments)
                    .as_str()
                    .to_owned()
            }
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::IntrinsicApplication {
                intrinsic: CompileTimeIntrinsic::IntegerAdd,
                arguments,
            }) => {
                let [left, right] = arguments.as_ref() else {
                    unreachable!("normalization preserves intrinsic arity")
                };
                format!(
                    "({} + {})",
                    self.normal_form(types, declarations, left),
                    self.normal_form(types, declarations, right),
                )
            }
            CompileTimeNormalForm::Poisoned { .. } => {
                panic!("a poisoned generic argument cannot receive a canonical type name")
            }
        }
    }

    fn constructor_from_generic(
        &self,
        declarations: &DeclarationIndex,
        declaration: DeclRef,
    ) -> NominalTypeConstructorIdentity {
        let content = declarations
            .content(declaration.content())
            .expect("a canonical specialization retains its generic declaration");
        let DeclContentKind::Generic(generic) = content.kind() else {
            panic!("a nominal specialization must name generic declaration content")
        };
        let inner = declarations
            .content(generic.inner_content())
            .expect("a canonical nominal generic retains its inner declaration");
        match inner.kind() {
            DeclContentKind::Struct(structure) => NominalTypeConstructorIdentity::Struct {
                structure: structure.struct_id(),
                declaration,
            },
            DeclContentKind::Enum(enumeration) => NominalTypeConstructorIdentity::Enum {
                enumeration: enumeration.enum_id(),
                declaration,
            },
            _ => panic!("only nominal generic declarations may appear in a nominal type name"),
        }
    }

    /// Verifies that kind-local constructor identity agrees with declaration content.
    fn assert_constructor_matches_declaration(
        &self,
        declarations: &DeclarationIndex,
        constructor: NominalTypeConstructorIdentity,
    ) {
        let declaration = constructor.declaration();
        assert!(
            declaration.belongs_to_program(self.program),
            "a nominal constructor must share its presentation owner",
        );
        let content = declarations
            .content(declaration.content())
            .expect("a nominal constructor declaration resolves in its program");
        let kind = match content.kind() {
            DeclContentKind::Generic(generic) => declarations
                .content(generic.inner_content())
                .expect("a nominal generic retains its inner declaration")
                .kind(),
            direct => direct,
        };
        match (constructor, kind) {
            (
                NominalTypeConstructorIdentity::Struct { structure, .. },
                DeclContentKind::Struct(candidate),
            ) => assert_eq!(
                structure,
                candidate.struct_id(),
                "a nominal constructor must name its exact struct identity",
            ),
            (
                NominalTypeConstructorIdentity::Enum { enumeration, .. },
                DeclContentKind::Enum(candidate),
            ) => assert_eq!(
                enumeration,
                candidate.enum_id(),
                "a nominal constructor must name its exact enum identity",
            ),
            _ => panic!("a nominal constructor kind must match its declaration content"),
        }
    }
}
