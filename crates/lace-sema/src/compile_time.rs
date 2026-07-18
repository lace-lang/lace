//! Semantic terms classified for use during compilation.
//!
//! Lace uses one source-expression language for runtime values, types, and
//! other compile-time entities. Semantic representations nevertheless keep
//! their evaluation categories explicit. A [`ConcreteValue`] denotes one
//! canonical known value. A [`CompileTimeTerm`] admits those values and rigid
//! symbolic terms over generic parameters. A [`CheckedTypeTerm`] adds the
//! proof that such a term denotes a type.
//!
//! These categories embed in one direction. A concrete value is always usable
//! as a compile-time term, and a checked type term is already a compile-time
//! term proven to denote a type. The reverse direction is an operation on the
//! program's type store because it must validate both meaning and ownership.

use crate::{DeclRef, TypeID};

/// One exact semantic value known during compilation.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ConcreteValue {
    kind: ConcreteValueKind,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum ConcreteValueKind {
    /// A concrete type value represented by its canonical semantic identity.
    Type(TypeID),
}

impl ConcreteValue {
    pub(crate) fn type_value(type_id: TypeID) -> Self {
        Self {
            kind: ConcreteValueKind::Type(type_id),
        }
    }

    /// Projects the canonical identity from a concrete type value.
    ///
    /// This directed accessor keeps clients independent of the concrete-value
    /// representation while the bootstrap vocabulary contains only types.
    /// Later value categories can make the projection meaningfully fallible
    /// without changing its callers.
    pub fn as_type_value(self) -> Option<TypeID> {
        match self.kind {
            ConcreteValueKind::Type(type_id) => Some(type_id),
        }
    }
}

/// An ordinary term whose value is available for compile-time use.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum CompileTimeTerm {
    /// A term reduced to one exact value.
    Concrete(ConcreteValue),
    /// The value bound by one generic parameter in an unspecialized context.
    ///
    /// Every generic parameter has a rigid term, irrespective of whether it
    /// binds a type or a value. The program's type store separately records
    /// which of these declarations have been proven to denote types. Keeping
    /// that proof out of this variant prevents an ordinary value parameter
    /// such as `N: Int` from being mistaken for a type merely because its
    /// value is available during compilation.
    RigidParameter(DeclRef),
    /// Poisoned knowledge retained after a source diagnostic.
    ///
    /// `type_id` is the recovery type assigned by the checking context. It is
    /// not a concrete value, so semantic operations must propagate the poison
    /// rather than comparing it as an ordinary term.
    Error { type_id: TypeID },
}

impl CompileTimeTerm {
    /// Creates poisoned compile-time knowledge with a contextual recovery type.
    pub fn error(recovery_type: CheckedTypeTerm) -> Self {
        Self::Error {
            type_id: recovery_type.type_id(),
        }
    }

    /// Projects the canonical identity from a concrete type value.
    ///
    /// This directed observation does not decide whether an arbitrary future
    /// symbolic term denotes a type; [`crate::TypeStore::project_type_term`]
    /// owns that semantic judgment.
    pub fn as_type_value(self) -> Option<TypeID> {
        match self {
            Self::Concrete(value) => value.as_type_value(),
            Self::RigidParameter(_) => None,
            Self::Error { .. } => None,
        }
    }

    /// Returns the contextual type assigned to poisoned knowledge, if any.
    pub fn recovery_type(self) -> Option<TypeID> {
        match self {
            Self::Concrete(_) => None,
            Self::RigidParameter(_) => None,
            Self::Error { type_id } => Some(type_id),
        }
    }

    /// Returns whether evaluation already diagnosed this term as invalid.
    pub fn contains_error(self) -> bool {
        matches!(self, Self::Error { .. })
    }
}

/// A compile-time term checked to denote one semantic type.
///
/// `type_id` is the type denoted by the term, not the type *of* the term. For
/// example, the checked term for `Int32` denotes the `Int32` type while its
/// most specific type is `Type`. [`crate::TypeStore::most_specific_type_of`]
/// computes that latter projection.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct CheckedTypeTerm {
    term: CompileTimeTerm,
    type_id: TypeID,
}

impl CheckedTypeTerm {
    pub(crate) fn new(term: CompileTimeTerm, type_id: TypeID) -> Self {
        Self { term, type_id }
    }

    /// Returns the semantic identity of the type denoted by this term.
    pub fn type_id(self) -> TypeID {
        self.type_id
    }

    /// Returns the checked term in the enclosing compile-time category.
    pub fn as_compile_time_term(self) -> CompileTimeTerm {
        self.term
    }

    /// Returns whether this is recovery knowledge rather than a valid type.
    pub fn contains_error(self) -> bool {
        self.term.contains_error()
    }
}
