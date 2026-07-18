//! Semantic values that are known well enough for compile-time use.
//!
//! Lace does not divide source expressions into disjoint value and type
//! languages.  Instead, semantic checking classifies the result of an ordinary
//! expression by how much is known about its evaluation.  A [`ConcreteValue`]
//! identifies one exact value; a [`CompileTimeTerm`] can contain such a value
//! now and will grow symbolic forms whose values depend on generic parameters.
//!
//! Transparent aliases provide the first narrow client of this model.  The
//! prototype evaluator currently produces only concrete type values from
//! identifier expressions.  Keeping that capability limit here, rather than
//! representing an alias fact as a bare type handle, leaves room for symbolic
//! and non-type compile-time terms without introducing a second expression
//! hierarchy.

use crate::TypeID;

/// One exact semantic value known during compilation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ConcreteValue {
    /// A concrete type value represented by its canonical semantic handle.
    Type(TypeID),
}

/// An ordinary term whose value is available for compile-time use.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CompileTimeTerm {
    /// A term reduced to one exact value.
    Concrete(ConcreteValue),
    /// Poisoned knowledge retained after a source diagnostic.
    Error,
}

impl CompileTimeTerm {
    /// Creates a compile-time term for one canonical type value.
    pub(crate) fn type_value(type_id: TypeID) -> Self {
        Self::Concrete(ConcreteValue::Type(type_id))
    }

    /// Projects a canonical type value, distinguishing it from poison and
    /// future non-type compile-time terms.
    pub fn as_type_value(&self) -> Option<TypeID> {
        match self {
            Self::Concrete(ConcreteValue::Type(type_id)) => Some(*type_id),
            Self::Error => None,
        }
    }

    /// Returns whether evaluation already diagnosed this term as invalid.
    pub fn contains_error(&self) -> bool {
        matches!(self, Self::Error)
    }
}
