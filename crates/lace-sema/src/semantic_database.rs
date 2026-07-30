//! Typed, memoized semantic knowledge retained by a checked program.
//!
//! Declaration indexing answers *which entity* a name denotes without forcing
//! that entity's definition.  The semantic database answers subsequent
//! questions about those stable entities.  Each [`SemanticQuery`] has one
//! immutable [`SemanticFactRecord`] containing its value, direct dependencies,
//! and locally produced diagnostics.
//!
//! The database covers one immutable compiler request.  It intentionally has
//! no revision or invalidation model: editing source creates a new declaration
//! owner and a new database.  Query cycles likewise have no universal fallback.
//! The mechanical runtime reports an ordered cycle, while the provider for the
//! affected query applies the policy documented by
//! [`SemanticQuery::cycle_policy`].  Fixed-point evaluation is unavailable
//! until a real monotone query defines its domain, join, and convergence proof.

use std::collections::HashMap;
use std::sync::Arc;

use lace_diagnostics::Diagnostic;

use crate::query::{QueryCycle, QueryEvaluation, QueryMemo, QueryRuntime};
use crate::{
    CallableSignature, CompileTimeTerm, ConformanceTemplate, DeclContentID, DeclRef, EnumID,
    EnumSignature, GenericSignature, HIRFunction, ImplementationSignature, ProtocolConstructorID,
    ProtocolPropositionID, ProtocolSignature, ScopeID, SpecializedProtocolSignature,
    StructCopyableClosure, StructID, StructRuntimeClosure, StructSignature,
};

/// One demand that can be memoized by the initial semantic database.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum SemanticQuery {
    /// Evaluate one transparent alias under a specialization.
    AliasValue(DeclRef),
    /// Obtain the canonical callable signature under a specialization.
    CallableSignature(DeclRef),
    /// Obtain one dependent telescope and wrapped declaration identity.
    GenericSignature(DeclRef),
    /// Check one nominal protocol once under its rigid internal telescope.
    ProtocolSignature(ProtocolConstructorID),
    /// Instantiate a checked protocol signature for one canonical proposition.
    SpecializedProtocolSignature(ProtocolPropositionID),
    /// Check one implementation header without inspecting its members.
    ImplementationSignature(DeclRef),
    /// Match one conformance implementation against its protocol requirements.
    ConformanceTemplate(DeclRef),
    /// Validate one same-scope declaration namespace and its function overloads.
    RedeclarationValidation(ScopeID),
    /// Check one source body under its unspecialized inner function content.
    ///
    /// A generic declaration uses the same key while its enclosing parameters
    /// remain rigid. Because substitutions are absent from this query shape,
    /// specialization cannot accidentally trigger a second body check.
    CheckedFunction(DeclContentID),
    /// Authenticate one nominal enum's exact declaration and canonical type.
    EnumSignature(EnumID),
    /// Check the ordered field and synthetic-constructor contract of one struct.
    ///
    StructSignature(StructID),
    /// Classify the complete nominal containment graph for runtime materialization.
    ///
    StructRuntimeClosure,
    /// Classify the complete nominal graph under the initial copyable closure.
    ///
    StructCopyableClosure,
}

impl SemanticQuery {
    /// Returns how re-entry must be interpreted by this query's provider.
    pub fn cycle_policy(self) -> SemanticQueryCyclePolicy {
        match self {
            // Transparent aliases do not define recursive fixed points.  A
            // direct or indirect recurrence is invalid source and recovers
            // with a poisoned compile-time term.
            SemanticQuery::AliasValue(_) => SemanticQueryCyclePolicy::Reject,
            // A callable signature is explicit source information.  A cycle
            // can arise only through a recursively defined constituent such
            // as a future alias, and must recover as erroneous knowledge.
            SemanticQuery::CallableSignature(_) => SemanticQueryCyclePolicy::Reject,
            // A generic signature is explicit source information checked under
            // a finite ordered telescope. Re-entry would expose an invalid
            // provider dependency rather than legal recursive source.
            SemanticQuery::GenericSignature(_) => SemanticQueryCyclePolicy::AcyclicByConstruction,
            // Protocol signatures can depend on aliases and other declaration
            // signatures. Re-entry denotes invalid recursive semantic source,
            // not a protocol fixed point.
            SemanticQuery::ProtocolSignature(_) => SemanticQueryCyclePolicy::Reject,
            // Specialization only substitutes into an already checked rigid
            // template. A recurrence would be an invalid provider edge.
            SemanticQuery::SpecializedProtocolSignature(_) => {
                SemanticQueryCyclePolicy::AcyclicByConstruction
            }
            // Implementation targets and interface applications can depend on
            // recursively defined semantic facts and recover with poison.
            SemanticQuery::ImplementationSignature(_) => SemanticQueryCyclePolicy::Reject,
            // Requirement matching may traverse callable facts. Recursive
            // conformance completion is rejected until a fixed-point contract
            // is deliberately specified.
            SemanticQuery::ConformanceTemplate(_) => SemanticQueryCyclePolicy::Reject,
            // Namespace validation requests canonical signatures only for
            // function-only name groups. A recurrence would reveal a compiler
            // dependency mistake, not legal recursion.
            SemanticQuery::RedeclarationValidation(_) => {
                SemanticQueryCyclePolicy::AcyclicByConstruction
            }
            // Calls request signatures rather than checked bodies.  A body
            // recurrence would therefore expose an invalid provider edge.
            SemanticQuery::CheckedFunction(_) => SemanticQueryCyclePolicy::AcyclicByConstruction,
            // A struct signature resolves nominal type names without demanding
            // another struct's fields. Re-entry would therefore expose an
            // invalid provider dependency rather than recursive containment.
            //
            SemanticQuery::EnumSignature(_) | SemanticQuery::StructSignature(_) => {
                SemanticQueryCyclePolicy::AcyclicByConstruction
            }
            // Both closure queries build the complete containment graph and
            // analyze its strongly connected components directly. They never
            // express graph recursion by re-entering the query runtime.
            //
            SemanticQuery::StructRuntimeClosure | SemanticQuery::StructCopyableClosure => {
                SemanticQueryCyclePolicy::AcyclicByConstruction
            }
        }
    }
}

/// The cycle contract implemented by one production query kind.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SemanticQueryCyclePolicy {
    /// Re-entry denotes invalid semantic source and produces poisoned knowledge.
    Reject,
    /// The query decomposition must never re-enter this kind.
    AcyclicByConstruction,
}

/// One immutable value computed by a semantic query.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SemanticFact {
    /// The normalized compile-time value of one transparent alias.
    AliasValue(CompileTimeTerm),
    /// Canonical callable information available before checking a body.
    CallableSignature(CallableSignature),
    /// A dependent generic telescope and its exact wrapped declaration.
    GenericSignature(GenericSignature),
    /// Canonical protocol requirements checked under rigid interface binders.
    ProtocolSignature(ProtocolSignature),
    /// A checked protocol signature instantiated for one proposition.
    SpecializedProtocolSignature(SpecializedProtocolSignature),
    /// Checked target and optional proposition for one implementation header.
    ImplementationSignature(ImplementationSignature),
    /// A complete conformance template, or no template after recovery.
    ConformanceTemplate(Option<ConformanceTemplate>),
    /// The duplicate declarations discovered for one lexical scope.
    RedeclarationValidation(RedeclarationValidation),
    /// Parametrically checked HIR for one inner function definition, or no HIR
    /// after recoverable diagnostics.
    CheckedFunction(Option<HIRFunction>),
    /// Exact declaration and canonical type meaning of one nominal enum.
    EnumSignature(EnumSignature),
    /// Ordered checked fields and the dedicated memberwise constructor contract.
    ///
    StructSignature(StructSignature),
    /// Runtime-materialization classifications for the complete struct graph.
    ///
    StructRuntimeClosure(StructRuntimeClosure),
    /// Initial copyable-closure membership for the complete struct graph.
    ///
    StructCopyableClosure(StructCopyableClosure),
}

/// Invalid same-name declaration contents discovered in one lexical scope.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RedeclarationValidation {
    duplicate_contents: Vec<DeclContentID>,
}

impl RedeclarationValidation {
    pub(crate) fn new(duplicate_contents: Vec<DeclContentID>) -> Self {
        Self { duplicate_contents }
    }

    /// Returns whether this declaration belongs to an invalid same-name group.
    pub fn is_duplicate(&self, content: DeclContentID) -> bool {
        self.duplicate_contents.contains(&content)
    }

    /// Returns invalid declaration contents in deterministic indexing order.
    pub fn duplicate_contents(&self) -> &[DeclContentID] {
        &self.duplicate_contents
    }
}

type RuntimeMemo = QueryMemo<SemanticQuery, SemanticFact, Diagnostic>;

/// Public view of one immutable memoized semantic query.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SemanticFactRecord {
    memo: Arc<RuntimeMemo>,
}

impl SemanticFactRecord {
    /// Returns the exact query key whose meaning this record stores.
    pub fn query(&self) -> SemanticQuery {
        *self.memo.key()
    }

    /// Returns the semantic knowledge computed for the query.
    pub fn fact(&self) -> &SemanticFact {
        self.memo.value()
    }

    /// Returns direct dependencies in first-demand order.
    pub fn dependencies(&self) -> &[SemanticQuery] {
        self.memo.dependencies()
    }

    /// Returns diagnostics produced directly by this query.
    pub fn diagnostics(&self) -> &[Diagnostic] {
        self.memo.diagnostics()
    }
}

/// Completed semantic facts for one immutable checked-program owner.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SemanticDatabase {
    runtime: QueryRuntime<SemanticQuery, SemanticFact, Diagnostic>,
    records: HashMap<SemanticQuery, SemanticFactRecord>,
}

impl SemanticDatabase {
    pub(crate) fn new() -> Self {
        Self {
            runtime: QueryRuntime::new(),
            records: HashMap::new(),
        }
    }

    /// Returns a completed semantic record without creating a new demand.
    pub fn record(&self, query: SemanticQuery) -> Option<&SemanticFactRecord> {
        self.records.get(&query)
    }

    /// Returns completed healthy function-body keys without exposing query-map order.
    pub(crate) fn checked_function_contents(&self) -> Vec<DeclContentID> {
        self.records
            .iter()
            .filter_map(|(query, record)| {
                let SemanticQuery::CheckedFunction(content) = query else {
                    return None;
                };
                matches!(record.fact(), SemanticFact::CheckedFunction(Some(_))).then_some(*content)
            })
            .collect()
    }

    pub(crate) fn begin(&mut self, query: SemanticQuery) -> SemanticQueryEvaluation {
        match self.runtime.begin(query) {
            QueryEvaluation::Cached(memo) => {
                SemanticQueryEvaluation::Cached(Box::new(memo.value().clone()))
            }
            QueryEvaluation::Start => SemanticQueryEvaluation::Start,
            QueryEvaluation::Cycle(cycle) => SemanticQueryEvaluation::Cycle(cycle),
        }
    }

    pub(crate) fn finish(&mut self, query: SemanticQuery, fact: SemanticFact) {
        let memo = self.runtime.finish(query, fact);
        let previous = self.records.insert(query, SemanticFactRecord { memo });

        assert!(previous.is_none(), "a semantic query completes only once");
    }

    pub(crate) fn emit_diagnostic(&mut self, diagnostic: Diagnostic) {
        self.runtime.emit_diagnostic(diagnostic);
    }

    pub(crate) fn diagnostic_checkpoint(&self) -> Option<(SemanticQuery, usize)> {
        self.runtime.diagnostic_checkpoint()
    }

    pub(crate) fn diagnostics_changed_since(
        &self,
        query: SemanticQuery,
        diagnostic_count: usize,
    ) -> bool {
        self.runtime
            .diagnostics_changed_since(&query, diagnostic_count)
    }

    pub(crate) fn aggregate_diagnostics(&self) -> Vec<Diagnostic> {
        self.runtime.aggregate_diagnostics()
    }
}

impl Default for SemanticDatabase {
    fn default() -> Self {
        Self::new()
    }
}

pub(crate) enum SemanticQueryEvaluation {
    /// A completed value kept behind indirection so this short-lived protocol
    /// does not reserve stack space for its largest HIR-bearing fact.
    Cached(Box<SemanticFact>),
    Start,
    Cycle(QueryCycle<SemanticQuery>),
}
