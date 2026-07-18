//! Single-request memoization and dependency tracking for semantic queries.
//!
//! A semantic query maps an immutable key to an immutable value. Query
//! providers may request other keys while computing that value, so evaluating
//! one root gradually exposes a dependency graph. This module records that
//! graph, memoizes completed values, and detects active-stack re-entry before
//! ordinary Rust recursion can overflow the stack.
//!
//! The runtime deliberately describes cycles without assigning meaning to
//! them. The provider that owns a query kind decides whether its cycle is a
//! source error, admits a fallback value, or requires some separately designed
//! fixed-point algorithm. Likewise, this runtime covers one immutable compiler
//! request; revision tracking, invalidation, parallel evaluation, and
//! persistence are separate concerns.

use std::collections::HashMap;
use std::hash::Hash;
use std::sync::Arc;

// ## Completed Knowledge
//
// A completed query owns not only its value, but also the direct dependencies
// and diagnostics discovered while computing that value. Keeping all three in
// one immutable memo makes cache hits observationally equivalent to the first
// evaluation: no diagnostic depends on whether the provider happened to run.

/// The immutable result and provenance recorded for one completed query.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct QueryMemo<K, V, D> {
    key: K,
    value: V,
    dependencies: Vec<K>,
    diagnostics: Vec<D>,
}

impl<K, V, D> QueryMemo<K, V, D> {
    /// Returns the query key whose knowledge this memo records.
    pub(crate) fn key(&self) -> &K {
        &self.key
    }

    /// Returns the semantic value computed for the query.
    pub(crate) fn value(&self) -> &V {
        &self.value
    }

    /// Returns direct dependencies in first-request order.
    pub(crate) fn dependencies(&self) -> &[K] {
        &self.dependencies
    }

    /// Returns diagnostics produced directly by this query.
    pub(crate) fn diagnostics(&self) -> &[D] {
        &self.diagnostics
    }
}

// ## Structured Cycles
//
// Re-entering an active key closes a cycle. The active stack supplies an
// unambiguous path from the first occurrence of that key through the request
// that tried to enter it again. Repeating the head key at the end makes both
// self-cycles (`A -> A`) and longer cycles (`A -> B -> A`) explicit to the
// query-specific recovery policy.

/// An ordered dependency path whose final key repeats its first key.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct QueryCycle<K> {
    path: Vec<K>,
}

impl<K> QueryCycle<K> {
    /// Returns the closed dependency path in evaluation order.
    pub(crate) fn path(&self) -> &[K] {
        &self.path
    }
}

/// The action a provider must take after demanding one query key.
#[derive(Clone, Debug)]
pub(crate) enum QueryEvaluation<K, V, D> {
    /// Reuse an immutable memo from an earlier demand.
    Cached(Arc<QueryMemo<K, V, D>>),
    /// Compute the provider and complete it with [`QueryRuntime::finish`].
    Start,
    /// Apply the demanded query kind's recovery policy to an active cycle.
    Cycle(QueryCycle<K>),
}

// ## Active Evaluation
//
// Each active frame accumulates only facts produced directly by that query.
// Child diagnostics remain in the child's memo, while the parent records the
// child key as a dependency. This separation prevents transitive diagnostics
// from being copied into every memo along a dependency chain.

#[derive(Clone, Debug, Eq, PartialEq)]
struct ActiveQuery<K, D> {
    key: K,
    dependencies: Vec<K>,
    diagnostics: Vec<D>,
}

/// Memoizes one family of single-request queries and records their evaluation.
///
/// Keys share one type so dependencies can cross all query kinds represented
/// by that type. Values and diagnostics are likewise ordinary caller-defined
/// data; the runtime performs no type erasure and assigns no semantic meaning
/// to either one.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct QueryRuntime<K: Eq + Hash, V, D> {
    memos: HashMap<K, Arc<QueryMemo<K, V, D>>>,
    active: Vec<ActiveQuery<K, D>>,
    evaluation_order: Vec<K>,
}

impl<K, V, D> QueryRuntime<K, V, D>
where
    K: Clone + Eq + Hash,
    V: Clone,
    D: Clone,
{
    /// Creates an empty runtime for one immutable compiler request.
    pub(crate) fn new() -> Self {
        Self {
            memos: HashMap::new(),
            active: Vec::new(),
            evaluation_order: Vec::new(),
        }
    }

    /// Demands the value associated with `key`.
    ///
    /// A demand made by an active provider first becomes a direct dependency,
    /// even when the requested value is cached or closes a cycle. A `Start`
    /// result pushes a new active frame; its caller must later invoke `finish`
    /// with the same key. `Cached` and `Cycle` do not change the active stack.
    pub(crate) fn begin(&mut self, key: K) -> QueryEvaluation<K, V, D> {
        self.record_dependency(&key);

        if let Some(memo) = self.memos.get(&key) {
            return QueryEvaluation::Cached(Arc::clone(memo));
        }

        if let Some(cycle_start) = self.active.iter().position(|query| query.key == key) {
            let mut path = self.active[cycle_start..]
                .iter()
                .map(|query| query.key.clone())
                .collect::<Vec<_>>();
            path.push(key);

            return QueryEvaluation::Cycle(QueryCycle { path });
        }

        self.evaluation_order.push(key.clone());
        self.active.push(ActiveQuery {
            key,
            dependencies: Vec::new(),
            diagnostics: Vec::new(),
        });

        QueryEvaluation::Start
    }

    /// Records one diagnostic on the currently evaluating query.
    ///
    /// Emitting without an active query violates the provider protocol. Input
    /// and indexing diagnostics that arise outside a query belong to their
    /// surrounding compiler phase rather than this runtime.
    pub(crate) fn emit_diagnostic(&mut self, diagnostic: D) {
        self.active
            .last_mut()
            .expect("query diagnostics require an active query")
            .diagnostics
            .push(diagnostic);
    }

    /// Captures the active provider and its current diagnostic count.
    ///
    /// A caller outside query evaluation receives `None`; compiler phases that
    /// can run both inside and outside a provider use this distinction to route
    /// diagnostics without inventing a second sink.
    pub(crate) fn diagnostic_checkpoint(&self) -> Option<(K, usize)> {
        self.active
            .last()
            .map(|query| (query.key.clone(), query.diagnostics.len()))
    }

    /// Returns whether the same active provider emitted another diagnostic.
    pub(crate) fn diagnostics_changed_since(&self, key: &K, count: usize) -> bool {
        let active = self
            .active
            .last()
            .expect("a query diagnostic checkpoint requires an active provider");
        assert!(
            &active.key == key,
            "a query diagnostic checkpoint must be tested in its owning provider"
        );

        active.diagnostics.len() != count
    }

    /// Completes the top active query and installs its immutable memo.
    ///
    /// Completing a key that is not the top active query is a provider
    /// protocol violation. The runtime records evaluation order when a query
    /// first starts, independently of when nested queries finish.
    pub(crate) fn finish(&mut self, key: K, value: V) -> Arc<QueryMemo<K, V, D>> {
        let matches_active_query = self
            .active
            .last()
            .is_some_and(|active_query| active_query.key == key);
        assert!(
            matches_active_query,
            "queries must finish in active-stack order"
        );
        assert!(
            !self.memos.contains_key(&key),
            "a query key must have only one completed memo"
        );

        let active_query = self
            .active
            .pop()
            .expect("a matching active query should exist");
        let memo = Arc::new(QueryMemo {
            key: active_query.key.clone(),
            value,
            dependencies: active_query.dependencies,
            diagnostics: active_query.diagnostics,
        });
        self.memos
            .insert(active_query.key.clone(), Arc::clone(&memo));

        memo
    }

    /// Returns a completed memo without recording a dependency.
    ///
    /// Query providers should use `begin`; this directed observation point is
    /// intended for finalization, debugging, and contract tests.
    #[cfg(test)]
    pub(crate) fn memo(&self, key: &K) -> Option<Arc<QueryMemo<K, V, D>>> {
        self.memos.get(key).map(Arc::clone)
    }

    /// Returns keys in deterministic first-start order.
    #[cfg(test)]
    pub(crate) fn evaluation_order(&self) -> &[K] {
        &self.evaluation_order
    }

    /// Clones every memo-owned diagnostic in deterministic first-start order.
    ///
    /// Cache hits do not add entries to `evaluation_order`, so each completed
    /// query contributes its local diagnostics exactly once.
    pub(crate) fn aggregate_diagnostics(&self) -> Vec<D> {
        self.evaluation_order
            .iter()
            .flat_map(|key| {
                self.memos
                    .get(key)
                    .expect("every completed query should retain its memo")
                    .diagnostics()
                    .iter()
                    .cloned()
            })
            .collect()
    }

    fn record_dependency(&mut self, dependency: &K) {
        let Some(active_query) = self.active.last_mut() else {
            return;
        };

        if !active_query.dependencies.contains(dependency) {
            active_query.dependencies.push(dependency.clone());
        }
    }
}

impl<K, V, D> Default for QueryRuntime<K, V, D>
where
    K: Clone + Eq + Hash,
    V: Clone,
    D: Clone,
{
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
    enum TestQuery {
        A,
        B,
        C,
    }

    type TestRuntime = QueryRuntime<TestQuery, usize, &'static str>;

    #[test]
    fn completed_values_are_reused_by_identity() {
        let mut runtime = TestRuntime::new();

        assert!(matches!(
            runtime.begin(TestQuery::A),
            QueryEvaluation::Start
        ));
        let computed = runtime.finish(TestQuery::A, 42);
        let QueryEvaluation::Cached(cached) = runtime.begin(TestQuery::A) else {
            panic!("a completed query should be memoized");
        };

        assert!(Arc::ptr_eq(&computed, &cached));
        assert_eq!(cached.key(), &TestQuery::A);
        assert_eq!(*cached.value(), 42);
        assert_eq!(runtime.evaluation_order(), &[TestQuery::A]);
    }

    #[test]
    fn cold_and_cached_demands_are_ordered_deduplicated_dependencies() {
        let mut runtime = TestRuntime::new();

        assert!(matches!(
            runtime.begin(TestQuery::C),
            QueryEvaluation::Start
        ));
        runtime.finish(TestQuery::C, 3);

        assert!(matches!(
            runtime.begin(TestQuery::A),
            QueryEvaluation::Start
        ));
        assert!(matches!(
            runtime.begin(TestQuery::B),
            QueryEvaluation::Start
        ));
        runtime.finish(TestQuery::B, 2);
        assert!(matches!(
            runtime.begin(TestQuery::C),
            QueryEvaluation::Cached(_)
        ));
        assert!(matches!(
            runtime.begin(TestQuery::B),
            QueryEvaluation::Cached(_)
        ));
        assert!(matches!(
            runtime.begin(TestQuery::C),
            QueryEvaluation::Cached(_)
        ));
        let parent = runtime.finish(TestQuery::A, 1);

        assert_eq!(
            parent.dependencies(),
            &[TestQuery::B, TestQuery::C],
            "first demand controls order and repeated demands add no edges"
        );
    }

    #[test]
    fn reentry_returns_the_closed_active_stack_path() {
        let mut runtime = TestRuntime::new();

        assert!(matches!(
            runtime.begin(TestQuery::A),
            QueryEvaluation::Start
        ));
        assert!(matches!(
            runtime.begin(TestQuery::B),
            QueryEvaluation::Start
        ));
        let QueryEvaluation::Cycle(cycle) = runtime.begin(TestQuery::A) else {
            panic!("re-entering an active key should describe a cycle");
        };

        assert_eq!(cycle.path(), &[TestQuery::A, TestQuery::B, TestQuery::A]);

        let child = runtime.finish(TestQuery::B, 2);
        let parent = runtime.finish(TestQuery::A, 1);
        assert_eq!(child.dependencies(), &[TestQuery::A]);
        assert_eq!(parent.dependencies(), &[TestQuery::B]);
    }

    #[test]
    fn self_reentry_records_a_self_edge_and_cycle() {
        let mut runtime = TestRuntime::new();

        assert!(matches!(
            runtime.begin(TestQuery::A),
            QueryEvaluation::Start
        ));
        let QueryEvaluation::Cycle(cycle) = runtime.begin(TestQuery::A) else {
            panic!("self-reentry should describe a cycle");
        };
        let memo = runtime.finish(TestQuery::A, 1);

        assert_eq!(cycle.path(), &[TestQuery::A, TestQuery::A]);
        assert_eq!(memo.dependencies(), &[TestQuery::A]);
    }

    #[test]
    fn provider_recovery_completes_a_cycle_with_one_owned_diagnostic() {
        let mut runtime = TestRuntime::new();

        assert!(matches!(
            runtime.begin(TestQuery::A),
            QueryEvaluation::Start
        ));
        assert!(matches!(
            runtime.begin(TestQuery::B),
            QueryEvaluation::Start
        ));
        let QueryEvaluation::Cycle(cycle) = runtime.begin(TestQuery::A) else {
            panic!("the provider needs a cycle path to choose its recovery");
        };
        assert_eq!(cycle.path(), &[TestQuery::A, TestQuery::B, TestQuery::A]);

        // The runtime reports structure; the active B provider assigns meaning
        // by emitting its own diagnostic and returning a poisoned value.
        runtime.emit_diagnostic("synthetic semantic cycle");
        let recovered_child = runtime.finish(TestQuery::B, usize::MAX);
        let recovered_parent = runtime.finish(TestQuery::A, usize::MAX);

        assert_eq!(recovered_child.diagnostics(), &["synthetic semantic cycle"]);
        assert!(recovered_parent.diagnostics().is_empty());
        assert_eq!(
            runtime.aggregate_diagnostics(),
            vec!["synthetic semantic cycle"]
        );

        assert!(matches!(
            runtime.begin(TestQuery::A),
            QueryEvaluation::Cached(_)
        ));
        assert_eq!(
            runtime.aggregate_diagnostics(),
            vec!["synthetic semantic cycle"]
        );
    }

    #[test]
    fn diagnostics_remain_local_and_aggregate_once_in_first_start_order() {
        let mut runtime = TestRuntime::new();

        assert!(matches!(
            runtime.begin(TestQuery::A),
            QueryEvaluation::Start
        ));
        runtime.emit_diagnostic("outer before child");
        assert!(matches!(
            runtime.begin(TestQuery::B),
            QueryEvaluation::Start
        ));
        runtime.emit_diagnostic("child");
        let child = runtime.finish(TestQuery::B, 2);
        runtime.emit_diagnostic("outer after child");
        let parent = runtime.finish(TestQuery::A, 1);

        assert_eq!(child.diagnostics(), &["child"]);
        assert_eq!(
            parent.diagnostics(),
            &["outer before child", "outer after child"]
        );
        assert_eq!(
            runtime.aggregate_diagnostics(),
            vec!["outer before child", "outer after child", "child"]
        );

        assert!(matches!(
            runtime.begin(TestQuery::B),
            QueryEvaluation::Cached(_)
        ));
        assert_eq!(
            runtime.aggregate_diagnostics(),
            vec!["outer before child", "outer after child", "child"],
            "cache hits must not replay memo-owned diagnostics"
        );
    }

    #[test]
    fn diagnostic_checkpoints_follow_one_active_provider_across_nested_queries() {
        let mut runtime = TestRuntime::new();

        assert!(matches!(
            runtime.begin(TestQuery::A),
            QueryEvaluation::Start
        ));
        let (checkpoint_key, checkpoint_count) = runtime
            .diagnostic_checkpoint()
            .expect("A should own the checkpoint");
        assert!(matches!(
            runtime.begin(TestQuery::B),
            QueryEvaluation::Start
        ));
        runtime.emit_diagnostic("child only");
        runtime.finish(TestQuery::B, 2);

        assert!(
            !runtime.diagnostics_changed_since(&checkpoint_key, checkpoint_count),
            "a child diagnostic must not change its parent's checkpoint"
        );
        runtime.emit_diagnostic("parent");
        assert!(runtime.diagnostics_changed_since(&checkpoint_key, checkpoint_count));
        runtime.finish(TestQuery::A, 1);
    }

    #[test]
    fn directed_memo_observation_does_not_create_a_dependency() {
        let mut runtime = TestRuntime::new();

        assert!(matches!(
            runtime.begin(TestQuery::B),
            QueryEvaluation::Start
        ));
        runtime.finish(TestQuery::B, 2);
        assert!(matches!(
            runtime.begin(TestQuery::A),
            QueryEvaluation::Start
        ));
        let observed = runtime.memo(&TestQuery::B).expect("B should be memoized");
        let parent = runtime.finish(TestQuery::A, 1);

        assert_eq!(*observed.value(), 2);
        assert!(parent.dependencies().is_empty());
    }

    #[test]
    #[should_panic(expected = "queries must finish in active-stack order")]
    fn finishing_a_non_top_query_is_a_protocol_violation() {
        let mut runtime = TestRuntime::new();

        assert!(matches!(
            runtime.begin(TestQuery::A),
            QueryEvaluation::Start
        ));
        assert!(matches!(
            runtime.begin(TestQuery::B),
            QueryEvaluation::Start
        ));
        runtime.finish(TestQuery::A, 1);
    }
}
