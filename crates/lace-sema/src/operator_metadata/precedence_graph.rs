//! Identity-based precedence reachability and cycle classification.
//!
//! Each invocation analyzes the relations visible in one semantic module
//! closure. A boolean transitive-closure matrix makes the semantic contract
//! explicit: direct source edges are only inputs, while every later comparison
//! in that same closure is constant-time reachability. The matrix also exposes
//! strongly connected cyclic components without a second traversal algorithm.

/// Complete graph analysis over zero-based precedence-group arena indexes.
pub(super) struct PrecedenceGraphValidation {
    reachability: Vec<Vec<bool>>,
    cyclic_components: Vec<Vec<usize>>,
}

impl PrecedenceGraphValidation {
    /// Builds transitive reachability from normalized higher-to-lower edges.
    ///
    /// Callers remove self-edges before this boundary so they can retain the
    /// exact written token for a focused diagnostic. Repeated edges are
    /// harmless because setting one matrix cell is idempotent.
    pub(super) fn analyze(
        vertex_count: usize,
        higher_to_lower_edges: impl IntoIterator<Item = (usize, usize)>,
    ) -> Self {
        let mut reachability = vec![vec![false; vertex_count]; vertex_count];
        for (higher, lower) in higher_to_lower_edges {
            debug_assert!(higher < vertex_count && lower < vertex_count);
            debug_assert_ne!(
                higher, lower,
                "self-edges are diagnosed before graph analysis"
            );
            reachability[higher][lower] = true;
        }

        // Warshall's recurrence admits paths whose intermediate vertices are
        // drawn from the completed prefix 0..=through. Arena order changes only
        // evaluation order; the fixed point is the same transitive relation.
        for through in 0..vertex_count {
            let destinations_through_vertex = reachability[through].clone();
            for source_destinations in &mut reachability {
                if !source_destinations[through] {
                    continue;
                }
                for (reachable, reachable_through_vertex) in source_destinations
                    .iter_mut()
                    .zip(&destinations_through_vertex)
                {
                    *reachable |= *reachable_through_vertex;
                }
            }
        }

        // Mutual reachability is an equivalence relation. Every vertex whose
        // diagonal became true belongs to exactly one nontrivial strongly
        // connected component, so selecting the lowest unassigned arena index
        // yields each cyclic component once.
        let mut assigned = vec![false; vertex_count];
        let mut cyclic_components = Vec::new();
        for first in 0..vertex_count {
            if assigned[first] || !reachability[first][first] {
                continue;
            }
            let component = (first..vertex_count)
                .filter(|candidate| {
                    !assigned[*candidate]
                        && reachability[first][*candidate]
                        && reachability[*candidate][first]
                })
                .collect::<Vec<_>>();
            for member in &component {
                assigned[*member] = true;
            }
            cyclic_components.push(component);
        }

        Self {
            reachability,
            cyclic_components,
        }
    }

    pub(super) fn cyclic_components(&self) -> &[Vec<usize>] {
        &self.cyclic_components
    }

    pub(super) fn into_reachability(self) -> Vec<Vec<bool>> {
        self.reachability
    }
}
