//! Representation-independent dominance proof for sealed control-flow graphs.
//!
//! Generic and monomorphic LIR have different type systems and operation
//! vocabularies, so their publication validators remain explicit phase-local
//! proofs. Dominance is the one graph algorithm whose meaning is identical at
//! both boundaries: a block dominates another when it occurs on every path
//! from the exact entry. Centralizing that fixed point prevents the two seals
//! from drifting while leaving ownership, edge typing, and instruction checks
//! in the representation that defines them.

use std::collections::{HashMap, HashSet};
use std::hash::Hash;

/// The completed dominance relation for one already-resolved CFG.
///
/// Callers must first prove that every block ID and predecessor belongs to the
/// same function, the entry exists, all blocks are reachable, and each
/// non-entry block has a predecessor. Those are publication-boundary facts with
/// representation-specific diagnostics; this helper consumes them rather than
/// hiding their validation behind a generic adapter framework.
pub(crate) struct Dominance<BlockID> {
    dominators: HashMap<BlockID, HashSet<BlockID>>,
}

impl<BlockID> Dominance<BlockID>
where
    BlockID: Copy + Eq + Hash,
{
    /// Computes the standard predecessor-intersection fixed point.
    ///
    /// `stable_index` determines only visitation order and therefore convergence
    /// speed. It must describe identity allocation, not block presentation.
    pub(crate) fn calculate(
        entry: BlockID,
        blocks: impl IntoIterator<Item = BlockID>,
        predecessors: &HashMap<BlockID, Vec<BlockID>>,
        stable_index: impl Fn(BlockID) -> usize,
    ) -> Self {
        let mut block_ids = blocks.into_iter().collect::<Vec<_>>();
        block_ids.sort_by_key(|block| stable_index(*block));
        let all_blocks = block_ids.iter().copied().collect::<HashSet<_>>();
        let mut dominators = HashMap::new();
        for block in &block_ids {
            let initial = if *block == entry {
                HashSet::from([entry])
            } else {
                all_blocks.clone()
            };
            dominators.insert(*block, initial);
        }

        loop {
            let mut changed = false;
            for block in block_ids.iter().copied().filter(|block| *block != entry) {
                let block_predecessors = predecessors
                    .get(&block)
                    .expect("every resolved block has a predecessor ledger");
                let mut predecessor_sets = block_predecessors.iter().map(|predecessor| {
                    dominators
                        .get(predecessor)
                        .expect("every resolved predecessor has a dominator set")
                });
                let mut next = predecessor_sets
                    .next()
                    .expect("every reachable non-entry block has a predecessor")
                    .clone();
                for predecessor_set in predecessor_sets {
                    next.retain(|candidate| predecessor_set.contains(candidate));
                }
                next.insert(block);
                if dominators.get(&block) != Some(&next) {
                    dominators.insert(block, next);
                    changed = true;
                }
            }
            if !changed {
                return Self { dominators };
            }
        }
    }

    /// Returns whether `definition` occurs on every path to `use_`.
    pub(crate) fn block_dominates(&self, definition: BlockID, use_: BlockID) -> bool {
        self.dominators
            .get(&use_)
            .expect("dominance was calculated for every resolved block")
            .contains(&definition)
    }
}
