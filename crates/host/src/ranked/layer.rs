use std::collections::HashSet;
use std::path::Path;

use super::parent_stream::Writer;
use super::{Graph, RankedFault, RankedOutcome, SearchPlan, Verdict};

struct Node<const W: usize> {
    key: [u64; W],
    concrete: [u64; W],
    offset: u64,
}

struct RankedLayer<const W: usize> {
    depth: u32,
    rank: i64,
    nodes: Vec<Node<W>>,
}

struct Witness<const W: usize> {
    depth: u32,
    parent: Option<u64>,
    raw: [u64; W],
}

#[derive(Default)]
struct BuildingLayer<const W: usize> {
    keys: HashSet<[u64; W]>,
    frontier: Option<RankedLayer<W>>,
    failure: Option<Witness<W>>,
}

enum Sealed<const W: usize> {
    Exhausted,
    Advance(RankedLayer<W>),
    Failed(Witness<W>),
}

impl<const W: usize> BuildingLayer<W> {
    fn seal(self, log: &mut Writer<W>) -> Result<Sealed<W>, RankedFault> {
        log.flush_layer()?;
        if let Some(hit) = self.failure {
            return Ok(Sealed::Failed(hit));
        }
        Ok(self.frontier.map_or(Sealed::Exhausted, Sealed::Advance))
    }
}

struct Search<'a, G, const W: usize> {
    graph: &'a G,
    plan: SearchPlan<'a, W>,
    log: Writer<W>,
    generated: u64,
}

impl<const W: usize> SearchPlan<'_, W> {
    /// Creates a new parent file. The caller owns its lifetime, including
    /// any incomplete file left by a stopped search.
    pub fn run(self, graph: &impl Graph<W>, path: impl AsRef<Path>) -> RankedOutcome<W> {
        let result = Writer::create(path.as_ref())
            .map_err(RankedFault::from)
            .and_then(|log| Search { graph, plan: self, log, generated: 0 }.run());
        match result {
            Ok(answer) => answer,
            Err(fault) => RankedOutcome::Stopped(fault),
        }
    }
}

impl<G: Graph<W>, const W: usize> Search<'_, G, W> {
    fn run(mut self) -> Result<RankedOutcome<W>, RankedFault> {
        let mut current: Option<RankedLayer<W>> = None;
        let (depth, failure) = loop {
            let mut batch = BuildingLayer::default();
            match &current {
                None => self.observe(&mut batch, None, self.graph.roots())?,
                Some(layer) => {
                    for node in &layer.nodes {
                        self.observe(&mut batch, Some((layer, node)), self.graph.successors(&node.key))?;
                    }
                }
            }
            match batch.seal(&mut self.log)? {
                Sealed::Failed(hit) => break (hit.depth, Some(hit)),
                Sealed::Exhausted => break (current.as_ref().map_or(0, |layer| layer.depth), None),
                Sealed::Advance(next) => current = Some(next),
            }
        };
        drop(current);
        let mut stream = self.log.finish()?;
        let verdict = match failure {
            None => Verdict::Safe,
            Some(Witness { parent, raw, .. }) => {
                let mut path = match parent {
                    Some(offset) => stream.recover_path(offset)?,
                    None => Vec::new(),
                };
                if path.len() as u64 != u64::from(depth) {
                    return Err(RankedFault::InvalidWitness);
                }
                path.push(raw);
                Verdict::Violation(path)
            }
        };
        Ok(RankedOutcome::Complete { verdict, generated: self.generated, distinct: stream.len(), depth })
    }

    fn observe(
        &mut self,
        batch: &mut BuildingLayer<W>,
        source: Option<(&RankedLayer<W>, &Node<W>)>,
        emissions: impl Iterator<Item = [u64; W]>,
    ) -> Result<(), RankedFault> {
        let start = self.generated;
        for raw in emissions {
            let ordinal = self.generated - start;
            self.generated = self.generated.checked_add(1).ok_or(RankedFault::CountOverflow)?;
            let parent = source.map(|(_, node)| node);
            let bad = !self.graph.invariant(&raw);
            let keep = self.graph.keep(parent.map(|p| &p.key), &raw);
            let hit = bad && batch.failure.is_none();
            if !keep && !hit {
                continue;
            }
            let depth = match source {
                None => 0,
                Some((layer, _)) => layer.depth.checked_add(1).ok_or(RankedFault::CountOverflow)?,
            };
            let admission = if keep {
                let (key, rank) = self.checked_key(batch, source.map(|(layer, _)| layer.rank), raw)?;
                batch.keys.insert(key).then_some((key, rank))
            } else {
                None
            };
            if admission.is_none() && !hit {
                continue;
            }

            let concrete = self.transport(parent, raw, keep, bad)?;
            let offset = parent.map(|p| p.offset);
            if hit {
                batch.failure = Some(Witness { depth, parent: offset, raw: concrete });
            }
            if let Some((key, rank)) = admission {
                if raw != concrete && self.rank(&concrete)? != rank {
                    return Err(RankedFault::SymmetryRankMismatch);
                }
                let offset = self.log.append(depth, offset, ordinal, rank, &concrete)?;
                batch
                    .frontier
                    .get_or_insert_with(|| RankedLayer { depth, rank, nodes: Vec::new() })
                    .nodes
                    .push(Node { key, concrete, offset });
            }
        }
        Ok(())
    }

    fn rank(&self, state: &[u64; W]) -> Result<i64, RankedFault> {
        self.graph.rank(state).ok_or(RankedFault::RankOverflow)
    }

    fn checked_key(
        &self,
        batch: &BuildingLayer<W>,
        parent_rank: Option<i64>,
        raw: [u64; W],
    ) -> Result<([u64; W], i64), RankedFault> {
        let rank = self.rank(&raw)?;
        match parent_rank {
            None => {
                if batch.frontier.as_ref().is_some_and(|layer| layer.rank != rank) {
                    return Err(RankedFault::MixedInitialRank);
                }
            }
            Some(previous) => {
                if previous.checked_add(1).ok_or(RankedFault::RankOverflow)? != rank {
                    return Err(RankedFault::RankMismatch);
                }
            }
        }
        let key = match self.plan {
            SearchPlan::Exact => raw,
            SearchPlan::Symmetry(symmetry) => {
                let key = symmetry.canonical(&raw);
                if self.rank(&key)? != rank {
                    return Err(RankedFault::SymmetryRankMismatch);
                }
                key
            }
        };
        Ok((key, rank))
    }

    fn transport(
        &self,
        parent: Option<&Node<W>>,
        raw: [u64; W],
        keep: bool,
        bad: bool,
    ) -> Result<[u64; W], RankedFault> {
        let (SearchPlan::Symmetry(symmetry), Some(p)) = (self.plan, parent) else {
            return Ok(raw);
        };
        if p.key == p.concrete {
            return Ok(raw);
        }
        let x = symmetry.lift(&p.concrete, &raw);
        if !self.graph.successors(&p.concrete).any(|next| next == x)
            || self.graph.keep(Some(&p.concrete), &x) != keep
            || self.graph.invariant(&x) == bad
            || symmetry.canonical(&x) != symmetry.canonical(&raw)
        {
            return Err(RankedFault::InvalidWitness);
        }
        Ok(x)
    }
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;

    use super::*;
    use crate::ranked::Symmetry;

    thread_local! {
        static DROPPED: Cell<u32> = const { Cell::new(0) };
    }

    impl<const W: usize> Drop for RankedLayer<W> {
        fn drop(&mut self) {
            DROPPED.set(DROPPED.get() + 1);
        }
    }

    struct Chain(Cell<u64>);

    impl Graph<1> for Chain {
        fn roots(&self) -> impl Iterator<Item = [u64; 1]> {
            [[0], [0]].into_iter()
        }

        fn successors(&self, &[n]: &[u64; 1]) -> impl Iterator<Item = [u64; 1]> {
            assert_eq!(u64::from(DROPPED.get()), n);
            [[n + 1], [n + 1]].into_iter().take(if n == 12 { 0 } else { 2 })
        }

        fn rank(&self, &[n]: &[u64; 1]) -> Option<i64> {
            self.0.set(self.0.get() + 1);
            i64::try_from(n).ok()
        }
    }

    impl Symmetry<1> for Chain {
        fn canonical(&self, raw: &[u64; 1]) -> [u64; 1] {
            *raw
        }

        fn lift(&self, _: &[u64; 1], _: &[u64; 1]) -> [u64; 1] {
            unreachable!()
        }
    }

    #[test]
    fn releases_every_old_frontier_and_checks_both_ranks_on_duplicates() {
        let graph = Chain(Cell::new(0));
        let log = std::env::temp_dir().join(format!("ranked-chain-{}", std::process::id()));
        let result = SearchPlan::Symmetry(&graph).run(&graph, &log);
        std::fs::remove_file(log).unwrap();
        assert_eq!(
            result,
            RankedOutcome::Complete { verdict: Verdict::Safe, generated: 26, distinct: 13, depth: 12 }
        );
        assert_eq!(DROPPED.get(), 13);
        assert_eq!(graph.0.get(), 52);
    }
}
