//! The rows a stopped breadth-first search claims, made again rather than kept
//!
//! A verifier replays the discovery chain of the state the search stopped on, and its last
//! expansion. The search keeps only its counts every few rows. Expanding a state again gives
//! the same successors in the same order, and the first of them with the key of the next
//! discovery is the one that made it, so the counts and the states place every row.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

use color_eyre::eyre::{Result, ensure, eyre};
use warpspec_abi::search_counts::BfsFrontier;
use warpspec_abi::walk::EmissionCounter;
use warpspec_abi::wire::claim::{
    Admission, Candidate, Emission, Expansion, History, Occurrence, Passed, Visit,
};

use super::States;
use crate::explore::ClaimIndex;
use crate::generated::{BuildOutcome, Spec};

/// Rows between two counts: a stop expands up to this many again for each state of its path
const SPACING: u64 = 256;

/// The counts of a search before a row
#[derive(Clone, Copy, Debug)]
struct Mark {
    row: u64,
    generated: u64,
    distinct: u64,
}

/// What a search records as it goes
#[derive(Default)]
pub(super) struct Trail {
    marks: Vec<Mark>,
    /// Each level, and the widest one before it
    levels: Vec<(BfsFrontier, u64)>,
}

/// The last row a search expanded
#[derive(Clone, Copy, Debug)]
pub(super) struct Last {
    pub(super) row: u64,
    /// The occurrences the search met in it
    pub(super) emitted: u64,
}

impl Trail {
    /// A level starts with these counts
    pub(super) fn level(&mut self, level: BfsFrontier) {
        let widest = self.levels.last().map_or(0, |(l, widest)| l.width.get().max(*widest));
        self.levels.push((level, widest));
    }

    /// The search expands `row` next
    pub(super) fn expanding(&mut self, row: u64, generated: u64, distinct: u64) {
        if row.is_multiple_of(SPACING) {
            self.marks.push(Mark { row, generated, distinct });
        }
    }

    /// The level that holds `row`, and the widest one expanded before it
    fn level_of(&self, row: u64) -> Result<(BfsFrontier, u64)> {
        let first = |l: &BfsFrontier| l.distinct - l.width.get();
        let at = self.levels.partition_point(|(l, _)| first(l) <= row);
        let (level, widest) = at.checked_sub(1).map(|i| self.levels[i]).ok_or_else(|| eyre!("a row before the search"))?;
        let started = if first(&level) < row { level.width.get() } else { 0 };
        Ok((level, widest.max(started)))
    }
}

/// Where a remade occurrence went
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Went {
    New,
    Repeat,
    Pruned,
    BeforeInsertion,
}

/// A row made again, with the counts before it
struct Remade<St> {
    before: Mark,
    emissions: Vec<(Occurrence, St, Went)>,
}

impl<St> Remade<St> {
    /// The discoveries the row made
    fn discovered(&self) -> std::ops::Range<u64> {
        let new = self.emissions.iter().filter(|e| e.2 == Went::New).count() as u64;
        self.before.distinct..self.before.distinct + new
    }
}

/// The number of a mark and the rows from it to the next one
type Segment<S> = (usize, Vec<Rc<Remade<S>>>);

/// Makes a stopped search's rows again
pub(super) struct Evidence<'a, P: Spec> {
    trail: &'a Trail,
    states: &'a States<P>,
    index: &'a mut ClaimIndex,
    last: Last,
    /// The rows from one mark to the next, which a path that steps back through the levels
    /// often meets again
    segment: Option<Segment<P::St>>,
}

impl<'a, P: Spec> Evidence<'a, P> {
    pub(super) fn new(
        trail: &'a Trail,
        states: &'a States<P>,
        index: &'a mut ClaimIndex,
        last: Last,
    ) -> Self {
        Self { trail, states, index, last, segment: None }
    }

    /// The history that carries the last row, the rows that expanded `sources` and the rows
    /// that discovered each of their states
    pub(super) fn history(mut self, roots: Vec<Candidate>, sources: impl IntoIterator<Item = u64>) -> Result<History> {
        let trail = self.trail;
        let initial = roots.iter().filter(|c| c.admission == Admission::New).count() as u64;
        let mut wanted: BTreeSet<u64> = sources.into_iter().chain([self.last.row]).collect();
        let mut remade: BTreeMap<u64, Rc<Remade<P::St>>> = BTreeMap::new();
        while let Some(row) = wanted.pop_last() {
            ensure!(row <= self.last.row, "evidence from a row the search did not expand");
            let marks = &trail.marks;
            let at = marks.partition_point(|m| m.row <= row) - 1;
            let offset = (row - marks[at].row) as usize;
            remade.insert(row, Rc::clone(&self.segment(at)?[offset]));
            if row >= initial {
                wanted.insert(self.discoverer(row)?);
            }
        }
        let repeats = self.repeats(&remade)?;
        let discovered: Vec<_> = remade.values().map(|row| row.discovered()).filter(|ids| !ids.is_empty()).collect();
        let carried = |id: u64| {
            let after = discovered.partition_point(|ids| ids.start <= id);
            id < initial || after.checked_sub(1).is_some_and(|i| discovered[i].contains(&id))
        };
        let mut rows = Vec::with_capacity(remade.len());
        let mut next = 0;
        for (&parent, row) in &remade {
            let visit = if parent == next {
                Visit::Dequeue
            } else {
                let (level, widest) = trail.level_of(parent)?;
                Visit::Resumed(Passed { level, generated: row.before.generated, distinct: row.before.distinct, widest })
            };
            next = parent + 1;
            let mut emissions = Vec::with_capacity(row.emissions.len());
            for (occurrence, state, went) in &row.emissions {
                let admission = match went {
                    Went::New => Admission::New,
                    Went::Pruned => Admission::Pruned,
                    Went::BeforeInsertion => Admission::BeforeInsertion,
                    Went::Repeat => {
                        let key = self.index.key::<P>(state);
                        let discovery = *repeats.get(&key).ok_or_else(|| eyre!("missing discovery for a repeated state"))?;
                        if carried(discovery) {
                            Admission::Seen { discovery }
                        } else {
                            Admission::Recalled { discovery, representative: self.states.words(discovery as usize)? }
                        }
                    }
                };
                let candidate = Candidate { state: state.as_ref()[..P::words()].to_vec(), admission };
                emissions.push(Emission { occurrence: occurrence.clone(), candidate });
            }
            rows.push(Expansion { parent, visit, emissions });
        }
        Ok(History { roots, rows })
    }

    /// The row that discovered state `id`, which is no root
    fn discoverer(&mut self, id: u64) -> Result<u64> {
        let at = self.trail.marks.partition_point(|m| m.distinct <= id);
        let segment = self.segment(at.checked_sub(1).ok_or_else(|| eyre!("a state before the search"))?)?;
        let row = segment.partition_point(|row| row.before.distinct <= id);
        let row = row.checked_sub(1).and_then(|i| segment.get(i)).filter(|row| row.discovered().contains(&id));
        row.map(|row| row.before.row).ok_or_else(|| eyre!("a state no expansion discovered again"))
    }

    /// The rows from mark `at` to the next one or the last row
    fn segment(&mut self, at: usize) -> Result<&[Rc<Remade<P::St>>]> {
        if self.segment.as_ref().is_none_or(|(held, _)| *held != at) {
            let mut before = self.trail.marks[at];
            let next = self.trail.marks.get(at + 1);
            let mut rows = Vec::new();
            for row in before.row..next.map_or(self.last.row + 1, |m| m.row) {
                before.row = row;
                let remade = self.remake(before)?;
                before.generated += remade.emissions.len() as u64;
                before.distinct = remade.discovered().end;
                rows.push(Rc::new(remade));
            }
            ensure!(
                next.is_none_or(|m| (m.generated, m.distinct) == (before.generated, before.distinct)),
                "a row expanded again differs from the search"
            );
            self.segment = Some((at, rows));
        }
        self.segment.as_ref().map(|(_, rows)| rows.as_slice()).ok_or_else(|| eyre!("missing rows"))
    }

    fn remake(&self, before: Mark) -> Result<Remade<P::St>> {
        let state = self.states.get(before.row as usize)?;
        let limit = (before.row == self.last.row).then_some(self.last.emitted as usize);
        let mut emissions = Vec::new();
        if limit == Some(0) {
            return Ok(Remade { before, emissions });
        }
        let meta = P::meta();
        let mut next = before.distinct as usize;
        let mut expected = self.next_key(next)?;
        let mut counter = EmissionCounter::default();
        let mut failed = None;
        let mut visit = |b: crate::generated::OrderedBuild<'_, P::St>| -> Result<bool> {
            let action = meta.tlc_action_ids.get(b.slot as usize).copied().ok_or_else(|| eyre!("missing action"))?;
            let copies = match b.outcome {
                BuildOutcome::Kept | BuildOutcome::Pruned { .. } => b.copies,
                // only a successor whose VIEW raised ends a row as an occurrence of it
                BuildOutcome::Failed { .. } if limit == Some(emissions.len() + 1) => 1,
                BuildOutcome::Failed { .. } | BuildOutcome::Fork => {
                    ensure!(limit == Some(emissions.len()), "an expansion failed when made again");
                    return Ok(true);
                }
            };
            for copy in 0..copies {
                if limit == Some(emissions.len()) {
                    return Ok(true);
                }
                let occurrence = counter.next(action, b.slot, b.cursor, copy).ok_or_else(|| eyre!("actions out of order"))?;
                let went = match b.outcome {
                    BuildOutcome::Kept if expected.is_some_and(|key| key == self.index.key::<P>(b.state)) => {
                        next += 1;
                        expected = self.next_key(next)?;
                        Went::New
                    }
                    BuildOutcome::Kept => Went::Repeat,
                    BuildOutcome::Pruned { .. } => Went::Pruned,
                    BuildOutcome::Failed { .. } | BuildOutcome::Fork => Went::BeforeInsertion,
                };
                emissions.push((occurrence, *b.state, went));
            }
            Ok(limit == Some(emissions.len()))
        };
        let mut walk = || {
            P::ordered_builds(&state, &mut |b| match visit(b) {
                Ok(stop) => stop,
                Err(e) => {
                    failed = Some(e);
                    true
                }
            })
        };
        if meta.runtime.is_some() {
            let level = self.trail.level_of(before.row)?.0.level.get();
            crate::rt::at_level(level, || {
                crate::rt::expand_begin();
                walk()
            });
        } else {
            walk();
        }
        if let Some(e) = failed {
            return Err(e);
        }
        ensure!(limit.is_none_or(|n| n == emissions.len()), "a row expanded again differs from the search");
        Ok(Remade { before, emissions })
    }

    fn next_key(&self, id: usize) -> Result<Option<crate::generated::Fp128>> {
        (id < self.states.len()).then(|| Ok(self.index.key::<P>(&self.states.get(id)?))).transpose()
    }

    /// The discovery of each key a repeated successor in `rows` has
    fn repeats(&mut self, rows: &BTreeMap<u64, Rc<Remade<P::St>>>) -> Result<HashMap<crate::generated::Fp128, u64>> {
        let mut found = HashMap::new();
        let mut missing = std::collections::HashSet::new();
        for (_, state, _) in rows.values().flat_map(|row| &row.emissions).filter(|e| e.2 == Went::Repeat) {
            let key = self.index.key::<P>(state);
            if found.contains_key(&key) || missing.contains(&key) {
                continue;
            }
            match self.index.find::<P>(self.states, key)? {
                Some(id) => {
                    found.insert(key, id);
                }
                None => {
                    missing.insert(key);
                }
            }
        }
        // an index of keys alone does not say which discovery has one
        for (id, state) in self.states.range(0..self.states.len()).enumerate() {
            if missing.is_empty() {
                break;
            }
            let key = self.index.key::<P>(&state?);
            if missing.remove(&key) {
                found.insert(key, id as u64);
            }
        }
        Ok(found)
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use warpspec_abi::wire::claim::{
        Admission, BfsExit, ExitClaim, Expansion, History, Request, Search, SearchExit, Visit,
    };

    use crate::check_order::{Discoveries, original_search};
    use crate::generated::{self, Spec};
    use crate::{Storage, StorageTable};

    fn claim<P: Spec>(storage: &Storage, liveness: bool) -> ExitClaim {
        let request = Request {
            startup: warpspec_abi::wire::claim::StartupId::fresh(),
            execution: warpspec_abi::wire::claim::ExecutionId::fresh(),
            encoding: warpspec_abi::wire::claim::Encoding::Scalar,
            model: P::meta().name.to_owned().try_into().unwrap(),
            words: (P::words() as u64).try_into().unwrap(),
            deadlock: P::meta().check_deadlock,
            liveness,
            seen_states: false,
            search: Search::Bfs,
        };
        let mut seen = Discoveries::<P>::new(storage).unwrap();
        let exit = original_search::<P>(&mut seen, &request, storage).unwrap();
        ExitClaim::new(request, exit).unwrap_or_else(|e| panic!("{}: {e:?}", P::meta().name))
    }

    fn history(claim: &ExitClaim) -> &History {
        match claim.outcome() {
            SearchExit::Bfs(BfsExit::ExpansionFailure(e)) => &e.history,
            SearchExit::Bfs(BfsExit::TemporalNext(e)) => &e.history,
            SearchExit::Bfs(BfsExit::SafetyTemporal(e)) => &e.history,
            SearchExit::Bfs(BfsExit::Lasso(e)) => &e.history,
            other => panic!("{} has no history: {other:?}", claim.request().model.as_str()),
        }
    }

    /// The rows a stop makes again are the ones a search that kept every row lists, in every
    /// index, and both claims close with the same totals. The rows left out of the first
    fn same_rows<P: Spec>(liveness: bool) -> usize {
        let name = P::meta().name;
        let whole = claim::<P>(&Storage { graph: true, ..Default::default() }, liveness);
        let every = history(&whole);
        assert!(every.complete(), "{name}");
        let states: Vec<&[u64]> = every
            .roots
            .iter()
            .chain(every.rows.iter().flat_map(|row| row.emissions.iter().map(|e| &e.candidate)))
            .filter(|c| c.admission == Admission::New)
            .map(|c| c.state.as_slice())
            .collect();
        let rows: HashMap<u64, &Expansion> = every.rows.iter().map(|row| (row.parent, row)).collect();
        let dir = std::env::temp_dir().join(format!("warpspec-trail-{name}-{}", std::process::id()));
        let compact = StorageTable::Compact(16.try_into().unwrap());
        let mut left_out = 0;
        for (table, ram) in [
            (StorageTable::Automatic, None),
            (StorageTable::Exact, None),
            (StorageTable::Exact, Some(4096)),
            (StorageTable::Wide, None),
            (compact, Some(0)),
        ] {
            let spill = ram.map(|ram| (dir.clone(), ram));
            let at = format!("{name} {table:?} {ram:?}");
            let made = claim::<P>(&Storage { table, spill, ..Default::default() }, liveness);
            assert_eq!(made.unverified_totals(), whole.unverified_totals(), "{at}");
            let again = history(&made);
            assert_eq!(again.roots, every.roots, "{at}");
            assert_eq!(again.rows.last().unwrap().parent, every.rows.last().unwrap().parent, "{at}");
            let mut next = 0;
            for row in &again.rows {
                assert_eq!(matches!(row.visit, Visit::Resumed(_)), row.parent != next, "{at}: {row:?}");
                next = row.parent + 1;
                let mut listed = row.emissions.clone();
                for e in &mut listed {
                    if let Admission::Recalled { discovery, representative } = &e.candidate.admission {
                        assert_eq!(representative, states[*discovery as usize], "{at}");
                        e.candidate.admission = Admission::Seen { discovery: *discovery };
                    }
                }
                assert_eq!(listed, rows[&row.parent].emissions, "{at}: row {}", row.parent);
            }
            left_out = every.rows.len() - again.rows.len();
        }
        if dir.exists() {
            assert_eq!(dir.read_dir().unwrap().count(), 0, "{name}");
            std::fs::remove_dir(dir).unwrap();
        }
        left_out
    }

    #[test]
    fn a_stop_makes_the_rows_of_its_evidence_again() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // each path leaves out rows of the levels it crosses
        assert!(same_rows::<generated::trace_diehard::Params>(false) > 0);
        assert!(same_rows::<generated::trace_mcdieharder::Params>(false) > 0);
        assert!(same_rows::<generated::trace_hanoi::Params>(false) > 0);
        same_rows::<generated::trace_deadlock::Params>(false);
        same_rows::<generated::trace_twoinv::Params>(false);
    }

    #[test]
    fn a_temporal_failure_makes_the_rows_of_its_behavior_again() {
        let _runtime = crate::rt::test_support::runtime_alone();
        same_rows::<generated::live_unfair::Params>(true);
        same_rows::<generated::live_strong_only::Params>(true);
    }
}
