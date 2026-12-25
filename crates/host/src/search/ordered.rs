//! The search's one ordered loop. Every state it expands passes here in TLC's order: rows the
//! workers settled together as one step, and each other row through [`ordered_row`]

use std::collections::VecDeque;
use std::ops::Range;

use color_eyre::eyre::{Result, ensure, eyre};
use warpspec_abi::check_order::CheckMode;
use warpspec_abi::search_counts::{BfsFrontier, ExpansionDelta, InitPrefix, VisitEnd, WorkerStop};
use warpspec_abi::wire::claim::{
    self, Admission, BfsExit, Checkpoint, ContinueExit, DfidExit, EngineStop, Expansion, ExpansionExit, ExpansionFault,
    FatalEvent, FiniteTemporalExit, FinishedCounts, History, LassoExit, Progress, Request, SearchExit, Stop, StoppedStep,
    SuccessorCheck, TemporalNextExit, TemporalStatus, Visit,
};
use warpspec_abi::check_order::Fate;

use super::Discoveries;
use super::evidence::{damaged, finite_path, full, lasso_claim, later_successors, raised_step, refused, search_evidence, stopped};
use super::pool::Pool;
use super::route::{Quiet, Route};
use super::row::{RowStop, Rows, Visitor, kept_candidate, liveness_step, named_check, ordered_row};
use super::span::{self, Checks, End, Sizes, Spans};
use super::visited::Visited;
use crate::check_order::trail::{Last, Trail};
use crate::checkpoint::Loaded;
use crate::dfid::Iterations;
use crate::generated::{BuildOutcome, OrderedBuild, OrderedWalk, Spec, claim_refusal as refusal};
use crate::liveness::claim::{Generated, Next, Recorder};
use crate::{Storage, Totals};

/// Rows expanded one at a time between two progress counts
const PROGRESS_ROWS: usize = 256;

/// The counts of a breadth-first search as it goes
struct Cursor {
    level: BfsFrontier,
    /// Rows of the level expanded, and what they added
    dequeued: u64,
    change: ExpansionDelta,
    totals: WorkerStop,
}

impl Cursor {
    /// None where Init left nothing to expand
    fn begin(init: InitPrefix, totals: WorkerStop) -> Option<Self> {
        let level = BfsFrontier {
            initial: init.emitted,
            generated: init.emitted,
            distinct: init.inserted,
            width: init.inserted.try_into().ok()?,
            level: std::num::NonZeroU64::MIN,
        };
        Some(Self { level, dequeued: 0, change: ExpansionDelta::default(), totals })
    }

    /// The state the level ends before
    fn end(&self) -> usize {
        self.level.distinct as usize
    }

    /// The counts once `rows` more rows added `delta`
    fn after(&self, rows: u64, delta: ExpansionDelta) -> Option<(ExpansionDelta, WorkerStop)> {
        let change = ExpansionDelta {
            generated: self.change.generated.checked_add(delta.generated)?,
            inserted: self.change.inserted.checked_add(delta.inserted)?,
            enqueued: self.change.enqueued.checked_add(delta.enqueued)?,
        };
        Some((change, self.level.at_stop(self.dequeued.checked_add(rows)?, change)?))
    }

    /// Credits `rows` rows that generated `generated` successors and discovered `inserted`
    fn settle(&mut self, rows: u64, generated: u64, inserted: u64) -> Result<()> {
        if rows == 0 {
            return Ok(());
        }
        (self.change, self.totals) = ExpansionDelta::from_visit(generated, 0, inserted, VisitEnd::Settled)
            .and_then(|delta| self.after(rows, delta))
            .ok_or_else(|| eyre!("invalid expansion counts"))?;
        self.dequeued += rows;
        Ok(())
    }

    /// Starts the next level once this one is expanded
    fn next_level(&mut self) -> Result<()> {
        ensure!(self.dequeued == self.level.width.get(), "a level ended early");
        self.level = BfsFrontier {
            initial: self.totals.initial,
            generated: self.totals.generated,
            distinct: self.totals.distinct,
            width: self.totals.queue.try_into()?,
            level: self.totals.diameter.try_into()?,
        };
        (self.dequeued, self.change) = (0, ExpansionDelta::default());
        Ok(())
    }
}

/// Rows built before the ordered walk reaches them. Admission and checks still take their
/// builds in TLC's order
struct Ahead<St> {
    ready: VecDeque<Built<St>>,
}

struct Built<St> {
    builds: Vec<(u32, u32, BuildOutcome, St, Vec<u64>)>,
    end: OrderedWalk,
}

impl<St: Copy + Send + Sync> Ahead<St> {
    /// Only a `Quiet` model's rows may be built before they are reached
    fn new(_: Quiet) -> Self {
        Self { ready: VecDeque::new() }
    }

    /// Builds the next of `remaining`, states of the level being expanded, unless built ones
    /// are left
    fn prepare<P: Spec<St = St>>(&mut self, pool: &mut Pool<'_>, seen: &Discoveries<P>, remaining: Range<usize>) -> Result<()> {
        const EACH: usize = 32;
        let workers = pool.workers().get();
        if workers == 1 || remaining.len() < 2 || !self.ready.is_empty() {
            return Ok(());
        }
        let end = remaining.end.min(remaining.start.saturating_add(workers * EACH));
        let states = seen.states.range(remaining.start..end).collect::<Result<Vec<_>>>()?;
        self.ready = pool
            .map(workers, states.len(), &|_, i| {
                let mut builds = Vec::new();
                let end = P::ordered_builds(&states[i], &mut |b| {
                    builds.push((b.slot, b.copies, b.outcome, *b.state, b.cursor.to_vec()));
                    false
                });
                Built { builds, end }
            })
            .into();
        Ok(())
    }

    fn walk<P: Spec<St = St>>(&mut self, state: &St, visit: Visitor<'_, St>) -> OrderedWalk {
        let Some(row) = self.ready.pop_front() else {
            return P::ordered_builds(state, visit);
        };
        let mut visited = 0u32;
        for (slot, copies, outcome, state, cursor) in row.builds {
            visited = visited.saturating_add(copies);
            if visit(OrderedBuild { slot, copies, outcome, state: &state, cursor: &cursor }) {
                // a walk that builds as it goes stops here, before any later malformed build
                return OrderedWalk::Walked(visited);
            }
        }
        match row.end {
            OrderedWalk::Walked(n) if n != visited || n == u32::MAX => OrderedWalk::Malformed,
            end => end,
        }
    }
}

/// A search past Init
pub(super) struct Search<'a, P: Spec> {
    pub(super) seen: &'a mut Discoveries<P>,
    pub(super) table: &'a mut Visited,
    pub(super) request: &'a Request,
    pub(super) storage: &'a Storage,
    pub(super) rows: Rows,
    pub(super) live: Option<Recorder<P>>,
    pub(super) history: History,
    pub(super) prefix: InitPrefix,
}

impl<P: Spec> Search<'_, P> {
    pub(super) fn run(mut self, pool: &mut Pool<'_>, route: Route, resume: Option<Loaded>, sizes: Option<Sizes>) -> Result<SearchExit> {
        let meta = P::meta();
        let prefix = self.prefix;
        let mut dfid = match self.request.search {
            claim::Search::Dfid { bound, .. } => Some(Iterations::begin(bound, self.seen.states.len(), prefix.emitted)?),
            claim::Search::Bfs | claim::Search::Continue | claim::Search::Simulate(_) | claim::Search::Generate(_) => None,
        };
        let closed = prefix.close().ok_or_else(|| eyre!("invalid Init counts"))?;
        let mut cursor = Cursor::begin(prefix, closed);
        self.table.start_level(self.seen.states.len());
        if let Some(saved) = resume {
            let cursor = cursor.as_mut().ok_or_else(|| eyre!("a checkpoint of no states"))?;
            if let Some(exit) = self.recover(&saved, cursor)? {
                return Ok(exit);
            }
        }
        let checks = Checks { deadlock: self.request.deadlock, actions: !self.rows.properties.action.is_empty(), plain: !meta.view && !meta.symmetry };
        let (mut spans, mut ahead) = match route {
            Route::Parallel(quiet) => (Some(Spans::<P>::new(pool.workers().get(), self.table, sizes, quiet)?), None),
            Route::Ordered { ahead, .. } => (None, ahead.map(Ahead::new)),
        };
        // counts to make rows again from, where the claim does not list every row
        let mut trail = (!route.lists_rows()).then(Trail::default);
        let mut last = Last { row: 0, emitted: 0 };
        let mut expanded = self.history.rows.len();
        let mut boundary = true;
        loop {
            let (mut index, visit) = if let Some(iterations) = &mut dfid {
                let Some(next) = iterations.next() else { break };
                self.table.start_level(iterations.level_start());
                next
            } else if expanded < self.seen.states.len() {
                (expanded, Visit::Dequeue)
            } else {
                break;
            };
            let cursor = cursor.as_mut().ok_or_else(|| eyre!("a state past an empty Init"))?;
            if dfid.is_none() && index == cursor.end() {
                boundary = true;
                cursor.next_level()?;
                self.table.start_level(cursor.end());
            }
            if boundary {
                self.seen.states.start_level();
                self.seen.tally.widest = self.seen.tally.widest.max(cursor.level.width.get());
                if let Some(trail) = &mut trail {
                    trail.level(cursor.level);
                }
                if let Some(exit) = self.save(cursor, index)? {
                    return Ok(exit);
                }
            }
            // a report shows each level as it starts, and a wide one as it goes on
            if boundary || spans.is_some() || expanded.is_multiple_of(PROGRESS_ROWS) {
                crate::progress::publish(match &dfid {
                    Some(iterations) => iterations.progress(),
                    None => crate::progress::Snapshot::Bfs {
                        depth: cursor.level.level.get(),
                        generated: cursor.totals.generated,
                        distinct: cursor.totals.distinct,
                        queue: cursor.totals.queue,
                        init: Some(prefix.inserted),
                        init_generated: Some(prefix.emitted),
                    },
                });
            }
            boundary = false;

            // the first row shows whether the model reports its builds in order, which a stop
            // would need
            let mut stepped = None;
            if expanded > 0
                && let (Some(spans), Some(trail)) = (&mut spans, &mut trail)
            {
                let before = cursor.totals;
                let fanout = (before.generated - prefix.emitted) / expanded as u64 + 1;
                let on = span::Progress {
                    states: &mut self.seen.states,
                    visited: self.table,
                    live: self.live.as_mut().map(|recorder| (recorder, prefix.inserted)),
                };
                let settled = spans.settle(pool, on, index..cursor.end(), fanout as usize, checks, &mut |row, counts| {
                    trail.expanding(row, before.generated + counts.generated, before.distinct + counts.inserted);
                });
                let settled = match settled {
                    Ok(settled) => settled,
                    Err(stop) => return full(stop),
                };
                cursor.settle(settled.rows as u64, settled.counts.generated, settled.counts.inserted)?;
                self.seen.tally.keep(settled.counts.kept)?;
                (expanded, index) = (expanded + settled.rows, index + settled.rows);
                if settled.rows > 0 {
                    last = Last { row: index as u64 - 1, emitted: settled.last };
                }
                match settled.end {
                    End::Clean => continue,
                    End::Suspect => {}
                    End::Stepped(step) => stepped = Some(step),
                }
            }

            let level = match visit {
                Visit::Iteration { depth, .. } => depth.get(),
                Visit::Dequeue | Visit::Resumed(_) => cursor.level.level.get(),
            };
            if meta.runtime.is_some() {
                crate::rt::set_level(level);
                crate::rt::expand_begin();
            }
            let state = self.seen.states.get(index)?;
            if let Some(trail) = &mut trail {
                trail.expanding(index as u64, cursor.totals.generated, cursor.totals.distinct);
            }
            if let Some(ahead) = &mut ahead {
                ahead.prepare(pool, self.seen, index..cursor.end())?;
            }
            let row = ordered_row(&mut self.rows, self.seen, self.table, index, &state, visit, |visitor| match &mut ahead {
                Some(ahead) => ahead.walk::<P>(&state, visitor),
                None => P::ordered_builds(&state, visitor),
            });
            let emitted = row.log.emitted;
            self.seen.tally.keep(row.log.kept)?;
            last = Last { row: index as u64, emitted };
            expanded += 1;
            if let Some(emissions) = row.log.listed {
                self.history.rows.push(Expansion { parent: index as u64, visit: row.visit, emissions });
            }
            let initial = (index as u64) < prefix.inserted;
            let settled = ExpansionDelta::from_visit(emitted, 0, row.inserted, VisitEnd::Settled);
            if let Some(stop) = row.stop {
                let stop = match stop {
                    RowStop::Storage(stop) => return full(stop),
                    stop => stop,
                };
                ensure!(stepped.is_none(), "checker error: a row the workers passed failed in order");
                let step = |recorder: &mut Recorder<P>| liveness_step(recorder, &row.found, index, &state, initial, &row.kept);
                let progress = |end| {
                    let delta = ExpansionDelta::from_visit(emitted, 0, row.inserted, end).filter(|_| dfid.is_none());
                    delta.and_then(|delta| cursor.after(1, delta)).map(|(_, totals)| totals)
                };
                return match stop {
                    RowStop::Storage(_) => unreachable!("handled above"),
                    RowStop::Fault(failure) => self.fail(failure, trail.as_ref(), last, &state, step),
                    // a new state is not queued before its invariants pass
                    RowStop::Unchecked => Ok(refusal(
                        "missing successor invariant evidence",
                        progress(VisitEnd::Inserted).map_or(Progress::Unavailable, Progress::WorkerStop),
                    )),
                    RowStop::Encoding { site, origin } => {
                        self.seen.encoding = Some(origin);
                        Ok(SearchExit::Stopped(EngineStop {
                            reason: Stop::Encoding { site },
                            progress: progress(VisitEnd::Settled)
                                .filter(|counts| counts.reachable())
                                .map_or(Progress::Unavailable, Progress::WorkerStop),
                        }))
                    }
                    RowStop::Damaged(why) => Ok(damaged(why)),
                    RowStop::Refusal(why) => Ok(refusal(why, Progress::Unavailable)),
                };
            }
            if let Some(recorder) = &mut self.live {
                let step = stepped.unwrap_or_else(|| liveness_step(recorder, &row.found, index, &state, initial, &row.kept));
                match step {
                    Ok(Next::Passed) => {}
                    Ok(Next::Atom(raised)) => {
                        let history = search_evidence(self.seen, self.table, trail.as_ref(), last, self.history, [])?;
                        let raised = match raised_step::<P>(&history, index, &state, &raised) {
                            Ok(raised) => raised,
                            Err(stop) => return stopped(self.seen, stop, Progress::Unavailable),
                        };
                        self.seen.liveness = Some(recorder.stats());
                        return Ok(SearchExit::Bfs(BfsExit::TemporalNext(TemporalNextExit { history, raised })));
                    }
                    Ok(Next::Safety { check, path }) => {
                        let status = if expanded < self.seen.states.len() { TemporalStatus::Partial } else { TemporalStatus::Complete };
                        return self.finite(check, &path, status, trail.as_ref(), last);
                    }
                    Err(e) => return refused(e),
                }
            }
            if let Some(iterations) = &mut dfid {
                iterations.expanded(index, self.history.rows.last().ok_or_else(|| eyre!("a depth-first row went unlisted"))?)?;
                continue;
            }
            let delta = settled.ok_or_else(|| eyre!("invalid expansion counts"))?;
            cursor.settle(1, delta.generated, delta.inserted)?;
        }
        let totals = cursor.map_or(closed, |cursor| cursor.totals);
        if let Some(recorder) = self.live.take() {
            let generated = Generated { all: totals.generated, kept: self.seen.tally.kept };
            let threads = self.storage.workers.map_or(1, std::num::NonZeroUsize::get);
            let (cycle, stats) = match recorder.finish(threads, generated) {
                Ok(finished) => finished,
                Err(e) => return refused(e),
            };
            self.seen.liveness = Some(stats);
            if let Some(cycle) = cycle {
                let sources = cycle.nodes.iter().map(|&(id, _)| u64::from(id));
                let history = search_evidence(self.seen, self.table, trail.as_ref(), last, self.history, sources)?;
                let states = cycle.nodes.iter().map(|&(id, _)| self.seen.states.words(id as usize)).collect::<Result<Vec<_>>>()?;
                let lasso = lasso_claim(&history, meta.live.checks[cycle.check].0, &cycle, &states)
                    .ok_or_else(|| eyre!("a temporal counterexample leaves the search"))?;
                return Ok(SearchExit::Bfs(BfsExit::Lasso(LassoExit { history, lasso, status: TemporalStatus::Complete })));
            }
        }
        Ok(if let Some(iterations) = dfid {
            SearchExit::Dfid(iterations.finish())
        } else if self.rows.mode == CheckMode::Continue {
            SearchExit::Continue(ContinueExit::Finished {
                violations: self.rows.events,
                counts: FinishedCounts::Recorded(self.history),
            })
        } else {
            SearchExit::Bfs(if self.storage.graph {
                BfsExit::Recorded(self.history)
            } else {
                BfsExit::Finished { totals, roots: prefix.inserted }
            })
        })
    }

    /// The exit of a search that `failure` stopped on `state`, the last row. `step` makes TLC's
    /// liveness step on it
    fn fail(
        mut self,
        mut failure: ExpansionFault,
        trail: Option<&Trail>,
        last: Last,
        state: &P::St,
        step: impl FnOnce(&mut Recorder<P>) -> Result<Next<P::St>>,
    ) -> Result<SearchExit> {
        if let ExpansionFault::Check(SuccessorCheck::Unclassified { fate: Fate::Kept, later, .. }) = &mut failure {
            *later = later_successors(&self.seen.states, self.table, state, last.emitted)?;
        }
        let depth_first = self.rows.mode == CheckMode::Dfid;
        if depth_first
            && let ExpansionFault::Next { occurrence, .. } = &failure
            && let Some(row) = self.history.rows.last()
            && row.emissions.last().is_some_and(|e| e.occurrence.action == occurrence.action)
        {
            return Ok(refusal("missing depth-first action replay evidence", Progress::Unavailable));
        }
        let history = search_evidence(self.seen, self.table, trail, last, self.history, [])?;
        let step = match &mut self.live {
            None => None,
            Some(recorder) => {
                let next = match step(recorder) {
                    Ok(next) => next,
                    Err(e) => return refused(e),
                };
                self.seen.liveness = Some(recorder.stats());
                Some(match next {
                    Next::Passed => StoppedStep::Passed,
                    Next::Atom(raised) => match raised_step::<P>(&history, last.row as usize, state, &raised) {
                        Ok(raised) => StoppedStep::Raised(raised),
                        Err(stop) => return stopped(self.seen, stop, Progress::Unavailable),
                    },
                    Next::Safety { .. } => {
                        return Ok(refusal(
                            "a safety-temporal violation the liveness step met after the search stopped, which TLC reports as a second error",
                            Progress::Unavailable,
                        ));
                    }
                })
            }
        };
        let exit = ExpansionExit { history, failure, step };
        Ok(match self.rows.mode {
            CheckMode::Dfid => SearchExit::Dfid(DfidExit::ExpansionFailure(exit)),
            CheckMode::Continue => SearchExit::Continue(ContinueExit::Interrupted {
                earlier: self.rows.events,
                terminal: Box::new(FatalEvent::Expansion(exit)),
            }),
            CheckMode::Bfs | CheckMode::Simulate | CheckMode::Generate | CheckMode::Conform => SearchExit::Bfs(BfsExit::ExpansionFailure(exit)),
        })
    }

    /// The exit of a search that met a finite counterexample `path` to temporal check `check`
    fn finite(self, check: usize, path: &[u32], status: TemporalStatus, trail: Option<&Trail>, last: Last) -> Result<SearchExit> {
        let property = named_check(check, P::meta().live.checks[check].0).ok_or_else(|| eyre!("missing temporal property"))?;
        // the last state of a path has no step from it
        let sources = path[..path.len().saturating_sub(1)].iter().map(|&id| u64::from(id));
        let history = search_evidence(self.seen, self.table, trail, last, self.history, sources)?;
        let states = path.iter().map(|&id| self.seen.states.words(id as usize)).collect::<Result<Vec<_>>>()?;
        let path = finite_path(&history, path, &states).ok_or_else(|| eyre!("a finite temporal counterexample leaves the search"))?;
        self.seen.liveness = self.live.as_ref().map(Recorder::stats);
        Ok(SearchExit::Bfs(BfsExit::SafetyTemporal(FiniteTemporalExit { history, property, path, status })))
    }

    /// Saves a checkpoint where one is due as the level of state `index` starts. The exit of a
    /// search that pauses there
    fn save(&mut self, cursor: &Cursor, index: usize) -> Result<Option<SearchExit>> {
        let Discoveries { checkpoint: Some(ck), states, tally, .. } = &mut *self.seen else { return Ok(None) };
        let current = index..cursor.end();
        let counts = Totals {
            init: self.prefix.inserted,
            gen_all: cursor.totals.generated,
            gen_in: tally.kept,
            distinct: cursor.totals.distinct,
            depth: cursor.level.level.get(),
            widest: tally.widest,
        };
        let paused = ck.boundary(&counts, |stage| {
            stage.history(&self.history)?;
            stage.frontier(P::W, |out| {
                for state in states.range(current) {
                    out.put(state?.as_ref())?;
                }
                Ok(())
            })
        })?;
        if !paused {
            return Ok(None);
        }
        Ok(Some(SearchExit::Bfs(BfsExit::Paused(Checkpoint { sequence: ck.sequence()?, frontier: cursor.level }))))
    }

    /// Goes on from a saved search, making its admissions again. An exit where the store has no
    /// room for them
    fn recover(&mut self, saved: &Loaded, cursor: &mut Cursor) -> Result<Option<SearchExit>> {
        let meta = P::meta();
        let mut level_start = 0;
        let prior = saved.history()?;
        ensure!(prior.roots == self.history.roots, "checkpoint Init differs");
        for row in prior.rows {
            let index = self.history.rows.len();
            ensure!(
                row.parent == index as u64 && index < cursor.end() && row.visit == Visit::Dequeue,
                "invalid checkpoint parent"
            );
            let before = self.seen.states.len();
            self.table.start_row(before);
            for e in &row.emissions {
                let candidate = &e.candidate;
                ensure!(candidate.state.len() == P::words(), "invalid checkpoint state width");
                let mut words = candidate.state.clone();
                words.resize(P::W, 0);
                let state = P::load(&words);
                for i in 0..meta.var_names.len() {
                    P::decode_var(&state, i)?;
                }
                if candidate.admission != Admission::Pruned {
                    self.seen.tally.keep(1)?;
                    let restored = match self.seen.admit(self.table, self.rows.mode, state) {
                        Ok(admitted) => kept_candidate::<P>(&state, admitted)?,
                        Err(stop) => return full(stop).map(Some),
                    };
                    ensure!(restored == *candidate, "inconsistent checkpoint discovery");
                }
            }
            cursor.settle(1, row.emissions.len() as u64, (self.seen.states.len() - before) as u64)?;
            self.history.rows.push(row);
            if self.history.rows.len() == cursor.end() {
                ensure!(cursor.totals.queue > 0, "a checkpoint of a finished search");
                level_start = cursor.end();
                cursor.next_level()?;
                self.table.start_level(cursor.end());
                self.seen.tally.widest = self.seen.tally.widest.max(cursor.totals.queue);
            }
        }
        let (totals, expanded) = (cursor.totals, self.history.rows.len());
        ensure!(
            saved.tot.depth == cursor.level.level.get()
                && saved.tot.init == self.prefix.inserted
                && saved.tot.distinct == totals.distinct
                && saved.tot.gen_all == totals.generated
                && saved.states == totals.queue
                && totals.queue > 0
                && expanded == level_start
                && saved.tot.widest == self.seen.tally.widest
                && saved.tot.gen_in == self.seen.tally.kept
                && totals.diameter == saved.tot.depth,
            "checkpoint counters differ from the search history"
        );
        let mut pending = self.seen.states.range(expanded..self.seen.states.len());
        saved.read_frontier(P::W, |words| {
            for state in words.chunks_exact(P::W) {
                ensure!(
                    pending.next().transpose()?.as_ref().map(AsRef::as_ref) == Some(state),
                    "checkpoint frontier differs from its history"
                );
            }
            Ok(())
        })?;
        ensure!(pending.next().is_none(), "incomplete checkpoint frontier");
        Ok(None)
    }
}

#[cfg(test)]
mod tests {
    use std::num::NonZeroUsize;

    use super::*;
    use crate::search::test_support::{Models, family::Params};
    use crate::generated::Registry;

    #[test]
    fn rows_built_ahead_keep_the_family_cursor_of_each_build() {
        assert_eq!(Models::NAMES, &["family", "pruned"]);
        let storage = Storage::default();
        let quiet = Quiet::of::<Params>().expect("a model with no runtime");
        let state = Params::init()[0];
        let mut seen = Discoveries::<Params>::new(&storage).unwrap();
        seen.states.push(&state).unwrap();
        seen.states.push(&state).unwrap();
        let mut expected = Vec::new();
        let end = Params::ordered_builds(&state, &mut |b| {
            expected.push((b.slot, b.cursor.to_vec(), b.copies));
            false
        });
        assert!(matches!(end, OrderedWalk::Walked(n) if n > 0));
        assert_eq!(&expected[..2], &[(0, vec![0], 1), (0, vec![1], 1)]);
        std::thread::scope(|scope| {
            let mut pool = Pool::start(scope, NonZeroUsize::new(2).unwrap());
            let mut ahead = Ahead::new(quiet);
            ahead.prepare::<Params>(&mut pool, &seen, 0..2).unwrap();
            assert_eq!(ahead.ready.len(), 2);
            for _ in 0..2 {
                let mut actual = Vec::new();
                let walked = ahead.walk::<Params>(&state, &mut |b| {
                    actual.push((b.slot, b.cursor.to_vec(), b.copies));
                    false
                });
                assert_eq!((walked, &actual), (end, &expected));
            }
            ahead.prepare::<Params>(&mut pool, &seen, 0..2).unwrap();
            for row in &mut ahead.ready {
                row.end = OrderedWalk::Malformed;
            }
            assert_eq!(ahead.walk::<Params>(&state, &mut |_| true), OrderedWalk::Walked(1));
            assert_eq!(ahead.walk::<Params>(&state, &mut |_| false), OrderedWalk::Malformed);
        });
    }

    /// Row 0 produces [1, 2]; row 1 has no successors; row 2 produces 300 distinct states (past a
    /// 16-bucket compact set) and raises a tableau state atom on state 100 so `Spans::record`
    /// stops with `End::Stepped` before `Commit` inserts row 2's successors
    struct SteppedOverflow;

    impl Spec for SteppedOverflow {
        const W: usize = 1;
        type St = [u64; 1];
        type Fp = u64;

        fn meta() -> &'static crate::generated::SpecMeta {
            use crate::generated::{InitReplay, LiveMeta, ModelCode, SpecMeta};
            static META: SpecMeta = SpecMeta {
                name: "stepped_overflow",
                code: ModelCode::Generated(b"stepped_overflow"),
                check_deadlock: false,
                symmetry: false,
                init_generated: 1,
                init_error: None,
                view: false,
                invariant_names: &[],
                inv_one_code: true,
                var_names: &["x"],
                slot_names: &["Step"],
                tlc_action_ids: &[0],
                init_pruned: &[],
                init_replay: InitReplay::Indexed(&[]),
                pruned_checks: false,
                dense_key_bits: 0,
                live: LiveMeta {
                    on: true,
                    state_atoms: 1,
                    step_atoms: 0,
                    atom_names: &["A"],
                    fair: &[],
                    init: &[],
                    action: &[],
                    checks: &[("Live", &[(true, &[1], &[0])], &[])],
                    tableau: None,
                    solutions: &[(&[], &[], 1, &[&[1]])],
                    safety_sinks: &[],
                },
                intern: None,
                runtime: None,
                labels_each_copy: true,
            };
            &META
        }

        fn init() -> &'static [Self::St] {
            static INIT: [[u64; 1]; 1] = [[0]];
            &INIT
        }

        fn load(w: &[u64]) -> Self::St {
            [w[0]]
        }

        fn successors<K: crate::generated::GenSink<Self::St>>(s: &Self::St, _: bool, sink: &mut K) -> u32 {
            match s[0] {
                0 => {
                    for x in [1u64, 2] {
                        sink.generated();
                        sink.emit(&[x]);
                    }
                    2
                }
                2 => {
                    for x in 100..400u64 {
                        sink.generated();
                        sink.emit(&[x]);
                    }
                    300
                }
                _ => 0,
            }
        }

        fn invariants_hold(_: &Self::St) -> u32 {
            0
        }

        fn fingerprint(s: &Self::St) -> u64 {
            (s[0] + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15)
        }

        fn fingerprint_hi(s: &Self::St) -> u64 {
            Self::fingerprint(s).rotate_left(17)
        }

        fn fp(s: &Self::St) -> u64 {
            Self::fingerprint(s)
        }

        fn narrow<V: crate::generated::Narrow<Self>>(v: V) -> Option<V::Out> {
            Some(v.run())
        }

        fn slot_of(fp: u64, cap: u64) -> u64 {
            fp % cap
        }

        fn live_state(s: &Self::St, _: bool, _: &mut [u64]) -> u32 {
            u32::from(s[0] == 100)
        }

        fn live_step(_: &Self::St, _: &Self::St, _: bool, _: &mut [u64]) -> u32 {
            0
        }

        fn live_tableau(_: &Self::St, _: &mut [u64]) -> u32 {
            0
        }

        fn live_init(_: &Self::St, _: &mut [u64]) -> Option<u32> {
            None
        }

        fn step_fault(_: &Self::St, _: &Self::St) -> u32 {
            0
        }

        fn atom_fault(_: &Self::St, _: &Self::St, _: u32) -> u32 {
            warpspec_abi::FAULT_EVAL
        }

        fn decode_var(s: &Self::St, _: usize) -> Result<crate::trace::Val> {
            Ok(crate::trace::Val::Int(s[0] as i64))
        }

        fn fmt_var(s: &Self::St, _: usize, out: &mut String) -> Result<()> {
            out.push_str(&s[0].to_string());
            Ok(())
        }

        fn traced_successors(_: &Self::St, _: &mut dyn FnMut(u32, &Self::St)) {}

        fn ordered_builds(s: &Self::St, visit: &mut dyn FnMut(OrderedBuild<'_, Self::St>) -> bool) -> OrderedWalk {
            let mut count = 0u32;
            let mut emit = |x: u64| {
                let cursor = [u64::from(count)];
                let state = [x];
                count += 1;
                visit(OrderedBuild { slot: 0, copies: 1, cursor: &cursor, outcome: BuildOutcome::Kept, state: &state })
            };
            match s[0] {
                0 => {
                    for x in [1u64, 2] {
                        if emit(x) {
                            break;
                        }
                    }
                }
                2 => {
                    for x in 100..400u64 {
                        if emit(x) {
                            break;
                        }
                    }
                }
                _ => {}
            }
            OrderedWalk::Walked(count)
        }

        fn traced_pruned(_: &Self::St, _: &mut dyn FnMut(u32, u32, &[u64])) {}

        fn decode_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }

        fn decode_init_pruned_var(_: usize, _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }

        fn fmt_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize, _: &mut String) -> Result<()> {
            unreachable!()
        }

        fn fmt_init_pruned_var(_: usize, _: usize, _: &mut String) -> Result<()> {
            unreachable!()
        }

        fn overflow_action(_: &Self::St, _: crate::trace::PrunedChecks) -> Option<crate::generated::OverflowAction> {
            None
        }

        fn decode_overflow_var(_: &Self::St, _: crate::trace::PrunedChecks, _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }
    }

    #[test]
    fn storage_stop_on_stepped_liveness_row_returns_capacity_not_internal_error() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let storage = Storage {
            table: crate::storage::Table::Compact(crate::storage::BucketCount::try_from(16).unwrap()),
            workers: NonZeroUsize::new(2),
            ..Default::default()
        };
        let request = Request {
            startup: claim::StartupId::fresh(),
            execution: claim::ExecutionId::fresh(),
            encoding: claim::Encoding::Scalar,
            model: "stepped_overflow".to_owned().try_into().unwrap(),
            words: 1.try_into().unwrap(),
            deadlock: false,
            liveness: true,
            seen_states: false,
            search: claim::Search::Bfs,
        };
        let sizes = Sizes { claims: 1 << 10, successors: 1 << 10, small: 0 };
        let mut seen = Discoveries::<SteppedOverflow>::new(&storage).unwrap();
        let exit = crate::search::run_sized(
            &mut seen,
            &request,
            &storage,
            crate::search::Properties::Checked,
            crate::search::InitEvidence::Strict,
            Some(sizes),
        )
        .unwrap();
        assert!(
            matches!(
                exit,
                SearchExit::Stopped(EngineStop {
                    reason: Stop::Capacity { limit: warpspec_abi::CapacityKind::CompactSetFull },
                    ..
                })
            ),
            "expected CompactSetFull on Stepped liveness row, got {exit:?}"
        );
    }
}
