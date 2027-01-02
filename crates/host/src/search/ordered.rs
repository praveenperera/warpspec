//! The search's one ordered loop. Every state it expands passes here in TLC's order: rows the
//! workers settled together as one step, and each other row through [`ordered_row`]

use std::collections::VecDeque;
use std::ops::{ControlFlow, Range};

use color_eyre::eyre::{Result, ensure, eyre};
use warpspec_abi::check_order::{CheckMode, Fate};
use warpspec_abi::search_counts::{BfsFrontier, ExpansionDelta, InitPrefix, VisitEnd, WorkerStop};
use warpspec_abi::wire::CheckpointTotals;
use warpspec_abi::wire::claim::{
    self, BfsExit, Checkpoint, ContinueExit, DfidExit, EngineStop, Expansion, ExpansionExit,
    ExpansionFault, ExpansionStop, FatalEvent, FiniteTemporalExit, FiniteTemporalStop, FinishedCounts, History,
    LassoExit, LassoStop, OrbitsRaised, Passed, Progress, Request, SearchExit, Stop, StopPath, StoppedStep, SuccessorCheck,
    TemporalNextExit, TemporalNextStop, TemporalStatus, Visit,
};

use super::bitmap;
use super::evidence::{
<<<<<<< HEAD
    damaged, emissions_all_visited, finite_path, finite_path_from_lineage, followed_lasso, full, lasso_claim, lasso_from_lineage,
    later_successors, raised_step, raised_step_on, refused, root_of, stop_path, stopped,
||||||| 3e86a7b80
    damaged, emissions_all_visited, finite_path, finite_path_from_lineage, full, lasso_claim, lasso_from_lineage,
    later_successors, raised_step, raised_step_on, refused, stop_path, stopped,
=======
    damaged, emissions_all_visited, finite_path, finite_path_from_lineage, full, lasso_claim, lasso_from_lineage,
    later_successors, listed_inputs, raised_step, raised_step_on, refused, stem_to, stop_path, stopped,
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
};
use super::frontier::Discovered;
<<<<<<< HEAD
use super::lineage::{self, Lineage};
use super::orbits::finite::{Finite, LastStep, ends_badly, finite};
use super::orbits::{self, Before, OrbitSteps};
||||||| 3e86a7b80
use super::lineage::{self, Lineage};
=======
use super::lineage::Lineage;
use super::pace::Pace;
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
use super::pool::Pool;
<<<<<<< HEAD
use super::route::{Quiet, Route};
use super::row::{RowLog, RowStop, Rows, Visitor, liveness_step, named_check, ordered_row, raised_atom};
||||||| 3e86a7b80
use super::route::{Quiet, Route};
use super::row::{RowStop, Rows, Visitor, liveness_step, named_check, ordered_row};
=======
use super::revisit::{Revisited, Revisits};
use super::route::Route;
use super::row::{RowStop, Rows, Visitor, liveness_step, named_check, ordered_row};
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
use super::span::{self, Checks, End, Sizes, Spans};
use super::unreduced;
use super::visited::{Numbering, Visited};
use super::{Discoveries, Tally};
use crate::check_order::AtomRaised;
use crate::checkpoint::{Boundary, Loaded};
use crate::dfid::Iterations;
use crate::generated::{
    BuildOutcome, Fp128, OrderedBuild, OrderedWalk, Spec, claim_refusal as refusal,
};
use crate::liveness::claim::{Generated, Next, Recorder};
use crate::rt::Readings;
use crate::ResolvedStorage;

/// Rows expanded one at a time between two progress counts
const PROGRESS_ROWS: usize = 256;

/// Estimated non-init successors per expanded row, using cumulative totals so checkpoint resumes
/// divide cumulative successors by cumulative expanded rows and fresh row-0 starts default to 4
fn estimated_fanout(generated: u64, init_emitted: u64, expanded: usize) -> usize {
    if expanded > 0 {
        (generated.saturating_sub(init_emitted) / expanded as u64 + 1) as usize
    } else {
        4
    }
}

fn settled_progress(counts: Option<WorkerStop>) -> Progress {
    counts.filter(|counts| counts.reachable()).map_or(Progress::Unavailable, Progress::WorkerStop)
}

/// The liveness step `next`, which must report the predicate that `raised` on one of its states
fn reported<St>(next: Result<Next<St>>, raised: bool) -> Result<Next<St>> {
    match next {
        Ok(Next::Passed) if raised => Err(crate::HostStop::unsupported(super::revisit::ATOM).into()),
        next => next,
    }
}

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
    chunks: VecDeque<Chunk<St>>,
}

/// Consecutive rows one worker built, their builds side by side
struct Chunk<St> {
    builds: Vec<Built<St>>,
    /// The cursor of each of `builds`
    cursors: Vec<u64>,
    /// Where the builds of each row end, and how its walk did
    rows: Vec<(usize, OrderedWalk)>,
    /// Rows, builds and cursor words taken
    taken: (usize, usize, usize),
    /// Builds whose place in the visited table is on its way to the cache
    expected: usize,
}

struct Built<St> {
    slot: u32,
    copies: u32,
    outcome: BuildOutcome,
    cursor: usize,
    state: St,
    /// The key of a state the constraints kept
    key: Option<Fp128>,
}

<<<<<<< HEAD
impl<St: Copy + Send + Sync> Chunk<St> {
    fn build<P: Spec<St = St>>(states: &[St], table: &Visited) -> Self {
        let mut chunk = Self { builds: Vec::new(), cursors: Vec::new(), rows: Vec::with_capacity(states.len()), taken: (0, 0, 0), expected: 0 };
        for state in states {
            let end = P::ordered_builds(state, &mut |b| {
                chunk.cursors.extend_from_slice(b.cursor);
                chunk.builds.push(Built {
                    slot: b.slot,
                    copies: b.copies,
                    outcome: b.outcome,
                    cursor: b.cursor.len(),
                    state: *b.state,
                    key: (b.outcome == BuildOutcome::Kept).then(|| table.key::<P>(b.state)),
||||||| 3e86a7b80
impl<St: Copy + Send + Sync> Ahead<St> {
    /// Only a `Quiet` model's rows may be built before they are reached
    fn new(_: Quiet) -> Self {
        Self { ready: VecDeque::new() }
    }

    /// Builds the next of `remaining`, states of the level being expanded, unless built ones
    /// are left
    fn prepare<P: Spec<St = St>>(&mut self, pool: &mut Pool<'_, '_>, seen: &Discoveries<P>, remaining: Range<usize>) -> Result<()> {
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
=======
impl<St: Copy + Send + Sync> Ahead<St> {
    fn new() -> Self {
        Self { ready: VecDeque::new() }
    }

    /// Builds the next of `remaining`, states of the level being expanded, unless built ones
    /// are left
    fn prepare<P: Spec<St = St>>(&mut self, pool: &mut Pool<'_, '_>, seen: &Discoveries<P>, remaining: Range<usize>) -> Result<()> {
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
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
                });
                false
            });
            chunk.rows.push((chunk.builds.len(), end));
        }
        chunk
    }

    /// Fetches the places in `table` of the builds taken next
    fn expect(&mut self, table: &Visited) {
        const AHEAD: usize = 32;
        let to = self.builds.len().min(self.taken.1 + AHEAD);
        let from = self.expected.max(self.taken.1);
        if from + AHEAD / 2 <= to || to == self.builds.len() {
            self.builds.get(from..to).into_iter().flatten().filter_map(|b| b.key).for_each(|key| table.expect(key));
            self.expected = to;
        }
    }

    fn walk(&mut self, visit: Visitor<'_, St>) -> OrderedWalk {
        let (row, mut build, mut cursor) = self.taken;
        let Some(&(end, walked)) = self.rows.get(row) else { return OrderedWalk::Missing };
        let mut visited = 0u32;
        while build < end {
            let b = &self.builds[build];
            let words = &self.cursors[cursor..cursor + b.cursor];
            visited = visited.saturating_add(b.copies);
            if visit(OrderedBuild { slot: b.slot, copies: b.copies, outcome: b.outcome, state: &b.state, cursor: words }) {
                // a walk that builds as it goes stops here, before any later malformed build
                return OrderedWalk::Walked(visited);
            }
            (build, cursor) = (build + 1, cursor + b.cursor);
        }
        self.taken = (row + 1, build, cursor);
        match walked {
            OrderedWalk::Walked(n) if n != visited || n == u32::MAX => OrderedWalk::Malformed,
            end @ (OrderedWalk::Missing | OrderedWalk::Malformed | OrderedWalk::Walked(_)) => end,
        }
    }
}

impl<St: Copy + Send + Sync> Ahead<St> {
    /// Rows one worker builds at a time, and how many such chunks each worker gets, where the
    /// builds stay within `CHUNK_BYTES`
    const ROWS: usize = 32;
    const CHUNKS: usize = 32;
    const CHUNK_BYTES: usize = 1 << 17;

    /// Only a `Quiet` model's rows may be built before they are reached
    fn new(_: Quiet) -> Self {
        Self { chunks: VecDeque::new() }
    }

    /// Builds the next of `remaining`, states of the level being expanded, unless built ones
    /// are left. A state has about `fanout` builds
    fn prepare<P: Spec<St = St>>(
        &mut self,
        pool: &mut Pool<'_, '_>,
        seen: &Discoveries<P>,
        table: &Visited,
        remaining: Range<usize>,
        fanout: usize,
    ) -> Result<()> {
        self.chunks.pop_front_if(|chunk| chunk.taken.0 == chunk.rows.len());
        if let Some(chunk) = self.chunks.front_mut() {
            chunk.expect(table);
            return Ok(());
        }
        let workers = pool.workers().get();
        let row_bytes = fanout.max(1).saturating_mul(std::mem::size_of::<Built<St>>());
        let each = (Self::CHUNK_BYTES / row_bytes).clamp(1, Self::ROWS);
        let wanted = workers * (Self::CHUNKS * Self::CHUNK_BYTES / row_bytes.saturating_mul(each)).clamp(1, Self::CHUNKS);
        let end = remaining.end.min(remaining.start.saturating_add(wanted.saturating_mul(each)));
        let states = seen.states.range(remaining.start..end).collect::<Result<Vec<_>>>()?;
        self.chunks = if states.len() <= each {
            VecDeque::from([Chunk::build::<P>(&states, table)])
        } else {
            let parts: Vec<_> = states.chunks(each).collect();
            pool.map(workers, parts.len(), &|_, i| Chunk::build::<P>(parts[i], table)).into()
        };
        if let Some(chunk) = self.chunks.front_mut() {
            chunk.expect(table);
        }
        Ok(())
    }

    /// Hands on the builds of the next row, which [`Self::prepare`] built
    fn walk(&mut self, visit: Visitor<'_, St>) -> OrderedWalk {
        self.chunks.front_mut().map_or(OrderedWalk::Missing, |chunk| chunk.walk(visit))
    }
}

/// What TLC's liveness step on a search by orbits met beside the states the search kept
enum Met<St> {
    Nothing,
    /// A temporal atom raised on a state the SYMMETRY merges, which TLC's step may reach
    Atom(AtomRaised<St>),
    /// The finite counterexample to this temporal check through these discoveries
    Violation { check: usize, path: Vec<u32> },
}

/// The exit of a search under SYMMETRY whose temporal PROPERTIES raised on a state it did not keep
fn orbits_raised<P: Spec>(seen: &mut Discoveries<P>, raised: &AtomRaised<P::St>) -> Result<SearchExit> {
    match raised_atom::<P>(raised) {
        Ok((atom, fault)) => Ok(SearchExit::Bfs(BfsExit::OrbitsRaised(OrbitsRaised { atom, fault }))),
        Err(stop) => stopped(seen, stop, Progress::Unavailable),
    }
}

/// A search past Init
pub(super) struct Search<'a, P: Spec> {
    pub(super) seen: &'a mut Discoveries<P>,
    pub(super) table: &'a mut Visited,
    pub(super) request: &'a Request,
    pub(super) storage: &'a ResolvedStorage,
    pub(super) rows: Rows,
    pub(super) live: Option<Recorder<P>>,
<<<<<<< HEAD
    /// Whether this search by orbits makes TLC's liveness step, where a second search over
    /// every state checks the temporal PROPERTIES once it passes
    pub(super) orbits: Option<OrbitSteps>,
||||||| 3e86a7b80
    /// Run a second concrete-state temporal pass after the reduced safety search passes
    pub(super) full_states: bool,
=======
    /// The states TLC expands again for its temporal checks, where that shows
    pub(super) revisits: Option<Revisits>,
    /// Run a second concrete-state temporal pass after the reduced safety search passes
    pub(super) full_states: bool,
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    pub(super) history: History,
    pub(super) lineage: Lineage,
    pub(super) prefix: InitPrefix,
}

impl<P: Spec> Search<'_, P> {
    pub(super) fn run(mut self, pool: &mut Pool<'_, '_>, route: Route, resume: Option<Loaded>, sizes: Option<Sizes>) -> Result<SearchExit> {
        let meta = P::meta();
        let prefix = self.prefix;
        let mut dfid = match self.request.search {
            claim::Search::Dfid { bound, .. } => Some(Iterations::begin(bound, self.seen.states.len(), prefix.emitted)?),
            claim::Search::Bfs | claim::Search::Continue | claim::Search::Simulate(_) | claim::Search::Generate(_) => None,
        };
        let closed = prefix.close().ok_or_else(|| eyre!("invalid Init counts"))?;
        let mut cursor = Cursor::begin(prefix, closed);
        if let Err(stop) = self.table.start_level(self.seen.states.len()) {
            return full(stop);
        }
        if let Some(saved) = resume {
            let cursor = cursor.as_mut().ok_or_else(|| eyre!("a checkpoint of no states"))?;
            if let Some(exit) = self.recover(&saved, cursor)? {
                return Ok(exit);
            }
        }
        let checks = Checks { deadlock: self.request.deadlock, actions: !self.rows.properties.action.is_empty(), plain: !meta.view && !meta.symmetry, orbits: self.orbits == Some(OrbitSteps::Made) };
        let (mut spans, mut ahead) = match route {
<<<<<<< HEAD
            Route::Parallel(quiet) => (Some(Spans::<P>::new(pool.workers().get(), self.table, sizes, quiet)?), None),
            // one worker builds each row as it reaches it
            Route::Ordered { ahead, .. } => (None, ahead.filter(|_| pool.workers().get() > 1).map(Ahead::new)),
||||||| 3e86a7b80
            Route::Parallel(quiet) => (Some(Spans::<P>::new(pool.workers().get(), self.table, sizes, quiet)?), None),
            Route::Ordered { ahead, .. } => (None, ahead.map(Ahead::new)),
=======
            // what the workers settle is never expanded again
            Route::Parallel if self.revisits.is_some() => (None, None),
            Route::Parallel => (Some(Spans::<P>::new(pool.workers().get(), self.table, sizes)?), None),
            Route::Ordered { ahead } => (None, ahead.then(Ahead::new)),
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        };
<<<<<<< HEAD
        let keep_all = route.lists_rows() || self.request.seen_states;
        let keep_states = keep_all || self.orbits.is_some_and(OrbitSteps::revisits::<P>);
||||||| 3e86a7b80
        let keep_all = route.lists_rows() || self.request.seen_states || self.storage.graph;
=======
        let mut pace = Pace::default();
        let keep_all = route.lists_rows() || self.request.seen_states || self.storage.graph;
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        // the lock-free bitmap path keeps nothing but the bitmap and the two levels it works on
        let can_fast_bitmap = matches!(route, Route::Parallel)
            && meta.runtime.is_none()
            && self.table.bitmap().is_some()
            && checks.plain
            && self.live.is_none()
            && self.orbits.is_none()
            && !keep_all
            && self.seen.checkpoint.is_none()
            && dfid.is_none()
            && sizes.is_none();
        let mut bitmap_buffers = self.storage.bitmap_buffers().filter(|_| can_fast_bitmap);
        let start_expanded = self.seen.states.dropped();
        let mut expanded = start_expanded;
        let mut last_before: Option<Passed> = None;
        let mut last_row: u64 = 0;
        let mut boundary = true;
        loop {
            if let Some(buffers) = bitmap_buffers
                && (expanded > start_expanded || meta.intern.is_none())
                && let Some(cursor) = cursor.as_mut()
                && let Some(bits) = self.table.bitmap()
            {
                bitmap_buffers = None;
                let remaining = self.seen.states.range(expanded..cursor.end()).collect::<Result<Vec<_>>>()?;
                let seeded = self.seen.states.range(cursor.end()..self.seen.states.len()).collect::<Result<Vec<_>>>()?;
                let fanout = 4;
                let widest = self.seen.tally.widest.max(cursor.level.width.get());
                if let Some(done) = bitmap::run::<P>(
                    pool,
                    bits,
                    prefix,
                    cursor.level,
                    cursor.dequeued,
                    cursor.change,
                    cursor.totals,
                    self.seen.tally.kept,
                    widest,
                    remaining,
                    seeded,
                    fanout,
                    buffers,
                    checks,
                )? {
                    self.seen.tally.kept = done.kept;
                    self.seen.tally.widest = done.widest;
                    return Ok(SearchExit::Bfs(BfsExit::Finished { totals: done.totals, roots: prefix.inserted }));
                }
                // suspect encountered: reset bitmap to the exact initial/resumed states and finish
                // through the ordered engine
                *self.table = Visited::new::<P>(self.storage, Numbering::KeysAlone)?;
                for state in self.seen.states.range(0..self.seen.states.len()) {
                    let s = state?;
                    if let Err(stop) = self.table.admit::<P>(0, &s) {
                        return full(stop);
                    }
                }
                if let Err(stop) = self.table.start_level(cursor.end()) {
                    return full(stop);
                }
            }
            let mut deepened = false;
            let (mut index, visit) = if let Some(iterations) = &mut dfid {
                let before = (!self.history.rows.is_empty()).then(|| iterations.progress());
                let Some(next) = iterations.next() else { break };
<<<<<<< HEAD
                deepened = iterations.progress() != before;
                if let Err(stop) = self.table.start_level(iterations.level_start()) {
                    return full(stop);
                }
||||||| 3e86a7b80
                deepened = iterations.progress() != before;
                self.table.start_level(iterations.level_start());
=======
                deepened = before.is_some_and(|before| iterations.progress() != before);
                if meta.runtime.is_some() && (before.is_none() || deepened)
                    && let Visit::Iteration { limit, .. } = next.1
                {
                    crate::rt::start_level(limit.get());
                }
                self.table.start_level(iterations.level_start());
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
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
                if let Err(stop) = self.table.start_level(cursor.end()) {
                    return full(stop);
                }
            }
            if boundary {
                self.seen.states.start_level(!keep_states);
                if !keep_states {
                    self.seen.states.drop_before(index)?;
                }
                self.seen.tally.widest = self.seen.tally.widest.max(cursor.level.width.get());
                if let Some(exit) = self.save(cursor, index)? {
                    return Ok(exit);
                }
            }
            // a report shows each level as it starts, and a wide one as it goes on
            let together = (expanded > start_expanded || meta.intern.is_none()) && pace.together();
            if boundary || deepened || (spans.is_some() && together) || expanded.is_multiple_of(PROGRESS_ROWS) {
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

            // settle clean rows in parallel; only a suspect row (a check failure, fault, deadlock,
            // overflow, or a span whose claims table filled) falls through to the ordered walk
            // (`P::ordered_builds`), so clean passing spans skip trace/ordered compilation. Arena
            // models keep row 0 ordered so an earlier violating disjunct stops before a later
            // unanswerable arena branch can taint the arena
            let mut stepped = None;
            if together && let Some(spans) = &mut spans {
                let before = cursor.totals;
                let fanout = estimated_fanout(before.generated, prefix.emitted, expanded);
                let on = span::Progress {
                    states: &mut self.seen.states,
                    visited: self.table,
                    lineage: &mut self.lineage,
                    live: self.live.as_mut().map(|recorder| (recorder, prefix.inserted)),
                };
                // rows lent the registers as they are now, which only a row walked in order changes
                let lent = meta.runtime.map(|_| Readings::at(cursor.level.level.get()));
                let rows = pace.reach(index..cursor.end());
                let settled = spans.settle(pool, on, rows, lent.as_ref(), fanout, checks);
                let settled = match settled {
                    Ok(settled) => settled,
                    Err(stop) => return full(stop),
                };
                pace.settled(settled.rows);
                cursor.settle(settled.rows as u64, settled.counts.generated, settled.counts.inserted)?;
                self.seen.tally.keep(settled.counts.kept)?;
                (expanded, index) = (expanded + settled.rows, index + settled.rows);
                if settled.rows > 0 {
                    last_row = index as u64 - 1;
                    last_before = Some(Passed {
                        level: cursor.level,
                        roots: prefix.inserted,
                        generated: before.generated + settled.last_before.generated,
                        distinct: before.distinct + settled.last_before.inserted,
                        widest: self.seen.tally.widest,
                    });
                }
                match settled.end {
                    End::Clean => continue,
                    End::Suspect => {}
                    End::Stepped(step) => stepped = Some(step),
                }
            }

            let level = match visit {
                Visit::Iteration { depth, .. } => depth.get(),
                Visit::Dequeue => cursor.level.level.get(),
            };
            let effects = meta.runtime.map(|_| {
                let row = if self.rows.listed { self.history.rows.len() } else { index };
                crate::rt::start_row(row as u64, level);
                crate::rt::effects()
            });
            let state = self.seen.states.get(index)?;
            let row_before = Passed {
                level: cursor.level,
                roots: prefix.inserted,
                generated: cursor.totals.generated,
                distinct: cursor.totals.distinct,
                widest: self.seen.tally.widest,
            };
            last_before = Some(row_before);
            last_row = index as u64;
            if let Some(ahead) = &mut ahead {
                let fanout = estimated_fanout(row_before.generated, prefix.emitted, expanded);
                ahead.prepare(pool, self.seen, self.table, index..cursor.end(), fanout)?;
            }
            let row = ordered_row(
                &mut self.rows,
                self.seen,
                self.table,
                dfid.is_none().then_some(&mut self.lineage),
                index,
                &state,
                visit,
                |visitor| match &mut ahead {
                    Some(ahead) => ahead.walk(visitor),
                    None => P::ordered_builds(&state, visitor),
                },
            );
<<<<<<< HEAD
            let emitted = self.rows.log.emitted + self.rows.log.intermediates;
            self.seen.tally.keep(self.rows.log.kept)?;
||||||| 3e86a7b80
            let emitted = row.log.emitted + row.log.intermediates;
            self.seen.tally.keep(row.log.kept)?;
=======
            if let Some(before) = effects {
                pace.walked(crate::rt::effects() != before);
            }
            let emitted = row.log.emitted + row.log.intermediates;
            self.seen.tally.keep(row.log.kept)?;
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
            expanded += 1;
            if self.rows.listed {
                let RowLog { intermediates, .. } = self.rows.log;
                let emissions = self.rows.log.emissions();
                self.history.rows.push(Expansion { intermediates, parent: index as u64, visit: row.visit, emissions });
            }
            let initial = (index as u64) < prefix.inserted;
            let mut raised_again = false;
            let settled = ExpansionDelta::from_visit(emitted, 0, row.inserted, VisitEnd::Settled);
<<<<<<< HEAD
            let orbits = self.orbits;
            let last = LastStep { index, state: &state, initial, kept: &row.kept };
            let step = |live: Option<&mut Recorder<P>>| match (live, orbits) {
                (Some(recorder), _) => liveness_step(recorder, &row.found, index, &state, initial, &row.kept).map(Some),
                (None, Some(OrbitSteps::Made)) => orbits::step::<P>(&state, initial, &row.kept).map(Some),
                (None, Some(OrbitSteps::Undecided) | None) => Ok(None),
            };
||||||| 3e86a7b80
=======
            if let Some(revisits) = &mut self.revisits
                && matches!(row.stop, None | Some(RowStop::Fault(_)))
            {
                let again = revisits.expanded::<P>(self.table, u32::try_from(index)?, &state, level, &row.kept, row.stop.is_some())?;
                match again {
                    Revisited::Settled => {}
                    Revisited::Raised if self.live.is_some() => raised_again = true,
                    Revisited::Raised => return Ok(refusal(super::revisit::ATOM, Progress::Unavailable)),
                    Revisited::Refused(why) => return Ok(refusal(why, Progress::Unavailable)),
                }
            }
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
            if let Some(stop) = row.stop {
                if let RowStop::Storage(stop) = stop {
                    return full(stop);
                }
                ensure!(stepped.is_none(), "checker error: a row the workers passed failed in order");
<<<<<<< HEAD
||||||| 3e86a7b80
                let step = |recorder: &mut Recorder<P>| liveness_step(recorder, &row.found, index, &state, initial, &row.kept);
=======
                let step = |recorder: &mut Recorder<P>| reported(liveness_step(recorder, &row.found, index, &state, initial, &row.kept), raised_again);
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
                let progress = |end| {
                    let delta = ExpansionDelta::from_visit(emitted, 0, row.inserted, end).filter(|_| dfid.is_none());
                    delta.and_then(|delta| cursor.after(1, delta)).map(|(_, totals)| totals)
                };
                return match stop {
                    RowStop::Storage(_) => unreachable!("handled above"),
                    RowStop::Fault(failure) => {
                        self.fail(failure, &last, row_before, keep_all, step)
                    }
                    // a new state is not queued before its invariants pass
                    RowStop::Unchecked => Ok(refusal(
                        "missing successor invariant evidence",
                        progress(VisitEnd::Inserted).map_or(Progress::Unavailable, Progress::WorkerStop),
                    )),
                    RowStop::Encoding { site, stage, reason } => {
                        self.seen.encoding = Some(stage.into());
                        let reason = if site.get() == warpspec_abi::FORK_SITE && dfid.is_none() {
                            Stop::Fork { path: self.fork_path(index, &state)? }
                        } else {
                            Stop::Encoding { site, reason, stage: Some(stage) }
                        };
                        Ok(SearchExit::Stopped(EngineStop { reason, progress: settled_progress(progress(VisitEnd::Settled)) }))
                    }
                    RowStop::Damaged(why) => Ok(damaged(why)),
                    RowStop::Refusal(why) => Ok(refusal(why, Progress::Unavailable)),
                    RowStop::Trap(reason) => Ok(SearchExit::Stopped(EngineStop { reason, progress: Progress::Unavailable })),
                };
            }
<<<<<<< HEAD
            if let Some(step) = stepped.or_else(|| step(self.live.as_mut()).transpose()) {
||||||| 3e86a7b80
            if let Some(recorder) = &mut self.live {
                let step = stepped.unwrap_or_else(|| liveness_step(recorder, &row.found, index, &state, initial, &row.kept));
=======
            if let Some(recorder) = &mut self.live {
                let step = stepped.unwrap_or_else(|| reported(liveness_step(recorder, &row.found, index, &state, initial, &row.kept), raised_again));
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
                match step {
                    Ok(Next::Passed) => {}
                    Ok(Next::Atom(raised)) => {
                        self.seen.liveness = self.live.as_ref().map(Recorder::stats);
                        // a later solution's error comes after the earlier ones stepped from here
                        let stepped = usize::from(meta.live.solutions.len() > 1);
                        match self.orbits_met(&last, index + stepped) {
                            Ok(Met::Nothing) => {}
                            Ok(Met::Atom(raised)) => return orbits_raised(self.seen, &raised),
                            Ok(Met::Violation { .. }) => return refused(orbits::unsettled::<()>(&Before::Violated)),
                            Err(e) => return refused(e),
                        }
                        if self.rows.listed {
                            let raised = match raised_step::<P>(&self.history, index, &state, &raised) {
                                Ok(raised) => raised,
                                Err(stop) => return stopped(self.seen, stop, Progress::Unavailable),
                            };
                            return Ok(SearchExit::Bfs(BfsExit::TemporalNext(TemporalNextExit {
                                history: self.history,
                                raised,
                            })));
                        }
                        let path = stop_path::<P>(&self.lineage, self.table, index as u64, Some(&state), self.rows.log.ending(), row_before)?;
                        let raised = match raised_step_on::<P>(&path.last.emissions, &state, &raised) {
                            Ok(raised) => raised,
                            Err(stop) => return stopped(self.seen, stop, Progress::Unavailable),
                        };
                        return Ok(SearchExit::Bfs(BfsExit::TemporalNextStop(TemporalNextStop { path, raised })));
                    }
                    Ok(Next::Safety { check, path }) => {
                        let status = if expanded < self.seen.states.len() { TemporalStatus::Partial } else { TemporalStatus::Complete };
                        return self.finite(check, &path, status, index, &state, row_before);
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
                if self.rows.listed {
                    let property = meta.live.checks[cycle.check].0;
                    let leaves = || eyre!("a temporal counterexample leaves the search");
                    let lasso = if let Some(followed) = &cycle.followed {
                        let first = cycle.nodes.first().ok_or_else(leaves)?.0;
                        let initial = root_of(&self.history, first as usize).ok_or_else(leaves)?;
                        followed_lasso::<P>(property, &cycle, followed, initial)?
                    } else {
                        let states = cycle.nodes.iter().map(|&(id, _)| self.seen.states.words(id as usize)).collect::<Result<Vec<_>>>()?;
                        lasso_claim(&self.history, property, &cycle, &states).ok_or_else(leaves)?
                    };
                    return Ok(SearchExit::Bfs(BfsExit::Lasso(LassoExit {
                        history: self.history,
                        lasso,
                        status: TemporalStatus::Complete,
                    })));
                }
                let before = last_before.ok_or_else(|| eyre!("checker error: lasso without expanded row"))?;
                let (stem, inputs) = stem_to::<P>(&self.lineage, self.table, last_row, None)?;
                let (intermediates, emissions) = emissions_all_visited::<P>(&stem.end, inputs.as_ref(), before.level.level.get())?;
                let stop = StopPath {
                    root: stem.root,
                    root_state: stem.root_state,
                    steps: stem.steps,
                    last: Expansion { intermediates, parent: last_row, visit: Visit::Dequeue, emissions },
                    before,
                };
                let lasso = lasso_from_lineage::<P>(&self.lineage, self.table, meta.live.checks[cycle.check].0, &cycle)?;
                return Ok(SearchExit::Bfs(BfsExit::LassoStop(LassoStop {
                    stop,
                    lasso,
                    status: TemporalStatus::Complete,
                })));
            }
        }
        if self.orbits.is_some() && totals.distinct > 0 {
            // pre-build Pass 1's small StopPath so Pass 1's visited table, lineage, and frontier
            // can be released before Pass 2 allocates its own spill budget
            let prebuilt_stop = if !self.rows.listed
                && let Some(before) = last_before
            {
                let (stem, inputs) = stem_to::<P>(&self.lineage, self.table, last_row, None)?;
                let (intermediates, emissions) = emissions_all_visited::<P>(&stem.end, inputs.as_ref(), before.level.level.get())?;
                Some(StopPath {
                    root: stem.root,
                    root_state: stem.root_state,
                    steps: stem.steps,
                    last: Expansion { intermediates, parent: last_row, visit: Visit::Dequeue, emissions },
                    before,
                })
            } else {
                None
            };
            self.table.release();
            self.lineage.release();
            if !keep_all {
                self.seen.states.release();
            }
            let outcome = match unreduced::check::<P>(self.storage) {
                Ok(outcome) => outcome,
                Err(e) => return refused(e),
            };
            match outcome {
                unreduced::Outcome::Full(stop) => return full(stop),
                unreduced::Outcome::Raised(raised) => return orbits_raised(self.seen, &raised),
                unreduced::Outcome::Passed { stats } => {
                    self.seen.liveness = Some(stats);
                }
                unreduced::Outcome::Lasso { stats, .. } | unreduced::Outcome::Prefix { stats, .. } if self.rows.listed => {
                    self.seen.liveness = Some(stats);
                    return refused(
                        crate::HostStop::unsupported("a violated temporal PROPERTY under SYMMETRY with listed history")
                            .into(),
                    );
                }
                unreduced::Outcome::Lasso { lasso, stats } => {
                    self.seen.liveness = Some(stats);
                    let stop = prebuilt_stop.ok_or_else(|| eyre!("checker error: lasso without expanded row"))?;
                    return Ok(SearchExit::Bfs(BfsExit::LassoStop(LassoStop {
                        stop,
                        lasso,
                        status: TemporalStatus::Complete,
                    })));
                }
                unreduced::Outcome::Prefix { property, path, stats } => {
                    self.seen.liveness = Some(stats);
                    let stop = prebuilt_stop.ok_or_else(|| eyre!("checker error: a finite path without expanded row"))?;
                    return Ok(SearchExit::Bfs(BfsExit::SafetyTemporalStop(FiniteTemporalStop {
                        stop,
                        property,
                        path,
                        status: TemporalStatus::Complete,
                    })));
                }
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
            SearchExit::Bfs(BfsExit::Finished { totals, roots: prefix.inserted })
        })
    }

    /// The fork stopped generation at its parent, before any copy could be counted
    fn fork_path(&self, index: usize, state: &P::St) -> Result<claim::Path> {
        let path = self.lineage.path(index as u64)?;
        if !self.rows.listed {
            let (stem, _) = stem_to::<P>(&self.lineage, self.table, index as u64, Some(state))?;
            return Ok(claim::Path {
                initial: claim::Initial { ordinal: stem.root, state: stem.root_state },
                steps: stem.steps,
            });
        }
        // listed rows can have effects, so read their original emissions rather than replaying
        let mut parent = path.root_id;
        let mut steps = Vec::with_capacity(path.steps.len());
        for (kept, child) in path.steps {
            let emission = self.history.row_of(parent)
                .and_then(|row| row.emissions.iter().filter(|e| e.candidate.admission.kept()).nth(kept as usize))
                .ok_or_else(|| eyre!("missing fork path emission"))?;
            steps.push(claim::Step { occurrence: emission.occurrence.clone(), state: emission.candidate.state.clone() });
            parent = child;
        }
        let root = self.history.roots.get(path.root as usize).ok_or_else(|| eyre!("missing fork path root"))?;
        Ok(claim::Path { initial: claim::Initial { ordinal: path.root, state: root.state.clone() }, steps })
    }

    /// The exit of a search that `failure` stopped on `state`, the last row. `step` makes TLC's
    /// liveness step on it
    #[allow(clippy::too_many_arguments)]
    fn fail(
        mut self,
        mut failure: ExpansionFault,
        last: &LastStep<'_, P>,
        row_before: Passed,
        keep_all: bool,
        step: impl FnOnce(Option<&mut Recorder<P>>) -> Result<Option<Next<P::St>>>,
    ) -> Result<SearchExit> {
        let (index, state) = (last.index, last.state);
        if let ExpansionFault::Check(SuccessorCheck::Unclassified { fate: Fate::Kept, later, .. }) = &mut failure {
            *later = later_successors(&self.seen.states, self.table, state, self.rows.log.emitted, keep_all && self.rows.listed)?;
        }
        let depth_first = self.rows.mode == CheckMode::Dfid;
<<<<<<< HEAD
        if depth_first
            && let ExpansionFault::Next { occurrence, .. } = &failure
            && let Some(row) = self.history.rows.last()
            && row.emissions.last().is_some_and(|e| e.occurrence.action == occurrence.action)
        {
            return Ok(refusal("missing depth-first action replay evidence", Progress::Unavailable));
        }
        let path = match self.rows.listed {
            true => None,
            false => Some(stop_path::<P>(&self.lineage, self.table, index as u64, Some(state), self.rows.log.ending(), row_before)?),
        };
        let step = match self.stopped_step(path.as_ref(), last, step)? {
            ControlFlow::Continue(step) => step,
            ControlFlow::Break(exit) => return Ok(exit),
        };
        if let Some(path) = path {
||||||| 3e86a7b80
        if depth_first
            && let ExpansionFault::Next { occurrence, .. } = &failure
            && let Some(row) = self.history.rows.last()
            && row.emissions.last().is_some_and(|e| e.occurrence.action == occurrence.action)
        {
            return Ok(refusal("missing depth-first action replay evidence", Progress::Unavailable));
        }
        if !self.rows.listed {
            let path = stop_path::<P>(&self.lineage, self.table, index as u64, Some(state), row_emissions, row_before)?;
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
                        Next::Atom(raised) => match raised_step_on::<P>(&path.last.emissions, state, &raised) {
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
=======
        if !self.rows.listed {
            let path = stop_path::<P>(&self.lineage, self.table, index as u64, Some(state), row_emissions, row_before)?;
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
                        Next::Atom(raised) => match raised_step_on::<P>(&path.last.emissions, state, &raised) {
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
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
            return Ok(SearchExit::Bfs(BfsExit::ExpansionStop(ExpansionStop { path, failure, step })));
        }
<<<<<<< HEAD
||||||| 3e86a7b80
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
                    Next::Atom(raised) => match raised_step::<P>(&self.history, index, state, &raised) {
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
=======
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
                    Next::Atom(raised) => match raised_step::<P>(&self.history, index, state, &raised) {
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
        if depth_first && P::meta().runtime.is_some() {
            crate::rt::propose_path(listed_inputs::<P>(&self.history)?);
        }
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        let exit = ExpansionExit { history: self.history, failure, step };
        Ok(match self.rows.mode {
            CheckMode::Dfid => SearchExit::Dfid(DfidExit::ExpansionFailure(exit)),
            CheckMode::Continue => SearchExit::Continue(ContinueExit::Interrupted {
                earlier: self.rows.events,
                terminal: Box::new(FatalEvent::Expansion(exit)),
            }),
            CheckMode::Bfs | CheckMode::Simulate | CheckMode::Generate | CheckMode::Conform => SearchExit::Bfs(BfsExit::ExpansionFailure(exit)),
        })
    }

    /// How TLC's liveness step ended on `state`, the last row, whose expansion a failure
    /// stopped, or the exit that leaves the failure with no claim. `path` leads to the row where
    /// no history lists it
    fn stopped_step(
        &mut self,
        path: Option<&StopPath>,
        last: &LastStep<'_, P>,
        step: impl FnOnce(Option<&mut Recorder<P>>) -> Result<Option<Next<P::St>>>,
    ) -> Result<ControlFlow<SearchExit, Option<StoppedStep>>> {
        let (index, state) = (last.index, last.state);
        let next = match step(self.live.as_mut()) {
            Ok(Some(next)) => next,
            Ok(None) => return Ok(ControlFlow::Continue(None)),
            Err(e) => return refused(e).map(ControlFlow::Break),
        };
        self.seen.liveness = self.live.as_ref().map(Recorder::stats);
        let next = match self.orbits_met(last, index + 1) {
            Ok(Met::Violation { check, path }) if ends_badly::<P>(&self.seen.states, &self.lineage, check, &path)? => {
                Next::Safety { check, path }
            }
            Ok(Met::Atom(raised)) => return orbits_raised(self.seen, &raised).map(ControlFlow::Break),
            Ok(Met::Nothing | Met::Violation { .. }) => next,
            Err(e) => return refused(e).map(ControlFlow::Break),
        };
        let step = match next {
            Next::Passed => StoppedStep::Passed,
            Next::Atom(raised) => {
                let raised = match path {
                    Some(path) => raised_step_on::<P>(&path.last.emissions, state, &raised),
                    None => raised_step::<P>(&self.history, index, state, &raised),
                };
                match raised {
                    Ok(raised) => StoppedStep::Raised(raised),
                    Err(stop) => return stopped(self.seen, stop, Progress::Unavailable).map(ControlFlow::Break),
                }
            }
            // TLC goes past the first failure to this one, which then sets the exit
            Next::Safety { .. } if self.rows.mode == CheckMode::Continue => {
                return Ok(ControlFlow::Break(refusal(
                    "a safety-temporal violation of a continued search whose step met a failure first",
                    Progress::Unavailable,
                )));
            }
            Next::Safety { check, path } => {
                let (property, path) = self.finite_claim(check, &path)?;
                StoppedStep::Violated { property, path }
            }
        };
        Ok(ControlFlow::Continue(Some(step)))
    }

    /// What TLC's liveness step on `last` met first beside the kept states, where the search is
    /// one by orbits, or may have met before, as it expanded one of the first `rows` discoveries
    /// again
    fn orbits_met(&self, last: &LastStep<'_, P>, rows: usize) -> Result<Met<P::St>> {
        if !self.orbits.is_some_and(OrbitSteps::revisits::<P>) {
            return Ok(Met::Nothing);
        }
        match orbits::before::<P>(&self.seen.states, self.table, rows)? {
            None => {}
            Some(Before::Atom(raised)) => return Ok(Met::Atom(raised)),
            Some(before @ (Before::Failed | Before::Violated)) => return Err(orbits::unsettled(&before)),
        }
        let roots = usize::try_from(self.prefix.inserted)?;
        match finite::<P>(&self.seen.states, self.table, roots, last)? {
            Finite::Never => Ok(Met::Nothing),
            Finite::Earlier => Err(orbits::unsettled::<()>(&Before::Violated)),
            // a depth-first search keeps no lineage to tell a behavior by
            Finite::Last { .. } if self.rows.mode == CheckMode::Dfid => Err(orbits::unsettled::<()>(&Before::Violated)),
            Finite::Last { check, path } => Ok(Met::Violation { check, path }),
        }
    }

    /// The finite counterexample through discoveries `path` to temporal check `check`, as a claim
    /// states it
    fn finite_claim(&self, check: usize, path: &[u32]) -> Result<(claim::Check, claim::Path)> {
        let property = named_check(check, P::meta().live.checks[check].0).ok_or_else(|| eyre!("missing temporal property"))?;
        if !self.rows.listed {
            return Ok((property, finite_path_from_lineage::<P>(&self.lineage, self.table, path)?));
        }
        let states = path.iter().map(|&id| self.seen.states.words(id as usize)).collect::<Result<Vec<_>>>()?;
        let path = finite_path(&self.history, path, &states).ok_or_else(|| eyre!("a finite temporal counterexample leaves the search"))?;
        Ok((property, path))
    }

    /// The exit of a search that met a finite counterexample `path` to temporal check `check`
    #[allow(clippy::too_many_arguments)]
    fn finite(
        self,
        check: usize,
        path: &[u32],
        status: TemporalStatus,
        index: usize,
        state: &P::St,
        row_before: Passed,
    ) -> Result<SearchExit> {
        self.seen.liveness = self.live.as_ref().map(Recorder::stats);
        let (property, path) = self.finite_claim(check, path)?;
        if self.rows.listed {
            return Ok(SearchExit::Bfs(BfsExit::SafetyTemporal(FiniteTemporalExit {
                history: self.history,
                property,
                path,
                status,
            })));
        }
        let stop = stop_path::<P>(&self.lineage, self.table, index as u64, Some(state), self.rows.log.ending(), row_before)?;
        Ok(SearchExit::Bfs(BfsExit::SafetyTemporalStop(FiniteTemporalStop { stop, property, path, status })))
    }

    /// Saves a checkpoint where one is due as the level of state `index` starts. The exit of a
    /// search that pauses there
    fn save(&mut self, cursor: &Cursor, index: usize) -> Result<Option<SearchExit>> {
        let Discoveries { checkpoint: Some(ck), states, tally, .. } = &mut *self.seen else { return Ok(None) };
        ensure!(!self.request.seen_states, "checkpoint recovery does not support specs that inspect seen states");
        ensure!(self.storage.graph.is_none(), "checkpoints require a safety search without full graph capture");
        let current = index..cursor.end();
        let counts = CheckpointTotals {
            init: self.prefix.inserted,
            generated_all: cursor.totals.generated,
            generated_in_model: tally.kept,
            distinct: cursor.totals.distinct,
            depth: cursor.level.level.get(),
            widest_level: tally.widest,
        };
        match ck.boundary(&counts, |stage| {
            self.table.save_checkpoint(stage)?;
            stage.lineage(|out| self.lineage.save(out))?;
            if P::meta().runtime.is_some() {
                stage.lines(&crate::rt::save_lines()?)?;
            }
            stage.frontier(P::W, |out| {
                for state in states.range(current) {
                    out.put(state?.as_ref())?;
                }
                Ok(())
            })
        })? {
            Boundary::Continue => Ok(None),
            Boundary::Pause => Ok(Some(SearchExit::Bfs(BfsExit::Paused(Checkpoint {
                sequence: ck.sequence()?,
                roots: self.prefix.inserted,
                frontier: cursor.level,
            })))),
            Boundary::Unanswered(why) => Ok(Some(why.into_stop(Progress::Unavailable))),
        }
    }

    /// Goes on from a saved v2 checkpoint, restoring visited keys, lineage, and the current
    /// frontier level directly. An exit where the store has no room for the visited set
    fn recover(&mut self, saved: &Loaded, cursor: &mut Cursor) -> Result<Option<SearchExit>> {
        let meta = P::meta();
        let (totals, width) = (*saved.totals(), saved.states());
        ensure!(!self.request.seen_states, "checkpoint recovery does not support specs that inspect seen states");
<<<<<<< HEAD
        ensure!(self.storage.graph.is_none(), "checkpoint recovery requires a safety search without full graph capture");
        ensure!(saved.tot.init == self.prefix.inserted, "checkpoint Init differs");
||||||| 3e86a7b80
        ensure!(!self.storage.graph, "checkpoint recovery requires a safety search without full graph capture");
        ensure!(saved.tot.init == self.prefix.inserted, "checkpoint Init differs");
=======
        ensure!(!self.storage.graph, "checkpoint recovery requires a safety search without full graph capture");
        ensure!(totals.init == self.prefix.inserted, "checkpoint Init differs");
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        ensure!(
            totals.depth >= 1
                && totals.distinct >= width.get()
                && totals.distinct >= totals.init
                && totals.generated_all >= self.prefix.emitted
                && totals.widest_level >= width.get().max(totals.init),
            "corrupt checkpoint totals"
        );
        let level_start = usize::try_from(totals.distinct - width.get())?;

        // reset the table seeded by Init and restore the full checkpoint visited set
        *self.table = Visited::new::<P>(self.storage, Numbering::KeysAlone)?;
        if let Err(stop) = self.table.restore_checkpoint(saved) {
            return full(stop).map(Some);
        }

        // restore lineage and verify its roots match Init
        let lineage_spill = self.storage.lineage_spill();
        let lineage = Lineage::load(saved, lineage_spill.as_ref())?;
        ensure!(
            lineage.len() == totals.distinct && lineage.roots() == totals.init,
            "checkpoint lineage differs from totals"
        );
        for id in 0..lineage.roots() {
            ensure!(lineage.root_ordinal(id) == self.lineage.root_ordinal(id), "checkpoint Init roots differ");
        }
        self.lineage = lineage;
        if meta.runtime.is_some() {
            crate::rt::recover_lines(saved.read_lines()?.as_deref())?;
        }

        // restore the current frontier level at `level_start..totals.distinct`
        let state_spill = self.storage.state_spill();
        self.seen.states = Discovered::from_offset(level_start, state_spill.as_ref())?;
        saved.read_frontier(P::W, |words| {
            for state_words in words.chunks_exact(P::W) {
                let state = P::load(state_words);
                for i in 0..meta.var_names.len() {
                    P::decode_var(&state, i)?;
                }
                ensure!(
                    self.table.contains(self.table.key::<P>(&state))?,
                    "checkpoint frontier state absent from visited set"
                );
                self.seen.states.push(&state)?;
            }
            Ok(())
        })?;
        ensure!(self.seen.states.len() as u64 == totals.distinct, "incomplete checkpoint frontier");

        let level = std::num::NonZeroU64::new(totals.depth).ok_or_else(|| eyre!("invalid checkpoint depth"))?;
        cursor.level = BfsFrontier {
            initial: self.prefix.emitted,
            generated: totals.generated_all,
            distinct: totals.distinct,
            width,
            level,
        };
        cursor.dequeued = 0;
        cursor.change = ExpansionDelta::default();
        cursor.totals = WorkerStop {
            initial: self.prefix.emitted,
            generated: totals.generated_all,
            distinct: totals.distinct,
            queue: width.get(),
            diameter: totals.depth,
        };
<<<<<<< HEAD
        if let Err(stop) = self.table.start_level(cursor.end()) {
            return full(stop).map(Some);
        }
        self.seen.tally = Tally { roots: saved.tot.init, kept: saved.tot.gen_in, widest: saved.tot.widest };
||||||| 3e86a7b80
        self.table.start_level(cursor.end());
        self.seen.tally = Tally { roots: saved.tot.init, kept: saved.tot.gen_in, widest: saved.tot.widest };
=======
        self.table.start_level(cursor.end());
        self.seen.tally = Tally { roots: totals.init, kept: totals.generated_in_model, widest: totals.widest_level };
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        Ok(None)
    }
}

#[cfg(test)]
mod tests {
    use std::num::NonZeroUsize;

    use super::*;
    use crate::Storage;
    use crate::search::test_support::{Models, family::Params};
    use crate::generated::Registry;

    #[test]
    fn rows_built_ahead_keep_the_family_cursor_of_each_build() {
        assert_eq!(Models::NAMES, &["family", "pruned"]);
        let storage = Storage::default().resolve().unwrap();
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
<<<<<<< HEAD
            let mut ahead = Ahead::new(quiet);
            let table = Visited::new::<Params>(&storage, Numbering::Numbered).unwrap();
            // one row a chunk, as where the builds of a row fill it
            ahead.prepare::<Params>(&mut pool, &seen, &table, 0..2, usize::MAX).unwrap();
            assert_eq!(ahead.chunks.len(), 2);
            for row in 0..2 {
                ahead.prepare::<Params>(&mut pool, &seen, &table, row..2, usize::MAX).unwrap();
||||||| 3e86a7b80
            let mut ahead = Ahead::new(quiet);
            ahead.prepare::<Params>(&mut pool, &seen, 0..2).unwrap();
            assert_eq!(ahead.ready.len(), 2);
            for _ in 0..2 {
=======
            let mut ahead = Ahead::new();
            ahead.prepare::<Params>(&mut pool, &seen, 0..2).unwrap();
            assert_eq!(ahead.ready.len(), 2);
            for _ in 0..2 {
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
                let mut actual = Vec::new();
                let walked = ahead.walk(&mut |b| {
                    actual.push((b.slot, b.cursor.to_vec(), b.copies));
                    false
                });
                assert_eq!((walked, &actual), (end, &expected));
            }
            assert_eq!(ahead.walk(&mut |_| false), OrderedWalk::Missing);
            ahead.prepare::<Params>(&mut pool, &seen, &table, 0..2, 1).unwrap();
            assert_eq!(ahead.chunks.len(), 1);
            for (_, walked) in &mut ahead.chunks[0].rows {
                *walked = OrderedWalk::Malformed;
            }
            assert_eq!(ahead.walk(&mut |_| true), OrderedWalk::Walked(1));
            assert_eq!(ahead.walk(&mut |_| false), OrderedWalk::Malformed);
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
        }.resolve().unwrap();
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

    /// Deep chain 0 -> 1 -> ... -> 1200 where 1200 violates `Inv`, exercising level dropping
    /// and deep lineage replay (> 1000 steps) into a Wire v8 `StopPath`
    struct DeepViolation;

    impl Spec for DeepViolation {
        const W: usize = 1;
        type St = [u64; 1];
        type Fp = u64;

        fn meta() -> &'static crate::generated::SpecMeta {
            use crate::generated::{InitReplay, LiveMeta, ModelCode, SpecMeta};
            static META: SpecMeta = SpecMeta {
                name: "deep_violation",
                code: ModelCode::Generated(b"deep_violation"),
                check_deadlock: false,
                symmetry: false,
                init_generated: 1,
                init_error: None,
                view: false,
                invariant_names: &["Inv"],
                inv_one_code: true,
                var_names: &["x"],
                slot_names: &["Inc"],
                tlc_action_ids: &[0],
                init_pruned: &[],
                init_replay: InitReplay::Indexed(&[]),
                pruned_checks: false,
                dense_key_bits: 0,
                live: LiveMeta {
                    on: false,
                    state_atoms: 0,
                    step_atoms: 0,
                    atom_names: &[],
                    fair: &[],
                    init: &[],
                    action: &[],
                    checks: &[],
                    tableau: None,
                    solutions: &[],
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
            if s[0] < 1200 {
                sink.generated();
                sink.emit(&[s[0] + 1]);
                1
            } else {
                0
            }
        }

        fn invariants_hold(s: &Self::St) -> u32 {
            u32::from(s[0] == 1200)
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

        fn live_state(_: &Self::St, _: bool, _: &mut [u64]) -> u32 {
            0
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
            0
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
            if s[0] < 1200 {
                let next = [s[0] + 1];
                let _ = visit(OrderedBuild { slot: 0, copies: 1, cursor: &[0], outcome: BuildOutcome::Kept, state: &next });
                OrderedWalk::Walked(1)
            } else {
                OrderedWalk::Walked(0)
            }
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
    fn estimated_fanout_uses_cumulative_expanded_rows_across_checkpoint_resume() {
        assert_eq!(estimated_fanout(1, 1, 0), 4);
        // after resuming a checkpoint with 10,000 prior expanded rows and 50,001 generated states,
        // the fanout estimate divides by cumulative `expanded` rather than rows since resume
        assert_eq!(estimated_fanout(50_001, 1, 10_000), 6);
        assert_eq!(estimated_fanout(50_006, 1, 10_001), 6);
    }

    #[test]
    fn deep_trace_drops_expanded_levels_and_rebuilds_stop_path_from_lineage() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let storage = Storage {
            table: crate::storage::Table::Exact,
            workers: NonZeroUsize::new(2),
            ..Default::default()
        }.resolve().unwrap();
        let request = Request {
            startup: claim::StartupId::fresh(),
            execution: claim::ExecutionId::fresh(),
            encoding: claim::Encoding::Scalar,
            model: "deep_violation".to_owned().try_into().unwrap(),
            words: 1.try_into().unwrap(),
            deadlock: false,
            liveness: false,
            seen_states: false,
            search: claim::Search::Bfs,
        };
        let mut seen = Discoveries::<DeepViolation>::new(&storage).unwrap();
        let exit = crate::search::run_sized(
            &mut seen,
            &request,
            &storage,
            crate::search::Properties::Checked,
            crate::search::InitEvidence::Strict,
            None,
        )
        .unwrap();
        assert!(seen.states.dropped() >= 1199, "expected expanded levels dropped, got {}", seen.states.dropped());
        assert!(seen.states.get(0).is_err(), "dropped root must no longer be readable from frontier");
        let claim = claim::ExitClaim::new(request, exit).expect("valid Wire v8 StopPath claim");
        let SearchExit::Bfs(BfsExit::ExpansionStop(stop)) = claim.outcome() else {
            panic!("expected ExpansionStop, got {:?}", claim.outcome());
        };
        assert_eq!(stop.path.root, 0);
        assert_eq!(stop.path.root_state, vec![0]);
        assert_eq!(stop.path.steps.len(), 1199);
        assert_eq!(stop.path.end_state(), &[1199]);
        assert_eq!(stop.path.last.parent, 1199);
        assert_eq!(stop.path.last.emissions.len(), 1);
        assert_eq!(stop.path.last.emissions[0].candidate.state, vec![1200]);
    }
}
