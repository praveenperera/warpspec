//! The parallel part of the search: rows of one level expanded together, with the counts and
//! discoveries one worker would have made of them
//!
//! It never reports a failure. It settles the rows before the first one that may fail, a
//! suspect, and leaves that one to the ordered walk ([`super::row`]), which decides it against
//! the state one worker would have had there. A suspect may turn out to pass

use std::ops::Range;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicUsize, Ordering};
use std::sync::{Mutex, OnceLock, PoisonError};

use color_eyre::eyre::{Report, Result, eyre};
use warpspec_abi::CapacityKind;
use warpspec_store::packed::{Block, Packer};
use warpspec_store::spill::{Entry as Filed, FindScratch};

use super::claims::{Claim, MAX_ROWS, Pos, Slot, SpanClaims};
use super::direct::Direct;
use super::frontier::{BLOCK, Discovered, Packed};
use super::lineage::Lineage;
use super::orbits::{raises, scratch};
use super::pool::Pool;
use super::visited::{IndexStop, Room, Visited};
use crate::check_order::eval_action_props;
use crate::generated::{Fp128, GenSink, Spec};
use crate::liveness::claim::{EdgeLayout, Found, Next, Prepared, Recorder, Steps};
use crate::rt::Readings;

/// Successors a worker looks up together
const BATCH: usize = 64;
/// Target successors per piece when splitting a span across multiple workers: small enough to
/// keep all workers busy on high-fanout states, large enough to keep lookup batches full
const PIECE_SUCCESSORS: usize = 1024;
/// Target pieces per active worker to absorb per-state fanout skew across a span
const PIECES_PER_WORKER: usize = 8;
/// Floor on expected successors per piece so short spans do not over-fragment
const MIN_PIECE_SUCCESSORS: usize = 256;
/// How far ahead a commit fetches the slots it writes
const AHEAD: usize = 16;
/// Keys a worker remembers from the span, to pass over a repeat of its own
const RECENT: usize = 1 << 12;
/// No suspect row
const NONE: u32 = u32::MAX;

/// How much work a span holds, which changes how fast a search is and nothing else
#[derive(Clone, Copy, Debug)]
pub(crate) struct Sizes {
    /// Slots of the claims table
    pub(crate) claims: u32,
    /// Successors a span aims for
    pub(crate) successors: usize,
    /// Successors one thread is done with before others would have begun
    pub(crate) small: usize,
}

impl Sizes {
    /// Spans large enough that little time goes to waiting for the last worker, whose
    /// successors, `bytes` bytes each, stay small beside a memory `budget`
    fn new(workers: usize, bytes: usize, budget: Option<u64>) -> Self {
        const CLAIMS: usize = 1 << 14;
        const BYTES: u64 = 32 << 20;
        let most = budget.map_or(BYTES, |ram| (ram / 4).min(BYTES)) as usize / bytes;
        let claims = (workers * CLAIMS).min(most.max(256) * 2).next_power_of_two();
        Self { claims: claims as u32, successors: (claims / 2).min(most).max(1), small: 1 << 11 }
    }

    /// Spans as large as the `budget` allows, for a store in files. Looking up a span's keys in
    /// order reads each block of a file once, so the more keys the fewer reads each takes
    fn filed(self, bytes: usize, budget: u64) -> Self {
        const BYTES: u64 = 64 << 20;
        // two slots of the claims table for each successor, wide ones at most
        const CLAIMS: usize = 64;
        let most = ((budget / 4).min(BYTES) as usize / (bytes + CLAIMS)).max(self.successors);
        Self { claims: (most * 2).next_power_of_two().max(self.claims as usize) as u32, successors: most, ..self }
    }
}

/// Counts of rows settled together
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Counts {
    pub(crate) generated: u64,
    /// Those the constraints kept
    pub(crate) kept: u64,
    /// The new states among them
    pub(crate) inserted: u64,
}

impl Counts {
    pub(crate) fn add(&mut self, other: Self) {
        self.generated += other.generated;
        self.kept += other.kept;
        self.inserted += other.inserted;
    }
}

/// What a request checks on each row
#[derive(Clone, Copy, Debug)]
pub(crate) struct Checks {
    pub(crate) deadlock: bool,
    /// Whether the cfg has `[][A]_v` conjuncts to check on each step
    pub(crate) actions: bool,
    /// Whether equal keys are equal states, so any of them shows whether an invariant holds
    pub(crate) plain: bool,
    /// Whether the search by orbits makes TLC's liveness step, whose atoms may raise
    pub(crate) orbits: bool,
}

/// Rows settled from the start of what was asked for
pub(crate) struct Settled<St> {
    pub(crate) rows: usize,
    pub(crate) counts: Counts,
    /// Counts before the last settled row (valid when `rows > 0`)
    pub(crate) last_before: Counts,
    pub(crate) end: End<St>,
}

/// Why no row past the settled ones is
pub(crate) enum End<St> {
    /// The rows ran out
    Clean,
    /// The next row may fail
    Suspect,
    /// The next row passes its checks, and TLC's liveness step on it, which is made, stops the
    /// search
    Stepped(Result<Next<St>>),
}

/// The search a span moves on
pub(crate) struct Progress<'a, P: Spec> {
    pub(crate) states: &'a mut Discovered<P>,
    pub(crate) visited: &'a mut Visited,
    pub(crate) lineage: &'a mut Lineage,
    /// The liveness graph and how many states Init made
    pub(crate) live: Option<(&'a mut Recorder<P>, u64)>,
}

/// A successor that was the first with its key when a worker claimed it
struct Candidate<St> {
    at: Pos,
    slot: Slot,
    key: Fp128,
    state: St,
}

/// A step the liveness graph records
struct Edge<St> {
    state: St,
    to: To,
}

/// The discovery a step reached
enum To {
    Known(u64),
    Claimed(Slot),
    /// A state the claims had no room for, whose row is suspect
    Lost,
}

impl To {
    fn discovery(&self, claims: &SpanClaims) -> Result<u32> {
        match *self {
            Self::Known(id) => Ok(u32::try_from(id)?),
            Self::Claimed(slot) => claims.numbered(slot).ok_or_else(|| eyre!("checker error: a step to a state with no number")),
            Self::Lost => Err(eyre!("checker error: a step to a state that was never claimed")),
        }
    }
}

/// A piece of the span one worker expanded
struct Piece {
    /// Its place among the span's pieces, and its first row in the span
    index: usize,
    first: u32,
    /// Its counts before each row and at its end, in [`Worker::rows`]
    rows: Range<usize>,
    found: Range<usize>,
    /// Where its steps start, in [`Worker::edges`], and with the stuttering ones, in
    /// [`Worker::steps`]
    edges: usize,
    steps: usize,
    /// Where its states start, in [`Worker::sources`]
    sources: usize,
}

/// The candidates of a piece that were first with their keys, by their place in it
#[derive(Default)]
struct Won {
    at: Vec<u32>,
    /// Their atoms, for a liveness graph
    atoms: Found,
}

/// Maximum rows per work piece for a span of `rows` states with expected `fanout` successors
/// each across `active_workers` workers. Single-worker spans keep full frontier blocks to avoid
/// extra block decodes and seals; multi-worker spans size pieces by successors and balance
/// them across active workers
fn piece_rows(rows: usize, fanout: usize, active_workers: usize) -> usize {
    if active_workers <= 1 || rows <= 1 {
        return BLOCK;
    }
    let fanout = fanout.max(1);
    let by_successors = (PIECE_SUCCESSORS / fanout).max(1);
    let per_worker = (rows / active_workers).max(1);
    let min_rows = (MIN_PIECE_SUCCESSORS / fanout).max(1).min(per_worker);
    let target_pieces = active_workers.saturating_mul(PIECES_PER_WORKER).max(1);
    let by_balance = (rows / target_pieces).max(min_rows);
    by_successors.min(by_balance).clamp(1, BLOCK)
}

/// Splits `rows` into ordered pieces of at most `max_rows` states, aligning to packed frontier
/// block boundaries whenever whole adjacent blocks fit inside the piece budget
fn plan_pieces<P: Spec>(states: &Discovered<P>, rows: Range<usize>, max_rows: usize) -> Vec<Range<usize>> {
    let max_rows = max_rows.max(1);
    let mut pieces = Vec::new();
    let mut at = rows.start;
    while at < rows.end {
        let limit = rows.end.min(at.saturating_add(max_rows));
        let first_end = states.piece(at);
        let mut end = if first_end > at { first_end.min(limit) } else { limit };
        while end < limit {
            let next = states.piece(end).min(rows.end);
            if next <= end || next > limit {
                break;
            }
            end = next;
        }
        pieces.push(at..end);
        at = end;
    }
    pieces
}

/// What a piece added to the search
#[derive(Default)]
struct Kept {
    /// New states inserted by rows strictly before the last settled row
    before_last: u64,
    inserted: u64,
    /// `(parent_row, kept_ordinal)` for each new discovery in piece order
    lineage: Vec<(u64, u64)>,
    blocks: Vec<Block>,
    /// Their keys, for a store that files them
    filed: Vec<Filed>,
    /// Keys that could not fit into an in-memory compact set before spilling
    missed: Vec<Filed>,
    /// Why the store could not take them all
    full: Option<CapacityKind>,
}

/// One worker's part of a span, whose buffers the next span uses again. Workers write theirs
/// all the time, so no two share a pair of cache lines
#[repr(align(128))]
struct Worker<P: Spec> {
    parents: Vec<P::St>,
    found: Vec<Candidate<P::St>>,
    /// Counts before each row of a piece, and at its end
    rows: Vec<Counts>,
    pieces: Vec<Piece>,
    batch: Batch<P::St>,
    /// Those of the batch no earlier span discovered
    fresh: Vec<usize>,
    /// Keys met in the span by their low bits. A worker takes rows in order, so its own earlier
    /// meeting of a key always comes first
    recent: Box<[Fp128]>,
    /// The expanded states, and their steps and atoms, for a liveness graph
    sources: Vec<P::St>,
    edges: Vec<Edge<P::St>>,
    steps: Steps,
    prepared: Prepared,
    packer: Packer,
    bits: Vec<u64>,
    scratch: FindScratch,
    /// Keys to look up in a store of files, in order, each beside its place in `found`, and the
    /// claims of those it holds
    wanted: Vec<(Fp128, u32)>,
    keys: Vec<Fp128>,
    known: Vec<Slot>,
    /// The first row this worker cannot settle, and whether the claims were full
    suspect: u32,
    full: bool,
    failed: Option<Report>,
}

struct Batch<St> {
    keys: Vec<Fp128>,
    states: Vec<(Pos, St)>,
}

/// A value every worker writes, away from those they only read
#[repr(align(128))]
struct Apart<T>(T);

/// Where workers read the states they expand
enum Parents<'a, P: Spec> {
    Packed(&'a Packed),
    /// Read ahead from pages, which only one thread reads, from this state on
    Loaded(usize, Vec<P::St>),
}

impl<P: Spec> Parents<'_, P> {
    fn read(&self, ids: Range<usize>, out: &mut Vec<P::St>) -> Result<()> {
        match self {
            Self::Packed(packed) => packed.read::<P>(ids, out),
            Self::Loaded(first, states) => {
                out.clear();
                out.extend_from_slice(&states[ids.start - first..ids.end - first]);
                Ok(())
            }
        }
    }
}

/// What the workers of one span share
struct Shared<'a, P: Spec> {
    parents: &'a Parents<'a, P>,
    visited: &'a Visited,
    claims: &'a SpanClaims,
    checks: Checks,
    /// Whether a liveness graph records every step
    live: bool,
    /// What a model that reads the run may read on a worker
    lent: Option<&'a Readings>,
    /// The first row found suspect so far, past which no work counts
    cut: &'a Apart<AtomicU32>,
}

/// `f` with no more of the run in reach than `lent`, for a model that reads it
fn lend<T>(lent: Option<&Readings>, f: impl FnOnce() -> T) -> T {
    match lent {
        Some(readings) => readings.lend(f),
        None => f(),
    }
}

/// Whether the model asked for an effect, which only a row walked in order may have
#[inline(always)]
fn refused(lent: Option<&Readings>) -> bool {
    lent.is_some() && crate::rt::refused()
}

/// Expands rows of a level on every worker
pub(crate) struct Spans<P: Spec> {
    max_workers: usize,
    workers: Vec<Mutex<Worker<P>>>,
    claims: Option<SpanClaims>,
    sizes: Sizes,
    /// Successors a span aims for, fewer after one row found the claims full
    target: usize,
    /// Recent observed successors per settled row, adapting faster than cumulative averages
    observed_fanout: Option<usize>,
    /// Whether the sizes are those the caller set, or for a store in files
    fixed: bool,
    wide: bool,
    direct: Direct<P>,
}

fn held<T>(slot: &mut Mutex<T>) -> &mut T {
    slot.get_mut().unwrap_or_else(PoisonError::into_inner)
}

impl<P: Spec> Spans<P> {
    /// Worker buffers and the claims table are allocated lazily on the first parallel span so
    /// bitmap and serial-direct searches pay nothing for them
    pub(crate) fn new(workers: usize, visited: &Visited, sizes: Option<Sizes>) -> Result<Self> {
        let fixed = sizes.is_some();
        let sizes = sizes.unwrap_or_else(|| Sizes::new(workers, size_of::<Candidate<P::St>>(), visited.budget()));
        Ok(Self {
            max_workers: workers,
            workers: Vec::new(),
            claims: None,
            sizes,
            target: sizes.successors,
            observed_fanout: None,
            fixed,
            wide: visited.wide(),
            direct: Direct::new(),
        })
    }

    /// Updates the recent fanout estimate from a settled batch of `rows` rows that generated
    /// `generated` successors
    fn observe_fanout(&mut self, rows: usize, generated: u64) {
        if rows == 0 {
            return;
        }
        let actual = usize::try_from(generated.div_ceil(rows as u64)).unwrap_or(usize::MAX).max(1);
        self.observed_fanout = Some(match self.observed_fanout {
            Some(prev) if rows >= 16 => (prev / 4).saturating_add(actual - actual / 4).max(1),
            Some(prev) => (prev / 2).saturating_add(actual.div_ceil(2)).max(1),
            None => actual,
        });
    }

    fn new_worker() -> Mutex<Worker<P>> {
        Mutex::new(Worker {
            parents: Vec::new(),
            found: Vec::new(),
            rows: Vec::new(),
            pieces: Vec::new(),
            batch: Batch { keys: Vec::with_capacity(BATCH), states: Vec::with_capacity(BATCH) },
            fresh: Vec::with_capacity(BATCH),
            // allocated on first non-liveness expand so liveness and unused workers pay nothing
            recent: Box::default(),
            sources: Vec::new(),
            edges: Vec::new(),
            steps: Steps::default(),
            prepared: Prepared::new(),
            packer: Packer::new(P::W),
            bits: scratch::<P>(),
            scratch: FindScratch::default(),
            wanted: Vec::new(),
            keys: Vec::new(),
            known: Vec::new(),
            suspect: NONE,
            full: false,
            failed: None,
        })
    }

    /// Ensures the claims table and at least `active` worker slots exist for a span of `work`
    /// estimated successors, growing the claims table on demand up to `sizes.claims`
    fn prepare_span(&mut self, active: usize, work: usize) -> Result<()> {
        let active = active.clamp(1, self.max_workers);
        if self.workers.len() < active {
            self.workers.resize_with(active, Self::new_worker);
        }
        let want = if self.fixed {
            self.sizes.claims
        } else {
            const MIN_CLAIMS: usize = 1 << 11;
            work.saturating_mul(2).next_power_of_two().clamp(MIN_CLAIMS.min(self.sizes.claims as usize), self.sizes.claims as usize) as u32
        };
        let needs_grow = self.claims.as_ref().is_none_or(|c| c.slots() < want);
        if needs_grow {
            self.claims = Some(SpanClaims::new(want, self.wide)?);
        }
        Ok(())
    }

    /// Settles rows from the front of `rows`, states of the level being expanded. `fanout` is
    /// how many successors a row makes on average. Rows past a stop may be expanded, and rows
    /// before it out of order, so a model that reads the run gets only what it is `lent`: a row
    /// that asks for more, as one that prints does, is suspect and settles nothing
    pub(crate) fn settle(
        &mut self,
        pool: &mut Pool<'_, '_>,
        on: Progress<'_, P>,
        rows: Range<usize>,
        lent: Option<&Readings>,
        fanout: usize,
        checks: Checks,
    ) -> Result<Settled<P::St>, IndexStop> {
        if let Some(budget) = on.visited.budget().filter(|_| on.visited.files() && !self.fixed) {
            self.fixed = true;
            self.sizes = self.sizes.filed(size_of::<Candidate<P::St>>(), budget);
            self.target = self.sizes.successors;
            self.claims = Some(SpanClaims::new(self.sizes.claims, self.wide)?);
        }
        let fanout = self.observed_fanout.unwrap_or_else(|| fanout.max(1));
        let work = rows.len().saturating_mul(fanout);
        let alone = work <= self.sizes.small || (self.max_workers == 1 && on.visited.is_bitmap());
        if alone && on.live.is_none() && on.visited.enters() {
            let settled = lend(lent, || {
                self.direct.settle(pool, on.states, on.visited, on.lineage, rows, lent.is_some(), checks)
            })?;
            self.observe_fanout(settled.rows, settled.counts.generated);
            return Ok(settled);
        }
        let most = (self.target / fanout).clamp(1, MAX_ROWS - 1);
        let rows = rows.start..rows.end.min(rows.start + most);
        let span_work = rows.len().saturating_mul(fanout);
        let workers = work.div_ceil(self.sizes.small.max(1)).clamp(1, self.max_workers);
        self.span(pool, workers, span_work, fanout, on, rows, lent, checks)
    }

    #[allow(clippy::too_many_arguments)]
    fn span(
        &mut self,
        pool: &mut Pool<'_, '_>,
        most: usize,
        span_work: usize,
        fanout: usize,
        on: Progress<'_, P>,
        rows: Range<usize>,
        lent: Option<&Readings>,
        checks: Checks,
    ) -> Result<Settled<P::St>, IndexStop> {
        let Progress { states, visited, lineage, live } = on;
        let active_workers = most.min(self.max_workers).min(rows.len()).max(1);
        let max_rows = piece_rows(rows.len(), fanout, active_workers);
        let pieces = plan_pieces(states, rows.clone(), max_rows);
        self.prepare_span(most.min(pieces.len()), span_work)?;
        let parents = match states.packed() {
            Some(packed) => Parents::Packed(packed),
            None => {
                let mut loaded = Vec::with_capacity(rows.len());
                states.read(rows.clone(), &mut loaded)?;
                Parents::Loaded(rows.start, loaded)
            }
        };
        let cut = Apart(AtomicU32::new(NONE));
        let mut full;
        loop {
            cut.0.store(NONE, Ordering::Relaxed);
            let claims = self.claims.as_ref().expect("claims prepared above");
            let shared = Shared::<P> { parents: &parents, visited, claims, checks, live: live.is_some(), lent, cut: &cut };
            self.generate(pool, most, &shared, &pieces);
            full = false;
            for worker in &mut self.workers {
                let worker = held(worker);
                if let Some(e) = worker.failed.take() {
                    return Err(e.into());
                }
                full |= std::mem::take(&mut worker.full);
            }
            let cur_claims = claims.slots();
            // if the lazily-sized claims table overflowed on a sudden fan-out spike while still
            // below `sizes.claims`, grow it and retry the span instead of falling back to an
            // expensive ordered walk
            if full && !self.fixed && cur_claims < self.sizes.claims {
                for worker in &mut self.workers {
                    let worker = held(worker);
                    worker.pieces.clear();
                    worker.found.clear();
                    worker.rows.clear();
                    worker.sources.clear();
                    worker.edges.clear();
                    worker.steps.clear();
                    worker.batch.keys.clear();
                    worker.batch.states.clear();
                    worker.fresh.clear();
                    worker.suspect = NONE;
                }
                let next_slots = cur_claims.saturating_mul(2).min(self.sizes.claims);
                self.claims = Some(SpanClaims::new(next_slots, self.wide)?);
                continue;
            }
            if visited.files() {
                self.resolve(pool, most, &shared);
            }
            break;
        }
        let claims = self.claims.as_ref().expect("claims prepared above");

        // a worker's index beside each of its pieces, in the span's order
        let mut made: Vec<(usize, Piece)> = Vec::with_capacity(pieces.len());
        let mut found = Vec::with_capacity(self.workers.len());
        for (i, worker) in self.workers.iter_mut().enumerate() {
            let worker = held(worker);
            if let Some(e) = worker.failed.take() {
                return Err(e.into());
            }
            made.extend(worker.pieces.drain(..).map(|piece| (i, piece)));
            found.push(std::mem::take(&mut worker.found));
        }
        made.sort_unstable_by_key(|(_, piece)| piece.index);
        self.target = if full { (self.target / 2).max(1) } else { self.target.saturating_mul(2).min(self.sizes.successors) };

        let claimed: u64 = found.iter().map(|found| found.len() as u64).sum();
        let mut room = visited.room(states.len());
        if live.is_some() {
            // its states have 32-bit numbers, the last of which names none
            room.states = room.states.min(u64::from(u32::MAX).saturating_sub(states.len() as u64));
        }
        let won = if !checks.plain || live.is_some() || visited.numbers() || claimed > room.states || room.row != u64::MAX {
            let recorded = live.is_some();
            let active: Vec<usize> = made
                .iter()
                .enumerate()
                .filter_map(|(i, (_, piece))| (!piece.found.is_empty()).then_some(i))
                .collect();
            let mut won: Vec<Won> = (0..made.len()).map(|_| Won::default()).collect();
            if !active.is_empty() {
                let confirmed = pool.map(most.min(active.len()), active.len(), &|_, idx| {
                    let (owner, piece) = &made[active[idx]];
                    lend(lent, || Self::confirm(claims, &found[*owner][piece.found.clone()], checks, recorded, lent, &cut.0))
                });
                for (idx, item) in active.into_iter().zip(confirmed) {
                    won[idx] = item;
                }
            }
            let over = over_limit(&made, &found, &won, room, cut.0.load(Ordering::Relaxed));
            cut.0.fetch_min(over, Ordering::Relaxed);
            Some(won)
        } else {
            None
        };
        let mut limit = cut.0.load(Ordering::Relaxed).min(rows.len() as u32);
        let mut end = if cut.0.load(Ordering::Relaxed) == NONE { End::Clean } else { End::Suspect };
        if let Some((recorder, roots)) = live && let Some(won) = &won {
            let expanded = Expanded { made: &made, found: &found, won };
            expanded.number(claims, states.len() as u64, limit);
            Self::prepare_edges(&self.workers[..most.min(pieces.len())], pool, claims, recorder.layout(), &made, rows.start, limit);
            if let Some((row, step)) = self.record((recorder, roots), claims, &expanded, rows.start, limit) {
                (limit, end) = (row, End::Stepped(step));
            }
        }
        // size growth or spill by the winning states before `limit`, never by losing claims or
        // speculative rows past an earlier suspect
        let (to_insert, first_ids): (u64, Vec<u64>) = match &won {
            Some(won) => {
                let mut total = 0u64;
                let first_ids = (made.iter().zip(won))
                    .map(|((owner, piece), won)| {
                        let first = states.len() as u64 + total;
                        total += won.before(&found[*owner][piece.found.clone()], limit) as u64;
                        first
                    })
                    .collect();
                (total, first_ids)
            }
            None if limit == 0 || !visited.needs_reserve(claimed) => (0, vec![0; made.len()]),
            None => {
                let active: Vec<usize> = made
                    .iter()
                    .enumerate()
                    .filter_map(|(i, (_, piece))| (piece.first < limit && !piece.found.is_empty()).then_some(i))
                    .collect();
                let mut per_piece = vec![0u64; made.len()];
                if !active.is_empty() {
                    let counts = pool.map(most.min(active.len()), active.len(), &|_, idx| {
                        let (owner, piece) = &made[active[idx]];
                        found[*owner][piece.found.clone()]
                            .iter()
                            .filter(|c| c.at.row() < limit && claims.winner(c.slot) == Some(c.at))
                            .count() as u64
                    });
                    for (idx, count) in active.into_iter().zip(counts) {
                        per_piece[idx] = count;
                    }
                }
                let mut total = 0u64;
                let first_ids = per_piece
                    .into_iter()
                    .map(|n| {
                        let first = states.len() as u64 + total;
                        total += n;
                        first
                    })
                    .collect();
                (total, first_ids)
            }
        };
        if to_insert > 0 {
            visited.reserve(Some(pool), to_insert)?;
        }
        let commit = Commit { claims, visited, files: visited.files(), start: rows.start, limit };
        let kept: Vec<OnceLock<Kept>> = made.iter().map(|_| OnceLock::new()).collect();
        let taken: Vec<AtomicBool> = made.iter().map(|_| AtomicBool::new(false)).collect();
        let mut non_empty = 0usize;
        for (i, (_, piece)) in made.iter().enumerate() {
            if piece.found.is_empty() {
                taken[i].store(true, Ordering::Relaxed);
                let _ = kept[i].set(Kept::default());
            } else {
                non_empty += 1;
            }
        }
        if non_empty > 0 {
            let workers = &self.workers;
            pool.share(most.min(non_empty), &|id, took| {
                let packer = &mut id.own(workers).packer;
                // what a worker found is in its own cache, so it takes that first
                for own in [true, false] {
                    for (i, (owner, piece)) in made.iter().enumerate() {
                        if (*owner == id.index()) == own && !taken[i].load(Ordering::Relaxed) && !taken[i].swap(true, Ordering::Relaxed) {
                            took.set(true);
                            let won = won.as_ref().map(|won| &won[i]);
                            let _ = kept[i].set(commit.piece::<P>(piece, &found[*owner][piece.found.clone()], won, first_ids[i], packer));
                        }
                    }
                }
            });
        }

        let mut counts = Counts::default();
        let mut last_before = Counts::default();
        let mut blocks = Vec::with_capacity(made.len());
        let mut filed = Vec::new();
        let mut missed = Vec::new();
        let mut full = None;
        for ((owner, piece), kept) in made.iter().zip(kept) {
            let mut kept = kept.into_inner().ok_or_else(|| eyre!("checker error: a piece of a span was lost"))?;
            let before = &held(&mut self.workers[*owner]).rows[piece.rows.clone()];
            let done = limit.saturating_sub(piece.first).min(before.len() as u32 - 1) as usize;
            if done > 0 {
                last_before = Counts {
                    generated: counts.generated + before[done - 1].generated,
                    kept: counts.kept + before[done - 1].kept,
                    inserted: counts.inserted + kept.before_last,
                };
            }
            counts.add(Counts { inserted: kept.inserted, ..before[done] });
            for (parent, kept_ord) in kept.lineage {
                lineage.push(parent, kept_ord)?;
            }
            blocks.append(&mut kept.blocks);
            filed.append(&mut kept.filed);
            missed.append(&mut kept.missed);
            full = full.or(kept.full);
        }
        for (worker, mut found) in self.workers.iter_mut().zip(found) {
            let worker = held(worker);
            found.clear();
            worker.found = found;
            for slot in worker.known.drain(..) {
                claims.clear(slot);
            }
            worker.rows.clear();
            worker.sources.clear();
            worker.edges.clear();
            worker.steps.clear();
        }
        states.append(blocks)?;
        visited.added(counts.inserted);
        if !filed.is_empty() {
            visited.file(filed)?;
        }
        if let Some(full) = full {
            visited.overflowed(full)?;
            if !missed.is_empty() {
                visited.file(missed)?;
            }
        }
        self.observe_fanout(limit as usize, counts.generated);
        Ok(Settled { rows: limit as usize, counts, last_before, end })
    }

    /// Expands `pieces`, consecutive rows, claiming each new state at its place
    fn generate(&self, pool: &mut Pool<'_, '_>, most: usize, shared: &Shared<'_, P>, pieces: &[Range<usize>]) {
        let (cut, start) = (&shared.cut.0, pieces.first().map_or(0, |ids| ids.start));
        let next = Apart(AtomicUsize::new(0));
        let workers = &self.workers;
        pool.share(most.min(pieces.len()), &|id, took| {
            let mut worker = id.own(workers);
            let mut initialized = false;
            loop {
                let index = next.0.fetch_add(1, Ordering::Relaxed);
                let Some(ids) = pieces.get(index) else { return };
                let first = (ids.start - start) as u32;
                if first >= cut.load(Ordering::Relaxed) {
                    return;
                }
                if !initialized {
                    initialized = true;
                    if !shared.live {
                        if worker.recent.is_empty() {
                            worker.recent = vec![Fp128 { lo: 0, hi: 0 }; RECENT].into();
                        } else {
                            worker.recent.fill(Fp128 { lo: 0, hi: 0 });
                        }
                    }
                    worker.suspect = NONE;
                }
                match lend(shared.lent, || worker.expand(shared, index, first, ids.clone())) {
                    Ok(expanded) => {
                        if expanded {
                            took.set(true);
                        }
                    }
                    Err(e) => {
                        took.set(true);
                        worker.failed.get_or_insert(e);
                        cut.store(0, Ordering::Relaxed);
                        return;
                    }
                }
            }
        });
    }

    /// Looks up the keys the span claimed in a store of files, whose blocks a worker reads once
    /// for all it found there. The claim of a known key then names its discovery and no
    /// candidate
    fn resolve(&self, pool: &mut Pool<'_, '_>, most: usize, shared: &Shared<'_, P>) {
        let workers = &self.workers;
        let active: Vec<usize> = workers
            .iter()
            .enumerate()
            .filter_map(|(i, w)| (!w.lock().unwrap_or_else(PoisonError::into_inner).found.is_empty()).then_some(i))
            .collect();
        if active.is_empty() {
            return;
        }
        // a worker's own list may be long and another's empty, so none is tied to its thread
        let _ = pool.map(most.min(active.len()), active.len(), &|_, idx| {
            let mut worker = workers[active[idx]].lock().unwrap_or_else(PoisonError::into_inner);
            if let Err(e) = lend(shared.lent, || worker.resolve(shared)) {
                worker.failed.get_or_insert(e);
            }
        });
    }

    /// The candidates of a piece that won their keys, with the checks that only the state one
    /// worker keeps decides: one of its class under a VIEW or SYMMETRY. Those past a suspect
    /// row are listed unchecked, for their claims to be cleared
    fn confirm(
        claims: &SpanClaims,
        found: &[Candidate<P::St>],
        checks: Checks,
        live: bool,
        lent: Option<&Readings>,
        cut: &AtomicU32,
    ) -> Won {
        let mut won = Won::default();
        for (i, c) in found.iter().enumerate() {
            if let Some(ahead) = found.get(i + AHEAD) {
                claims.expect_slot(ahead.slot);
            }
            if claims.winner(c.slot) != Some(c.at) {
                continue;
            }
            won.at.push(i as u32);
            if c.at.row() >= cut.load(Ordering::Relaxed) {
                continue;
            }
            if !checks.plain && (P::invariants_hold(&c.state) != 0 || refused(lent)) {
                cut.fetch_min(c.at.row(), Ordering::Relaxed);
            }
            if live {
                won.atoms.push::<P>(&c.state, false);
            }
        }
        won
    }

    fn prepare_edges(
        workers: &[Mutex<Worker<P>>], pool: &mut Pool<'_, '_>, claims: &SpanClaims, layout: EdgeLayout,
        made: &[(usize, Piece)], start: usize, limit: u32,
    ) {
        if limit == 0 {
            return;
        }
        let next = AtomicUsize::new(0);
        let made = &made[..made.partition_point(|(_, p)| p.first < limit)];
        pool.share(workers.len().min(made.len()), &|_, took| loop {
            let owner = next.fetch_add(1, Ordering::Relaxed);
            let Some(worker) = workers.get(owner) else { break };
            let mut worker = worker.lock().unwrap_or_else(PoisonError::into_inner);
            worker.prepared.clear();
            worker.steps.settle();
            for (_, piece) in made.iter().filter(|(w, _)| *w == owner) {
                took.set(true);
                worker.prepare_edges(claims, layout, piece, start, limit);
            }
        });
    }

    /// Commits rows in discovery order up to the first failing liveness step.
    fn record(
        &self,
        (recorder, roots): (&mut Recorder<P>, u64),
        claims: &SpanClaims,
        expanded: &Expanded<'_, P::St>,
        start: usize,
        limit: u32,
    ) -> Option<(u32, Result<Next<P::St>>)> {
        for ((owner, piece), won) in expanded.made.iter().zip(expanded.won) {
            let mut worker = self.workers[*owner].lock().unwrap_or_else(PoisonError::into_inner);
            let Worker { rows, sources, steps, edges, prepared, .. } = &mut *worker;
            let found = &expanded.found[*owner][piece.found.clone()];
            let mut news = won.at.iter().enumerate().peekable();
            for (i, counts) in rows[piece.rows.clone()].windows(2).enumerate() {
                let row = piece.first + i as u32;
                if row >= limit {
                    return None;
                }
                let mut step = || {
                    while let Some((n, &c)) = news.next_if(|(_, c)| found[**c as usize].at.row() == row) {
                        let c = &found[c as usize];
                        // a raised atom of a later state waits for TLC's step on the state that found it
                        recorder.admit_with(&c.state, false, &won.atoms, n)?;
                    }
                    let kept = piece.edges(edges, counts).iter().map(|edge| Ok((edge.to.discovery(claims)?, edge.state)));
                    if P::meta().view {
                        for edge in kept.clone() {
                            let (id, state) = edge?;
                            recorder.alias(id, &state)?;
                        }
                    }
                    let source = start + row as usize;
                    let state = &sources[piece.sources + i];
                    recorder.expanded_with(u32::try_from(source)?, state, (source as u64) < roots, kept, steps, prepared)
                };
                match step() {
                    Ok(Next::Passed) => {}
                    stop => return Some((row, stop)),
                }
            }
        }
        None
    }
}

/// The pieces of a span in order, each beside its worker, with what each worker found and
/// which of them each piece won
struct Expanded<'a, St> {
    made: &'a [(usize, Piece)],
    found: &'a [Vec<Candidate<St>>],
    won: &'a [Won],
}

impl<St> Expanded<'_, St> {
    fn number(&self, claims: &SpanClaims, mut next: u64, limit: u32) {
        for ((owner, piece), won) in self.made.iter().zip(self.won) {
            let found = &self.found[*owner][piece.found.clone()];
            for &i in &won.at {
                let c = &found[i as usize];
                if c.at.row() >= limit {
                    return;
                }
                claims.number(c.slot, next);
                next += 1;
            }
        }
    }
}

impl Piece {
    fn edges<'a, St>(&self, edges: &'a [Edge<St>], counts: &[Counts]) -> &'a [Edge<St>] {
        &edges[self.edges + counts[0].kept as usize..self.edges + counts[1].kept as usize]
    }
}

impl Won {
    /// How many are of rows before `limit`
    fn before<St>(&self, found: &[Candidate<St>], limit: u32) -> usize {
        self.at.partition_point(|&i| found[i as usize].at.row() < limit)
    }
}

/// The first row before `limit` with a new state past what `room` allows, or `limit`
fn over_limit<St>(made: &[(usize, Piece)], found: &[Vec<Candidate<St>>], won: &[Won], room: Room, limit: u32) -> u32 {
    if room.states == u64::MAX && room.row == u64::MAX {
        return limit;
    }
    let rows = made.iter().zip(won).flat_map(|((owner, piece), won)| {
        let found = &found[*owner][piece.found.clone()];
        won.at.iter().map(|&i| found[i as usize].at.row())
    });
    let mut in_row = (NONE, 0);
    for (n, row) in rows.take_while(|&row| row < limit).enumerate() {
        in_row = if in_row.0 == row { (row, in_row.1 + 1) } else { (row, 1) };
        if n as u64 >= room.states || in_row.1 > room.row {
            return row;
        }
    }
    limit
}

/// How the pieces of a span add what they found
struct Commit<'a> {
    claims: &'a SpanClaims,
    visited: &'a Visited,
    files: bool,
    /// The span's first state, and the row it settles up to
    start: usize,
    limit: u32,
}

impl Commit<'_> {
    /// Keeps the states of `found` that were found first, of the rows before the limit, and
    /// empties every claim they hold. They take discovery numbers from `next` on where the
    /// store keeps any
    fn piece<P: Spec>(&self, _piece: &Piece, found: &[Candidate<P::St>], won: Option<&Won>, mut next: u64, packer: &mut Packer) -> Kept {
        let last_row = self.limit.saturating_sub(1);
        let mut kept = Kept {
            before_last: 0,
            inserted: 0,
            lineage: Vec::new(),
            blocks: Vec::new(),
            filed: Vec::new(),
            missed: Vec::new(),
            full: None,
        };
        let expect = |ahead: &Candidate<P::St>| {
            self.claims.expect_slot(ahead.slot);
            self.visited.expect(ahead.key);
        };
        let mut in_block = 0usize;
        let mut keep = |c: &Candidate<P::St>| {
            self.claims.clear(c.slot);
            if c.at.row() >= self.limit {
                return;
            }
            if self.files {
                kept.filed.push((c.key, next));
            } else if let Err(full) = self.visited.insert(c.key, next) {
                kept.full.get_or_insert(full);
                kept.missed.push((c.key, next));
            }
            next += 1;
            packer.push(c.state.as_ref());
            in_block += 1;
            if in_block == BLOCK {
                packer.seal();
                in_block = 0;
            }
            kept.lineage.push((self.start as u64 + u64::from(c.at.row()), c.at.kept()));
            kept.inserted += 1;
            kept.before_last += u64::from(c.at.row() < last_row);
        };
        match won {
            None => {
                for (i, c) in found.iter().enumerate() {
                    if let Some(ahead) = found.get(i + AHEAD) {
                        expect(ahead);
                    }
                    if self.claims.winner(c.slot) == Some(c.at) {
                        keep(c);
                    }
                }
            }
            Some(won) => {
                for (n, &i) in won.at.iter().enumerate() {
                    if let Some(&ahead) = won.at.get(n + AHEAD) {
                        expect(&found[ahead as usize]);
                    }
                    keep(&found[i as usize]);
                }
            }
        }
        if in_block > 0 {
            packer.seal();
        }
        kept.blocks = std::mem::take(&mut packer.blocks);
        kept
    }
}

impl<P: Spec> Worker<P> {
    fn prepare_edges(&mut self, claims: &SpanClaims, layout: EdgeLayout, piece: &Piece, start: usize, limit: u32) {
        let count = (limit - piece.first) as usize;
        for (i, counts) in self.rows[piece.rows.clone()].windows(2).take(count).enumerate() {
            let source = start + piece.first as usize + i;
            let first = piece.steps + counts[0].kept as usize + i;
            let ids = piece.edges(&self.edges, counts).iter().map(|edge| edge.to.discovery(claims));
            self.prepared.push(layout, source, ids, &self.steps, first);
        }
    }

    /// Expands the states `ids`, rows of the span from `first` on. Returns `true` if at least
    /// one row ran before `cut`
    fn expand(&mut self, shared: &Shared<'_, P>, index: usize, first: u32, ids: Range<usize>) -> Result<bool> {
        let mut parents = std::mem::take(&mut self.parents);
        shared.parents.read(ids, &mut parents)?;
        let piece = Piece {
            index,
            first,
            rows: self.rows.len()..0,
            found: self.found.len()..0,
            edges: self.edges.len(),
            steps: self.steps.len(),
            sources: self.sources.len(),
        };
        let mut counts = Counts::default();
        self.rows.push(counts);
        let mut expanded = false;
        for (i, parent) in parents.iter().enumerate() {
            let row = first + i as u32;
            if row >= shared.cut.0.load(Ordering::Relaxed) {
                break;
            }
            expanded = true;
            if shared.live {
                self.sources.push(*parent);
                self.steps.push::<P>(parent, parent);
            }
<<<<<<< HEAD
            let suspect = shared.checks.orbits && raises::<P>(parent, parent, &mut self.bits);
            let mut sink = Sink { worker: self, shared, parent, row, kept: 0, generated: 0, suspect };
||||||| 3e86a7b80
            let mut sink = Sink { worker: self, shared, parent, row, kept: 0, generated: 0, suspect: false };
=======
            if shared.lent.is_some() {
                crate::rt::expand_begin();
            }
            let mut sink = Sink { worker: self, shared, parent, row, kept: 0, generated: 0, suspect: false };
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
            let n = P::successors(parent, false, &mut sink);
            let (kept, generated) = (sink.kept, sink.generated);
            let suspect = sink.suspect || refused(shared.lent);
            if suspect || self.steps.raised() || (shared.checks.deadlock && (n == 0 || generated == 0)) {
                self.suspect(shared, row);
            }
            counts.add(Counts { generated, kept, inserted: 0 });
            self.rows.push(counts);
        }
        if !expanded {
            self.rows.truncate(piece.rows.start);
            self.parents = parents;
            return Ok(false);
        }
        self.look(shared)?;
        self.parents = parents;
        self.pieces.push(Piece { rows: piece.rows.start..self.rows.len(), found: piece.found.start..self.found.len(), ..piece });
        Ok(true)
    }

    fn suspect(&mut self, shared: &Shared<'_, P>, row: u32) {
        if row < self.suspect {
            self.suspect = row;
            shared.cut.0.fetch_min(row, Ordering::Relaxed);
        }
    }

    /// Looks up what the worker was first to claim, and checks the new states among it
    fn resolve(&mut self, shared: &Shared<'_, P>) -> Result<()> {
        let mut wanted = std::mem::take(&mut self.wanted);
        wanted.extend((self.found.iter().enumerate()).filter(|(_, c)| shared.claims.winner(c.slot) == Some(c.at)).map(|(i, c)| (c.key, i as u32)));
        wanted.sort_unstable();
        self.keys.clear();
        self.keys.extend(wanted.iter().map(|&(key, _)| key));
        let (found, known) = (&self.found, &mut self.known);
        shared.visited.look_sorted(&self.keys, &mut self.scratch, |i, id| {
            let slot = found[wanted[i].1 as usize].slot;
            shared.claims.number(slot, id);
            known.push(slot);
        })?;
        wanted.clear();
        self.wanted = wanted;
        if shared.checks.plain {
            for c in &self.found {
                let row = c.at.row();
                if row < shared.cut.0.load(Ordering::Relaxed)
                    && shared.claims.winner(c.slot) == Some(c.at)
                    && (P::invariants_hold(&c.state) != 0 || refused(shared.lent))
                {
                    shared.cut.0.fetch_min(row, Ordering::Relaxed);
                }
            }
        }
        Ok(())
    }

    /// Claims the successors of the batch no earlier span discovered. A store in files is
    /// [looked up](Self::resolve) once the span has claimed them all
    fn look(&mut self, shared: &Shared<'_, P>) -> Result<()> {
        let mut batch = std::mem::replace(&mut self.batch, Batch { keys: Vec::new(), states: Vec::new() });
        let mut fresh = std::mem::take(&mut self.fresh);
        let edges = self.edges.len();
        let mut unnumbered = false;
        let filed = shared.visited.files();
        if filed {
            fresh.extend(0..batch.keys.len());
            if shared.live {
                self.edges.extend(batch.states.iter().map(|&(_, state)| Edge { state, to: To::Lost }));
            }
        }
        let keys = if filed { &[][..] } else { &batch.keys[..] };
        shared.visited.look(keys, &mut self.scratch, |i, known| {
            if shared.live {
                let to = match known {
                    Some(Some(id)) => To::Known(id),
                    Some(None) | None => To::Lost,
                };
                unnumbered |= known == Some(None);
                self.edges.push(Edge { state: batch.states[i].1, to });
            }
            if known.is_none() {
                shared.claims.expect(batch.keys[i]);
                fresh.push(i);
            }
        })?;
        if unnumbered {
            return Err(eyre!("checker error: a liveness graph over a store with no discovery numbers"));
        }
        for i in fresh.drain(..) {
            let (key, (at, state)) = (batch.keys[i], &batch.states[i]);
            let slot = match shared.claims.claim(key, *at) {
                Claim::First(slot) => {
                    if !filed && shared.checks.plain && (P::invariants_hold(state) != 0 || refused(shared.lent)) {
                        self.suspect(shared, at.row());
                    }
                    self.found.push(Candidate { at: *at, slot, key, state: *state });
                    slot
                }
                Claim::Seen(slot) => slot,
                Claim::Full => {
                    self.full = true;
                    self.suspect(shared, at.row());
                    continue;
                }
            };
            if shared.live {
                self.edges[edges + i].to = To::Claimed(slot);
            }
        }
        batch.keys.clear();
        batch.states.clear();
        (self.batch, self.fresh) = (batch, fresh);
        Ok(())
    }
}

/// Counts a row's successors and gathers those to look up
struct Sink<'a, 'b, P: Spec> {
    worker: &'a mut Worker<P>,
    shared: &'a Shared<'b, P>,
    parent: &'a P::St,
    row: u32,
    kept: u64,
    generated: u64,
    suspect: bool,
}

impl<P: Spec> GenSink<P::St> for Sink<'_, '_, P> {
    #[inline(always)]
    fn generated(&mut self) {
        self.generated += 1;
    }

    #[inline(always)]
    fn emit(&mut self, s: &P::St) {
        let at = Pos::new(self.row, self.kept);
        self.kept += 1;
        // a full batch is checked below, whose states earlier rows may have made
        self.suspect |= refused(self.shared.lent);
        let Some(at) = at.filter(|_| !self.suspect) else {
            self.suspect = true;
            return;
        };
        if self.shared.checks.actions && eval_action_props::<P>(self.parent, s, &mut self.worker.bits).is_some() {
            self.suspect = true;
            return;
        }
        // the states of one orbit share a key, but not their atoms
        if self.shared.checks.orbits && raises::<P>(self.parent, s, &mut self.worker.bits) {
            self.suspect = true;
            return;
        }
        let key = self.shared.visited.key::<P>(s);
        if refused(self.shared.lent) {
            self.suspect = true;
            return;
        }
        if self.shared.live {
            // the graph keeps every step, the repeated ones too
            self.worker.steps.push::<P>(self.parent, s);
        } else {
            let recent = &mut self.worker.recent[key.lo as usize % RECENT];
            if *recent == key {
                return;
            }
            *recent = key;
        }
        self.shared.visited.expect(key);
        self.worker.batch.keys.push(key);
        self.worker.batch.states.push((at, *s));
        if self.worker.batch.keys.len() == BATCH {
            if let Err(e) = self.worker.look(self.shared) {
                self.worker.failed.get_or_insert(e);
            }
            // a full claims table sends this row to a retry or ordered walk.
            // keep counting but skip the remaining probes for the discarded row
            self.suspect = self.worker.suspect <= self.row;
        }
    }

    fn overflow(&mut self) {
        self.suspect = true;
    }

    fn pruned(&mut self, _: u32) {
        self.suspect = true;
    }
}

#[cfg(test)]
mod tests {
    use std::num::NonZeroUsize;

    use warpspec_abi::wire::claim::{BfsExit, Encoding, ExecutionId, ExpansionFault, Request, Search, SearchExit, StartupId, SuccessorCheck};
    use warpspec_abi::wire::VisitedIndex;

    use super::*;
    use crate::generated::{
        BuildOutcome, InitReplay, LiveMeta, ModelCode, Narrow, OrderedBuild, OrderedWalk, OverflowAction, SpecMeta,
    };
    use crate::search::{Discoveries, InitEvidence, Properties, run_sized};
    use crate::storage::{Storage, Table};
    use crate::Memory;
    use crate::trace::PrunedChecks;

    /// Level 1 has rows 1..=64; row 1 produces a failing state (setting `limit == 0`), while rows
    /// 2..=64 each produce 64 distinct passing states (> 4000 speculative candidates, past the
    /// initial table's growth/spill threshold)
    struct SpeculativeFail;

    impl Spec for SpeculativeFail {
        const W: usize = 1;
        type St = [u64; 1];
        type Fp = u64;

        fn meta() -> &'static SpecMeta {
            static META: SpecMeta = SpecMeta {
                name: "speculative_fail",
                code: ModelCode::Generated(b"speculative_fail"),
                check_deadlock: false,
                symmetry: false,
                init_generated: 1,
                init_error: None,
                view: false,
                invariant_names: &["Inv"],
                inv_one_code: true,
                var_names: &["x"],
                slot_names: &["Step"],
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

        fn successors<K: GenSink<Self::St>>(s: &Self::St, _: bool, sink: &mut K) -> u32 {
            match s[0] {
                0 => {
                    for x in 1..=64u64 {
                        sink.generated();
                        sink.emit(&[x]);
                    }
                    64
                }
                1 => {
                    sink.generated();
                    sink.emit(&[999_999]);
                    1
                }
                x if (2..=64).contains(&x) => {
                    let base = x * 100;
                    for k in 0..64u64 {
                        sink.generated();
                        sink.emit(&[base + k]);
                    }
                    64
                }
                _ => 0,
            }
        }

        fn invariants_hold(s: &Self::St) -> u32 {
            u32::from(s[0] == 999_999)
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

        fn narrow<V: Narrow<Self>>(v: V) -> Option<V::Out> {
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
            let mut count = 0u32;
            let mut emit = |x: u64| {
                let cursor = [u64::from(count)];
                let state = [x];
                count += 1;
                visit(OrderedBuild { slot: 0, copies: 1, cursor: &cursor, outcome: BuildOutcome::Kept, state: &state })
            };
            match s[0] {
                0 => {
                    for x in 1..=64u64 {
                        if emit(x) {
                            break;
                        }
                    }
                }
                1 => {
                    emit(999_999);
                }
                x if (2..=64).contains(&x) => {
                    let base = x * 100;
                    for k in 0..64u64 {
                        if emit(base + k) {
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

        fn overflow_action(_: &Self::St, _: PrunedChecks) -> Option<OverflowAction> {
            None
        }

        fn decode_overflow_var(_: &Self::St, _: PrunedChecks, _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }
    }

    #[test]
    fn failed_first_row_does_not_reserve_or_spill_speculative_later_rows() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // initial Narrow table is 4096 * 16 = 64 KiB; `index_spill` gets half of `ram` (128 KiB),
        // which fits the initial table (and 0 new states from limit == 0) but would spill
        // (peak 192 KiB >= 128 KiB) if the ~4000 speculative candidates from rows 2..=64 triggered
        // reserve before `limit` was applied. Using a regular file path as the spill directory
        // ensures any spill attempt fails immediately with an I/O error. `resolve` would refuse
        // that path before the search
        let sentinel = std::env::temp_dir().join(format!("warpspec-no-spill-{}", std::process::id()));
        std::fs::write(&sentinel, b"not-a-dir").unwrap();
        let storage = Storage {
            table: Table::Exact,
            workers: NonZeroUsize::new(2),
            memory: Memory::Spill { dir: sentinel.clone(), ram: Some(256 * 1024) },
            ..Default::default()
        }.resolve_with(warpspec_store::memory::MemorySnapshot::capture()).unwrap();
        let request = Request {
            startup: StartupId::fresh(),
            execution: ExecutionId::fresh(),
            encoding: Encoding::Scalar,
            model: "speculative_fail".to_owned().try_into().unwrap(),
            words: 1.try_into().unwrap(),
            deadlock: false,
            liveness: false,
            seen_states: false,
            search: Search::Bfs,
        };
        let sizes = Sizes { claims: 1 << 14, successors: 1 << 13, small: 0 };
        let mut seen = Discoveries::<SpeculativeFail>::new(&Storage { table: Table::Exact, ..Default::default() }.resolve().unwrap()).unwrap();
        let exit = run_sized(&mut seen, &request, &storage, Properties::Checked, InitEvidence::Strict, Some(sizes)).unwrap();
        let _ = std::fs::remove_file(&sentinel);
        assert!(
            matches!(
                exit,
                SearchExit::Bfs(BfsExit::ExpansionStop(ref e))
                    if matches!(&e.failure, ExpansionFault::Check(SuccessorCheck::Invariant { which, .. }) if which.name.as_str() == "Inv")
            ),
            "expected Inv violation from row 1 without spilling, got {exit:?}"
        );
        assert_eq!(seen.index, Some(VisitedIndex::Narrow));
    }

    /// Root 0 produces 2 states; row 1 produces 600 distinct states in one piece (> BLOCK = 256)
    struct WidePiece;

    impl Spec for WidePiece {
        const W: usize = 1;
        type St = [u64; 1];
        type Fp = u64;

        fn meta() -> &'static SpecMeta {
            static META: SpecMeta = SpecMeta {
                name: "wide_piece",
                code: ModelCode::Generated(b"wide_piece"),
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

        fn successors<K: GenSink<Self::St>>(s: &Self::St, _: bool, sink: &mut K) -> u32 {
            match s[0] {
                0 => {
                    for x in 1..=2u64 {
                        sink.generated();
                        sink.emit(&[x]);
                    }
                    2
                }
                1 => {
                    for x in 10..610u64 {
                        sink.generated();
                        sink.emit(&[x]);
                    }
                    600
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

        fn narrow<V: Narrow<Self>>(v: V) -> Option<V::Out> {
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
            let mut count = 0u32;
            let mut emit = |x: u64| {
                let cursor = [u64::from(count)];
                let state = [x];
                count += 1;
                visit(OrderedBuild { slot: 0, copies: 1, cursor: &cursor, outcome: BuildOutcome::Kept, state: &state })
            };
            match s[0] {
                0 => {
                    for x in 1..=2u64 {
                        if emit(x) {
                            break;
                        }
                    }
                }
                1 => {
                    for x in 10..610u64 {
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

        fn overflow_action(_: &Self::St, _: PrunedChecks) -> Option<OverflowAction> {
            None
        }

        fn decode_overflow_var(_: &Self::St, _: PrunedChecks, _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }
    }

    #[test]
    fn commit_seals_blocks_at_frontier_block_size() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let storage = Storage { table: Table::Exact, workers: NonZeroUsize::new(2), ..Default::default() }.resolve().unwrap();
        let mut states = Discovered::<WidePiece>::new(None).unwrap();
        let mut visited = Visited::new::<WidePiece>(&storage, super::super::visited::Numbering::KeysAlone).unwrap();
        let mut lineage = Lineage::new(None).unwrap();
        for x in 0..=2u64 {
            assert_eq!(visited.admit::<WidePiece>(x, &[x]).unwrap(), super::super::visited::Admitted::New);
            states.push(&[x]).unwrap();
            if x == 0 {
                lineage.push_root(0, 0).unwrap();
            } else {
                lineage.push(0, x - 1).unwrap();
            }
        }
        let sizes = Sizes { claims: 1 << 13, successors: 1 << 12, small: 0 };
<<<<<<< HEAD
        let mut spans = Spans::<WidePiece>::new(2, &visited, Some(sizes), quiet).unwrap();
        let checks = Checks { deadlock: false, actions: false, plain: true, orbits: false };
||||||| 3e86a7b80
        let mut spans = Spans::<WidePiece>::new(2, &visited, Some(sizes), quiet).unwrap();
        let checks = Checks { deadlock: false, actions: false, plain: true };
=======
        let mut spans = Spans::<WidePiece>::new(2, &visited, Some(sizes)).unwrap();
        let checks = Checks { deadlock: false, actions: false, plain: true };
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        std::thread::scope(|scope| {
            let mut pool = Pool::start(scope, NonZeroUsize::new(2).unwrap());
            let settled = spans
                .settle(
                    &mut pool,
                    Progress { states: &mut states, visited: &mut visited, lineage: &mut lineage, live: None },
                    1..3,
                    None,
                    300,
                    checks,
                )
                .unwrap();
            assert_eq!(settled.rows, 2);
            assert_eq!(settled.counts.inserted, 600);
        });
        assert_eq!(lineage.len(), 603);
        assert_eq!(states.len(), 603);
        let packed = states.packed().unwrap();
        let mut at = 3usize;
        let mut blocks = 0usize;
        while at < states.len() {
            let range = packed.block(at);
            assert!(range.len() <= BLOCK, "block {range:?} exceeds frontier::BLOCK ({BLOCK})");
            blocks += 1;
            at = range.end;
        }
        assert_eq!(blocks, 3, "600 new states must pack into 3 blocks of 256, 256, 88");
    }

    static FAN_SPIKE_ORDERED: AtomicUsize = AtomicUsize::new(0);

    /// Level 0: state 0 -> 300 low-fanout states (1..=300) plus 1 high-fanout trigger (301).
    /// Level 1: each of 1..=300 emits 1 successor; state 301 suddenly emits 6,000 successors,
    /// overflowing the initial 2,048-slot SpanClaims table
    struct FanSpike;

    impl Spec for FanSpike {
        const W: usize = 1;
        type St = [u64; 1];
        type Fp = u64;

        fn meta() -> &'static SpecMeta {
            static META: SpecMeta = SpecMeta {
                name: "fan_spike",
                code: ModelCode::Generated(b"fan_spike"),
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

        fn successors<K: GenSink<Self::St>>(s: &Self::St, _: bool, sink: &mut K) -> u32 {
            match s[0] {
                0 => {
                    for i in 1..=301u64 {
                        sink.generated();
                        sink.emit(&[i]);
                    }
                    301
                }
                1..=300 => {
                    sink.generated();
                    sink.emit(&[10_000 + s[0]]);
                    1
                }
                301 => {
                    for i in 0..6_000u64 {
                        sink.generated();
                        sink.emit(&[20_000 + i]);
                    }
                    6_000
                }
                _ => 0,
            }
        }

        fn invariants_hold(_: &Self::St) -> u32 {
            0
        }

        fn fingerprint(s: &Self::St) -> u64 {
            let mut x = s[0].wrapping_add(0x9e37_79b9_7f4a_7c15);
            x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            (x ^ (x >> 31)).max(1)
        }

        fn fingerprint_hi(s: &Self::St) -> u64 {
            Self::fingerprint(&[s[0].wrapping_add(1)])
        }

        fn fp(s: &Self::St) -> u64 {
            Self::fingerprint(s)
        }

        fn narrow<V: Narrow<Self>>(v: V) -> Option<V::Out> {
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
            FAN_SPIKE_ORDERED.fetch_add(1, Ordering::Relaxed);
            let mut emit = |st: [u64; 1]| {
                visit(OrderedBuild {
                    slot: 0,
                    copies: 1,
                    cursor: &[],
                    outcome: crate::generated::BuildOutcome::Kept,
                    state: &st,
                })
            };
            let mut n = 0u32;
            match s[0] {
                0 => {
                    for i in 1..=301u64 {
                        n += 1;
                        if !emit([i]) {
                            return OrderedWalk::Walked(n);
                        }
                    }
                }
                1..=300 => {
                    n += 1;
                    if !emit([10_000 + s[0]]) {
                        return OrderedWalk::Walked(n);
                    }
                }
                301 => {
                    for i in 0..6_000u64 {
                        n += 1;
                        if !emit([20_000 + i]) {
                            return OrderedWalk::Walked(n);
                        }
                    }
                }
                _ => {}
            }
            OrderedWalk::Walked(n)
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

        fn overflow_action(_: &Self::St, _: crate::trace::PrunedChecks) -> Option<OverflowAction> {
            None
        }

        fn decode_overflow_var(_: &Self::St, _: crate::trace::PrunedChecks, _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }
    }

    #[test]
    fn a_full_claim_table_stops_probes_but_keeps_counting_the_row() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let visited = Visited::new::<FanSpike>(&Storage::default().resolve().unwrap(), super::super::visited::Numbering::KeysAlone).unwrap();
        let shared = Shared {
            parents: &Parents::Loaded(0, vec![[301]]),
            visited: &visited,
            claims: &SpanClaims::new(2, false).unwrap(),
            checks: Checks { deadlock: false, actions: false, plain: true, orbits: false },
            live: false,
            lent: None,
            cut: &Apart(AtomicU32::new(NONE)),
        };
        let mut worker = Spans::<FanSpike>::new_worker().into_inner().unwrap();
        worker.recent = vec![Fp128 { lo: 0, hi: 0 }; RECENT].into();
        let mut sink = Sink { worker: &mut worker, shared: &shared, parent: &[301], row: 1, kept: 0, generated: 0, suspect: false };
        FanSpike::successors(&[301], false, &mut sink);
        assert_eq!((sink.generated, sink.kept), (6_000, 6_000));
        assert!(sink.suspect && sink.worker.full);
        assert_eq!(shared.cut.0.load(Ordering::Relaxed), 1);
        assert!(sink.worker.batch.keys.is_empty());
        assert_eq!(sink.worker.found.len(), 2);
    }

    #[test]
    fn sudden_high_fanout_grows_claims_and_settles_without_suspect_fallback() {
        let _runtime = crate::rt::test_support::runtime_alone();
        FAN_SPIKE_ORDERED.store(0, Ordering::Relaxed);

        // Exercise Spans::span directly with unfixed default sizes (initial MIN_CLAIMS = 2048)
        let storage = Storage { table: Table::Exact, workers: NonZeroUsize::new(2), ..Default::default() }.resolve().unwrap();
        let mut states = Discovered::<FanSpike>::new(None).unwrap();
        let mut visited = Visited::new::<FanSpike>(&storage, super::super::visited::Numbering::KeysAlone).unwrap();
        let mut lineage = Lineage::new(None).unwrap();
        for x in 0..=301u64 {
            assert_eq!(visited.admit::<FanSpike>(x, &[x]).unwrap(), super::super::visited::Admitted::New);
            states.push(&[x]).unwrap();
            if x == 0 {
                lineage.push_root(0, 0).unwrap();
            } else {
                lineage.push(0, x - 1).unwrap();
            }
        }
<<<<<<< HEAD
        let quiet = Quiet::of::<FanSpike>().unwrap();
        let mut spans = Spans::<FanSpike>::new(2, &visited, None, quiet).unwrap();
        let checks = Checks { deadlock: false, actions: false, plain: true, orbits: false };
||||||| 3e86a7b80
        let quiet = Quiet::of::<FanSpike>().unwrap();
        let mut spans = Spans::<FanSpike>::new(2, &visited, None, quiet).unwrap();
        let checks = Checks { deadlock: false, actions: false, plain: true };
=======
        let mut spans = Spans::<FanSpike>::new(2, &visited, None).unwrap();
        let checks = Checks { deadlock: false, actions: false, plain: true };
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        std::thread::scope(|scope| {
            let mut pool = Pool::start(scope, NonZeroUsize::new(2).unwrap());
            // Call span() directly with low span_work=301 so initial SpanClaims starts at 2048
            // slots, overflows on row 301's 6,000 successors, grows cleanly, and retries
            let settled = spans
                .span(
                    &mut pool,
                    2,
                    301,
                    1,
                    Progress { states: &mut states, visited: &mut visited, lineage: &mut lineage, live: None },
                    1..302,
                    None,
                    checks,
                )
                .unwrap();
            assert!(matches!(settled.end, End::Clean), "spike must grow claims instead of falling back to Suspect");
            assert_eq!(settled.rows, 301);
            assert_eq!(settled.counts.generated, 6_300);
            assert_eq!(settled.counts.inserted, 6_300);
        });
        assert!(
            spans.claims.as_ref().expect("claims allocated").slots() >= 8_192,
            "claims table must grow past initial 2048 slots"
        );
        assert_eq!(states.len(), 6_602);
        assert_eq!(lineage.len(), 6_602);
        assert_eq!(FAN_SPIKE_ORDERED.load(Ordering::Relaxed), 0);

        // Full end-to-end search must also never invoke ordered_builds and report exact counts
        let request = Request {
            startup: StartupId::fresh(),
            execution: ExecutionId::fresh(),
            encoding: Encoding::Scalar,
            model: "fan_spike".to_owned().try_into().unwrap(),
            words: 1.try_into().unwrap(),
            deadlock: false,
            liveness: false,
            seen_states: false,
            search: Search::Bfs,
        };
        let mut seen = Discoveries::<FanSpike>::new(&Storage { table: Table::Exact, ..Default::default() }.resolve().unwrap()).unwrap();
        let exit = run_sized(&mut seen, &request, &storage, Properties::Checked, InitEvidence::Strict, None).unwrap();
        match exit {
            SearchExit::Bfs(BfsExit::Finished { totals, roots }) => {
                assert_eq!(roots, 1);
                assert_eq!(totals.distinct, 6_602);
                assert_eq!(totals.generated, 6_602);
            }
            other => panic!("expected Finished BFS, got {other:?}"),
        }
        assert_eq!(
            FAN_SPIKE_ORDERED.load(Ordering::Relaxed),
            0,
            "full search must never fall back to ordered_builds on a fan-out spike"
        );
    }

    #[test]
    fn piece_rows_adapts_to_fanout_and_worker_count() {
        // single worker keeps full frontier blocks regardless of fanout
        assert_eq!(piece_rows(284, 115, 1), BLOCK);
        assert_eq!(piece_rows(16, 5_000, 1), BLOCK);
        assert_eq!(piece_rows(4_096, 2, 1), BLOCK);

        // high-fanout 4-worker span (like PConProof: ~115 succ/state, ~284 rows) splits small
        assert_eq!(piece_rows(284, 115, 4), 8);
        // extreme fanout drops down to 1 state per piece so all workers share rows
        assert_eq!(piece_rows(16, 5_000, 4), 1);
        // medium fanout (like MCCheckpointCoordination: ~26 succ/state, ~1260 rows)
        assert_eq!(piece_rows(1_260, 26, 4), 39);
        // low fanout on full spans keeps full BLOCK pieces to avoid dispatch and decode overhead
        assert_eq!(piece_rows(16_384, 2, 4), BLOCK);
        assert_eq!(piece_rows(8_192, 4, 4), BLOCK);
        // shorter low-fanout span still balances across workers down to MIN_PIECE_SUCCESSORS
        assert_eq!(piece_rows(4_096, 2, 4), 128);
        // shorter mid-fanout span balances across workers without over-fragmenting
        assert_eq!(piece_rows(500, 10, 3), 25);
        // tight spill-capped span on a wide level still gives each active worker a piece
        assert_eq!(piece_rows(500, 1, 4), 125);
        assert_eq!(piece_rows(200, 1, 4), 50);
    }

    #[test]
    fn plan_pieces_splits_high_fanout_and_respects_packed_block_boundaries() {
        // 284 states packed as [0..256, 256..284]
        let mut states = Discovered::<WidePiece>::new(None).unwrap();
        for x in 0..284u64 {
            states.push(&[x]).unwrap();
        }
        let pieces = plan_pieces(&states, 0..284, 8);
        assert_eq!(pieces.len(), 36);
        assert_eq!(pieces.first(), Some(&(0..8)));
        assert_eq!(pieces.last(), Some(&(280..284)));
        let mut prev = 0usize;
        for p in &pieces {
            assert_eq!(p.start, prev);
            assert!(!p.is_empty() && p.len() <= 8);
            // no piece straddles the 256 block boundary
            assert!(!(p.start < BLOCK && p.end > BLOCK), "piece {p:?} crossed block boundary");
            prev = p.end;
        }
        assert_eq!(prev, 284);

        // small blocks coalesce up to max_rows without straddling a larger following block
        let mut mixed = Discovered::<WidePiece>::new(None).unwrap();
        let mut blocks = Vec::new();
        for len in [50usize, 50, 50, 200] {
            let mut packer = Packer::new(1);
            for i in 0..len as u64 {
                packer.push(&[i]);
            }
            packer.seal();
            blocks.extend(packer.blocks);
        }
        mixed.append(blocks).unwrap();
        let pieces = plan_pieces(&mixed, 0..350, 128);
        assert_eq!(pieces, vec![0..100, 100..150, 150..278, 278..350]);
    }

    static HIGH_FANOUT_THREADS: Mutex<Vec<std::thread::ThreadId>> = Mutex::new(Vec::new());
    static HIGH_FANOUT_WAIT_FOR: AtomicUsize = AtomicUsize::new(0);
    static HIGH_FANOUT_FIRST_ROW_FAIL: AtomicUsize = AtomicUsize::new(0);

    /// Level 0: state 0 -> 284 states (1..=284).
    /// Level 1: each state `x` in 1..=284 emits 120 successors (overlapping across adjacent
    /// parents so cross-worker claim ordering is exercised). When `HIGH_FANOUT_FIRST_ROW_FAIL`
    /// is nonzero, rows 40, 120, and 260 each emit a failing state (`9_000_000 + row`)
    struct HighFanout;

    impl Spec for HighFanout {
        const W: usize = 1;
        type St = [u64; 1];
        type Fp = u64;

        fn meta() -> &'static SpecMeta {
            static META: SpecMeta = SpecMeta {
                name: "high_fanout",
                code: ModelCode::Generated(b"high_fanout"),
                check_deadlock: false,
                symmetry: false,
                init_generated: 1,
                init_error: None,
                view: false,
                invariant_names: &["Inv"],
                inv_one_code: true,
                var_names: &["x"],
                slot_names: &["Step"],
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

        fn successors<K: GenSink<Self::St>>(s: &Self::St, _: bool, sink: &mut K) -> u32 {
            match s[0] {
                0 => {
                    for x in 1..=284u64 {
                        sink.generated();
                        sink.emit(&[x]);
                    }
                    284
                }
                x if (1..=284).contains(&x) => {
                    let wait = HIGH_FANOUT_WAIT_FOR.load(Ordering::Relaxed);
                    if wait > 0 {
                        let me = std::thread::current().id();
                        let count = {
                            let mut seen = HIGH_FANOUT_THREADS.lock().unwrap_or_else(PoisonError::into_inner);
                            if !seen.contains(&me) {
                                seen.push(me);
                            }
                            seen.len()
                        };
                        if count < wait {
                            let deadline = std::time::Instant::now() + std::time::Duration::from_millis(500);
                            while HIGH_FANOUT_THREADS.lock().unwrap_or_else(PoisonError::into_inner).len() < wait
                                && std::time::Instant::now() < deadline
                            {
                                std::thread::yield_now();
                            }
                        }
                    }
                    let fail = HIGH_FANOUT_FIRST_ROW_FAIL.load(Ordering::Relaxed) != 0;
                    // overlap 20 states with the previous row so claim winners depend on row order
                    let base = 10_000 + (x - 1) * 100;
                    for k in 0..120u64 {
                        let st = if fail && k == 50 && matches!(x, 40 | 120 | 260) {
                            9_000_000 + x
                        } else {
                            base + k
                        };
                        sink.generated();
                        sink.emit(&[st]);
                    }
                    120
                }
                _ => 0,
            }
        }

        fn invariants_hold(s: &Self::St) -> u32 {
            u32::from(s[0] >= 9_000_000)
        }

        fn fingerprint(s: &Self::St) -> u64 {
            let mut x = s[0].wrapping_add(0x9e37_79b9_7f4a_7c15);
            x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            (x ^ (x >> 31)).max(1)
        }

        fn fingerprint_hi(s: &Self::St) -> u64 {
            Self::fingerprint(&[s[0].wrapping_add(1)])
        }

        fn fp(s: &Self::St) -> u64 {
            Self::fingerprint(s)
        }

        fn narrow<V: Narrow<Self>>(v: V) -> Option<V::Out> {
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
            let mut count = 0u32;
            let mut emit = |x: u64| {
                let cursor = [u64::from(count)];
                let state = [x];
                count += 1;
                visit(OrderedBuild { slot: 0, copies: 1, cursor: &cursor, outcome: BuildOutcome::Kept, state: &state })
            };
            match s[0] {
                0 => {
                    for x in 1..=284u64 {
                        if emit(x) {
                            break;
                        }
                    }
                }
                x if (1..=284).contains(&x) => {
                    let fail = HIGH_FANOUT_FIRST_ROW_FAIL.load(Ordering::Relaxed) != 0;
                    let base = 10_000 + (x - 1) * 100;
                    for k in 0..120u64 {
                        let st = if fail && k == 50 && matches!(x, 40 | 120 | 260) {
                            9_000_000 + x
                        } else {
                            base + k
                        };
                        if emit(st) {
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

        fn overflow_action(_: &Self::St, _: PrunedChecks) -> Option<OverflowAction> {
            None
        }

        fn decode_overflow_var(_: &Self::St, _: PrunedChecks, _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }
    }

    #[test]
    fn high_fanout_span_utilizes_all_four_workers_and_matches_serial() {
        let _runtime = crate::rt::test_support::runtime_alone();
        HIGH_FANOUT_FIRST_ROW_FAIL.store(0, Ordering::Relaxed);
        HIGH_FANOUT_THREADS.lock().unwrap_or_else(PoisonError::into_inner).clear();
        HIGH_FANOUT_WAIT_FOR.store(4, Ordering::Relaxed);

        let storage = Storage { table: Table::Exact, workers: NonZeroUsize::new(4), ..Default::default() }.resolve().unwrap();
        let mut states = Discovered::<HighFanout>::new(None).unwrap();
        let mut visited = Visited::new::<HighFanout>(&storage, super::super::visited::Numbering::KeysAlone).unwrap();
        let mut lineage = Lineage::new(None).unwrap();
        for x in 0..=284u64 {
            assert_eq!(visited.admit::<HighFanout>(x, &[x]).unwrap(), super::super::visited::Admitted::New);
            states.push(&[x]).unwrap();
            if x == 0 {
                lineage.push_root(0, 0).unwrap();
            } else {
                lineage.push(0, x - 1).unwrap();
            }
        }
        let sizes = Sizes { claims: 1 << 16, successors: 1 << 15, small: 1 << 11 };
<<<<<<< HEAD
        let mut spans = Spans::<HighFanout>::new(4, &visited, Some(sizes), quiet).unwrap();
        let checks = Checks { deadlock: false, actions: false, plain: true, orbits: false };
||||||| 3e86a7b80
        let mut spans = Spans::<HighFanout>::new(4, &visited, Some(sizes), quiet).unwrap();
        let checks = Checks { deadlock: false, actions: false, plain: true };
=======
        let mut spans = Spans::<HighFanout>::new(4, &visited, Some(sizes)).unwrap();
        let checks = Checks { deadlock: false, actions: false, plain: true };
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        let (settled, ran, batches) = std::thread::scope(|scope| {
            let mut pool = Pool::start(scope, NonZeroUsize::new(4).unwrap());
            let settled = spans
                .settle(
                    &mut pool,
                    Progress { states: &mut states, visited: &mut visited, lineage: &mut lineage, live: None },
                    1..285,
                    None,
                    120,
                    checks,
                )
                .unwrap();
            (settled, pool.dispatch.workers_ran(), pool.dispatch.parallel_batches())
        });
        HIGH_FANOUT_WAIT_FOR.store(0, Ordering::Relaxed);
        // target=32,768 / fanout=120 caps this span at 273 rows (which previously made only
        // 256 + 17 = 2 pieces): 273 * 120 = 32,760 generated, 273 * 100 + 20 = 27,320 distinct
        assert!(matches!(settled.end, End::Clean));
        assert_eq!(settled.rows, 273);
        assert_eq!(settled.counts.generated, 32_760);
        assert_eq!(settled.counts.inserted, 27_320);
        assert_eq!(
            HIGH_FANOUT_THREADS.lock().unwrap_or_else(PoisonError::into_inner).len(),
            4,
            "all 4 workers must expand pieces of the 273-row span"
        );
        assert_eq!(ran, 4);
        assert!(batches >= 1);

        // full 1-worker vs 4-worker search must agree on exact totals and discovered state order
        let request = Request {
            startup: StartupId::fresh(),
            execution: ExecutionId::fresh(),
            encoding: Encoding::Scalar,
            model: "high_fanout".to_owned().try_into().unwrap(),
            words: 1.try_into().unwrap(),
            deadlock: false,
            liveness: false,
            seen_states: true,
            search: Search::Bfs,
        };
        let mut seen1 = Discoveries::<HighFanout>::new(&Storage { table: Table::Exact, ..Default::default() }.resolve().unwrap()).unwrap();
        let exit1 = run_sized(
            &mut seen1,
            &request,
            &Storage { table: Table::Exact, workers: NonZeroUsize::new(1), ..Default::default() }.resolve().unwrap(),
            Properties::Checked,
            InitEvidence::Strict,
            None,
        )
        .unwrap();
        let mut seen4 = Discoveries::<HighFanout>::new(&Storage { table: Table::Exact, ..Default::default() }.resolve().unwrap()).unwrap();
        let exit4 = run_sized(
            &mut seen4,
            &request,
            &Storage { table: Table::Exact, workers: NonZeroUsize::new(4), ..Default::default() }.resolve().unwrap(),
            Properties::Checked,
            InitEvidence::Strict,
            None,
        )
        .unwrap();
        match (exit1, exit4) {
            (
                SearchExit::Bfs(BfsExit::Finished { totals: t1, roots: r1 }),
                SearchExit::Bfs(BfsExit::Finished { totals: t4, roots: r4 }),
            ) => {
                assert_eq!((r1, t1), (r4, t4));
                assert_eq!(r1, 1);
                assert_eq!(t1.distinct, 28_705);
                assert_eq!(t1.generated, 34_365);
            }
            other => panic!("expected matching Finished BFS, got {other:?}"),
        }
        assert_eq!(seen1.into_words().unwrap(), seen4.into_words().unwrap());
    }

    #[test]
    fn high_fanout_early_stop_matches_serial_order() {
        let _runtime = crate::rt::test_support::runtime_alone();
        HIGH_FANOUT_WAIT_FOR.store(0, Ordering::Relaxed);
        HIGH_FANOUT_FIRST_ROW_FAIL.store(1, Ordering::Relaxed);

        let request = Request {
            startup: StartupId::fresh(),
            execution: ExecutionId::fresh(),
            encoding: Encoding::Scalar,
            model: "high_fanout".to_owned().try_into().unwrap(),
            words: 1.try_into().unwrap(),
            deadlock: false,
            liveness: false,
            seen_states: true,
            search: Search::Bfs,
        };
        let sizes = Sizes { claims: 1 << 16, successors: 1 << 15, small: 0 };
        let dir = std::env::temp_dir().join(format!("warpspec-overlap-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let expected: Vec<_> = (0..=284).chain(10_000..13_950).chain([9_000_040]).map(|x| vec![x]).collect();
        let mut reference = None;
        for (table, slots, memory) in [
            (Table::Exact, None, Memory::Automatic),
            (Table::Exact, std::num::NonZeroU64::new(4235), Memory::Automatic),
            (Table::Compact(1024.try_into().unwrap()), std::num::NonZeroU64::new(3950), Memory::Automatic),
            (Table::Exact, std::num::NonZeroU64::new(4235), Memory::Spill { dir: dir.clone(), ram: Some(0) }),
        ] {
            for threads in [1, 4] {
                let storage = Storage { table, slots, workers: NonZeroUsize::new(threads), memory: memory.clone(), ..Default::default() }.resolve().unwrap();
                let mut seen = Discoveries::<HighFanout>::new(&storage).unwrap();
                let exit = run_sized(&mut seen, &request, &storage, Properties::Checked, InitEvidence::Strict, Some(sizes)).unwrap();
                let SearchExit::Bfs(BfsExit::ExpansionStop(stop)) = exit else { panic!("{storage:?}: {exit:?}") };
                assert_eq!(stop.path.last.parent, 40);
                assert_eq!((stop.path.before.generated, stop.path.before.distinct), (4965, 4205));
                assert_eq!(stop.path.last.emissions.len(), 51);
                assert!(matches!(&stop.failure, ExpansionFault::Check(SuccessorCheck::Invariant { which, .. }) if which.name.as_str() == "Inv"));
                assert_eq!(&stop, reference.get_or_insert_with(|| stop.clone()));
                assert_eq!(seen.into_words().unwrap(), expected);
            }
        }
        std::fs::remove_dir_all(dir).unwrap();
        HIGH_FANOUT_FIRST_ROW_FAIL.store(0, Ordering::Relaxed);
    }

    #[test]
    fn single_piece_span_reports_single_worker_on_four_worker_pool() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let storage = Storage { table: Table::Exact, workers: NonZeroUsize::new(4), ..Default::default() }.resolve().unwrap();
        let mut states = Discovered::<WidePiece>::new(None).unwrap();
        let mut visited = Visited::new::<WidePiece>(&storage, super::super::visited::Numbering::KeysAlone).unwrap();
        let mut lineage = Lineage::new(None).unwrap();
        for x in 0..=1u64 {
            assert_eq!(visited.admit::<WidePiece>(x, &[x]).unwrap(), super::super::visited::Admitted::New);
            states.push(&[x]).unwrap();
            if x == 0 {
                lineage.push_root(0, 0).unwrap();
            } else {
                lineage.push(0, 0).unwrap();
            }
        }
        let sizes = Sizes { claims: 1 << 13, successors: 1 << 12, small: 0 };
        let mut spans = Spans::<WidePiece>::new(4, &visited, Some(sizes)).unwrap();
        // non-plain forces confirm() as well as generate() and commit()
        let checks = Checks { deadlock: false, actions: false, plain: false, orbits: false };
        let (settled, ran, batches) = std::thread::scope(|scope| {
            let mut pool = Pool::start(scope, NonZeroUsize::new(4).unwrap());
            let settled = spans
                .settle(
                    &mut pool,
                    Progress { states: &mut states, visited: &mut visited, lineage: &mut lineage, live: None },
                    1..2,
                    None,
                    600,
                    checks,
                )
                .unwrap();
            (settled, pool.dispatch.workers_ran(), pool.dispatch.parallel_batches())
        });
        assert!(matches!(settled.end, End::Clean));
        assert_eq!(settled.rows, 1);
        assert_eq!(settled.counts.inserted, 600);
        assert_eq!((ran, batches), (1, 0), "a 1-row span must not report multiple workers");
    }

    static WIDE_LOW_THREADS: Mutex<Vec<std::thread::ThreadId>> = Mutex::new(Vec::new());
    static WIDE_LOW_WAIT_FOR: AtomicUsize = AtomicUsize::new(0);

    /// Level 0: state 0 -> 8,192 states (1..=8,192), enough to request all 4 workers past
    /// `Sizes::small` (2,048).
    /// Level 1: each state emits 1 successor (every 10th repeats its neighbor's successor so
    /// cross-worker claim ordering is exercised)
    struct WideLowFanout;

    impl Spec for WideLowFanout {
        const W: usize = 1;
        type St = [u64; 1];
        type Fp = u64;

        fn meta() -> &'static SpecMeta {
            static META: SpecMeta = SpecMeta {
                name: "wide_low_fanout",
                code: ModelCode::Generated(b"wide_low_fanout"),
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

        fn successors<K: GenSink<Self::St>>(s: &Self::St, _: bool, sink: &mut K) -> u32 {
            match s[0] {
                0 => {
                    for x in 1..=8_192u64 {
                        sink.generated();
                        sink.emit(&[x]);
                    }
                    8_192
                }
                x if (1..=8_192).contains(&x) => {
                    let wait = WIDE_LOW_WAIT_FOR.load(Ordering::Relaxed);
                    if wait > 0 {
                        let me = std::thread::current().id();
                        let (inserted, count) = {
                            let mut seen = WIDE_LOW_THREADS.lock().unwrap_or_else(PoisonError::into_inner);
                            let inserted = if seen.contains(&me) {
                                false
                            } else {
                                seen.push(me);
                                true
                            };
                            (inserted, seen.len())
                        };
                        if inserted && count < wait {
                            let deadline = std::time::Instant::now() + std::time::Duration::from_millis(500);
                            while WIDE_LOW_THREADS.lock().unwrap_or_else(PoisonError::into_inner).len() < wait
                                && std::time::Instant::now() < deadline
                            {
                                std::thread::yield_now();
                            }
                        }
                    }
                    let next = if x.is_multiple_of(10) { 10_000 + x - 1 } else { 10_000 + x };
                    sink.generated();
                    sink.emit(&[next]);
                    1
                }
                _ => 0,
            }
        }

        fn invariants_hold(_: &Self::St) -> u32 {
            0
        }

        fn fingerprint(s: &Self::St) -> u64 {
            let mut x = s[0].wrapping_add(0x9e37_79b9_7f4a_7c15);
            x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            (x ^ (x >> 31)).max(1)
        }

        fn fingerprint_hi(s: &Self::St) -> u64 {
            Self::fingerprint(&[s[0].wrapping_add(1)])
        }

        fn fp(s: &Self::St) -> u64 {
            Self::fingerprint(s)
        }

        fn narrow<V: Narrow<Self>>(v: V) -> Option<V::Out> {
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
            let mut count = 0u32;
            let mut emit = |x: u64| {
                let cursor = [u64::from(count)];
                let state = [x];
                count += 1;
                visit(OrderedBuild { slot: 0, copies: 1, cursor: &cursor, outcome: BuildOutcome::Kept, state: &state })
            };
            match s[0] {
                0 => {
                    for x in 1..=8_192u64 {
                        if emit(x) {
                            break;
                        }
                    }
                }
                x if (1..=8_192).contains(&x) => {
                    let next = if x.is_multiple_of(10) { 10_000 + x - 1 } else { 10_000 + x };
                    emit(next);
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

        fn overflow_action(_: &Self::St, _: PrunedChecks) -> Option<OverflowAction> {
            None
        }

        fn decode_overflow_var(_: &Self::St, _: PrunedChecks, _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }
    }

    #[test]
    fn small_target_on_wide_level_keeps_workers_parallel_and_matches_serial() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // target=600 is below small=2048 (matching tight --spill-ram budgets), while level 1 has
        // 8,192 states so the wide level must still share each capped span across all 4 workers
        let sizes = Sizes { claims: 1 << 11, successors: 600, small: 1 << 11 };

        WIDE_LOW_THREADS.lock().unwrap_or_else(PoisonError::into_inner).clear();
        WIDE_LOW_WAIT_FOR.store(4, Ordering::Relaxed);
        let storage4 = Storage { table: Table::Exact, workers: NonZeroUsize::new(4), ..Default::default() }.resolve().unwrap();
        let mut states = Discovered::<WideLowFanout>::new(None).unwrap();
        let mut visited = Visited::new::<WideLowFanout>(&storage4, super::super::visited::Numbering::KeysAlone).unwrap();
        let mut lineage = Lineage::new(None).unwrap();
        for x in 0..=8_192u64 {
            assert_eq!(visited.admit::<WideLowFanout>(x, &[x]).unwrap(), super::super::visited::Admitted::New);
            states.push(&[x]).unwrap();
            if x == 0 {
                lineage.push_root(0, 0).unwrap();
            } else {
                lineage.push(0, x - 1).unwrap();
            }
        }
<<<<<<< HEAD
        let quiet = Quiet::of::<WideLowFanout>().unwrap();
        let mut spans = Spans::<WideLowFanout>::new(4, &visited, Some(sizes), quiet).unwrap();
        let checks = Checks { deadlock: false, actions: false, plain: true, orbits: false };
||||||| 3e86a7b80
        let quiet = Quiet::of::<WideLowFanout>().unwrap();
        let mut spans = Spans::<WideLowFanout>::new(4, &visited, Some(sizes), quiet).unwrap();
        let checks = Checks { deadlock: false, actions: false, plain: true };
=======
        let mut spans = Spans::<WideLowFanout>::new(4, &visited, Some(sizes)).unwrap();
        let checks = Checks { deadlock: false, actions: false, plain: true };
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        let (settled, ran, batches) = std::thread::scope(|scope| {
            let mut pool = Pool::start(scope, NonZeroUsize::new(4).unwrap());
            let settled = spans
                .settle(
                    &mut pool,
                    Progress { states: &mut states, visited: &mut visited, lineage: &mut lineage, live: None },
                    1..8_193,
                    None,
                    1,
                    checks,
                )
                .unwrap();
            (settled, pool.dispatch.workers_ran(), pool.dispatch.parallel_batches())
        });
        WIDE_LOW_WAIT_FOR.store(0, Ordering::Relaxed);
        assert!(matches!(settled.end, End::Clean));
        assert_eq!(settled.rows, 600, "span cap must stay bounded by target");
        assert_eq!(settled.counts.generated, 600);
        assert_eq!(settled.counts.inserted, 540);
        assert_eq!(
            WIDE_LOW_THREADS.lock().unwrap_or_else(PoisonError::into_inner).len(),
            4,
            "all 4 workers must share the budget-capped span on a wide level"
        );
        assert_eq!(ran, 4);
        assert!(batches >= 1);

        // end-to-end 1-worker vs 4-worker search under the same small target must agree on exact
        // counts and discovered state order while recording real multi-worker execution
        let request = Request {
            startup: StartupId::fresh(),
            execution: ExecutionId::fresh(),
            encoding: Encoding::Scalar,
            model: "wide_low_fanout".to_owned().try_into().unwrap(),
            words: 1.try_into().unwrap(),
            deadlock: false,
            liveness: false,
            seen_states: true,
            search: Search::Bfs,
        };
        let mut seen1 = Discoveries::<WideLowFanout>::new(&Storage { table: Table::Exact, ..Default::default() }.resolve().unwrap()).unwrap();
        let exit1 = run_sized(
            &mut seen1,
            &request,
            &Storage { table: Table::Exact, workers: NonZeroUsize::new(1), ..Default::default() }.resolve().unwrap(),
            Properties::Checked,
            InitEvidence::Strict,
            Some(sizes),
        )
        .unwrap();

        WIDE_LOW_THREADS.lock().unwrap_or_else(PoisonError::into_inner).clear();
        WIDE_LOW_WAIT_FOR.store(4, Ordering::Relaxed);
        let mut seen4 = Discoveries::<WideLowFanout>::new(&Storage { table: Table::Exact, ..Default::default() }.resolve().unwrap()).unwrap();
        let exit4 = run_sized(
            &mut seen4,
            &request,
            &Storage { table: Table::Exact, workers: NonZeroUsize::new(4), ..Default::default() }.resolve().unwrap(),
            Properties::Checked,
            InitEvidence::Strict,
            Some(sizes),
        )
        .unwrap();
        WIDE_LOW_WAIT_FOR.store(0, Ordering::Relaxed);

        match (exit1, exit4) {
            (
                SearchExit::Bfs(BfsExit::Finished { totals: t1, roots: r1 }),
                SearchExit::Bfs(BfsExit::Finished { totals: t4, roots: r4 }),
            ) => {
                assert_eq!((r1, t1), (r4, t4));
                assert_eq!(r1, 1);
                assert_eq!(t1.distinct, 15_566);
                assert_eq!(t1.generated, 16_385);
            }
            other => panic!("expected matching Finished BFS, got {other:?}"),
        }
        let dispatch4 = seen4.dispatch.expect("parallel search records dispatch");
        assert!(dispatch4.workers_ran() > 1, "expected multi-worker execution, got {dispatch4:?}");
        assert!(dispatch4.parallel_batches() >= 1, "expected shared batches, got {dispatch4:?}");
        assert_eq!(seen1.into_words().unwrap(), seen4.into_words().unwrap());
    }
}
