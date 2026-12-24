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
use super::frontier::{Discovered, Packed, SPACING};
use super::pool::Pool;
use super::route::Quiet;
use super::visited::{IndexStop, Room, Visited};
use crate::check_order::eval_action_props;
use crate::generated::{Fp128, GenSink, Spec};
use crate::liveness::claim::{Found, Next, Recorder, Steps};

/// Successors a worker looks up together
const BATCH: usize = 64;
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
}

/// Rows settled from the start of what was asked for
pub(crate) struct Settled<St> {
    pub(crate) rows: usize,
    pub(crate) counts: Counts,
    /// Successors the last of them generated
    pub(crate) last: u64,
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

/// The counts before one row, for a stop to make rows again from
pub(crate) type Marks<'a> = &'a mut dyn FnMut(u64, Counts);

/// The search a span moves on
pub(crate) struct Progress<'a, P: Spec> {
    pub(crate) states: &'a mut Discovered<P>,
    pub(crate) visited: &'a mut Visited,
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

/// What a piece added to the search
struct Kept {
    /// New states before its marked row, and all of them
    marked: u64,
    inserted: u64,
    blocks: Vec<Block>,
    /// Their keys, for a store that files them
    filed: Vec<Filed>,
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
    parents: Parents<'a, P>,
    visited: &'a Visited,
    claims: &'a SpanClaims,
    checks: Checks,
    /// Whether a liveness graph records every step
    live: bool,
    /// The first row found suspect so far, past which no work counts
    cut: &'a Apart<AtomicU32>,
}

/// Expands rows of a level on every worker
pub(crate) struct Spans<P: Spec> {
    workers: Vec<Mutex<Worker<P>>>,
    claims: SpanClaims,
    sizes: Sizes,
    /// Successors a span aims for, fewer after one row found the claims full
    target: usize,
    /// Whether the sizes are those the caller set, or for a store in files
    fixed: bool,
    direct: Direct<P>,
}

fn held<T>(slot: &mut Mutex<T>) -> &mut T {
    slot.get_mut().unwrap_or_else(PoisonError::into_inner)
}

impl<P: Spec> Spans<P> {
    /// Rows past a stop may be expanded, and rows before it out of order, which only a `Quiet`
    /// model allows
    pub(crate) fn new(workers: usize, visited: &Visited, sizes: Option<Sizes>, _: Quiet) -> Result<Self> {
        let fixed = sizes.is_some();
        let sizes = sizes.unwrap_or_else(|| Sizes::new(workers, size_of::<Candidate<P::St>>(), visited.budget()));
        let words = P::meta().live.step_atoms.div_ceil(64).max(1);
        let workers = (0..workers)
            .map(|_| {
                Mutex::new(Worker {
                    parents: Vec::new(),
                    found: Vec::new(),
                    rows: Vec::new(),
                    pieces: Vec::new(),
                    batch: Batch { keys: Vec::with_capacity(BATCH), states: Vec::with_capacity(BATCH) },
                    fresh: Vec::with_capacity(BATCH),
                    recent: vec![Fp128 { lo: 0, hi: 0 }; RECENT].into(),
                    sources: Vec::new(),
                    edges: Vec::new(),
                    steps: Steps::default(),
                    packer: Packer::new(P::W),
                    bits: vec![0; words],
                    scratch: FindScratch::default(),
                    wanted: Vec::new(),
                    keys: Vec::new(),
                    known: Vec::new(),
                    suspect: NONE,
                    full: false,
                    failed: None,
                })
            })
            .collect();
        let claims = SpanClaims::new(sizes.claims, visited.wide())?;
        Ok(Self { workers, claims, sizes, target: sizes.successors, fixed, direct: Direct::new() })
    }

    /// Settles rows from the front of `rows`, states of the level being expanded. `fanout` is
    /// how many successors a row makes on average
    pub(crate) fn settle(
        &mut self,
        pool: &mut Pool<'_>,
        on: Progress<'_, P>,
        rows: Range<usize>,
        fanout: usize,
        checks: Checks,
        mark: Marks<'_>,
    ) -> Result<Settled<P::St>, IndexStop> {
        if let Some(budget) = on.visited.budget().filter(|_| on.visited.files() && !self.fixed) {
            self.fixed = true;
            self.sizes = self.sizes.filed(size_of::<Candidate<P::St>>(), budget);
            self.target = self.sizes.successors;
            self.claims = SpanClaims::new(self.sizes.claims, on.visited.wide())?;
        }
        let work = rows.len().saturating_mul(fanout);
        let alone = work <= self.sizes.small || (self.workers.len() == 1 && on.visited.is_bitmap());
        if alone && on.live.is_none() && on.visited.enters() {
            return self.direct.settle(pool, on.states, on.visited, rows, checks, mark);
        }
        let most = (self.target / fanout.max(1)).clamp(1, MAX_ROWS - 1);
        let rows = rows.start..rows.end.min(rows.start + most);
        let workers = work.div_ceil(self.sizes.small.max(1));
        self.span(pool, workers, on, rows, checks, mark)
    }

    fn span(
        &mut self,
        pool: &mut Pool<'_>,
        most: usize,
        on: Progress<'_, P>,
        rows: Range<usize>,
        checks: Checks,
        mark: Marks<'_>,
    ) -> Result<Settled<P::St>, IndexStop> {
        let Progress { states, visited, live } = on;
        let mut pieces = Vec::new();
        let mut at = rows.start;
        while at < rows.end {
            let end = states.piece(at).min(rows.end);
            pieces.push(at..end);
            at = end;
        }
        let cut = Apart(AtomicU32::new(NONE));
        let parents = match states.packed() {
            Some(packed) => Parents::Packed(packed),
            None => {
                let mut loaded = Vec::with_capacity(rows.len());
                states.read(rows.clone(), &mut loaded)?;
                Parents::Loaded(rows.start, loaded)
            }
        };
        let shared = Shared::<P> { parents, visited, claims: &self.claims, checks, live: live.is_some(), cut: &cut };
        self.generate(pool, most, &shared, &pieces);
        if visited.files() {
            self.resolve(pool, most, &shared);
        }

        // a worker's index beside each of its pieces, in the span's order
        let mut made: Vec<(usize, Piece)> = Vec::with_capacity(pieces.len());
        let mut found = Vec::with_capacity(self.workers.len());
        let mut full = false;
        for (i, worker) in self.workers.iter_mut().enumerate() {
            let worker = held(worker);
            if let Some(e) = worker.failed.take() {
                return Err(e.into());
            }
            full |= std::mem::take(&mut worker.full);
            made.extend(worker.pieces.drain(..).map(|piece| (i, piece)));
            found.push(std::mem::take(&mut worker.found));
        }
        made.sort_unstable_by_key(|(_, piece)| piece.index);
        self.target = if full { (self.target / 2).max(1) } else { self.target.saturating_mul(2).min(self.sizes.successors) };

        let claimed: u64 = found.iter().map(|found| found.len() as u64).sum();
        visited.reserve::<P>(Some(pool), states, claimed)?;
        let mut room = visited.room(states.len());
        if live.is_some() {
            // its states have 32-bit numbers, the last of which names none
            room.states = room.states.min(u64::from(u32::MAX).saturating_sub(states.len() as u64));
        }
        let won = if !checks.plain || live.is_some() || visited.numbers() || claimed > room.states || room.row != u64::MAX {
            let (claims, recorded) = (&self.claims, live.is_some());
            let won = pool.map(most, made.len(), &|_, i| {
                let (owner, piece) = &made[i];
                Self::confirm(claims, &found[*owner][piece.found.clone()], checks, recorded, &cut.0)
            });
            let over = over_limit(&made, &found, &won, room, cut.0.load(Ordering::Relaxed));
            cut.0.fetch_min(over, Ordering::Relaxed);
            Some(won)
        } else {
            None
        };
        let mut limit = cut.0.load(Ordering::Relaxed).min(rows.len() as u32);
        let mut end = if cut.0.load(Ordering::Relaxed) == NONE { End::Clean } else { End::Suspect };
        if let Some((recorder, roots)) = live
            && let Some(won) = &won
            && let Some((row, step)) = self.record((recorder, roots), &Expanded { made: &made, found: &found, won }, rows.start, states.len() as u32, limit)
        {
            (limit, end) = (row, End::Stepped(step));
        }

        let first_ids: Vec<u64> = match &won {
            None => vec![0; made.len()],
            Some(won) => (made.iter().zip(won))
                .scan(states.len() as u64, |next, ((owner, piece), won)| {
                    let first = *next;
                    *next += won.before(&found[*owner][piece.found.clone()], limit) as u64;
                    Some(first)
                })
                .collect(),
        };
        let commit = Commit { claims: &self.claims, visited, files: visited.files(), start: rows.start, limit };
        let kept: Vec<OnceLock<Kept>> = made.iter().map(|_| OnceLock::new()).collect();
        let taken: Vec<AtomicBool> = made.iter().map(|_| AtomicBool::new(false)).collect();
        let workers = &self.workers;
        pool.run(most.min(made.len()), &|id| {
            let packer = &mut id.own(workers).packer;
            // what a worker found is in its own cache, so it takes that first
            for own in [true, false] {
                for (i, (owner, piece)) in made.iter().enumerate() {
                    if (*owner == id.index()) == own && !taken[i].load(Ordering::Relaxed) && !taken[i].swap(true, Ordering::Relaxed) {
                        let won = won.as_ref().map(|won| &won[i]);
                        let _ = kept[i].set(commit.piece::<P>(piece, &found[*owner][piece.found.clone()], won, first_ids[i], packer));
                    }
                }
            }
        });

        let mut counts = Counts::default();
        let mut blocks = Vec::with_capacity(made.len());
        let mut filed = Vec::new();
        let mut full = None;
        let mut last = 0;
        for ((owner, piece), kept) in made.iter().zip(kept) {
            let mut kept = kept.into_inner().ok_or_else(|| eyre!("checker error: a piece of a span was lost"))?;
            let before = &held(&mut self.workers[*owner]).rows[piece.rows.clone()];
            let done = limit.saturating_sub(piece.first).min(before.len() as u32 - 1) as usize;
            let first = pieces[piece.index].start;
            if let Some(m) = marked_row(first, done) {
                let mut at = counts;
                at.add(Counts { inserted: kept.marked, ..before[m] });
                mark((first + m) as u64, at);
            }
            if done > 0 {
                last = before[done].generated - before[done - 1].generated;
            }
            counts.add(Counts { inserted: kept.inserted, ..before[done] });
            blocks.append(&mut kept.blocks);
            filed.append(&mut kept.filed);
            full = full.or(kept.full);
        }
        for (worker, mut found) in self.workers.iter_mut().zip(found) {
            let worker = held(worker);
            found.clear();
            worker.found = found;
            for slot in worker.known.drain(..) {
                self.claims.clear(slot);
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
            visited.overflowed(states, full)?;
        }
        Ok(Settled { rows: limit as usize, counts, last, end })
    }

    /// Expands `pieces`, consecutive rows, claiming each new state at its place
    fn generate(&self, pool: &mut Pool<'_>, most: usize, shared: &Shared<'_, P>, pieces: &[Range<usize>]) {
        let (cut, start) = (&shared.cut.0, pieces.first().map_or(0, |ids| ids.start));
        let next = Apart(AtomicUsize::new(0));
        let workers = &self.workers;
        pool.run(most.min(pieces.len()), &|id| {
            let mut worker = id.own(workers);
            for turn in 0.. {
                let index = next.0.fetch_add(1, Ordering::Relaxed);
                let Some(ids) = pieces.get(index) else { return };
                if turn == 0 {
                    worker.recent.fill(Fp128 { lo: 0, hi: 0 });
                    worker.suspect = NONE;
                }
                let first = (ids.start - start) as u32;
                if first > cut.load(Ordering::Relaxed) {
                    return;
                }
                if let Err(e) = worker.expand(shared, index, first, ids.clone()) {
                    worker.failed.get_or_insert(e);
                    cut.store(0, Ordering::Relaxed);
                    return;
                }
            }
        });
    }

    /// Looks up the keys the span claimed in a store of files, whose blocks a worker reads once
    /// for all it found there. The claim of a known key then names its discovery and no
    /// candidate
    fn resolve(&self, pool: &mut Pool<'_>, most: usize, shared: &Shared<'_, P>) {
        let workers = &self.workers;
        // a worker's own list may be long and another's empty, so none is tied to its thread
        let _ = pool.map(most, workers.len(), &|_, i| {
            let mut worker = workers[i].lock().unwrap_or_else(PoisonError::into_inner);
            if let Err(e) = worker.resolve(shared) {
                worker.failed.get_or_insert(e);
            }
        });
    }

    /// The candidates of a piece that won their keys, with the checks that only the state one
    /// worker keeps decides: one of its class under a VIEW or SYMMETRY. Those past a suspect
    /// row are listed unchecked, for their claims to be cleared
    fn confirm(claims: &SpanClaims, found: &[Candidate<P::St>], checks: Checks, live: bool, cut: &AtomicU32) -> Won {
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
            if !checks.plain && P::invariants_hold(&c.state) != 0 {
                cut.fetch_min(c.at.row(), Ordering::Relaxed);
            }
            if live {
                won.atoms.push::<P>(&c.state, false);
            }
        }
        won
    }

    /// Records the rows before `limit` in the liveness graph, in order, whose first new state is
    /// discovery `next`. The row where TLC's liveness step stops the search, with that step
    fn record(
        &self,
        (recorder, roots): (&mut Recorder<P>, u64),
        expanded: &Expanded<'_, P::St>,
        start: usize,
        mut next: u32,
        limit: u32,
    ) -> Option<(u32, Result<Next<P::St>>)> {
        let mut kept: Vec<(u32, P::St)> = Vec::new();
        for ((owner, piece), won) in expanded.made.iter().zip(expanded.won) {
            let mut worker = self.workers[*owner].lock().unwrap_or_else(PoisonError::into_inner);
            // an atom that raised is of a row from `limit` on
            worker.steps.settle();
            let found = &expanded.found[*owner][piece.found.clone()];
            let mut news = won.at.iter().enumerate().peekable();
            for (i, counts) in worker.rows[piece.rows.clone()].windows(2).enumerate() {
                let row = piece.first + i as u32;
                if row >= limit {
                    return None;
                }
                let mut step = || {
                    while let Some((n, &c)) = news.next_if(|(_, c)| found[**c as usize].at.row() == row) {
                        let c = &found[c as usize];
                        // a raised atom of a later state waits for TLC's step on the state that found it
                        recorder.admit_with(&c.state, false, &won.atoms, n)?;
                        self.claims.number(c.slot, u64::from(next));
                        next += 1;
                    }
                    kept.clear();
                    for edge in &worker.edges[piece.edges + counts[0].kept as usize..piece.edges + counts[1].kept as usize] {
                        let id = match edge.to {
                            To::Known(id) => u32::try_from(id)?,
                            To::Claimed(slot) => self.claims.numbered(slot).ok_or_else(|| eyre!("checker error: a step to a state with no number"))?,
                            To::Lost => return Err(eyre!("checker error: a step to a state that was never claimed")),
                        };
                        recorder.alias(id, &edge.state)?;
                        kept.push((id, edge.state));
                    }
                    let source = start + row as usize;
                    let first = piece.steps + counts[0].kept as usize + i;
                    let state = &worker.sources[piece.sources + i];
                    recorder.expanded_with(u32::try_from(source)?, state, (source as u64) < roots, &kept, &worker.steps, first)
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
    fn piece<P: Spec>(&self, piece: &Piece, found: &[Candidate<P::St>], won: Option<&Won>, mut next: u64, packer: &mut Packer) -> Kept {
        let first = self.start + piece.first as usize;
        let mark = piece.first + (first.next_multiple_of(SPACING) - first) as u32;
        let mut kept = Kept { marked: 0, inserted: 0, blocks: Vec::new(), filed: Vec::new(), full: None };
        let expect = |ahead: &Candidate<P::St>| {
            self.claims.expect_slot(ahead.slot);
            self.visited.expect::<P>(ahead.key);
        };
        let mut keep = |c: &Candidate<P::St>| {
            self.claims.clear(c.slot);
            if c.at.row() >= self.limit {
                return;
            }
            if self.files {
                kept.filed.push((c.key, next));
            } else if let Err(full) = self.visited.insert::<P>(c.key, next) {
                kept.full.get_or_insert(full);
            }
            next += 1;
            packer.push(c.state.as_ref());
            kept.inserted += 1;
            kept.marked += u64::from(c.at.row() < mark);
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
        packer.seal();
        kept.blocks = std::mem::take(&mut packer.blocks);
        kept
    }
}

/// The row of a piece from discovery `first` on, among its first `rows`, to mark
fn marked_row(first: usize, rows: usize) -> Option<usize> {
    let to = first.next_multiple_of(SPACING) - first;
    (to < rows).then_some(to)
}

impl<P: Spec> Worker<P> {
    /// Expands the states `ids`, rows of the span from `first` on
    fn expand(&mut self, shared: &Shared<'_, P>, index: usize, first: u32, ids: Range<usize>) -> Result<()> {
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
        for (i, parent) in parents.iter().enumerate() {
            let row = first + i as u32;
            if row > shared.cut.0.load(Ordering::Relaxed) {
                break;
            }
            if shared.live {
                self.sources.push(*parent);
                self.steps.push::<P>(parent, parent);
            }
            let mut sink = Sink { worker: self, shared, parent, row, kept: 0, generated: 0, suspect: false };
            let n = P::successors(parent, false, &mut sink);
            let (kept, generated, suspect) = (sink.kept, sink.generated, sink.suspect);
            if suspect || self.steps.raised() || (shared.checks.deadlock && (n == 0 || generated == 0)) {
                self.suspect(shared, row);
            }
            counts.add(Counts { generated, kept, inserted: 0 });
            self.rows.push(counts);
        }
        self.look(shared)?;
        self.parents = parents;
        self.pieces.push(Piece { rows: piece.rows.start..self.rows.len(), found: piece.found.start..self.found.len(), ..piece });
        Ok(())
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
                if row < shared.cut.0.load(Ordering::Relaxed) && shared.claims.winner(c.slot) == Some(c.at) && P::invariants_hold(&c.state) != 0 {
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
        shared.visited.look::<P>(keys, &mut self.scratch, |i, known| {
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
                    if !filed && shared.checks.plain && P::invariants_hold(state) != 0 {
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
        let Some(at) = at.filter(|_| !self.suspect) else {
            self.suspect = true;
            return;
        };
        if self.shared.checks.actions && eval_action_props::<P>(self.parent, s, &mut self.worker.bits).is_some() {
            self.suspect = true;
            return;
        }
        let key = self.shared.visited.key::<P>(s);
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
        self.shared.visited.expect::<P>(key);
        self.worker.batch.keys.push(key);
        self.worker.batch.states.push((at, *s));
        if self.worker.batch.keys.len() == BATCH
            && let Err(e) = self.worker.look(self.shared)
        {
            self.worker.failed.get_or_insert(e);
        }
    }

    fn overflow(&mut self) {
        self.suspect = true;
    }

    fn pruned(&mut self, _: u32) {
        self.suspect = true;
    }
}
