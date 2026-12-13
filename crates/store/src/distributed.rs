//! One participant of a level-synchronous owner-computes safety search
//!
//! All ranks execute the same sequence of exchanges. Ownership of visited keys never
//! changes, even when a small frontier is gathered for expansion on rank zero.

use crate::executor::Executor;
use crate::fp::FpKey;
use crate::partition::{Partitioner, ShardId};
use crate::spill::{
    Engine, Expanded, Faults, FrontierStore, Misses, SeedChecks, Shape, Span, SpillTotals, VisitedStore, first_failure,
    par_sort_with,
};
use eyre::{Result, bail, ensure};

/// Model features checked once before creating a distributed search
#[derive(Default)]
pub struct Features {
    /// State words contain process-local intern handles
    pub intern: bool,
    /// Evaluation requires a process-local runtime
    pub runtime: bool,
    /// Temporal checking needs the complete graph
    pub liveness: bool,
    /// Visited keys represent views
    pub view: bool,
    /// Visited keys represent orbits
    pub symmetry: bool,
}

/// A fixed-width, process-independent safety model
pub struct Safety<'a>(&'a Shape<'a>);

impl<'a> Safety<'a> {
    /// Rejects models whose local handles, effects or equivalence classes cannot be exchanged
    pub fn new(shape: &'a Shape<'a>, features: Features) -> Result<Self> {
        ensure!(
            !shape.orbits
                && !features.intern
                && !features.runtime
                && !features.liveness
                && !features.view
                && !features.symmetry,
            "distributed search requires packed safety BFS without intern, runtime, liveness, VIEW or SYMMETRY"
        );
        ensure!(shape.w > 0 && shape.init.len().is_multiple_of(shape.w), "invalid packed state width");
        // pruned initial states' failures carry no place in Init's order, which only a walk
        // over Init before the search gives them
        ensure!(
            shape.seed_checks == SeedChecks::Checked || shape.init_faults == Faults::default(),
            "distributed search needs Init's pruned failures checked in Init's order before the search"
        );
        Ok(Self(shape))
    }
}

/// Which failures of an expanded parent a late failure is: those of the parent and its
/// successors, or the first one the parent found past its own capacity overflow, which follows
/// every successor it kept
#[repr(u32)]
#[derive(Default, Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum Phase {
    /// Found expanding the parent or checking its new successors
    #[default]
    Successors = 0,
    /// Found past the parent's overflow, after every successor it kept
    After = 1,
}

/// Where a failure found after a capacity overflow falls in the level's order. A rank meets
/// its parents in frontier order, as the local spill loop does, and lower ranks come first
#[repr(C)]
#[derive(Default, Clone, Copy, Debug, Eq, PartialEq)]
pub struct LateAt {
    /// Rank that expanded the parent
    pub rank: ShardId,
    /// Failures of the parent or past its overflow
    pub phase: Phase,
    /// Parent's position in that rank's part of the level
    pub parent: u64,
}

impl LateAt {
    fn order(&self) -> (ShardId, u64, Phase) {
        (self.rank, self.parent, self.phase)
    }
}

impl Ord for LateAt {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.order().cmp(&other.order())
    }
}

impl PartialOrd for LateAt {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// A single reduction operand. Counts are per level, never cumulative
#[repr(C)]
#[derive(Default, Clone, Copy, Debug, Eq, PartialEq)]
pub struct LevelDelta {
    /// All generated states, including those pruned
    pub gen_all: u64,
    /// Generated states in the model
    pub gen_in: u64,
    /// Newly visited keys
    pub distinct_added: u64,
    /// States queued for expansion
    pub next_frontier_states: u64,
    /// Evaluation and model error bits
    pub faults: u64,
    /// Error bits of the first stopping failure after a capacity failure, zero for none
    pub late_faults: u64,
    /// Capacity errors, kept separate until model failures are known
    pub overflow_bits: u64,
    /// Position of the first stopping failure after a capacity failure
    pub late_at: LateAt,
    /// First failed invariant by configuration order
    pub inv: u32,
    /// Failed invariant of the first stopping failure after overflow
    pub late_inv: u32,
    /// Nonzero if a participant could not seal its next frontier
    pub blind: u32,
    /// Nonzero if a participant requests a checkpoint
    pub checkpoint_requested: u32,
}

impl LevelDelta {
    /// Associative reduction with the all-zero identity
    pub fn merge(mut self, other: Self) -> Self {
        self.gen_all = self.gen_all.saturating_add(other.gen_all);
        self.gen_in = self.gen_in.saturating_add(other.gen_in);
        self.distinct_added = self.distinct_added.saturating_add(other.distinct_added);
        self.next_frontier_states = self.next_frontier_states.saturating_add(other.next_frontier_states);
        self.faults |= other.faults;
        self.inv = first_failure(self.inv, other.inv);
        self.merge_late(other.late_at, Faults { err: other.late_faults, inv: other.late_inv });
        self.overflow_bits |= other.overflow_bits;
        self.blind |= other.blind;
        self.checkpoint_requested |= other.checkpoint_requested;
        self
    }

    /// Keeps the earliest late failure. Only stopping failures are ever recorded, so a later
    /// one never replaces an earlier one or adds its error bits, and parts of one parent's
    /// failure found on several owners combine
    fn merge_late(&mut self, at: LateAt, f: Faults) {
        if f.err == 0 {
            return;
        }
        if self.late_faults == 0 || at < self.late_at {
            (self.late_at, self.late_faults, self.late_inv) = (at, f.err, f.inv);
        } else if at == self.late_at {
            self.late_faults |= f.err;
            self.late_inv = first_failure(self.late_inv, f.inv);
        }
    }

    fn record(&mut self, f: Faults) {
        self.faults |= f.err;
        self.inv = first_failure(self.inv, f.inv);
    }

    /// Records a failure found after this rank's overflow at `at`. As in the local spill loop,
    /// only a failure that stops the run counts
    fn record_late(&mut self, shape: &Shape, at: LateAt, f: Faults) {
        if fails(shape, f) {
            self.merge_late(at, f);
        }
    }

    /// Records a failure of a parent expanded before this rank's overflow, or after it at `late`
    fn record_at(&mut self, shape: &Shape, late: Option<LateAt>, f: Faults) {
        match late {
            Some(at) => self.record_late(shape, at, f),
            None => self.record(f),
        }
    }

    fn stopping(&self, shape: &Shape) -> bool {
        self.overflow_bits != 0 || fails(shape, Faults { err: self.faults, inv: self.inv })
    }

    fn model_result(&self, shape: &Shape) -> Result<()> {
        let mut f = Faults { err: self.faults, inv: self.inv };
        if self.overflow_bits != 0 {
            if !fails(shape, f) {
                f.add(Faults { err: self.late_faults, inv: self.late_inv });
            }
            f.err |= self.overflow_bits;
        }
        (shape.check)(f.err, f.inv)
    }

    /// Applies the model's stop order before reporting an incomplete write
    pub fn check(&self, shape: &Shape) -> Result<()> {
        self.model_result(shape)?;
        ensure!(self.blind == 0, "visited or frontier write failed during exchange");
        ensure!(self.overflow_bits == 0, "one state exceeded expansion capacity");
        ensure!(
            ![self.gen_all, self.gen_in, self.distinct_added, self.next_frontier_states].contains(&u64::MAX),
            "level count saturated"
        );
        Ok(())
    }
}

/// Whether `f` holds a failure that stops the run
fn fails(shape: &Shape, f: Faults) -> bool {
    f.err != 0 && (shape.check)(f.err, f.inv).is_err()
}

/// Optional ordering information for an orbit representative
#[derive(Clone, Copy, Debug)]
pub struct Origin {
    /// Parent's global position
    pub parent_id: u64,
    /// Position in the parent's successor sequence
    pub succ_ord: u64,
}

/// A state without any process-local handles
pub struct Record<K: FpKey> {
    /// Content fingerprint used for routing
    pub key: K,
    /// Complete encoded state
    pub bytes: Vec<u8>,
    /// Optional ordering information
    pub origin: Option<Origin>,
}

/// Logical contents of an owned transfer, independent of the transport's physical format
pub enum Batch<K: FpKey> {
    /// An already visited part of a small level
    Frontier(Vec<u64>),
    /// Self-contained records for transports with variable-size states
    Serialized(Vec<Record<K>>),
    /// Candidates for one owner
    Candidates {
        /// Whole states paired with their fingerprints
        data: Misses<K>,
        /// For successors of a parent expanded after capacity overflow, that parent's place
        late: Option<LateAt>,
        /// Optional order per candidate
        origins: Option<Vec<Origin>>,
    },
}

/// An asynchronous exchange endpoint. Implementations own in-flight memory until
/// completion and must make progress on receives while draining the last sends
pub trait Transport<K: FpKey> {
    /// Registered host or device allocation and any producer event
    type SendBuf: Send;
    /// Owned receive buffer, including any event required before access
    type RecvBuf: Send;
    /// Completion notification for an enqueued send
    type Completion;
    /// Local rank
    fn shard_id(&self) -> ShardId;
    /// Total number of endpoints in each collective
    fn shards(&self) -> u32;
    /// Moves a logical batch into transport storage
    fn pack(&mut self, batch: Batch<K>) -> Result<Self::SendBuf>;
    /// Consumes a completed buffer, returning its payload and recycling its storage
    fn unpack(buf: Self::RecvBuf) -> Result<Batch<K>>;
    /// Enqueues without waiting for peer credits. Coalesce small sends until finish
    /// and retain their storage even if the caller drops the notification immediately
    fn scatter(&mut self, dst: ShardId, buf: Self::SendBuf) -> Result<Self::Completion>;
    /// Drains currently available receives without waiting for any peer
    fn poll_recv(&mut self, receive: &mut dyn FnMut(Self::RecvBuf) -> Result<()>) -> Result<()>;
    /// Flushes sends, signals completion and drains through every peer's last send
    fn finish_exchange(&mut self, receive: &mut dyn FnMut(Self::RecvBuf) -> Result<()>) -> Result<()>;
    /// Returns the reduction over all ranks, including this one
    fn barrier(&mut self, local: LevelDelta) -> Result<LevelDelta>;
    /// Wakes peers blocked in collectives after a local failure
    fn abort(&mut self);
    /// Whether to request a checkpoint at the next boundary
    fn checkpoint_requested(&self) -> bool {
        false
    }
}

/// One rank's state at a common boundary, ready to resume or stream to a checkpoint
pub struct Boundary<F> {
    /// Global search counts through the completed level
    pub totals: SpillTotals,
    /// Number of states across all participants
    pub width: u64,
    /// Local portion of the next frontier
    pub frontier: F,
}

/// Schedules a level on rank zero when the global frontier is smaller than this
pub const SMALL_LEVEL: u64 = 10_000;

/// Configuration shared by every participant
pub struct Job<'a, P, X> {
    /// Checked model
    pub model: Safety<'a>,
    /// Stable assignment of visited keys
    pub partition: &'a P,
    /// Scheduler for local work
    pub executor: &'a X,
    /// Exclusive threshold for gathering a level, zero disables gathering
    pub small_level: u64,
}

/// Runs until exhaustion or the first requested checkpoint. Supply the saved boundary
/// and restored visited store on every rank to continue
pub fn search<
    K: FpKey,
    E: Engine<K>,
    V: VisitedStore<K>,
    F: FrontierStore<V>,
    T: Transport<K>,
    P: Partitioner<K>,
    X: Executor,
>(
    job: &Job<P, X>,
    eng: &mut E,
    store: &mut V,
    net: &mut T,
    resume: Option<Boundary<F>>,
) -> Result<Boundary<F>> {
    let result = run(job, eng, store, net, resume);
    if result.is_err() {
        net.abort();
    }
    result
}

fn run<
    K: FpKey,
    E: Engine<K>,
    V: VisitedStore<K>,
    F: FrontierStore<V>,
    T: Transport<K>,
    P: Partitioner<K>,
    X: Executor,
>(
    job: &Job<P, X>,
    eng: &mut E,
    store: &mut V,
    net: &mut T,
    resume: Option<Boundary<F>>,
) -> Result<Boundary<F>> {
    let shape = job.model.0;
    let (w, chunk) = (shape.w, eng.chunk().max(1));
    let rank = net.shard_id();
    ensure!(net.shards() == job.partition.shards() && rank < net.shards(), "inconsistent shard topology");
    let limit = (64 << 20) / chunk.saturating_mul(w).saturating_mul(8).max(1);
    let mut seed = resume.is_none();
    let mut state = if let Some(state) = resume {
        state
    } else {
        let mut frontier = F::empty(w, chunk);
        if rank == 0 {
            frontier.push(store, shape.init)?;
        }
        frontier.seal(store)?;
        Boundary { totals: SpillTotals::default(), width: (shape.init.len() / w) as u64, frontier }
    };
    while seed || state.width != 0 {
        let mut cur = state.frontier;
        let totals = &mut state.totals;
        if !seed {
            totals.depth = totals.depth.checked_add(1).ok_or_else(|| eyre::eyre!("search depth overflow"))?;
            totals.widest = totals.widest.max(state.width);
            if state.width < job.small_level && net.shards() > 1 {
                let mut gathered = F::empty(w, chunk);
                let mut accept = |store: &mut V, buf| {
                    let Batch::Frontier(words) = T::unpack(buf)? else { bail!("expected frontier") };
                    ensure!(rank == 0 && words.len().is_multiple_of(w), "invalid frontier transfer");
                    gathered.push(store, &words)
                };
                loop {
                    let blocks = cur.read_batch(store, job.executor, limit)?;
                    if blocks.is_empty() {
                        break;
                    }
                    for words in blocks {
                        let buf = net.pack(Batch::Frontier(words))?;
                        net.scatter(0, buf)?;
                        net.poll_recv(&mut |buf| accept(store, buf))?;
                    }
                }
                net.finish_exchange(&mut |buf| accept(store, buf))?;
                gathered.seal(store)?;
                // no candidate may reach a rank still draining the gather
                let received =
                    net.barrier(LevelDelta { next_frontier_states: gathered.states(), ..LevelDelta::default() })?;
                ensure!(received.next_frontier_states == state.width, "incomplete frontier gather");
                cur = gathered;
            }
        }
        eng.begin_level(totals.depth);
        let mut local = LevelDelta::default();
        // a failing Init sends no state, so no owner writes after the run's failure is known
        let mut init_failed = false;
        if seed && rank == 0 {
            local.record(shape.init_faults);
            local.gen_all = shape.init_generated;
            init_failed = local.stopping(shape);
            if !init_failed && shape.seed_checks == SeedChecks::Check {
                init_failed = check_init(eng, shape, &mut local)?;
                eng.end_level()?;
                eng.begin_level(totals.depth);
            }
        }
        let mut owner = Owner { next: F::empty(w, chunk), delta: local, seed, rank };
        let mut overflow = false;
        let mut span = Span::new(chunk);
        // this rank's parents in frontier order, which orders failures found past an overflow
        let mut parent = 0u64;
        loop {
            let blocks = if init_failed { Vec::new() } else { cur.read_batch(store, job.executor, limit)? };
            if blocks.is_empty() {
                break;
            }
            for block in blocks {
                ensure!(block.len().is_multiple_of(w), "partial state in frontier");
                let mut words = block.as_slice();
                while !words.is_empty() {
                    // past an overflow each parent is a span of its own, so its failures keep
                    // their place, as in the local spill loop, whose span stays one state there
                    let mut len = if overflow { 1 } else { span.take(words.len() / w) };
                    let mut data = Misses::default();
                    let late = overflow.then_some(LateAt { rank, phase: Phase::Successors, parent });
                    loop {
                        match eng.expand(&words[..len * w], seed, &mut data)? {
                            Expanded::Done(c) => {
                                if !seed {
                                    owner.delta.gen_all = owner.delta.gen_all.saturating_add(c.gen_all);
                                }
                                owner.delta.gen_in = owner.delta.gen_in.saturating_add(c.gen_in);
                                owner.delta.record_at(shape, late, c.expand);
                                owner.delta.record_at(shape, late, c.reached);
                                let last = parent.saturating_add(len as u64 - 1);
                                owner.delta.record_late(shape, LateAt { rank, phase: Phase::After, parent: last }, c.late);
                                if late.is_none() {
                                    span.succeeded(chunk);
                                }
                                break;
                            }
                            Expanded::Overflow(o) => {
                                span.shrink(len);
                                if len > 1 {
                                    len = span.take(len);
                                } else if !eng.grow_level()? {
                                    owner.delta.record_at(shape, late, o.before);
                                    owner.delta.record_late(shape, LateAt { rank, phase: Phase::After, parent }, o.after);
                                    owner.delta.overflow_bits |= eng.overflow_bits().unwrap_or(shape.table_full);
                                    overflow = true;
                                    break;
                                }
                                data.truncate(0, w);
                            }
                        }
                    }
                    words = &words[len * w..];
                    parent = parent.saturating_add(len as u64);
                    route(job.partition, net, data, w, late)?;
                    net.poll_recv(&mut |buf| owner.ingest(T::unpack(buf)?, job, eng, store))?;
                }
            }
        }
        net.finish_exchange(&mut |buf| owner.ingest(T::unpack(buf)?, job, eng, store))?;
        eng.end_level()?;
        let Owner { mut next, mut delta, .. } = owner;
        let failed = if delta.stopping(shape) { None } else { next.seal(store).err() };
        delta.blind = u32::from(failed.is_some());
        delta.next_frontier_states = next.states();
        delta.checkpoint_requested = u32::from(net.checkpoint_requested());
        let delta = net.barrier(delta)?;
        if delta.blind != 0
            && delta.model_result(shape).is_ok()
            && let Some(err) = failed
        {
            return Err(err);
        }
        delta.check(shape)?;
        ensure!(delta.distinct_added == delta.next_frontier_states, "incomplete frontier");
        totals.gen_all =
            totals.gen_all.checked_add(delta.gen_all).ok_or_else(|| eyre::eyre!("generated count overflow"))?;
        totals.gen_in =
            totals.gen_in.checked_add(delta.gen_in).ok_or_else(|| eyre::eyre!("in-model count overflow"))?;
        totals.distinct =
            totals.distinct.checked_add(delta.distinct_added).ok_or_else(|| eyre::eyre!("distinct count overflow"))?;
        if seed {
            totals.init = delta.distinct_added;
        }
        state.width = delta.next_frontier_states;
        state.frontier = next;
        seed = false;
        if delta.checkpoint_requested != 0 {
            store.flush()?;
            break;
        }
    }
    Ok(state)
}

fn route<K: FpKey>(
    partition: &impl Partitioner<K>,
    net: &mut impl Transport<K>,
    data: Misses<K>,
    w: usize,
    late: Option<LateAt>,
) -> Result<()> {
    ensure!(data.fps.len().checked_mul(w) == Some(data.words.len()), "candidate width mismatch");
    let mut destinations = std::collections::BTreeMap::<_, Misses<K>>::new();
    let mut seen = std::collections::HashSet::new();
    let max = ((1 << 20) / w.saturating_add(K::WORDS) / 8).max(1);
    for (key, words) in data.fps.into_iter().zip(data.words.chunks_exact(w)) {
        if !seen.insert(key) {
            continue;
        }
        let rank = partition.owner(key);
        ensure!(rank < net.shards(), "invalid destination");
        let batch = destinations.entry(rank).or_default();
        batch.fps.push(key);
        batch.words.extend_from_slice(words);
        if batch.fps.len() >= max {
            let buf = net.pack(Batch::Candidates { data: std::mem::take(batch), late, origins: None })?;
            net.scatter(rank, buf)?;
        }
    }
    for (rank, data) in destinations {
        if !data.fps.is_empty() {
            let buf = net.pack(Batch::Candidates { data, late, origins: None })?;
            net.scatter(rank, buf)?;
        }
    }
    Ok(())
}

/// Checks Init's states in Init's order, as TLC's `DoInitFunctor` does, recording their faults
/// through the first that stops the run, and says whether one did. Each state goes through the
/// emit site alone, so one the CONSTRAINT prunes keeps its place among those it keeps, and a
/// state the level already holds is not checked again. The caller clears the level table after
fn check_init<K: FpKey>(eng: &mut impl Engine<K>, shape: &Shape, delta: &mut LevelDelta) -> Result<bool> {
    let w = shape.w;
    let mut data = Misses::default();
    let mut overflow = false;
    for (i, state) in shape.init.chunks_exact(w).enumerate() {
        let parent = i as u64;
        let late = overflow.then_some(LateAt { rank: 0, phase: Phase::Successors, parent });
        data.truncate(0, w);
        loop {
            match eng.expand(state, true, &mut data)? {
                Expanded::Done(c) => {
                    delta.record_at(shape, late, c.expand);
                    delta.record_at(shape, late, c.reached);
                    delta.record_late(shape, LateAt { rank: 0, phase: Phase::After, parent }, c.late);
                    break;
                }
                Expanded::Overflow(_) if eng.grow_level()? => data.truncate(0, w),
                Expanded::Overflow(o) => {
                    delta.record_at(shape, late, o.before);
                    delta.record_late(shape, LateAt { rank: 0, phase: Phase::After, parent }, o.after);
                    delta.overflow_bits |= eng.overflow_bits().unwrap_or(shape.table_full);
                    overflow = true;
                    break;
                }
            }
        }
        delta.record_at(shape, late, eng.check_new(&data.words)?);
        if fails(shape, Faults { err: delta.faults, inv: delta.inv }) || (overflow && delta.late_faults != 0) {
            return Ok(true);
        }
    }
    Ok(overflow)
}

struct Owner<F> {
    next: F,
    delta: LevelDelta,
    seed: bool,
    rank: ShardId,
}

impl<F> Owner<F> {
    fn ingest<K: FpKey, V: VisitedStore<K>, P: Partitioner<K>, X: Executor>(
        &mut self,
        batch: Batch<K>,
        job: &Job<P, X>,
        eng: &mut impl Engine<K>,
        store: &mut V,
    ) -> Result<()>
    where
        F: FrontierStore<V>,
    {
        let Self { next, delta, seed, rank } = self;
        let Batch::Candidates { data, late, origins: None } = batch else { bail!("expected safety candidates") };
        let shape = job.model.0;
        let w = shape.w;
        ensure!(data.fps.len().checked_mul(w) == Some(data.words.len()), "candidate width mismatch");
        let mut pairs: Vec<_> = data.fps.into_iter().enumerate().map(|(i, k)| (k, i)).collect();
        par_sort_with(&mut pairs, |p| p.0.leading(), job.executor);
        pairs.dedup_by_key(|p| p.0);
        let mut keys: Vec<_> = pairs.iter().map(|p| p.0).collect();
        ensure!(keys.iter().all(|&k| job.partition.owner(k) == *rank), "misrouted candidate");
        let found = store.filter_batch(&keys, job.executor)?;
        ensure!(found.len() == keys.len(), "partial visited filter");
        let mut fresh = Vec::new();
        keys.clear();
        for ((key, i), present) in pairs.into_iter().zip(found) {
            if !present {
                keys.push(key);
                fresh.extend_from_slice(&data.words[i * w..][..w]);
            }
        }
        if keys.is_empty() {
            return Ok(());
        }
        // Init's states were checked in Init's order before any was sent
        if !*seed {
            delta.record_at(shape, late, eng.check_new(&fresh)?);
        }
        // a stopped level needs no further writes, but every remaining batch
        // can still report a higher-priority failure. Rechecking is safe here
        // because packed safety models have no effects or orbit representatives
        // a late copy must not hide a regular candidate still in transit
        if late.is_none() && !delta.stopping(shape) {
            delta.distinct_added = delta.distinct_added.saturating_add(keys.len() as u64);
            store.insert_batch(keys)?;
            next.push(store, &fresh)?;
        }
        Ok(())
    }
}
