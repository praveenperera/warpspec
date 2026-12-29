//! Shared plain breadth-first search orchestration for CUDA and Metal.
//!
//! One level loop drives both discrete-memory CUDA devices (default-stream single-batch
//! execution with dynamic table growth, dynamic frontier growth, and restart on frontier
//! overflow) and unified-memory Metal devices (double-buffered in-flight command buffers,
//! volatile stop polling, and power-of-two table growth).

use std::cell::RefCell;
use std::collections::VecDeque;
use std::future::{Future, poll_fn};
use std::pin::Pin;
use std::rc::Rc;
use std::task::{Context, Poll, Waker};
use std::time::Duration;

use serde_json::{Value, json};
use warpspec_abi::search_counts::WorkerStop;
use warpspec_lir::meta::{ChecksRefusal, InitCutoff, InitEmission, ModelMeta, Stop, first_failure};

use crate::abi::{ERR_FRONTIER_FULL, ERR_TABLE_FULL, STOP_DONE, STOP_PAUSE, span_full};
use crate::error::{CapacityKind, Inconsistency, SearchError};
use crate::{Clock, DeviceLimits, LevelStop, Progress, Totals};

/// Levels queued per batch by default.
pub const BATCH: u32 = 16;

/// Minimum capacity (in candidates) of the ordered-representative (`SYMMETRY` / `VIEW`)
/// candidate staging buffers on GPU so a single parent producing multiple copies of the same
/// equivalence class fits even under a tiny fixed `--frontier` (e.g. `--frontier 1`).
pub const MIN_SYM_CANDS: u64 = 4096;

/// Most slots a table holds: the slot of a key is `((fp >> 32) * slots) >> 32`.
pub const MAX_SLOTS: u64 = 1 << 32;

/// Refuses frontier sizes no search on `engine` can start with: `first` states, growing to
/// at most `max`, where the engine's kernels count at most `limit`. An impossible size is a
/// capacity the engine lacks, so it declines the same way on every engine
pub fn check_frontier(
    engine: &str,
    (first, max): (u64, u64),
    limit: Option<u64>,
) -> Result<(), SearchError> {
    let most = limit.unwrap_or(u64::MAX);
    if (1..=max).contains(&first) && max <= most {
        return Ok(());
    }
    let range = limit.map_or("at least 1 state".into(), |n| format!("1 to {n} states"));
    Err(SearchError::Capacity(format!(
        "the {engine} frontier holds {range}, so it cannot start at {first} and grow to {max}"
    )))
}

/// The slots a growing table of `slots` moves to: fourfold while below `fourfold_below`,
/// then twofold; never past `max`.
pub fn grown_slots_with(slots: u64, max: u64, fourfold_below: u64) -> u64 {
    let by = if slots < fourfold_below { 4 } else { 2 };
    slots.saturating_mul(by).min(max)
}

/// The slots a growing table of `slots` moves to: fourfold while it is small, since each
/// growth pauses the search, then twofold from 2^26 slots (512 MiB), past which a fourfold
/// table may be far more than the model needs; never past `max`.
pub fn grown_slots(slots: u64, max: u64) -> u64 {
    grown_slots_with(slots, max, 1 << 26)
}

/// The states a table of `slots` holds before the search pauses to grow it, half its slots;
/// none for a table that cannot grow.
pub fn grow_at(slots: u64, max: u64) -> u64 {
    if slots < max { slots / 2 } else { u64::MAX }
}

/// The states a table of `slots` holds before the search pauses to grow it at load factor
/// `grow_load`; `u64::MAX` when the table cannot grow or `grow_load >= 1.0`.
pub fn grow_at_load(slots: u64, max: u64, grow_load: f64) -> u64 {
    if slots >= max || grow_load >= 1.0 {
        u64::MAX
    } else if (grow_load - 0.5).abs() < f64::EPSILON {
        slots / 2
    } else {
        (grow_load * slots as f64) as u64
    }
}

/// The states a frontier of `frontier` takes a level to before the search pauses to grow
/// it, a quarter, so that a level up to four times wider than the last still fits; none
/// for a frontier that cannot grow.
pub fn front_at(frontier: u64, max: u64) -> u64 {
    if frontier < max {
        (frontier / 4).max(1)
    } else {
        u64::MAX
    }
}

/// The frontier a growing frontier of `frontier` moves to, fourfold, never past `max`.
pub fn grown_frontier(frontier: u64, max: u64) -> u64 {
    frontier.saturating_mul(4).min(max)
}

/// The sizes a growth from `from` to `to` tries, largest first: `to`, then halving it while
/// it is still more than `from`, so a GPU without memory for the whole step still takes a
/// smaller one before the search stops growing.
pub fn growth_sizes(from: u64, to: u64) -> impl Iterator<Item = u64> {
    std::iter::successors(Some(to), |&s| Some(s / 2)).take_while(move |&s| s > from)
}

/// The first of `sizes` whose buffers `alloc` finds memory for, with them, or `None` when
/// none fits; `alloc` answers `Ok(None)` for a size the GPU has no memory for.
pub fn first_fit<T, E>(
    sizes: impl IntoIterator<Item = u64>,
    mut alloc: impl FnMut(u64) -> Result<Option<T>, E>,
) -> Result<Option<(u64, T)>, E> {
    for size in sizes {
        if let Some(b) = alloc(size)? {
            return Ok(Some((size, b)));
        }
    }
    Ok(None)
}

/// Control words read back from the GPU after a plain BFS batch.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct BfsControl {
    pub n: u64,
    pub stopped: u64,
    pub depth: u64,
    pub widest: u64,
    pub snap_gen_all: u64,
    pub snap_gen_in: u64,
}

/// Stats words read back from the GPU after a plain BFS batch.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct BfsStats {
    pub gen_all: u64,
    pub gen_in: u64,
    pub added: u64,
    pub err: u64,
    pub inv: u32,
}

/// Result of expanding one parent span in deterministic ordered (`SYMMETRY` or `VIEW`) mode.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SymExpandResult {
    /// Non-visited candidates emitted into the staging buffer (may exceed `sym_cand_cap`).
    pub n_cand: u64,
    /// Total successors generated by this span (before CONSTRAINT).
    pub gen_all: u64,
    /// Successors kept by CONSTRAINT in this span.
    pub gen_in: u64,
    /// Expansion-phase error bits (deadlock, encoding overflow, pruned invariant, candidate overflow).
    pub err: u64,
    /// Lowest nonzero pruned-invariant failure code in this span, or 0.
    pub inv: u32,
    /// GPU execution time in seconds (0.0 when untracked).
    pub gpu_s_nanos: u64,
}

/// Result of committing winning ordered (`SYMMETRY` or `VIEW`) candidates into the visited
/// table and next frontier.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SymCommitResult {
    /// Fingerprints newly inserted into the visited table during this commit.
    pub added: u64,
    /// Error bits from table insertion, invariant checks, or frontier capacity.
    pub err: u64,
    /// Lowest nonzero invariant failure code among committed winners, or 0.
    pub inv: u32,
    /// GPU execution time in seconds (0.0 when untracked).
    pub gpu_s_nanos: u64,
}

/// What the plain search does once its control words say it stopped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Next {
    /// The search is over, with or without an error.
    Done,
    /// The step paused before a level: grow the table, the frontiers, or both, then go on.
    Grow { table: bool, frontier: bool },
    /// The table filled mid-level: grow it and run the level again.
    Refill,
    /// A frontier overflowed, losing states the table holds: start over with larger ones.
    Restart,
}

/// Decides what the plain search does after stopping with control words `ctl` and stats `st`,
/// with table `(slots, max_slots)`, frontier `(frontier, max_frontier)`, and table growth
/// threshold `table_grow_at`.
pub fn next(
    ctl: &BfsControl,
    st: &BfsStats,
    (slots, max_slots): (u64, u64),
    (frontier, max_frontier): (u64, u64),
    table_grow_at: u64,
) -> Next {
    let err = st.err;
    if ctl.stopped == STOP_PAUSE && err == 0 {
        return Next::Grow {
            table: st.added >= table_grow_at,
            frontier: ctl.n >= front_at(frontier, max_frontier),
        };
    }
    retry(err, (slots, max_slots), (frontier, max_frontier))
}

fn retry(err: u64, (slots, max_slots): (u64, u64), (frontier, max_frontier): (u64, u64)) -> Next {
    // a lost frontier state makes every failure in this level provisional
    let table_full = err & ERR_TABLE_FULL != 0;
    if err & ERR_FRONTIER_FULL != 0 && frontier < max_frontier {
        Next::Restart
    } else if table_full && err & ERR_FRONTIER_FULL == 0 && slots < max_slots {
        Next::Refill
    } else {
        Next::Done
    }
}

/// Configuration for [`run_plain`].
#[derive(Clone, Copy, Debug)]
pub struct PlainConfig {
    pub slots: u64,
    pub max_slots: u64,
    pub frontier: u64,
    pub max_frontier: u64,
    pub batch: u32,
    /// Table load threshold before proactive growth (default 0.5; >= 1.0 disables proactive growth).
    pub grow_load: f64,
    /// Below this slot count, tables grow fourfold; at or above it, twofold.
    pub fourfold_below: u64,
    /// Maximum in-flight batches (1 for CUDA default stream; 2 for Metal pipelined command buffers).
    pub max_in_flight: usize,
    /// Minimum interval between draining the pipeline to report live progress.
    pub progress_every: Duration,
    /// Print and record per-level timings.
    pub levels: bool,
    /// Live progress hook.
    pub progress: Option<Progress>,
    /// Report table growth sizes as log2(slots) (Metal) rather than raw slot counts (CUDA).
    pub log2_grows: bool,
    /// Record each level using the post-batch control words (Metal) vs pre-batch input (CUDA).
    pub log_post_level: bool,
}

/// Outcome of [`run_plain`].
#[derive(Clone, Debug)]
pub struct PlainOutcome {
    pub totals: Totals,
    pub stop: Option<Stop>,
    pub device: String,
    pub setup_s: f64,
    pub seconds: f64,
    pub gpu_s: f64,
    pub slots: u64,
    pub frontier: u64,
    pub per_level: Vec<Value>,
    pub table_grows: Vec<Value>,
    pub frontier_grows: Vec<Value>,
    pub frontier_restarts: Vec<Value>,
}

/// How a plain search ended, read once from its outcome so that no caller decodes stop bits
/// or reads partial counts as totals
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PlainEnd {
    /// The queue drained with no error: the search's closing totals, Init's generated states
    /// included, and the states its seed level held (every kept initial state with repeats,
    /// or one per equivalence class under `SYMMETRY` or `VIEW`)
    Finished { totals: WorkerStop, seeded: u64 },
    /// Init generated no state, so the search checked nothing
    EmptyInit,
    /// A buffer filled; the counts reach partway into the level the search stopped in
    Capacity { kind: CapacityKind, partial: Totals },
    /// A check failed in the level the search stopped in. The counts reach partway into that
    /// level, and only an ordered walk names the failure TLC meets first
    Failed { stop: Stop, partial: Totals },
}

impl PlainOutcome {
    /// How the search ended, against the Init evidence of `meta`, the model it ran. A buffer
    /// that filled settles the search before any check failure the same level recorded,
    /// since the kernels stop checking a level once a buffer fills
    pub fn end(&self, meta: &ModelMeta) -> Result<PlainEnd, SearchError> {
        let emission = meta.init_emission()?;
        let t = self.totals;
        let Some(stop) = self.stop else {
            return match emission {
                InitEmission::Empty if t.gen_all != 0 || t.distinct != 0 => {
                    Err(SearchError::Inconsistent(Inconsistency::EmptyInitCounted {
                        generated: t.gen_all,
                        distinct: t.distinct,
                    }))
                }
                InitEmission::Empty => Ok(PlainEnd::EmptyInit),
                InitEmission::Emitted { generated } => Ok(PlainEnd::Finished {
                    totals: WorkerStop {
                        initial: generated.get(),
                        generated: t.gen_all,
                        distinct: t.distinct,
                        queue: 0,
                        // TLC reports depth 1 once Init generated any state, even when CONSTRAINT
                        // pruned every candidate so no BFS level ran
                        diameter: if t.distinct == 0 && t.depth == 0 && t.gen_all == generated.get()
                        {
                            1
                        } else {
                            t.depth
                        },
                    },
                    seeded: t.init,
                }),
            };
        };
        Ok(
            match LevelStop::try_from(stop).map_err(SearchError::Inconsistent)? {
                LevelStop::Capacity(kind) => PlainEnd::Capacity { kind, partial: t },
                LevelStop::Replay(stop) => PlainEnd::Failed { stop, partial: t },
            },
        )
    }
}

/// Backend operations needed by [`run_plain`].
pub trait BfsDevice {
    /// Holds the backend's allocated search buffers (`front[2]`, `table`, `stats`, `ctl`, etc.).
    type State;
    /// Token representing one submitted batch (`()` on CUDA; `InFlight` command buffer on Metal).
    type InFlight;
    type Error: From<warpspec_lir::meta::InitError> + From<ChecksRefusal>;

    fn device_name(&self) -> String;

    /// True if `err` represents device memory exhaustion (`Capacity` / `AllocError`), allowing
    /// growth/restart ladders to step down to a smaller size.
    fn is_capacity_error(err: &Self::Error) -> bool;

    /// Constructs a backend error for a search stop message.
    fn stopped_error(msg: String) -> Self::Error;

    /// Constructs a backend error for a typed capacity limit (frontier/candidate overflow).
    fn capacity_limit_error(_kind: warpspec_abi::CapacityKind, msg: String) -> Self::Error {
        Self::stopped_error(msg)
    }

    /// Allocates and initializes buffers for `(slots, frontier)` with `meta.init` and
    /// `init_pruned_stop(meta)`.
    fn init_state(
        &self,
        slots: u64,
        frontier: u64,
        meta: &ModelMeta,
    ) -> Result<Self::State, Self::Error>;

    /// Queues `count` levels starting at `first_level` (level 0 seeds `n_init` states, ordered
    /// when `ordered` is true) with pause thresholds `(grow_at, front_at)`.
    #[allow(clippy::too_many_arguments)]
    fn submit_batch(
        &self,
        state: &Self::State,
        first_level: u64,
        count: u64,
        n_init: u64,
        ordered: bool,
        grow_at: u64,
        front_at: u64,
    ) -> Result<Self::InFlight, Self::Error>;

    /// Waits for a submitted batch to finish; returns GPU time in seconds (0.0 when untracked).
    fn wait_batch(&self, inflight: Self::InFlight) -> Result<f64, Self::Error>;

    /// Non-blocking check whether the GPU has written a nonzero stop code into `ctl`.
    /// Used when `max_in_flight > 1` so pipelined submission stops once a segment pauses/ends.
    fn poll_stopped(&self, state: &Self::State) -> Result<bool, Self::Error>;

    /// Reads the control words (implicitly synchronizes on CUDA's default stream).
    fn read_control(&self, state: &Self::State) -> Result<BfsControl, Self::Error>;

    /// Reads the full stats words.
    fn read_stats(&self, state: &Self::State) -> Result<BfsStats, Self::Error>;

    /// Reads `(gen_all, distinct)` for live progress reporting.
    fn read_progress_counts(
        &self,
        state: &Self::State,
        ctl: &BfsControl,
    ) -> Result<(u64, u64), Self::Error> {
        let st = self.read_stats(state)?;
        let _ = ctl;
        Ok((st.gen_all, st.added))
    }

    /// Grows the visited table toward `to` slots and rehashes `added` fingerprints into it.
    /// Returns `Ok(Some((new_slots, gpu_s)))` if growth succeeded, or `Ok(None)` if the device
    /// lacks memory for any larger table.
    fn grow_table(
        &self,
        state: &mut Self::State,
        to: u64,
        added: u64,
    ) -> Result<Option<(u64, f64)>, Self::Error>;

    /// Grows both frontier buffers toward `to` states, preserving `n` states in `front[cur]`.
    /// Returns `Ok(Some(new_frontier))` if growth succeeded, or `Ok(None)` if the device lacks
    /// memory or does not grow frontiers in place.
    fn grow_frontier(
        &self,
        state: &mut Self::State,
        to: u64,
        cur: usize,
        n: u64,
    ) -> Result<Option<u64>, Self::Error>;

    /// Restores stats on a mid-level refill (`refill == true`), clears `CTL_STOPPED = 0`, and
    /// updates any indirect dispatch grid for `ctl.n`.
    fn resume(
        &self,
        state: &mut Self::State,
        ctl: &BfsControl,
        refill: bool,
    ) -> Result<(), Self::Error>;

    /// Evaluates fingerprints and invariant codes on `init` states (for `resolve_init_stop`).
    fn eval_init(&self, init: &[u64]) -> Result<(Vec<u64>, Vec<u32>), Self::Error>;

    /// Capacity of the ordered-representative candidate staging buffers (`cand`, `cand_fp`,
    /// `cand_key`). Only called when `meta.needs_ordered_representatives()` is true.
    fn sym_cand_cap(&self, state: &Self::State) -> u64;

    /// Expands `n` parents from `front[cur][offset..offset+n]` against the read-only visited
    /// table into the staging buffers without mutating the visited table or `next`.
    fn sym_expand_span(
        &self,
        state: &mut Self::State,
        cur: usize,
        offset: u64,
        n: u64,
    ) -> Result<SymExpandResult, Self::Error>;

    /// Reads `(cand_fp[0..n_cand], cand_key[0..n_cand])` produced by the last `sym_expand_span`.
    fn sym_read_candidates(
        &self,
        state: &Self::State,
        n_cand: u64,
    ) -> Result<(Vec<u64>, Vec<u64>), Self::Error>;

    /// Commits winning candidate indices `winners` (in ascending `(parent, succ)` order) into
    /// the visited table, checks their invariants, and stores them at `front[next][base_out..]`.
    /// Must be idempotent across table growth: fingerprints already present are skipped without
    /// double-counting `added`.
    fn sym_commit_winners(
        &self,
        state: &mut Self::State,
        next: usize,
        base_out: u64,
        winners: &[u32],
    ) -> Result<SymCommitResult, Self::Error>;
}

/// Sizes for the visited table, each frontier, and ordered candidate staging.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BfsBuffers {
    pub slots: u64,
    pub table_bytes: u64,
    pub frontier: u64,
    pub frontier_bytes: u64,
    pub candidate_capacity: u64,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct LevelTiming {
    pub depth: u64,
    pub states: u64,
    pub ms: f64,
}

#[derive(Debug)]
pub enum BfsAction {
    Initialize(BfsBuffers),
    /// Release the old search buffers before attempting this allocation.
    Restart(BfsBuffers),
    Submit {
        first_level: u64,
        count: u64,
        n_init: u64,
        ordered: bool,
        grow_at: u64,
        front_at: u64,
    },
    /// Wait for the oldest submission.
    Wait,
    Poll,
    Control,
    Stats,
    ProgressCounts(BfsControl),
    /// Allocate a new table and rehash the already inserted fingerprints.
    GrowTable {
        slots: u64,
        bytes: u64,
        added: u64,
    },
    GrowFrontier {
        states: u64,
        bytes: u64,
        current: usize,
        kept: u64,
    },
    Resume {
        control: BfsControl,
        refill: bool,
    },
    EvalInit,
    ExpandSpan {
        current: usize,
        offset: u64,
        count: u64,
    },
    ReadCandidates(u64),
    Commit {
        next: usize,
        base: u64,
        winners: Rc<[u32]>,
    },
}

#[derive(Debug)]
pub enum BfsEvent {
    Initialized(String),
    Restarted(bool),
    Submitted,
    Waited(f64),
    Polled(bool),
    Control(BfsControl),
    Stats(BfsStats),
    ProgressCounts(u64, u64),
    TableGrown(Option<(u64, f64)>),
    FrontierGrown(Option<u64>),
    Resumed,
    InitEvaluated(Vec<u64>, Vec<u32>),
    SpanExpanded(SymExpandResult, u64),
    Candidates(Vec<u64>, Vec<u64>),
    Committed(SymCommitResult),
}

#[derive(Debug)]
pub enum BfsStep {
    Action(BfsAction),
    Finished(PlainOutcome),
}

#[derive(Default)]
struct Exchange {
    action: Option<BfsAction>,
    event: Option<BfsEvent>,
}

type SearchFuture<'a> = Pin<Box<dyn Future<Output = Result<PlainOutcome, SearchError>> + 'a>>;

/// Drives the BFS request/response protocol, with one outstanding action at a time.
/// Each await in the search retains its continuation until the host replies to that action.
pub struct BfsMachine<'a> {
    exchange: Rc<RefCell<Exchange>>,
    search: Option<SearchFuture<'a>>,
}

impl<'a> BfsMachine<'a> {
    /// `clock` measures from the start of setup, including setup the host has already done.
    /// `log` receives level timings. The optional progress hook is in `cfg`.
    pub fn new(
        meta: &'a ModelMeta,
        mut cfg: PlainConfig,
        limits: DeviceLimits,
        clock: &'a impl Clock,
        log: Option<&'a mut dyn FnMut(LevelTiming)>,
    ) -> Result<(Self, BfsStep), SearchError> {
        crate::search_checks(meta)?;
        let row_bytes = (meta.words.max(1) as u64).checked_mul(8).ok_or_else(|| {
            SearchError::CapacityLimit {
                kind: CapacityKind::FrontierOverflow,
                message: "frontier row size exceeds u64".into(),
            }
        })?;
        let bytes = limits.storage_bytes();
        let ordered = meta.needs_ordered_representatives();
        let candidate_limit = (bytes / row_bytes).min(u64::from(u32::MAX));
        cfg.max_slots = cfg.max_slots.min(MAX_SLOTS).min(bytes / 8);
        cfg.max_frontier = cfg.max_frontier.min(bytes / row_bytes);
        if cfg.slots == 0 || cfg.max_slots == 0 {
            return Err(SearchError::Capacity("visited table does not fit".into()));
        }
        // Metal binds a table by its exponent, even when the byte limit is not a power of two.
        if cfg.log2_grows {
            cfg.max_slots = 1 << cfg.max_slots.ilog2();
            cfg.slots = 1 << cfg.slots.ilog2();
        }
        if cfg.max_frontier == 0
            || meta.init_states() as u64 > cfg.max_frontier
            || (ordered && candidate_limit < MIN_SYM_CANDS)
        {
            return Err(SearchError::CapacityLimit {
                kind: CapacityKind::FrontierOverflow,
                message: if meta.init_states() as u64 > cfg.max_frontier {
                    "frontier smaller than Init".into()
                } else {
                    "frontier or ordered staging does not fit".into()
                },
            });
        }
        cfg.slots = cfg.slots.min(cfg.max_slots);
        cfg.frontier = cfg.frontier.clamp(1, cfg.max_frontier);

        let exchange = Rc::new(RefCell::new(Exchange::default()));
        let io = BfsPort {
            exchange: Rc::clone(&exchange),
            row_bytes,
            ordered,
            log2_grows: cfg.log2_grows,
        };
        let search = Box::pin(async move {
            if ordered {
                run_plain_ordered(&io, meta, &cfg, clock, log).await
            } else {
                run_unordered(&io, meta, &cfg, clock, log).await
            }
        });
        let mut machine = Self {
            exchange,
            search: Some(search),
        };
        let first = machine.step()?;
        Ok((machine, first))
    }

    pub fn advance(&mut self, event: BfsEvent) -> Result<BfsStep, SearchError> {
        if self.search.is_none() {
            return Err(SearchError::Stopped("BFS has already finished".into()));
        }
        self.exchange.borrow_mut().event = Some(event);
        self.step()
    }

    fn step(&mut self) -> Result<BfsStep, SearchError> {
        let mut context = Context::from_waker(Waker::noop());
        match self
            .search
            .as_mut()
            .expect("active BFS")
            .as_mut()
            .poll(&mut context)
        {
            Poll::Pending => Ok(BfsStep::Action(
                self.exchange
                    .borrow_mut()
                    .action
                    .take()
                    .expect("BFS request"),
            )),
            Poll::Ready(result) => {
                self.search = None;
                result.map(BfsStep::Finished)
            }
        }
    }
}

struct BfsPort {
    exchange: Rc<RefCell<Exchange>>,
    row_bytes: u64,
    ordered: bool,
    log2_grows: bool,
}

macro_rules! request {
    ($io:expr, $action:expr, $response:pat => $result:expr) => {{
        let $response = $io.exchange($action).await else {
            return Err(SearchError::Stopped("unexpected BFS response".into()));
        };
        Ok::<_, SearchError>($result)
    }};
}

impl BfsPort {
    async fn exchange(&self, action: BfsAction) -> BfsEvent {
        self.exchange.borrow_mut().action = Some(action);
        poll_fn(|_| match self.exchange.borrow_mut().event.take() {
            Some(event) => Poll::Ready(event),
            None => Poll::Pending,
        })
        .await
    }

    fn buffers(&self, slots: u64, frontier: u64) -> BfsBuffers {
        let candidate_capacity = if self.ordered {
            frontier.max(MIN_SYM_CANDS).min(u64::from(u32::MAX))
        } else {
            0
        };
        BfsBuffers {
            slots,
            table_bytes: slots * 8,
            frontier,
            frontier_bytes: frontier * self.row_bytes,
            candidate_capacity,
        }
    }

    async fn initialize(&self, slots: u64, frontier: u64) -> Result<String, SearchError> {
        request!(self, BfsAction::Initialize(self.buffers(slots, frontier)),
            BfsEvent::Initialized(name) => name)
    }

    async fn restart(&self, slots: u64, from: u64, to: u64) -> Result<Option<u64>, SearchError> {
        for frontier in growth_sizes(from, to) {
            let allocated = request!(self, BfsAction::Restart(self.buffers(slots, frontier)),
                BfsEvent::Restarted(allocated) => allocated)?;
            if allocated {
                return Ok(Some(frontier));
            }
        }
        Ok(None)
    }

    #[allow(clippy::too_many_arguments)]
    async fn submit_batch(
        &self,
        first_level: u64,
        count: u64,
        n_init: u64,
        ordered: bool,
        grow_at: u64,
        front_at: u64,
    ) -> Result<(), SearchError> {
        request!(self, BfsAction::Submit { first_level, count, n_init, ordered, grow_at, front_at },
            BfsEvent::Submitted => ())
    }

    async fn wait_batch(&self) -> Result<f64, SearchError> {
        request!(self, BfsAction::Wait, BfsEvent::Waited(seconds) => seconds)
    }

    async fn poll_stopped(&self) -> Result<bool, SearchError> {
        request!(self, BfsAction::Poll, BfsEvent::Polled(stopped) => stopped)
    }

    async fn read_control(&self) -> Result<BfsControl, SearchError> {
        request!(self, BfsAction::Control, BfsEvent::Control(control) => control)
    }

    async fn read_stats(&self) -> Result<BfsStats, SearchError> {
        request!(self, BfsAction::Stats, BfsEvent::Stats(stats) => stats)
    }

    async fn read_progress_counts(&self, control: BfsControl) -> Result<(u64, u64), SearchError> {
        request!(self, BfsAction::ProgressCounts(control),
            BfsEvent::ProgressCounts(generated, distinct) => (generated, distinct))
    }

    async fn grow_table(
        &self,
        from: u64,
        slots: u64,
        added: u64,
    ) -> Result<Option<(u64, f64)>, SearchError> {
        let grown = request!(self, BfsAction::GrowTable { slots, bytes: slots * 8, added },
            BfsEvent::TableGrown(grown) => grown)?;
        if grown.is_some_and(|(size, _)| {
            !(from + 1..=slots).contains(&size) || (self.log2_grows && !size.is_power_of_two())
        }) {
            return Err(SearchError::Stopped("invalid grown table size".into()));
        }
        Ok(grown)
    }

    async fn grow_frontier(
        &self,
        from: u64,
        states: u64,
        current: usize,
        kept: u64,
    ) -> Result<Option<u64>, SearchError> {
        let grown = request!(self, BfsAction::GrowFrontier { states, bytes: states * self.row_bytes, current, kept },
            BfsEvent::FrontierGrown(grown) => grown)?;
        if grown.is_some_and(|size| !(from + 1..=states).contains(&size) || size < kept) {
            return Err(SearchError::Stopped("invalid grown frontier size".into()));
        }
        Ok(grown)
    }

    async fn resume(&self, control: BfsControl, refill: bool) -> Result<(), SearchError> {
        request!(self, BfsAction::Resume { control, refill }, BfsEvent::Resumed => ())
    }

    async fn level_stop(
        &self,
        meta: &ModelMeta,
        depth: u64,
        stop: Stop,
    ) -> Result<Stop, SearchError> {
        if crate::replay_seed(depth, stop)
            && stop.err & (crate::abi::ERR_INVARIANT | crate::abi::ERR_ENCODING) != 0
        {
            let evidence = request!(self, BfsAction::EvalInit, BfsEvent::InitEvaluated(fps, codes) => (fps, codes))?;
            crate::level_stop(meta, depth, stop, |_| Ok(evidence))
        } else {
            Ok(stop)
        }
    }

    async fn sym_expand_span(
        &self,
        current: usize,
        offset: u64,
        count: u64,
    ) -> Result<(SymExpandResult, u64), SearchError> {
        request!(self, BfsAction::ExpandSpan { current, offset, count },
            BfsEvent::SpanExpanded(expansion, capacity) => (expansion, capacity))
    }

    async fn sym_read_candidates(&self, n: u64) -> Result<(Vec<u64>, Vec<u64>), SearchError> {
        request!(self, BfsAction::ReadCandidates(n), BfsEvent::Candidates(fps, keys) => (fps, keys))
    }

    async fn sym_commit_winners(
        &self,
        next: usize,
        base: u64,
        winners: &Rc<[u32]>,
    ) -> Result<SymCommitResult, SearchError> {
        request!(self, BfsAction::Commit { next, base, winners: Rc::clone(winners) },
            BfsEvent::Committed(commit) => commit)
    }
}

fn record_level(
    out: &mut Vec<Value>,
    log: &mut Option<&mut dyn FnMut(LevelTiming)>,
    depth: u64,
    states: u64,
    ms: f64,
) {
    out.push(json!([depth, states, ms]));
    if let Some(sink) = log {
        sink(LevelTiming { depth, states, ms });
    }
}

/// Runs the plain breadth-first search on a synchronous native backend.
#[cfg(not(target_arch = "wasm32"))]
pub fn run_plain<D: BfsDevice>(
    dev: &D,
    meta: &ModelMeta,
    cfg: &PlainConfig,
    t_setup: std::time::Instant,
) -> Result<PlainOutcome, D::Error> {
    run_with_clock(
        dev,
        meta,
        cfg,
        DeviceLimits::UNBOUNDED,
        &crate::SystemClock::from_start(t_setup),
        Some(&mut crate::print_level),
    )
}

/// Drives the same BFS protocol with a synchronous device and caller-provided time and logging.
pub fn run_with_clock<'a, D: BfsDevice>(
    dev: &D,
    meta: &'a ModelMeta,
    cfg: &PlainConfig,
    limits: DeviceLimits,
    clock: &'a impl Clock,
    log: Option<&'a mut dyn FnMut(LevelTiming)>,
) -> Result<PlainOutcome, D::Error> {
    fn backend_error<D: BfsDevice>(error: SearchError) -> D::Error {
        match error {
            SearchError::Init(error) => D::Error::from(error),
            SearchError::Checks(error) => D::Error::from(error),
            SearchError::CapacityLimit { kind, message } => D::capacity_limit_error(kind, message),
            error @ (SearchError::Device(_)
            | SearchError::Load(_)
            | SearchError::Capacity(_)
            | SearchError::Stopped(_)
            | SearchError::Inconsistent(_)
            | SearchError::OrderedRecord(_)) => D::stopped_error(error.to_string()),
        }
    }

    let (mut machine, mut step) =
        BfsMachine::new(meta, *cfg, limits, clock, log).map_err(backend_error::<D>)?;
    let mut state = None;
    let mut queue = VecDeque::new();
    loop {
        let action = match step {
            BfsStep::Action(action) => action,
            BfsStep::Finished(outcome) => return Ok(outcome),
        };
        let event = match action {
            BfsAction::Initialize(b) => {
                state = Some(dev.init_state(b.slots, b.frontier, meta)?);
                BfsEvent::Initialized(dev.device_name())
            }
            BfsAction::Restart(b) => {
                drop(state.take());
                state = match dev.init_state(b.slots, b.frontier, meta) {
                    Ok(fresh) => Some(fresh),
                    Err(error) if D::is_capacity_error(&error) => None,
                    Err(error) => return Err(error),
                };
                BfsEvent::Restarted(state.is_some())
            }
            BfsAction::Submit {
                first_level,
                count,
                n_init,
                ordered,
                grow_at,
                front_at,
            } => {
                queue.push_back(dev.submit_batch(
                    state.as_ref().expect("allocated BFS"),
                    first_level,
                    count,
                    n_init,
                    ordered,
                    grow_at,
                    front_at,
                )?);
                BfsEvent::Submitted
            }
            BfsAction::Wait => {
                BfsEvent::Waited(dev.wait_batch(queue.pop_front().expect("submitted BFS batch"))?)
            }
            BfsAction::Poll => {
                BfsEvent::Polled(dev.poll_stopped(state.as_ref().expect("allocated BFS"))?)
            }
            BfsAction::Control => {
                BfsEvent::Control(dev.read_control(state.as_ref().expect("allocated BFS"))?)
            }
            BfsAction::Stats => {
                BfsEvent::Stats(dev.read_stats(state.as_ref().expect("allocated BFS"))?)
            }
            BfsAction::ProgressCounts(control) => {
                let (generated, distinct) =
                    dev.read_progress_counts(state.as_ref().expect("allocated BFS"), &control)?;
                BfsEvent::ProgressCounts(generated, distinct)
            }
            BfsAction::GrowTable {
                slots,
                bytes: _,
                added,
            } => BfsEvent::TableGrown(dev.grow_table(
                state.as_mut().expect("allocated BFS"),
                slots,
                added,
            )?),
            BfsAction::GrowFrontier {
                states,
                bytes: _,
                current,
                kept,
            } => BfsEvent::FrontierGrown(dev.grow_frontier(
                state.as_mut().expect("allocated BFS"),
                states,
                current,
                kept,
            )?),
            BfsAction::Resume { control, refill } => {
                dev.resume(state.as_mut().expect("allocated BFS"), &control, refill)?;
                BfsEvent::Resumed
            }
            BfsAction::EvalInit => {
                let (fps, codes) = dev.eval_init(&meta.init)?;
                BfsEvent::InitEvaluated(fps, codes)
            }
            BfsAction::ExpandSpan {
                current,
                offset,
                count,
            } => {
                let allocated = state.as_mut().expect("allocated BFS");
                let expanded = dev.sym_expand_span(allocated, current, offset, count)?;
                BfsEvent::SpanExpanded(expanded, dev.sym_cand_cap(allocated))
            }
            BfsAction::ReadCandidates(n) => {
                let (fps, keys) =
                    dev.sym_read_candidates(state.as_ref().expect("allocated BFS"), n)?;
                BfsEvent::Candidates(fps, keys)
            }
            BfsAction::Commit {
                next,
                base,
                winners,
            } => BfsEvent::Committed(dev.sym_commit_winners(
                state.as_mut().expect("allocated BFS"),
                next,
                base,
                &winners,
            )?),
        };
        step = machine.advance(event).map_err(backend_error::<D>)?;
    }
}

async fn run_unordered(
    io: &BfsPort,
    meta: &ModelMeta,
    cfg: &PlainConfig,
    clock: &impl Clock,
    mut log: Option<&mut dyn FnMut(LevelTiming)>,
) -> Result<PlainOutcome, SearchError> {
    let n_init = meta.init_states() as u64;
    let init_only = meta.view_init_error;
    let per_batch = if cfg.levels || init_only {
        1
    } else {
        u64::from(cfg.batch.max(1))
    };
    let max_in_flight = cfg.max_in_flight.max(1);

    let mut slots = cfg.slots;
    let mut max_slots = cfg.max_slots;
    let mut frontier = cfg.frontier.max(n_init);
    let mut max_frontier = cfg.max_frontier;

    let device = io.initialize(slots, frontier).await?;
    let setup_s = clock.now().as_secs_f64();

    let start = clock.now();
    let mut gpu_s = 0.0;
    let mut per_level = Vec::new();
    let mut table_grows = Vec::new();
    let mut frontier_grows = Vec::new();
    let mut frontier_restarts = Vec::new();

    let mut first_level = 0u64;
    let init_distinct = n_init;
    let mut input: Option<(u64, u64)> = None;

    let build_outcome = async |c: &BfsControl,
                               st: &BfsStats,
                               init_distinct: u64,
                               slots: u64,
                               frontier: u64,
                               gpu_s: f64,
                               per_level: Vec<Value>,
                               table_grows: Vec<Value>,
                               frontier_grows: Vec<Value>,
                               frontier_restarts: Vec<Value>,
                               override_stop: Option<Stop>|
           -> Result<PlainOutcome, SearchError> {
        let tot = Totals {
            init: init_distinct,
            // the seed kernel counts no generated states; Init's count comes from the model
            gen_all: st.gen_all.saturating_add(meta.init_generated),
            gen_in: st.gen_in,
            distinct: st.added,
            depth: c.depth,
            widest: c.widest,
        };
        let stop = match override_stop {
            Some(s) => Some(s),
            None if st.err == 0 => None,
            None => Some(
                io.level_stop(meta, c.depth, Stop::new(st.err, st.inv))
                    .await?,
            ),
        };
        Ok(PlainOutcome {
            totals: tot,
            stop,
            device: device.clone(),
            setup_s,
            seconds: clock.elapsed_since(start).as_secs_f64(),
            gpu_s,
            slots,
            frontier,
            per_level,
            table_grows,
            frontier_grows,
            frontier_restarts,
        })
    };

    loop {
        let cur_grow_at = grow_at_load(slots, max_slots, cfg.grow_load);
        let cur_front_at = front_at(frontier, max_frontier);

        let t_first = clock.now();
        io.submit_batch(
            first_level,
            per_batch,
            n_init,
            false,
            cur_grow_at,
            cur_front_at,
        )
        .await?;
        let mut queued: VecDeque<Duration> = VecDeque::from([t_first]);
        let mut next_level = first_level.saturating_add(per_batch);
        let mut progress_due = clock.now();
        let mut last_ctl: Option<BfsControl> = None;

        while let Some(t_batch) = queued.pop_front() {
            let t_wait = clock.now();
            gpu_s += io.wait_batch().await?;

            if max_in_flight == 1 {
                let c = io.read_control().await?;
                if cfg.levels {
                    let ms = clock.elapsed_since(t_batch).as_secs_f64() * 1e3;
                    if cfg.log_post_level {
                        record_level(&mut per_level, &mut log, c.depth, c.n, ms);
                    } else if let Some((depth, n)) = input {
                        record_level(&mut per_level, &mut log, depth, n, ms);
                    }
                }
                input = Some((c.depth, c.n));
                if let Some(hook) = cfg.progress
                    && c.stopped != STOP_DONE
                {
                    let (gen_all, distinct) = io.read_progress_counts(c).await?;
                    hook(
                        c.depth,
                        gen_all.saturating_add(meta.init_generated),
                        distinct,
                        c.n,
                    );
                }
                if init_only || c.stopped != 0 {
                    last_ctl = Some(c);
                    break;
                }
                let t_next = clock.now();
                io.submit_batch(
                    next_level,
                    per_batch,
                    n_init,
                    false,
                    cur_grow_at,
                    cur_front_at,
                )
                .await?;
                next_level = next_level.saturating_add(per_batch);
                queued.push_back(t_next);
            } else {
                if cfg.levels {
                    let c = io.read_control().await?;
                    let ms = clock.elapsed_since(t_wait).as_secs_f64() * 1e3;
                    record_level(&mut per_level, &mut log, c.depth, c.n, ms);
                }
                if let Some(hook) = cfg.progress
                    && queued.is_empty()
                {
                    let c = io.read_control().await?;
                    let (gen_all, distinct) = io.read_progress_counts(c).await?;
                    hook(
                        c.depth,
                        gen_all.saturating_add(meta.init_generated),
                        distinct,
                        c.n,
                    );
                    progress_due = clock.now().saturating_add(cfg.progress_every);
                }
                if io.poll_stopped().await? || init_only {
                    continue;
                }
                let depth = match (cfg.levels, cfg.progress) {
                    (true, _) => 1,
                    (false, Some(_)) if clock.now() >= progress_due => 1,
                    (false, _) => max_in_flight,
                };
                while queued.len() < depth {
                    let t_next = clock.now();
                    io.submit_batch(
                        next_level,
                        per_batch,
                        n_init,
                        false,
                        cur_grow_at,
                        cur_front_at,
                    )
                    .await?;
                    next_level = next_level.saturating_add(per_batch);
                    queued.push_back(t_next);
                }
            }
        }

        let c = match last_ctl {
            Some(c) => c,
            None => io.read_control().await?,
        };
        let st = io.read_stats().await?;

        // Under a VIEW whose evaluation fails on an initial state, TLC checks Init and stops
        // unless Init failed an invariant or filled the table and seeds again into a larger one.
        if init_only && st.err == 0 {
            let cut = InitCutoff {
                generated: meta.init_generated,
                distinct: st.added,
            };
            return build_outcome(
                &c,
                &st,
                init_distinct,
                slots,
                frontier,
                gpu_s,
                per_level,
                table_grows,
                frontier_grows,
                frontier_restarts,
                Some(Stop::init_view(cut)),
            )
            .await;
        }

        let t_grow = clock.now();
        let was = (slots, frontier);
        let action = next(
            &c,
            &st,
            (slots, max_slots),
            (frontier, max_frontier),
            cur_grow_at,
        );
        // Under INIT_ERROR only Init's level runs: a full table refills, but a proactive pause
        // ends the search (already handled above when st.err == 0).
        let action = if init_only && !matches!(action, Next::Refill | Next::Restart) {
            Next::Done
        } else {
            action
        };

        match action {
            Next::Grow {
                table: grow_t,
                frontier: grow_f,
            } => {
                if grow_t {
                    let target = grown_slots_with(slots, max_slots, cfg.fourfold_below);
                    match io.grow_table(slots, target, st.added).await? {
                        Some((to, g_s)) => {
                            gpu_s += g_s;
                            slots = to;
                        }
                        None => {
                            max_slots = slots;
                        }
                    }
                }
                if grow_f {
                    let target = grown_frontier(frontier, max_frontier);
                    let cur = (c.depth % 2) as usize;
                    match io.grow_frontier(frontier, target, cur, c.n).await? {
                        Some(to) => {
                            frontier = to;
                        }
                        None => {
                            max_frontier = frontier;
                        }
                    }
                }
                let ms = clock.elapsed_since(t_grow).as_secs_f64() * 1e3;
                if slots != was.0 {
                    record_table_grow(&mut table_grows, was.0, slots, ms, false, cfg.log2_grows);
                }
                if frontier != was.1 {
                    frontier_grows.push(json!([was.1, frontier, ms]));
                }
                io.resume(c, false).await?;
                first_level = c.depth;
            }
            Next::Refill => {
                let target = grown_slots_with(slots, max_slots, cfg.fourfold_below);
                let Some((to, g_s)) = io.grow_table(slots, target, st.added).await? else {
                    return build_outcome(
                        &c,
                        &st,
                        init_distinct,
                        slots,
                        frontier,
                        gpu_s,
                        per_level,
                        table_grows,
                        frontier_grows,
                        frontier_restarts,
                        None,
                    )
                    .await;
                };
                gpu_s += g_s;
                slots = to;
                let ms = clock.elapsed_since(t_grow).as_secs_f64() * 1e3;
                record_table_grow(&mut table_grows, was.0, slots, ms, true, cfg.log2_grows);
                io.resume(c, true).await?;
                first_level = c.depth;
            }
            Next::Restart => {
                let full = build_outcome(
                    &c,
                    &st,
                    init_distinct,
                    slots,
                    frontier,
                    gpu_s,
                    per_level.clone(),
                    table_grows.clone(),
                    frontier_grows.clone(),
                    frontier_restarts.clone(),
                    None,
                )
                .await?;
                let from = frontier;
                let to = grown_frontier(from, max_frontier);
                // Free the old buffers before allocating the larger pair.
                let Some(f) = io.restart(slots, from, to).await? else {
                    return Ok(full);
                };

                frontier = f;
                let ms = clock.elapsed_since(t_grow).as_secs_f64() * 1e3;
                frontier_restarts.push(json!([from, f, ms]));
                first_level = 0;
                input = None;
            }
            Next::Done => {
                return build_outcome(
                    &c,
                    &st,
                    init_distinct,
                    slots,
                    frontier,
                    gpu_s,
                    per_level,
                    table_grows,
                    frontier_grows,
                    frontier_restarts,
                    None,
                )
                .await;
            }
        }
    }
}

fn record_table_grow(out: &mut Vec<Value>, from: u64, to: u64, ms: f64, forced: bool, log2: bool) {
    if log2 {
        out.push(json!([
            from.trailing_zeros(),
            to.trailing_zeros(),
            ms,
            forced
        ]));
    } else {
        out.push(json!([from, to, ms, forced]));
    }
}

/// Deterministic 1-worker BFS level loop for plain GPU searches under `SYMMETRY` or `VIEW`.
///
/// Level 0 seeds Init in exact Init order via `submit_batch(0, 1, ..., ordered = true)`.
/// Every subsequent level expands parents in ordered spans against the read-only visited table,
/// selects per-fingerprint winners by minimum `(parent_idx, succ_ord)` via
/// [`crate::symmetry::select_winners`], and commits winners in exact `(parent_idx, succ_ord)`
/// order into the visited table and next frontier.
async fn run_plain_ordered(
    io: &BfsPort,
    meta: &ModelMeta,
    cfg: &PlainConfig,
    clock: &impl Clock,
    mut log: Option<&mut dyn FnMut(LevelTiming)>,
) -> Result<PlainOutcome, SearchError> {
    let n_init = meta.init_states() as u64;
    let init_only = meta.view_init_error;

    let mut slots = cfg.slots;
    let mut max_slots = cfg.max_slots;
    let mut frontier = cfg.frontier.max(n_init);
    let mut max_frontier = cfg.max_frontier;

    let device = io.initialize(slots, frontier).await?;
    let setup_s = clock.now().as_secs_f64();

    let start = clock.now();
    let mut gpu_s = 0.0;
    let mut per_level = Vec::new();
    let mut table_grows = Vec::new();
    let mut frontier_grows = Vec::new();
    let mut frontier_restarts = Vec::new();

    #[allow(clippy::too_many_arguments)]
    let finish = async |totals: Totals,
                        err: u64,
                        inv: u32,
                        override_stop: Option<Stop>,
                        slots: u64,
                        frontier: u64,
                        gpu_s: f64,
                        per_level: Vec<Value>,
                        table_grows: Vec<Value>,
                        frontier_grows: Vec<Value>,
                        frontier_restarts: Vec<Value>|
           -> Result<PlainOutcome, SearchError> {
        let stop = match override_stop {
            Some(s) => Some(s),
            None if err == 0 => None,
            None => Some(
                io.level_stop(meta, totals.depth, Stop::new(err, inv))
                    .await?,
            ),
        };
        Ok(PlainOutcome {
            totals,
            stop,
            device: device.clone(),
            setup_s,
            seconds: clock.elapsed_since(start).as_secs_f64(),
            gpu_s,
            slots,
            frontier,
            per_level,
            table_grows,
            frontier_grows,
            frontier_restarts,
        })
    };

    'restart: loop {
        // ---- Level 0: ordered Init seeding ----
        let (
            init_distinct,
            mut gen_all,
            mut gen_in,
            mut distinct,
            mut depth,
            mut widest,
            mut cur_n,
        ) = loop {
            let cur_grow_at = grow_at_load(slots, max_slots, cfg.grow_load);
            let cur_front_at = front_at(frontier, max_frontier);
            let t_seed = clock.now();
            io.submit_batch(0, 1, n_init, true, cur_grow_at, cur_front_at)
                .await?;
            gpu_s += io.wait_batch().await?;
            let c = io.read_control().await?;
            let st = io.read_stats().await?;
            if cfg.levels && cfg.log_post_level {
                let ms = clock.elapsed_since(t_seed).as_secs_f64() * 1e3;
                record_level(&mut per_level, &mut log, c.depth, c.n, ms);
            }
            if init_only && st.err == 0 {
                let tot = Totals {
                    init: c.n,
                    gen_all: st.gen_all.saturating_add(meta.init_generated),
                    gen_in: st.gen_in,
                    distinct: st.added,
                    depth: c.depth,
                    widest: c.widest,
                };
                let cut = InitCutoff {
                    generated: meta.init_generated,
                    distinct: st.added,
                };
                return finish(
                    tot,
                    0,
                    0,
                    Some(Stop::init_view(cut)),
                    slots,
                    frontier,
                    gpu_s,
                    per_level,
                    table_grows,
                    frontier_grows,
                    frontier_restarts,
                )
                .await;
            }
            let action = retry(st.err, (slots, max_slots), (frontier, max_frontier));
            if action == Next::Restart {
                let from = frontier;
                let to = grown_frontier(from, max_frontier);
                let t_grow = clock.now();
                let Some(f) = io.restart(slots, from, to).await? else {
                    let tot = Totals {
                        init: c.n,
                        gen_all: st.gen_all.saturating_add(meta.init_generated),
                        gen_in: st.gen_in,
                        distinct: st.added,
                        depth: c.depth,
                        widest: c.widest,
                    };
                    return finish(
                        tot,
                        st.err,
                        st.inv,
                        None,
                        slots,
                        frontier,
                        gpu_s,
                        per_level,
                        table_grows,
                        frontier_grows,
                        frontier_restarts,
                    )
                    .await;
                };

                frontier = f;
                frontier_restarts.push(json!([
                    from,
                    f,
                    clock.elapsed_since(t_grow).as_secs_f64() * 1e3
                ]));
                continue 'restart;
            }
            if action == Next::Refill {
                let t_grow = clock.now();
                let was = slots;
                let target = grown_slots_with(slots, max_slots, cfg.fourfold_below);
                if let Some((to, g_s)) = io.grow_table(slots, target, st.added).await? {
                    gpu_s += g_s;
                    slots = to;
                    record_table_grow(
                        &mut table_grows,
                        was,
                        slots,
                        clock.elapsed_since(t_grow).as_secs_f64() * 1e3,
                        true,
                        cfg.log2_grows,
                    );
                    io.resume(c, true).await?;
                    continue;
                }
                max_slots = slots;
            }
            if st.err != 0 || c.n == 0 {
                let tot = Totals {
                    init: c.n,
                    gen_all: st.gen_all.saturating_add(meta.init_generated),
                    gen_in: st.gen_in,
                    distinct: st.added,
                    depth: c.depth,
                    widest: c.widest,
                };
                return finish(
                    tot,
                    st.err,
                    st.inv,
                    None,
                    slots,
                    frontier,
                    gpu_s,
                    per_level,
                    table_grows,
                    frontier_grows,
                    frontier_restarts,
                )
                .await;
            }
            break (c.n, st.gen_all, st.gen_in, st.added, c.depth, c.widest, c.n);
        };

        let mut cur_idx = (depth % 2) as usize;
        // Proactive table/frontier growth right after seeding if Init already crossed thresholds.
        {
            let t_grow = clock.now();
            let was = (slots, frontier);
            if distinct >= grow_at_load(slots, max_slots, cfg.grow_load) {
                let target = grown_slots_with(slots, max_slots, cfg.fourfold_below);
                match io.grow_table(slots, target, distinct).await? {
                    Some((to, g_s)) => {
                        gpu_s += g_s;
                        slots = to;
                    }
                    None => max_slots = slots,
                }
            }
            if cur_n >= front_at(frontier, max_frontier) {
                let target = grown_frontier(frontier, max_frontier);
                match io.grow_frontier(frontier, target, cur_idx, cur_n).await? {
                    Some(to) => frontier = to,
                    None => max_frontier = frontier,
                }
            }
            let ms = clock.elapsed_since(t_grow).as_secs_f64() * 1e3;
            if slots != was.0 {
                record_table_grow(&mut table_grows, was.0, slots, ms, false, cfg.log2_grows);
            }
            if frontier != was.1 {
                frontier_grows.push(json!([was.1, frontier, ms]));
            }
        }

        // ---- Levels 1, 2, ...: ordered span expand + winner selection + commit ----
        loop {
            if let Some(hook) = cfg.progress {
                hook(
                    depth,
                    gen_all.saturating_add(meta.init_generated),
                    distinct,
                    cur_n,
                );
            }
            let t_level = clock.now();
            let next_idx = 1 - cur_idx;
            let mut next_offset = 0u64;
            let mut level_err = 0u64;
            let mut level_inv = 0u32;

            let mut a = 0u64;
            let mut span = cur_n.min(u64::from(u32::MAX));
            while a < cur_n {
                let b = (a + span).min(cur_n);
                let count = b - a;
                let (exp, cand_cap) = io.sym_expand_span(cur_idx, a, count).await?;
                gpu_s += exp.gpu_s_nanos as f64 * 1e-9;
                let full = span_full(exp.err, exp.n_cand, cand_cap.min(u64::from(u32::MAX)));
                if full != 0 {
                    if count > 1 {
                        // Candidate staging overflowed; retry a smaller span cleanly since
                        // `sym_expand_span` did not mutate `table` or `next`.
                        span = count / 2;
                        continue;
                    }
                    // Single state overflowed the candidate staging buffer.
                    // Under SYMMETRY or VIEW, never check invariants on dropped copies and never
                    // let a spec error from this incomplete expansion mask the capacity overflow
                    // (earlier completed spans' errors in `level_err` still precede it).
                    gen_all = gen_all.saturating_add(exp.gen_all);
                    gen_in = gen_in.saturating_add(exp.gen_in);
                    level_err |= full;
                    break;
                }

                gen_all = gen_all.saturating_add(exp.gen_all);
                gen_in = gen_in.saturating_add(exp.gen_in);

                if exp.n_cand > 0 {
                    let (fps, keys) = io.sym_read_candidates(exp.n_cand).await?;
                    let winners = crate::symmetry::read_winners(exp.n_cand, &fps, &keys)
                        .map_err(SearchError::Stopped)?;
                    let winners: Rc<[u32]> = winners.into();
                    let n_win = winners.len() as u64;
                    if n_win > 0 {
                        // Proactively grow the table before committing if this batch would push
                        // past the growth threshold.
                        while slots < max_slots
                            && distinct.saturating_add(n_win)
                                >= grow_at_load(slots, max_slots, cfg.grow_load)
                        {
                            let t_grow = clock.now();
                            let was = slots;
                            let target = grown_slots_with(slots, max_slots, cfg.fourfold_below);
                            match io.grow_table(slots, target, distinct).await? {
                                Some((to, g_s)) => {
                                    gpu_s += g_s;
                                    slots = to;
                                    record_table_grow(
                                        &mut table_grows,
                                        was,
                                        slots,
                                        clock.elapsed_since(t_grow).as_secs_f64() * 1e3,
                                        false,
                                        cfg.log2_grows,
                                    );
                                }
                                None => {
                                    max_slots = slots;
                                    break;
                                }
                            }
                        }

                        // Commit winning candidates; retry idempotently after table growth if
                        // `ERR_TABLE_FULL` happens while the table can still grow.
                        let mut commit_err = 0u64;
                        let mut commit_inv = 0u32;
                        loop {
                            let cm = io
                                .sym_commit_winners(next_idx, next_offset, &winners)
                                .await?;
                            gpu_s += cm.gpu_s_nanos as f64 * 1e-9;
                            distinct = distinct.saturating_add(cm.added);
                            commit_inv = first_failure(commit_inv, cm.inv);
                            if cm.err & ERR_TABLE_FULL != 0 && slots < max_slots {
                                // Preserve any non-table-full faults (e.g. invariant or frontier
                                // overflow) observed on the partial commit before retrying.
                                commit_err |= cm.err & !ERR_TABLE_FULL;
                                let t_grow = clock.now();
                                let was = slots;
                                let target = grown_slots_with(slots, max_slots, cfg.fourfold_below);
                                if let Some((to, g_s)) =
                                    io.grow_table(slots, target, distinct).await?
                                {
                                    gpu_s += g_s;
                                    slots = to;
                                    record_table_grow(
                                        &mut table_grows,
                                        was,
                                        slots,
                                        clock.elapsed_since(t_grow).as_secs_f64() * 1e3,
                                        true,
                                        cfg.log2_grows,
                                    );
                                    continue;
                                }
                                max_slots = slots;
                            }
                            commit_err |= cm.err;
                            break;
                        }

                        next_offset = next_offset.saturating_add(n_win);
                        // On a fixed table that filled under SYMMETRY or VIEW, stop before
                        // checking any later span that might contain a copy of a dropped
                        // equivalence class. If this span also had expansion-phase faults (e.g. a
                        // deadlock), we cannot order them against the partial commit's invariants,
                        // so report capacity alone.
                        if commit_err & ERR_TABLE_FULL != 0 {
                            if exp.err == 0 {
                                level_err |= commit_err;
                                level_inv = first_failure(level_inv, commit_inv);
                            } else {
                                level_err |= ERR_TABLE_FULL;
                            }
                            break;
                        }
                        level_err |= commit_err;
                        level_inv = first_failure(level_inv, commit_inv);
                        if next_offset > frontier {
                            level_err |= ERR_FRONTIER_FULL;
                            level_err |= exp.err;
                            level_inv = first_failure(level_inv, exp.inv);
                            break;
                        }
                    }
                }
                level_err |= exp.err;
                level_inv = first_failure(level_inv, exp.inv);
                // spans are in parent order, so later capacity loss cannot invalidate a
                // failure already found in a complete prefix
                if matches!(
                    LevelStop::try_from(Stop::new(level_err, level_inv)),
                    Ok(LevelStop::Replay(_))
                ) {
                    break;
                }
                a = b;
            }

            if cfg.levels {
                let ms = clock.elapsed_since(t_level).as_secs_f64() * 1e3;
                if cfg.log_post_level {
                    record_level(&mut per_level, &mut log, depth + 1, next_offset, ms);
                } else {
                    record_level(&mut per_level, &mut log, depth, cur_n, ms);
                }
            }

            if level_err != 0 {
                if retry(level_err, (slots, max_slots), (frontier, max_frontier)) == Next::Restart {
                    let from = frontier;
                    let to = grown_frontier(from, max_frontier);
                    let t_grow = clock.now();
                    let Some(f) = io.restart(slots, from, to).await? else {
                        let tot = Totals {
                            init: init_distinct,
                            gen_all: gen_all.saturating_add(meta.init_generated),
                            gen_in,
                            distinct,
                            depth,
                            widest,
                        };
                        return finish(
                            tot,
                            level_err,
                            level_inv,
                            None,
                            slots,
                            frontier,
                            gpu_s,
                            per_level,
                            table_grows,
                            frontier_grows,
                            frontier_restarts,
                        )
                        .await;
                    };

                    frontier = f;
                    frontier_restarts.push(json!([
                        from,
                        f,
                        clock.elapsed_since(t_grow).as_secs_f64() * 1e3
                    ]));
                    continue 'restart;
                }
                let tot = Totals {
                    init: init_distinct,
                    gen_all: gen_all.saturating_add(meta.init_generated),
                    gen_in,
                    distinct,
                    depth,
                    widest,
                };
                return finish(
                    tot,
                    level_err,
                    level_inv,
                    None,
                    slots,
                    frontier,
                    gpu_s,
                    per_level,
                    table_grows,
                    frontier_grows,
                    frontier_restarts,
                )
                .await;
            }

            if next_offset == 0 {
                let tot = Totals {
                    init: init_distinct,
                    gen_all: gen_all.saturating_add(meta.init_generated),
                    gen_in,
                    distinct,
                    depth,
                    widest,
                };
                return finish(
                    tot,
                    0,
                    0,
                    None,
                    slots,
                    frontier,
                    gpu_s,
                    per_level,
                    table_grows,
                    frontier_grows,
                    frontier_restarts,
                )
                .await;
            }

            depth += 1;
            widest = widest.max(next_offset);
            cur_n = next_offset;
            cur_idx = next_idx;

            // Proactive frontier/table growth between levels.
            let t_grow = clock.now();
            let was = (slots, frontier);
            if distinct >= grow_at_load(slots, max_slots, cfg.grow_load) {
                let target = grown_slots_with(slots, max_slots, cfg.fourfold_below);
                match io.grow_table(slots, target, distinct).await? {
                    Some((to, g_s)) => {
                        gpu_s += g_s;
                        slots = to;
                    }
                    None => max_slots = slots,
                }
            }
            if cur_n >= front_at(frontier, max_frontier) {
                let target = grown_frontier(frontier, max_frontier);
                match io.grow_frontier(frontier, target, cur_idx, cur_n).await? {
                    Some(to) => frontier = to,
                    None => max_frontier = frontier,
                }
            }
            let ms = clock.elapsed_since(t_grow).as_secs_f64() * 1e3;
            if slots != was.0 {
                record_table_grow(&mut table_grows, was.0, slots, ms, false, cfg.log2_grows);
            }
            if frontier != was.1 {
                frontier_grows.push(json!([was.1, frontier, ms]));
            }
        }
    }
}
