//! The liveness pass on the GPU (msl/live.metal): the state graph recorded during a
//! breadth-first search, then per liveness check a product reachability search, a coloring
//! decomposition into strongly connected components, the fairness verdicts and a lasso. It
//! follows the CUDA coloring pass (`model/fair.rs`) step for step, with every atomic
//! 32 bits wide, and decides as the CPU pass (host/src/liveness.rs) does
//!
//! The caller sizes the recording: a safety search of the same model first (`bfs::run`) gives
//! the distinct states, the steps Next generates and a table that held them, so the recording
//! needs no growth and a count that differs from the safety search's is an error. Failures are
//! reported in the CPU pass's order: an invariant, deadlock or encoding overflow first, then
//! per level a `[][A]_v` conjunct, a step atom's error and a state atom's error. The GPU keeps
//! no order within a level, so a level where two steps fail different conjuncts, or two atoms
//! err, is `Verdict::Unordered`, which the caller checks on the CPU instead
//!
//! The fixed points (product reachability, the forward spread of colors, the backward spread
//! of marks) run as passes over the edges grouped by the BFS level of their source, in order,
//! so a stretch of the graph without back edges settles in one pass

use std::collections::{HashMap, HashSet};
use std::time::Instant;

use eyre::{Result, bail, eyre};
use warpspec_lir::meta::{AtomError, AtomPhase, InitCutoff, InitItem, InitPropCheck, PrunedFail};
use warpspec_trace::Lasso;

use crate::bfs::{ERR_DEADLOCK, ERR_ENCODING, ERR_INVARIANT, ERR_TABLE_FULL, Totals};
use crate::runtime::{Arg, Batch, Buffer, Gpu, Kernel};
use crate::{Check, LiveMeta, Model, Stop};

/// More states than the recording holds
pub const ERR_STATES_FULL: u64 = 64;
/// More edges than the recording holds
pub const ERR_EDGES_FULL: u64 = 128;
/// Two of Init's distinct states share a fingerprint
const ERR_INIT: u64 = 256;
const FULL: u64 = ERR_TABLE_FULL | ERR_STATES_FULL | ERR_EDGES_FULL;

/// The recording's control words (msl/live.metal `R_*`)
const R_STATES: usize = 0;
const R_EDGES: usize = 1;
const R_GEN_ALL: usize = 2;
const R_GEN_IN: usize = 4;
const R_ERR: usize = 6;
const R_INV: usize = 7;
const R_ACT_MIN: usize = 8;
const R_WORDS: usize = 16;

/// The product's control words (msl/live.metal `P_*`)
const P_CHANGED: usize = 0;
const P_FOUND: usize = 1;
const P_AGAIN: usize = 2;
const P_ACTIVE: usize = 3;
const P_NODES: usize = 4;
const P_ROOT: usize = 5;
const P_CUR: usize = 6;
const P_START: usize = 7;
const P_HIT: usize = 8;
const P_HIT_V: usize = 9;
const P_HIT_U: usize = 10;
const P_WORDS: usize = 16;
const NONE: u32 = u32::MAX;
/// A hit's `from` saying the seek's start already met its need
const HERE: u32 = u32::MAX;

/// Component flag bits (msl/live.metal `F_*`)
const F_CYCLIC: u32 = 0;
const F_ACCEPT: u32 = 2;

/// Edges a band of BFS levels holds at least before the fixed points dispatch it on its own
const BAND_EDGES: u64 = 1 << 15;

/// The recording's sizes, from a safety search of the same model
#[derive(Clone, Copy, Debug)]
pub struct Options {
    /// The visited set's slots, log2; a table this size held every state
    pub slots_log2: u32,
    /// Distinct states the safety search found
    pub states: u64,
    /// Steps Next generated that passed the constraints, Init's states excluded
    pub edges: u64,
    /// Threads per threadgroup
    pub group: usize,
}

/// The recording and the products do not fit the GPU; the caller can check on the CPU
#[derive(Debug)]
pub struct TooLarge(pub String);

impl std::fmt::Display for TooLarge {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for TooLarge {}

/// The recording's visited set, of 2^`slots_log2` slots, filled although a table that size
/// held every state in the safety search, since the recording inserts them in another order;
/// a larger table fits them
#[derive(Debug)]
pub struct TableFull {
    pub slots_log2: u32,
}

impl std::fmt::Display for TableFull {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "the liveness recording's visited set of 2^{} slots filled",
            self.slots_log2
        )
    }
}

impl std::error::Error for TableFull {}

/// Where a property conjunct failed outside a liveness check
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Violated {
    /// A state predicate, on this initial state in Init's order
    Initial(InitItem),
    /// A `[][A]_v` conjunct, on a step Next generated: a shortest behavior's states, each
    /// `words` words, from an initial state through the step that violates it
    Action(Vec<Vec<u64>>),
}

impl Violated {
    /// The runner's `kind`
    pub fn kind(&self) -> &'static str {
        match self {
            Self::Initial(_) => "initial",
            Self::Action(_) => "action",
        }
    }
}

/// How the pass ended
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// Every check holds
    Holds,
    /// The search stopped on an invariant, a deadlock or an encoding overflow
    Stopped(Stop),
    /// Evaluating a liveness atom raised an error
    AtomError(AtomError),
    /// Evaluating the named property's `[][A]_v` conjunct on a step raised an error, which
    /// TLC stops on as an error of the action property
    ActionError(String),
    /// A conjunct of `property` failed outside a liveness check, where `at` says
    PropertyViolated { property: String, at: Violated },
    /// Check `check` of `property` failed, with a lasso the host checked against the graph
    Temporal {
        property: String,
        check: usize,
        lasso: Lasso,
    },
    /// At this depth several steps or states fail differently, and which one TLC names
    /// depends on the order a one-worker search meets them, which the GPU does not keep
    Unordered(String),
}

/// A finished pass
#[derive(Debug)]
pub struct Outcome {
    pub totals: Totals,
    pub verdict: Verdict,
    pub device: String,
    pub compile_s: f64,
    /// Buffer allocation and clearing
    pub setup_s: f64,
    /// The recording search, and the checks after it
    pub search_s: f64,
    pub check_s: f64,
    /// GPU time summed over every command buffer
    pub gpu_s: f64,
    /// Steps Next generated that the recording kept, one per action reaching a successor, so
    /// the CPU pass's edges (distinct source and target pairs) may be fewer; stuttering steps
    /// are not counted, and a run that stopped counts the steps up to its stop
    pub steps: u64,
    /// The most reachable product cells of any check
    pub product_nodes: u64,
    /// Dispatches each check took
    pub dispatches: Vec<u64>,
}

/// msl/live.metal's `RecArgs`
#[repr(C)]
#[derive(Clone, Copy, Default)]
struct RecArgs {
    lo: u32,
    n: u32,
    k: u32,
    cap_states: u32,
    cap_edges: u32,
    n_action: u32,
    /// Nonzero when a state with no successor is a deadlock: the model's `check_deadlock`
    deadlock: u32,
}

/// msl/live.metal's `ProdArgs`
#[repr(C)]
#[derive(Clone, Copy, Default)]
struct ProdArgs {
    k: u32,
    n_acc: u32,
    accw: u32,
    n_fair: u32,
    fw: u32,
    lo: u32,
    n: u32,
    round: u32,
    need: u32,
    need_x: u32,
}

/// The bytes of a plain value, for `setBytes`
fn bytes_of<T: Copy>(v: &T) -> &[u8] {
    // SAFETY: T is plain data passed by value to a kernel
    unsafe { std::slice::from_raw_parts((v as *const T).cast(), size_of::<T>()) }
}

/// What a seek through the lasso's component looks for (msl/live.metal `NEED_*`)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Need {
    /// A cell whose tableau node is in acceptance set i
    Accept(u32),
    /// A cell whose state has fairness constraint j's `ENABLED <<A>>_v` false
    Disabled(u32),
    /// An edge that is fairness constraint j's `<<A>>_v` step
    Taken(u32),
    AnyEdge,
    Cell(u32),
}

impl Need {
    fn code(self) -> (u32, u32) {
        match self {
            Need::Accept(i) => (0, i),
            Need::Disabled(j) => (1, j),
            Need::Taken(j) => (2, j),
            Need::AnyEdge => (3, 0),
            Need::Cell(v) => (4, v),
        }
    }
}

/// The product sweeps, each a kernel of msl/live.metal
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Sweep {
    ReachInit,
    ReachStep,
    LabInit,
    ColInit,
    ColStep,
    MarkInit,
    MarkStep,
    Settle,
    FlagsCell,
    FlagsEdge,
    Verdict,
    Prune,
    Start,
    SeekInit,
    SeekStep,
    TrimInit,
    TrimEdge,
    TrimCell,
}

impl Sweep {
    const ALL: [Sweep; 18] = [
        Sweep::ReachInit,
        Sweep::ReachStep,
        Sweep::LabInit,
        Sweep::ColInit,
        Sweep::ColStep,
        Sweep::MarkInit,
        Sweep::MarkStep,
        Sweep::Settle,
        Sweep::FlagsCell,
        Sweep::FlagsEdge,
        Sweep::Verdict,
        Sweep::Prune,
        Sweep::Start,
        Sweep::SeekInit,
        Sweep::SeekStep,
        Sweep::TrimInit,
        Sweep::TrimEdge,
        Sweep::TrimCell,
    ];

    fn kernel(self) -> &'static str {
        match self {
            Sweep::ReachInit => "lv_reach_init",
            Sweep::ReachStep => "lv_reach_step",
            Sweep::LabInit => "lv_lab_init",
            Sweep::ColInit => "lv_col_init",
            Sweep::ColStep => "lv_col_step",
            Sweep::MarkInit => "lv_mark_init",
            Sweep::MarkStep => "lv_mark_step",
            Sweep::Settle => "lv_settle",
            Sweep::FlagsCell => "lv_flags_cell",
            Sweep::FlagsEdge => "lv_flags_edge",
            Sweep::Verdict => "lv_verdict",
            Sweep::Prune => "lv_prune",
            Sweep::Start => "lv_start",
            Sweep::SeekInit => "lv_seek_init",
            Sweep::SeekStep => "lv_seek_step",
            Sweep::TrimInit => "lv_trim_init",
            Sweep::TrimEdge => "lv_trim_edge",
            Sweep::TrimCell => "lv_trim_cell",
        }
    }
}

/// The order a fixed point's pass visits the bands of BFS levels in
#[derive(Clone, Copy, PartialEq, Eq)]
enum Order {
    /// Shallowest first, for what spreads forward along edges
    Up,
    /// Deepest first, for what spreads backward
    Down,
}

/// Consecutive BFS levels: their states and the real edges their states' expansion recorded
#[derive(Clone, Copy, Debug)]
struct Band {
    states: (u32, u32),
    edges: (u32, u32),
}

/// Bytes of `n` entries of `words` elements of `size` bytes, rounded up to the 16-byte blocks
/// `ws_zero` clears; None when they overflow
fn bytes(n: u64, words: u64, size: u64) -> Option<u64> {
    n.checked_mul(words)?
        .checked_mul(size)?
        .checked_next_multiple_of(16)
}

/// A tableau flattened as the kernels read it
struct Tableau {
    k: u32,
    init: Vec<u32>,
    lo: Vec<u32>,
    lits: Vec<u32>,
    so: Vec<u32>,
    succ: Vec<u32>,
    acc: Vec<u32>,
    accw: u32,
    n_acc: u32,
}

impl Tableau {
    fn of(c: &Check) -> Self {
        let k = c.nodes.len() as u32;
        let n_acc = c.accept.len() as u32;
        let accw = n_acc.div_ceil(32).max(1);
        let mut t = Tableau {
            k,
            init: c.nodes.iter().map(|n| u32::from(n.init)).collect(),
            lo: vec![0],
            lits: Vec::new(),
            so: vec![0],
            succ: Vec::new(),
            acc: vec![0; (k * accw) as usize],
            accw,
            n_acc,
        };
        for n in &c.nodes {
            t.lits.extend_from_slice(&n.lits);
            t.lo.push(t.lits.len() as u32);
            t.succ.extend_from_slice(&n.succ);
            t.so.push(t.succ.len() as u32);
        }
        for (i, set) in c.accept.iter().enumerate() {
            for &q in set {
                t.acc[(q * accw) as usize + i / 32] |= 1 << (i % 32);
            }
        }
        t
    }

    fn lits(&self, q: usize) -> &[u32] {
        &self.lits[self.lo[q] as usize..self.lo[q + 1] as usize]
    }

    fn state_ok(&self, g: &Graph, q: usize, s: u32) -> bool {
        self.lits(q)
            .iter()
            .all(|&l| l & 2 != 0 || g.state_bit(s, l >> 2) == (l & 1 != 0))
    }

    fn step_ok(&self, g: &Graph, q: usize, e: usize) -> bool {
        self.lits(q)
            .iter()
            .all(|&l| l & 2 == 0 || g.step_bit(e, l >> 2) == (l & 1 != 0))
    }

    fn accepts(&self, q: usize, i: usize) -> bool {
        self.acc[q * self.accw as usize + i / 32] >> (i % 32) & 1 != 0
    }
}

/// The recorded graph, read on the host
struct Graph<'a> {
    src: &'a [u32],
    dst: &'a [u32],
    sbits: &'a [u64],
    ebits: &'a [u64],
    n_init: u32,
    sw: usize,
    ew: usize,
}

impl Graph<'_> {
    fn state_bit(&self, s: u32, atom: u32) -> bool {
        self.sbits[s as usize * self.sw + atom as usize / 64] >> (atom % 64) & 1 != 0
    }

    fn step_bit(&self, e: usize, atom: u32) -> bool {
        self.ebits[e * self.ew + atom as usize / 64] >> (atom % 64) & 1 != 0
    }
}

/// One run's kernels and buffers
struct Run<'a> {
    gpu: Gpu,
    model: &'a Model,
    live: &'a LiveMeta,
    group: usize,
    zero: Kernel,
    seed: Kernel,
    expand: Kernel,
    resolve: Kernel,
    sweeps: Vec<Kernel>,
    // the recording
    table: Buffer,
    ids: Buffer,
    states: Buffer,
    sbits: Buffer,
    src: Buffer,
    dst: Buffer,
    ebits: Buffer,
    ctl: Buffer,
    act: Buffer,
    init_err: Buffer,
    rec: RecArgs,
    // the products, sized for the largest tableau
    prod: [Buffer; 7],
    pctl: Buffer,
    fair: Buffer,
    /// States, real edges and initial states once recorded
    n: u32,
    m: u32,
    n_init: u32,
    /// For each kept state in `model.meta.init`, its deduplicated id in `0..n_init`
    kept_id: Vec<usize>,
    bands: Vec<Band>,
    gpu_s: f64,
    dispatches: u64,
}

/// The per-cell arrays, by index into `Run::prod`
const REACH: usize = 0;
const PAR: usize = 1;
const COL: usize = 3;
const FLAGS: usize = 6;

impl Run<'_> {
    fn ctl(&self) -> Vec<u32> {
        // SAFETY: called only between command buffers
        unsafe { self.ctl.slice::<u32>(R_WORDS) }.to_vec()
    }

    fn pctl(&self, i: usize) -> u32 {
        // SAFETY: as above
        unsafe { self.pctl.slice::<u32>(P_WORDS)[i] }
    }

    fn set_pctl(&self, i: usize, v: u32) {
        // SAFETY: as above
        unsafe { self.pctl.slice_mut::<u32>(P_WORDS)[i] = v };
    }

    /// Clears `b` on the GPU, which also maps its pages for the GPU
    fn clear(&self, b: &mut Batch, buf: &Buffer) {
        let blocks = (buf.bytes / 16) as u64;
        b.dispatch(
            &self.zero,
            &[Arg::Buf(buf), Arg::Bytes(bytes_of(&blocks))],
            blocks,
            self.zero.max_threads().min(1024),
        );
    }

    fn finish(&mut self, b: Batch) -> Result<()> {
        self.gpu_s += b.finish()?.gpu_s;
        Ok(())
    }

    fn rec_dispatch(&self, b: &mut Batch, k: &Kernel, args: &RecArgs, extra: Option<&Buffer>) {
        let mut list = vec![
            Arg::Buf(&self.table),
            Arg::Buf(&self.ids),
            Arg::Buf(&self.states),
            Arg::Buf(&self.sbits),
            Arg::Buf(&self.src),
            Arg::Buf(&self.dst),
            Arg::Buf(&self.ebits),
            Arg::Buf(&self.ctl),
            Arg::Bytes(bytes_of(args)),
            Arg::Buf(&self.act),
        ];
        if let Some(x) = extra {
            list.push(Arg::Buf(x));
        }
        b.dispatch(k, &list, u64::from(args.n), self.group);
    }

    /// Dispatches `sweep` over items `lo .. lo + n` of the current check
    fn sweep(&mut self, b: &mut Batch, t: &[Buffer; 7], sweep: Sweep, args: ProdArgs) {
        if args.n == 0 {
            return;
        }
        let p = &self.prod;
        let list = [
            Arg::Buf(&self.src),
            Arg::Buf(&self.dst),
            Arg::Buf(&self.sbits),
            Arg::Buf(&self.ebits),
            Arg::Buf(&self.pctl),
            Arg::Bytes(bytes_of(&args)),
            Arg::Buf(&t[0]),
            Arg::Buf(&t[1]),
            Arg::Buf(&t[2]),
            Arg::Buf(&t[3]),
            Arg::Buf(&t[4]),
            Arg::Buf(&t[5]),
            Arg::Buf(&self.fair),
            Arg::Buf(&p[0]),
            Arg::Buf(&p[1]),
            Arg::Buf(&p[2]),
            Arg::Buf(&p[3]),
            Arg::Buf(&p[4]),
            Arg::Buf(&p[5]),
            Arg::Buf(&p[6]),
        ];
        let k = &self.sweeps[Sweep::ALL
            .iter()
            .position(|&s| s == sweep)
            .expect("a sweep")];
        b.dispatch(k, &list, u64::from(args.n), self.group);
        self.dispatches += 1;
    }

    /// Runs `sweep` over every state, or every initial state
    fn over_states(&mut self, t: &[Buffer; 7], sweep: Sweep, base: ProdArgs) -> Result<()> {
        let n = if sweep == Sweep::ReachInit {
            self.n_init
        } else {
            self.n
        };
        let mut b = self.gpu.batch()?;
        self.sweep(&mut b, t, sweep, ProdArgs { lo: 0, n, ..base });
        self.finish(b)
    }

    /// Runs `sweep` over the edges until a pass changes nothing; returns the passes
    fn fixpoint(
        &mut self,
        t: &[Buffer; 7],
        sweep: Sweep,
        order: Order,
        base: ProdArgs,
    ) -> Result<u32> {
        let mut passes = 0;
        loop {
            self.set_pctl(P_CHANGED, 0);
            let mut b = self.gpu.batch()?;
            let bands = self.bands.clone();
            let mut visit = |run: &mut Self, band: &Band| {
                let stutter = ProdArgs {
                    lo: band.states.0,
                    n: band.states.1 - band.states.0,
                    ..base
                };
                // real edges follow the n stuttering ones
                let real = ProdArgs {
                    lo: run.n + band.edges.0,
                    n: band.edges.1 - band.edges.0,
                    ..base
                };
                let (first, second) = if order == Order::Up {
                    (stutter, real)
                } else {
                    (real, stutter)
                };
                run.sweep(&mut b, t, sweep, first);
                run.sweep(&mut b, t, sweep, second);
            };
            match order {
                Order::Up => bands.iter().for_each(|band| visit(self, band)),
                Order::Down => bands.iter().rev().for_each(|band| visit(self, band)),
            }
            self.finish(b)?;
            passes += 1;
            if self.pctl(P_CHANGED) == 0 {
                return Ok(passes);
            }
        }
    }

    /// The graph as recorded, for the host
    fn graph(&self) -> Graph<'_> {
        let sw = self.live.state_words();
        let ew = self.live.step_words();
        let total = (self.n + self.m) as usize;
        // SAFETY: nothing is queued, and every slice is within the recording's buffers
        unsafe {
            Graph {
                src: self.src.slice(total),
                dst: self.dst.slice(total),
                sbits: self.sbits.slice(self.n as usize * sw),
                ebits: self.ebits.slice(total * ew),
                n_init: self.n_init,
                sw,
                ew,
            }
        }
    }

    fn state_words(&self, s: u32) -> &[u64] {
        let w = self.model.meta.words;
        // SAFETY: nothing is queued, and state s was recorded
        unsafe { &self.states.slice::<u64>((s as usize + 1) * w)[s as usize * w..] }
    }
}

/// Words per state of Init's distinct states in Init's order, and for each kept initial state
/// its deduplicated id in `0..distinct.len()`
fn distinct_init(model: &Model) -> (Vec<&[u64]>, Vec<usize>) {
    let w = model.meta.words.max(1);
    let mut seen: HashMap<&[u64], usize> = HashMap::new();
    let mut distinct = Vec::new();
    let mut ids = Vec::with_capacity(model.meta.init_states());
    for s in model.meta.init.chunks(w) {
        let id = *seen.entry(s).or_insert_with(|| {
            let id = distinct.len();
            distinct.push(s);
            id
        });
        ids.push(id);
    }
    (distinct, ids)
}

/// Records the state graph of `model` and checks its liveness properties
pub fn run(model: &Model, opts: &Options) -> Result<Outcome> {
    let Some(live) = model.live_meta() else {
        bail!("the model has no lowered liveness pass");
    };
    let w = model.meta.words as u64;
    let (sw, ew) = (live.state_words() as u64, live.step_words() as u64);
    let (init, kept_id) = distinct_init(model);
    let n_init = init.len() as u64;
    let cap_states = opts.states.max(n_init);
    let total_edges = cap_states.checked_add(opts.edges);
    let k_max = live
        .checks
        .iter()
        .map(|c| c.nodes.len() as u64)
        .max()
        .unwrap_or(0);
    let fw = |c: &Check| (2 + c.accept.len() as u64 + 4 * live.fair.len() as u64).div_ceil(32);
    let fw_max = live.checks.iter().map(fw).max().unwrap_or(1);
    let cells = cap_states.checked_mul(k_max);
    let (Some(total_edges), Some(cells)) = (total_edges, cells) else {
        return Err(TooLarge("the liveness graph overflows its counters".into()).into());
    };
    // ids of states, edges and cells are 32 bits; NONE marks no cell
    if total_edges >= u64::from(u32::MAX) || cells >= u64::from(u32::MAX) {
        return Err(TooLarge(format!(
            "{cap_states} states, {total_edges} edges and {cells} product cells exceed the Metal liveness pass's 32-bit ids"
        ))
        .into());
    }
    // each product array but the flags is its own buffer of one word a cell
    let cell_arrays = [
        "product reachability",
        "product parents",
        "product labels",
        "product colors",
        "product marks",
        "product components",
    ]
    .map(|what| (what, bytes(cells, 1, 4)));
    let sizes = [
        ("visited set", bytes(1 << opts.slots_log2, 1, 8)),
        ("state ids", bytes(1 << opts.slots_log2, 1, 4)),
        ("states", bytes(cap_states, w, 8)),
        ("state atoms", bytes(cap_states, sw, 8)),
        ("edge sources", bytes(total_edges, 1, 4)),
        ("edge targets", bytes(total_edges, 1, 4)),
        ("step atoms", bytes(total_edges, ew, 8)),
        ("component flags", bytes(cells, fw_max, 4)),
    ];
    let gpu = Gpu::new()?;
    let mut sum = 0u64;
    for (what, b) in sizes.into_iter().chain(cell_arrays) {
        let b = b.ok_or_else(|| TooLarge(format!("the liveness {what} overflow")))?;
        if b > gpu.max_buffer() as u64 {
            return Err(TooLarge(format!(
                "the liveness {what} need {b} bytes, over Metal's {}-byte buffer limit",
                gpu.max_buffer()
            ))
            .into());
        }
        sum = sum.saturating_add(b);
    }
    if sum > gpu.working_set() {
        return Err(TooLarge(format!(
            "the liveness graph and products need {} MiB, over the GPU's {} MiB working set",
            sum >> 20,
            gpu.working_set() >> 20
        ))
        .into());
    }

    let t_compile = Instant::now();
    let lib = gpu.compile_cached(&model.live_source(), model.pipeline_cache.as_deref())?;
    let sweeps = Sweep::ALL
        .iter()
        .map(|s| gpu.kernel(&lib, s.kernel()))
        .collect::<Result<Vec<_>>>()?;
    let kernel = |n: &str| gpu.kernel(&lib, n);
    let (zero, seed, expand, resolve) = (
        kernel("ws_zero")?,
        kernel("lv_seed")?,
        kernel("lv_expand")?,
        kernel("lv_resolve")?,
    );
    let compile_s = t_compile.elapsed().as_secs_f64();
    let group = sweeps
        .iter()
        .chain([&seed, &expand])
        .map(Kernel::max_threads)
        .fold(opts.group, usize::min);

    let t_setup = Instant::now();
    let buf = |n: u64, words: u64, size: u64, what: &str| -> Result<Buffer> {
        let b = bytes(n, words, size).ok_or_else(|| eyre!("{what}: overflow"))?;
        gpu.buffer(usize::try_from(b)?, what)
    };
    let cell_words = |i: usize| if i == FLAGS { fw_max } else { 1 };
    let prod: Vec<Buffer> = (0..7)
        .map(|i| buf(cells.max(1), cell_words(i), 4, "liveness product"))
        .collect::<Result<_>>()?;
    let act: Vec<u32> = live.action.iter().map(|(_, a)| *a).collect();
    let fair: Vec<u32> = live
        .fair
        .iter()
        .flat_map(|f| [u32::from(f.strong), f.enabled, f.step])
        .collect();
    let small = |xs: &[u32], what: &str| -> Result<Buffer> {
        let b = gpu.buffer(xs.len().max(1) * 4, what)?;
        // SAFETY: nothing is queued on a new buffer
        unsafe { b.slice_mut::<u32>(xs.len()).copy_from_slice(xs) };
        Ok(b)
    };
    let mut run = Run {
        model,
        live,
        group,
        table: buf(1 << opts.slots_log2, 1, 8, "liveness visited set")?,
        ids: buf(1 << opts.slots_log2, 1, 4, "liveness state ids")?,
        states: buf(cap_states, w, 8, "liveness states")?,
        sbits: buf(cap_states, sw, 8, "liveness state atoms")?,
        src: buf(total_edges, 1, 4, "liveness edge sources")?,
        dst: buf(total_edges, 1, 4, "liveness edge targets")?,
        ebits: buf(total_edges, ew, 8, "liveness step atoms")?,
        ctl: gpu.buffer(R_WORDS * 4, "liveness control")?,
        act: small(&act, "liveness actions")?,
        init_err: gpu.buffer(init.len().max(1) * 12, "liveness init errors")?,
        rec: RecArgs {
            lo: 0,
            n: 0,
            k: opts.slots_log2,
            cap_states: cap_states as u32,
            cap_edges: opts.edges as u32,
            n_action: act.len() as u32,
            deadlock: u32::from(model.meta.check_deadlock),
        },
        prod: prod.try_into().map_err(|_| eyre!("seven product arrays"))?,
        pctl: gpu.buffer(P_WORDS * 4, "liveness product control")?,
        fair: small(&fair, "liveness fairness")?,
        n: 0,
        m: 0,
        n_init: n_init as u32,
        kept_id,
        bands: Vec::new(),
        gpu_s: 0.0,
        dispatches: 0,
        sweeps,
        zero,
        seed,
        expand,
        resolve,
        gpu,
    };
    let mut b = run.gpu.batch()?;
    run.clear(&mut b, &run.table);
    run.finish(b)?;
    // SAFETY: nothing is queued
    unsafe {
        let st = run.states.slice_mut::<u64>(init.len() * w as usize);
        for (i, s) in init.iter().enumerate() {
            st[i * w as usize..(i + 1) * w as usize].copy_from_slice(s);
        }
        let c = run.ctl.slice_mut::<u32>(R_WORDS);
        c.fill(0);
        c[R_STATES] = n_init as u32;
    }
    let setup_s = t_setup.elapsed().as_secs_f64();

    let start = Instant::now();
    let mut tot = Totals {
        gen_in: model.init_states() as u64,
        gen_all: model.meta.init_generated,
        ..Totals::default()
    };
    let verdict = record(&mut run, &mut tot)?;
    let steps = u64::from(run.ctl()[R_EDGES]);
    let search_s = start.elapsed().as_secs_f64();
    let t_check = Instant::now();
    let mut product_nodes = 0;
    let mut dispatches = Vec::new();
    let verdict = match verdict {
        Some(v) => v,
        None => {
            if u64::from(run.n) != cap_states || u64::from(run.m) != opts.edges {
                bail!(
                    "checker error: the liveness search recorded {} states and {} steps, the safety search {cap_states} and {}",
                    run.n,
                    run.m,
                    opts.edges
                );
            }
            let mut b = run.gpu.batch()?;
            let args = RecArgs {
                lo: run.n,
                n: run.m,
                ..run.rec
            };
            let resolve = &run.resolve;
            run.rec_dispatch(&mut b, resolve, &args, None);
            run.finish(b)?;
            let mut found = Verdict::Holds;
            for (k, c) in live.checks.iter().enumerate() {
                let before = run.dispatches;
                let (lasso, nodes) = check(&mut run, c)?;
                dispatches.push(run.dispatches - before);
                product_nodes = product_nodes.max(nodes);
                if let Some(lasso) = lasso {
                    found = Verdict::Temporal {
                        property: c.property.clone(),
                        check: k,
                        lasso,
                    };
                    break;
                }
            }
            found
        }
    };

    Ok(Outcome {
        totals: tot,
        verdict,
        device: run.gpu.name(),
        compile_s,
        setup_s,
        search_s,
        check_s: t_check.elapsed().as_secs_f64(),
        gpu_s: run.gpu_s,
        steps,
        product_nodes,
        dispatches,
    })
}

/// The least and greatest failure of one kind a level saw, or None
fn failures(c: &[u32], kind: usize) -> Option<(u32, u32)> {
    let (lo, hi) = (c[R_ACT_MIN + 2 * kind], c[R_ACT_MIN + 2 * kind + 1]);
    (hi != 0).then_some((lo, hi))
}

/// The search with the graph recorded; a verdict when it stopped before the checks
fn record(run: &mut Run, tot: &mut Totals) -> Result<Option<Verdict>> {
    let live = run.live;
    let model = run.model;
    let meta = &model.meta;
    let k = run.rec.k;
    let stop = |c: &[u32]| -> Result<Option<Verdict>> {
        let err = u64::from(c[R_ERR]);
        if err & FULL == ERR_TABLE_FULL {
            return Err(TableFull { slots_log2: k }.into());
        }
        if err & FULL != 0 {
            bail!(
                "checker error: the liveness recording outgrew the safety search's sizes (error bits {err:#x})"
            );
        }
        if err & ERR_INIT != 0 {
            bail!("checker error: two initial states share a fingerprint");
        }
        let inv = c[R_INV];
        Ok(
            (err & (ERR_INVARIANT | ERR_DEADLOCK | ERR_ENCODING) != 0).then_some(Verdict::Stopped(
                Stop::new(err, if inv == 0 { 0 } else { u32::MAX - inv }),
            )),
        )
    };
    let atom = |base: u32, code: u32, phase: AtomPhase| {
        Verdict::AtomError(live.atom_error(base, code, phase))
    };
    let reset_mins = |run: &Run| {
        // SAFETY: nothing is queued
        let c = unsafe { run.ctl.slice_mut::<u32>(R_WORDS) };
        for i in 0..3 {
            c[R_ACT_MIN + 2 * i] = u32::MAX;
            c[R_ACT_MIN + 2 * i + 1] = 0;
        }
    };

    // Init, in Init's order, at ids 0..n_init
    reset_mins(run);
    let mut b = run.gpu.batch()?;
    let args = RecArgs {
        lo: 0,
        n: run.n_init,
        ..run.rec
    };
    let seed = &run.seed;
    run.rec_dispatch(&mut b, seed, &args, Some(&run.init_err));
    run.finish(b)?;
    let c = run.ctl();
    // capacity or duplicate-fingerprint errors abort before reading per-state Init arrays
    {
        let err = u64::from(c[R_ERR]);
        if err & FULL == ERR_TABLE_FULL {
            return Err(TableFull { slots_log2: k }.into());
        }
        if err & FULL != 0 {
            bail!(
                "checker error: the liveness recording outgrew the safety search's sizes (error bits {err:#x})"
            );
        }
        if err & ERR_INIT != 0 {
            bail!("checker error: two initial states share a fingerprint");
        }
    }
    tot.init = u64::from(c[R_STATES]);
    tot.distinct = tot.init;
    let n_init = run.n_init as usize;
    // SAFETY: nothing is queued
    let init_err = unsafe { run.init_err.slice::<u32>(n_init * 3) };
    let sw = live.state_words();
    // SAFETY: nothing is queued
    let init_bits = unsafe { run.sbits.slice::<u64>(n_init * sw) };
    // walk kept and pruned initial states in Init's generation order (`init_at`), checking
    // temporal state atoms first (matching CPU `host/src/init_order.rs:LiveEval::first`), then
    // invariants and initial-state PROPERTY predicates as TLC does. A temporal atom's error
    // (`AtomPhase::Initial`) goes to the CPU, which replays TLC's second pass over Init
    let mut seen_ids = HashSet::with_capacity(n_init);
    let mut kept_seen: u64 = 0;
    let pruned = meta.pruned.codes();
    let cutoff = |at: u32, distinct: usize| InitCutoff {
        generated: (u64::from(at) + 1).min(meta.init_generated),
        distinct: distinct as u64,
    };
    let apply_cutoff = |tot: &mut Totals, cut: InitCutoff, kept: u64| {
        tot.gen_all = cut.generated;
        tot.gen_in = kept;
        tot.distinct = cut.distinct;
        tot.depth = 1;
    };
    for (at, item) in meta.init_items() {
        match item {
            InitItem::Kept(i) => {
                let Some(&id) = run.kept_id.get(i) else {
                    continue;
                };
                if !seen_ids.insert(id) {
                    continue;
                }
                kept_seen += 1;
                let cut = cutoff(at, seen_ids.len());
                let temp_err = init_err[3 * id];
                let state_err = init_err[3 * id + 1];
                let inv = init_err[3 * id + 2];
                if temp_err != 0 {
                    return Ok(Some(atom(0, temp_err, AtomPhase::Initial)));
                }
                if inv != 0 {
                    apply_cutoff(tot, cut, kept_seen);
                    return Ok(Some(Verdict::Stopped(Stop::in_init(
                        ERR_INVARIANT,
                        inv,
                        cut,
                    ))));
                }
                if !live.init.is_empty() {
                    let bits = &init_bits[id * sw..(id + 1) * sw];
                    match live.check_init_props(bits, state_err) {
                        InitPropCheck::Holds => {}
                        InitPropCheck::Violated(idx) => {
                            apply_cutoff(tot, cut, kept_seen);
                            return Ok(Some(Verdict::PropertyViolated {
                                property: live.init[idx].0.clone(),
                                at: Violated::Initial(item),
                            }));
                        }
                        // `temp_err == 0` guarantees every ordinary temporal atom succeeded, so
                        // any error here is in a PROPERTY's initial predicate
                        InitPropCheck::Error(e) => {
                            apply_cutoff(tot, cut, kept_seen);
                            return Ok(Some(atom(0, e, AtomPhase::Init(cut))));
                        }
                    }
                }
                if state_err != 0 {
                    return Ok(Some(atom(0, state_err, AtomPhase::Initial)));
                }
            }
            InitItem::Pruned(j) => {
                let Some(p) = pruned else { continue };
                let code = p.init.get(j).copied().unwrap_or(0);
                if code == 0 {
                    continue;
                }
                let cut = cutoff(at, seen_ids.len());
                match p.parse(code) {
                    PrunedFail::Invariant(inv) => {
                        apply_cutoff(tot, cut, kept_seen);
                        return Ok(Some(Verdict::Stopped(Stop::in_init(
                            ERR_INVARIANT,
                            inv,
                            cut,
                        ))));
                    }
                    PrunedFail::Truncated => {
                        apply_cutoff(tot, cut, kept_seen);
                        return Ok(Some(Verdict::Stopped(Stop::in_init(ERR_ENCODING, 0, cut))));
                    }
                    PrunedFail::Property => {
                        if let Some((idx, is_err)) =
                            p.parse_property(code, meta.inv_eval_error, meta.inv_overflow)
                        {
                            if is_err {
                                let a = live.init.get(idx).map_or(0, |&(_, a)| a + 1);
                                apply_cutoff(tot, cut, kept_seen);
                                return Ok(Some(atom(0, a, AtomPhase::Init(cut))));
                            }
                            if let Some((name, _)) = live.init.get(idx) {
                                apply_cutoff(tot, cut, kept_seen);
                                return Ok(Some(Verdict::PropertyViolated {
                                    property: name.clone(),
                                    at: Violated::Initial(item),
                                }));
                            }
                        }
                    }
                }
            }
        }
    }
    if let Some(v) = stop(&c)? {
        return Ok(Some(v));
    }
    // an ordinary temporal atom on an initial state, whose error TLC follows with a second
    // pass over Init the CPU replays
    if let Some(e) = (0..n_init).map(|id| init_err[3 * id]).find(|&e| e != 0) {
        return Ok(Some(atom(0, e, AtomPhase::Initial)));
    }

    let (mut lo, mut hi) = (0u32, c[R_STATES]);
    let mut edges = 0u32;
    while lo < hi {
        tot.depth += 1;
        tot.widest = tot.widest.max(u64::from(hi - lo));
        reset_mins(run);
        let mut b = run.gpu.batch()?;
        let args = RecArgs {
            lo,
            n: hi - lo,
            ..run.rec
        };
        let expand = &run.expand;
        run.rec_dispatch(&mut b, expand, &args, None);
        run.finish(b)?;
        let c = run.ctl();
        let pair = |i: usize| u64::from(c[i]) | (u64::from(c[i + 1]) << 32);
        tot.gen_all = meta.init_generated + pair(R_GEN_ALL);
        tot.gen_in = (model.init_states() as u64) + pair(R_GEN_IN);
        tot.distinct = u64::from(c[R_STATES]);
        if let Some(v) = stop(&c)? {
            return Ok(Some(v));
        }
        let unordered = |a: String, b: String| {
            Verdict::Unordered(format!(
                "at depth {} one step {a} and another {b}",
                tot.depth
            ))
        };
        // a step failure key + 1: 2k + 1 violates `[][A]_v` conjunct k, 2k + 2 errs in it
        let step = |key: u32| {
            let (name, at) = &live.action[((key - 1) / 2) as usize];
            if (key - 1).is_multiple_of(2) {
                format!("violates {name}")
            } else {
                format!(
                    "fails evaluating liveness atom {}",
                    live.atom_name(live.state_atoms, at + 1)
                )
            }
        };
        // TLC checks a [][A]_v conjunct on each transition as it generates it, before it
        // evaluates any liveness predicate on the states reached
        if let Some((a, b)) = failures(&c, 0) {
            if a != b {
                return Ok(Some(unordered(step(a), step(b))));
            }
            let key = a - 1;
            let (name, _) = &live.action[(key / 2) as usize];
            return Ok(Some(if key % 2 == 0 {
                Verdict::PropertyViolated {
                    property: name.clone(),
                    at: Violated::Action(run.action_behavior(
                        (key / 2) as usize,
                        edges,
                        c[R_EDGES],
                    )),
                }
            } else {
                Verdict::ActionError(name.clone())
            }));
        }
        for (kind, base) in [(1, live.state_atoms), (2, 0)] {
            if let Some((a, b)) = failures(&c, kind) {
                return Ok(Some(if a == b {
                    atom(base, a, AtomPhase::Search)
                } else {
                    let err =
                        |x| format!("fails evaluating liveness atom {}", live.atom_name(base, x));
                    unordered(err(a), err(b))
                }));
            }
        }
        run.bands_push(lo, hi, edges, c[R_EDGES]);
        edges = c[R_EDGES];
        (lo, hi) = (hi, c[R_STATES]);
    }
    run.n = hi;
    run.m = edges;
    Ok(None)
}

impl Run<'_> {
    /// A shortest behavior that ends in a step violating `[][A]_v` conjunct `k`: from an
    /// initial state to the source of the first such step among real edges `e_lo..e_hi`, the
    /// level just recorded, then its target. Empty when no recorded step violates it
    fn action_behavior(&self, k: usize, e_lo: u32, e_hi: u32) -> Vec<Vec<u64>> {
        let base = self.rec.cap_states as usize;
        let ew = self.live.step_words();
        let end = base + e_hi as usize;
        // SAFETY: nothing is queued, the level's edges are recorded, and every slot an edge
        // names is within the visited set
        let (src, dst, ebits, ids) = unsafe {
            (
                self.src.slice::<u32>(end),
                self.dst.slice::<u32>(end),
                self.ebits.slice::<u64>(end * ew),
                self.ids.slice::<u32>(1usize << self.rec.k),
            )
        };
        let bit = |e: usize, atom: u32| ebits[e * ew + atom as usize / 64] >> (atom % 64) & 1 != 0;
        // the GPU keys a step by the first conjunct it fails, so the ones before k held
        let violates = |e: usize| {
            self.live.action[..k].iter().all(|(_, a)| bit(e, *a)) && !bit(e, self.live.action[k].1)
        };
        let Some(e) = (base + e_lo as usize..end).find(|&e| violates(e)) else {
            return Vec::new();
        };
        // real edges name their target by its slot in the visited set until lv_resolve
        let target = |e: usize| ids[dst[e] as usize];
        // ids are given level by level, so the first recorded step into a state comes from a
        // state one level shallower
        let from = src[e];
        let mut parent = vec![NONE; from as usize + 1];
        let earlier = base..base + e_lo as usize;
        for (&s, &slot) in src[earlier.clone()].iter().zip(&dst[earlier]) {
            let t = ids[slot as usize];
            if t >= self.n_init && t <= from && parent[t as usize] == NONE {
                parent[t as usize] = s;
            }
        }
        let mut path = vec![from];
        let mut s = from;
        while s >= self.n_init {
            s = parent[s as usize];
            if s == NONE {
                return Vec::new();
            }
            path.push(s);
        }
        path.reverse();
        path.push(target(e));
        path.iter().map(|&s| self.state_words(s).to_vec()).collect()
    }

    /// Adds a level to the bands the fixed points visit, merging small ones
    fn bands_push(&mut self, lo: u32, hi: u32, e_lo: u32, e_hi: u32) {
        match self.bands.last_mut() {
            Some(b)
                if u64::from(b.edges.1 - b.edges.0) + u64::from(b.states.1 - b.states.0)
                    < BAND_EDGES =>
            {
                b.states.1 = hi;
                b.edges.1 = e_hi;
            }
            _ => self.bands.push(Band {
                states: (lo, hi),
                edges: (e_lo, e_hi),
            }),
        }
    }
}

/// Searches one check's product for a fair accepting cycle; returns the lasso through the
/// first one found and the number of reachable product cells
fn check(run: &mut Run, c: &Check) -> Result<(Option<Lasso>, u64)> {
    let t = Tableau::of(c);
    let small = |xs: &[u32], what: &str| -> Result<Buffer> {
        let b = run.gpu.buffer(xs.len().max(1) * 4, what)?;
        // SAFETY: nothing is queued on a new buffer
        unsafe { b.slice_mut::<u32>(xs.len()).copy_from_slice(xs) };
        Ok(b)
    };
    let tb = [
        small(&t.init, "tableau")?,
        small(&t.lo, "tableau")?,
        small(&t.lits, "tableau")?,
        small(&t.so, "tableau")?,
        small(&t.succ, "tableau")?,
        small(&t.acc, "tableau")?,
        small(&[0], "unused")?,
    ];
    let n_fair = run.live.fair.len() as u32;
    let base = ProdArgs {
        k: t.k,
        n_acc: t.n_acc,
        accw: t.accw,
        n_fair,
        fw: (2 + t.n_acc + 4 * n_fair).div_ceil(32),
        ..ProdArgs::default()
    };
    let mut b = run.gpu.batch()?;
    for i in 0..7 {
        let p = &run.prod[i];
        run.clear(&mut b, p);
    }
    run.finish(b)?;
    // SAFETY: nothing is queued
    unsafe { run.pctl.slice_mut::<u32>(P_WORDS).fill(0) };
    run.set_pctl(P_FOUND, NONE);

    run.over_states(&tb, Sweep::ReachInit, base)?;
    run.fixpoint(&tb, Sweep::ReachStep, Order::Up, base)?;
    run.over_states(&tb, Sweep::LabInit, base)?;
    let nodes = u64::from(run.pctl(P_NODES));
    if nodes == 0 {
        return Ok((None, 0));
    }

    loop {
        // decompose every active work set into components
        loop {
            if !trim(run, &tb, base)? {
                break;
            }
            run.over_states(&tb, Sweep::ColInit, base)?;
            run.fixpoint(&tb, Sweep::ColStep, Order::Up, base)?;
            run.over_states(&tb, Sweep::MarkInit, base)?;
            run.fixpoint(&tb, Sweep::MarkStep, Order::Down, base)?;
            run.set_pctl(P_ACTIVE, 0);
            run.over_states(&tb, Sweep::Settle, base)?;
            if run.pctl(P_ACTIVE) == 0 {
                break;
            }
        }

        let mut b = run.gpu.batch()?;
        let flags = &run.prod[FLAGS];
        run.clear(&mut b, flags);
        run.finish(b)?;
        run.over_states(&tb, Sweep::FlagsCell, base)?;
        let mut b = run.gpu.batch()?;
        let all = ProdArgs {
            lo: 0,
            n: run.n + run.m,
            ..base
        };
        run.sweep(&mut b, &tb, Sweep::FlagsEdge, all);
        run.finish(b)?;
        run.set_pctl(P_FOUND, NONE);
        run.set_pctl(P_AGAIN, 0);
        run.over_states(&tb, Sweep::Verdict, base)?;
        let found = run.pctl(P_FOUND);
        if found != NONE {
            return Ok((Some(lasso(run, &t, &tb, base, found)?), nodes));
        }
        if run.pctl(P_AGAIN) == 0 {
            return Ok((None, nodes));
        }
        run.set_pctl(P_ACTIVE, 0);
        run.over_states(&tb, Sweep::Prune, base)?;
        if run.pctl(P_ACTIVE) == 0 {
            return Ok((None, nodes));
        }
    }
}

/// Settles the active cells that are components of their own until none is left (see
/// msl/live.metal on trimming); returns whether any cell is still active
fn trim(run: &mut Run, tb: &[Buffer; 7], base: ProdArgs) -> Result<bool> {
    let states = ProdArgs {
        lo: 0,
        n: run.n,
        ..base
    };
    let edges = ProdArgs {
        lo: 0,
        n: run.n + run.m,
        ..base
    };
    loop {
        run.set_pctl(P_CHANGED, 0);
        run.set_pctl(P_ACTIVE, 0);
        let mut b = run.gpu.batch()?;
        run.sweep(&mut b, tb, Sweep::TrimInit, states);
        run.sweep(&mut b, tb, Sweep::TrimEdge, edges);
        run.sweep(&mut b, tb, Sweep::TrimCell, states);
        run.finish(b)?;
        if run.pctl(P_ACTIVE) == 0 {
            return Ok(false);
        }
        if run.pctl(P_CHANGED) == 0 {
            return Ok(true);
        }
    }
}

/// The lasso through the component rooted at `root`, as the CPU pass builds it: a stem to the
/// component's least cell, then a cycle from there through a cell of every acceptance set and
/// a witness of every fairness constraint, and back; checked against the recorded graph
fn lasso(run: &mut Run, t: &Tableau, tb: &[Buffer; 7], base: ProdArgs, root: u32) -> Result<Lasso> {
    run.set_pctl(P_ROOT, root);
    run.set_pctl(P_START, NONE);
    run.over_states(tb, Sweep::Start, base)?;
    let start = run.pctl(P_START);
    // SAFETY: nothing is queued; every cell is below n * k
    let (reach, par) = unsafe {
        let cells = (run.n * t.k) as usize;
        (
            run.prod[REACH].slice::<u32>(cells),
            run.prod[PAR].slice::<u32>(cells),
        )
    };
    // a cell reach_init set holds 1, one reach_step reached holds its parent beside it
    let mut stem = vec![start];
    let mut v = start;
    while reach[v as usize] != 1 {
        if stem.len() > reach.len() {
            bail!("checker error: the liveness pass's reachability parents form a cycle");
        }
        v = par[v as usize];
        stem.push(v);
    }
    stem.reverse();

    let fw = base.fw;
    // the GPU indexes the flags in 64 bits, and so must the host
    let at = root as usize * fw as usize;
    // SAFETY: as above
    let flags = unsafe { run.prod[FLAGS].slice::<u32>(at + fw as usize) };
    let flag = |b: u32| flags[at + (b / 32) as usize] >> (b % 32) & 1 != 0;
    let mut needs: Vec<Need> = (0..t.n_acc).map(Need::Accept).collect();
    for (j, f) in run.live.fair.iter().enumerate() {
        let j = j as u32;
        if flag(F_ACCEPT + t.n_acc + 4 * j + 2) {
            needs.push(Need::Taken(j));
        } else if !f.strong {
            needs.push(Need::Disabled(j));
        }
    }
    debug_assert!(flag(F_CYCLIC));

    let mut cycle = vec![start];
    for need in needs {
        let cur = *cycle.last().expect("nonempty");
        cycle.extend(seek(run, tb, base, cur, need)?);
    }
    if cycle.len() == 1 {
        cycle.extend(seek(run, tb, base, start, Need::AnyEdge)?);
    }
    let cur = *cycle.last().expect("nonempty");
    cycle.extend(seek(run, tb, base, cur, Need::Cell(start))?);

    let g = run.graph();
    validate(&g, t, &run.live.fair, &stem, &cycle)
        .map_err(|e| eyre!("checker error: the Metal liveness pass found an invalid lasso: {e}"))?;
    let state = |v: &u32| v / t.k;
    let (stem, cycle): (Vec<u32>, Vec<u32>) = (
        stem.iter().map(state).collect(),
        cycle.iter().map(state).collect(),
    );
    Ok(states(run, &stem, &cycle))
}

/// The lasso through the state ids `stem` and `cycle` (closed: its last is its first) as
/// host/src/trace.rs `Lasso::new` keeps it: repeated states (a stuttering step) dropped, the
/// cycle's closing state dropped, and the stem's last state dropped when it starts the cycle
fn states(run: &Run, stem: &[u32], cycle: &[u32]) -> Lasso {
    let words = |ids: &[u32]| -> Vec<Vec<u64>> {
        let mut v: Vec<Vec<u64>> = ids.iter().map(|&s| run.state_words(s).to_vec()).collect();
        v.dedup();
        v
    };
    let mut cycle = words(cycle);
    while cycle.len() > 1 && cycle[0] == cycle[cycle.len() - 1] {
        cycle.pop();
    }
    let mut stem = words(stem);
    if stem.last().is_some_and(|s| Some(s) == cycle.first()) {
        stem.pop();
    }
    Lasso { stem, cycle }
}

/// Breadth-first from `cur` inside the lasso's component to the nearest cell meeting `need`,
/// or across the nearest edge meeting it; returns the cells after `cur` on the way
fn seek(run: &mut Run, tb: &[Buffer; 7], base: ProdArgs, cur: u32, need: Need) -> Result<Vec<u32>> {
    let (kind, x) = need.code();
    let base = ProdArgs {
        need: kind,
        need_x: x,
        ..base
    };
    run.set_pctl(P_CUR, cur);
    run.set_pctl(P_HIT, 0);
    run.over_states(tb, Sweep::SeekInit, base)?;
    let mut round = 1;
    while run.pctl(P_HIT) == 0 {
        run.set_pctl(P_CHANGED, 0);
        let mut b = run.gpu.batch()?;
        let all = ProdArgs {
            lo: 0,
            n: run.n + run.m,
            round,
            ..base
        };
        run.sweep(&mut b, tb, Sweep::SeekStep, all);
        run.finish(b)?;
        if run.pctl(P_HIT) == 0 && run.pctl(P_CHANGED) == 0 {
            bail!(
                "checker error: the Metal liveness pass's lasso search found no {need:?} in its component"
            );
        }
        round += 1;
    }
    let (v, u) = (run.pctl(P_HIT_V), run.pctl(P_HIT_U));
    if u == HERE {
        return Ok(Vec::new());
    }
    // SAFETY: nothing is queued; the seek parents of this seek's cells are in `col`
    let col = unsafe { run.prod[COL].slice::<u32>((run.n * base.k) as usize) };
    let mut path = vec![v];
    let mut x = u;
    while x != cur {
        if path.len() > col.len() {
            bail!("checker error: the Metal liveness pass's seek parents form a cycle");
        }
        path.push(x);
        x = col[x as usize];
    }
    path.reverse();
    Ok(path)
}

/// Checks a lasso of product cells against the recorded graph: the stem starts at an initial
/// cell, each step is a product edge, and the cycle returns to its start, meets every
/// acceptance set and is fair
fn validate(
    g: &Graph,
    t: &Tableau,
    fair: &[crate::Fair],
    stem: &[u32],
    cycle: &[u32],
) -> Result<()> {
    let k = t.k;
    let split = |v: u32| (v / k, (v % k) as usize);
    let Some(&first) = stem.first() else {
        bail!("the stem is empty");
    };
    let (s0, q0) = split(first);
    if s0 >= g.n_init || t.init[q0] == 0 || !t.state_ok(g, q0, s0) {
        bail!("the stem starts at cell {first} (state {s0}, node {q0}), not an initial one");
    }
    if stem.last() != cycle.first() || cycle.first() != cycle.last() || cycle.len() < 2 {
        bail!("the cycle does not close at the stem's end: stem {stem:?}, cycle {cycle:?}");
    }

    let steps: Vec<(u32, u32)> = stem
        .windows(2)
        .chain(cycle.windows(2))
        .map(|w| (w[0], w[1]))
        .collect();
    let wanted: HashSet<(u32, u32)> = steps
        .iter()
        .map(|&(a, b)| (split(a).0, split(b).0))
        .collect();
    let mut by_pair: HashMap<(u32, u32), Vec<usize>> = HashMap::new();
    for (e, (&s, &d)) in g.src.iter().zip(g.dst).enumerate() {
        if wanted.contains(&(s, d)) {
            by_pair.entry((s, d)).or_default().push(e);
        }
    }
    // the graph edges each step can take
    let edges = |a: u32, b: u32| -> Vec<usize> {
        let ((s, q), (t2, q2)) = (split(a), split(b));
        let succ = &t.succ[t.so[q] as usize..t.so[q + 1] as usize];
        if !succ.contains(&(q2 as u32)) || !t.state_ok(g, q2, t2) {
            return Vec::new();
        }
        by_pair
            .get(&(s, t2))
            .into_iter()
            .flatten()
            .copied()
            .filter(|&e| t.step_ok(g, q, e))
            .collect()
    };
    for &(a, b) in &steps {
        if edges(a, b).is_empty() {
            bail!("no product edge from cell {a} to cell {b}");
        }
    }

    let ring = &cycle[..cycle.len() - 1];
    for i in 0..t.n_acc as usize {
        if !ring.iter().any(|&v| t.accepts(split(v).1, i)) {
            bail!("the cycle misses acceptance set {i}");
        }
    }
    for (j, f) in fair.iter().enumerate() {
        let taken = cycle
            .windows(2)
            .any(|w| edges(w[0], w[1]).iter().any(|&e| g.step_bit(e, f.step)));
        let mut enabled = ring.iter().map(|&v| g.state_bit(split(v).0, f.enabled));
        let ok = taken
            || if f.strong {
                !enabled.any(|x| x)
            } else {
                enabled.any(|x| !x)
            };
        if !ok {
            bail!(
                "the cycle is unfair to constraint {j} ({})",
                if f.strong { "SF" } else { "WF" }
            );
        }
    }
    Ok(())
}
