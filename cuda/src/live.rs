//! The liveness pass on an NVIDIA GPU: the host side of warpspec-ptx's liveness kernels
//! (`warpspec_ptx::live`), a port of the Metal pass's host (metal/src/live.rs) that runs them
//! through the CUDA driver API, with no NVRTC
//!
//! A breadth-first search records the state graph: each state's words and atom bits at its id,
//! a stuttering step per state and every step Next generates as an edge with its step atom
//! bits. Then each liveness check searches the product of the graph with its tableau for a
//! fair accepting cycle: product reachability, a decomposition into strongly connected
//! components by coloring with trimming, the fairness verdicts (pruning the enabled states of
//! a component a strong fairness constraint is unfair to, then decomposing again) and a lasso
//! through the first fair accepting component, which the host checks against the recorded
//! graph before it reports it
//!
//! The caller sizes the recording from a safety search of the same model, so it needs no
//! growth and a count that differs from that search's is an error. Init's states are checked
//! in Init's order (`init_at`), as TLC checks them. Past Init, failures are reported in the CPU
//! pass's order: an invariant, deadlock or encoding overflow first, then per level a step
//! atom's error and a state atom's error. The GPU keeps no order within a level, so a level
//! where a step fails a `[][A]_v` conjunct, which TLC counts the states only up to, where a
//! safety stop and an atom error occur together, or where two atoms err, is
//! [`Verdict::Unordered`], which the caller checks on the CPU instead
//!
//! The driver is generic over [`Device`], so the crate's tests run it on warpspec-ptx's host
//! simulator with no GPU

use std::collections::{HashMap, HashSet};
use std::fmt;
use std::time::Instant;

use sha2::{Digest, Sha256};
use warpspec_lir::gpu::Blocker;
use warpspec_lir::meta::{
    AtomError, AtomPhase, Check, Fair, InitCutoff, InitItem, InitPropCheck, LiveMeta, PrunedFail,
};
use warpspec_ptx::live::{
    self as abi, ERR_EDGES_FULL, ERR_INIT, ERR_STATES_FULL, F_CYCLIC, HERE, NEED_ACCEPT,
    NEED_ANY_EDGE, NEED_CELL, NEED_DISABLED, NEED_TAKEN, P_ACTIVE, P_AGAIN, P_CHANGED, P_CUR,
    P_FOUND, P_HIT, P_HIT_U, P_HIT_V, P_NODES, P_ROOT, P_START, P_WORDS, R_ACT_MIN, R_ERR,
    R_GEN_ALL, R_GEN_IN, R_INV, R_STATES, R_WORDS, Sweep,
};
use warpspec_trace::Lasso;

use crate::compile::{CompileError, read_cached_with_prefix, write_cached};
use crate::driver::{self, Buffer, Driver, DriverError, Function, Image};
use crate::search::{ERR_DEADLOCK, ERR_ENCODING, ERR_INVARIANT, ERR_TABLE_FULL, Totals, inv_code};
use crate::{Model, Stop};
use warpspec_cachefile::CacheDir;

const FULL: u64 = ERR_TABLE_FULL | ERR_STATES_FULL | ERR_EDGES_FULL;
/// No cell, as `P_FOUND` and `P_START` hold it
const NONE: u32 = u32::MAX;
/// Edges a band of BFS levels holds at least before the fixed points launch it on its own
const BAND_EDGES: u64 = 1 << 15;
/// Threads a block
const BLOCK: u32 = 256;
/// Fewest visited-set slots the recording takes
const MIN_SLOTS: u64 = 1 << 10;
/// Device memory the pass leaves free, for the driver's own and the JIT-compiled kernels
const HEADROOM: u64 = 256 << 20;

/// Why the pass did not run to a verdict
#[derive(Debug)]
pub enum LiveError {
    /// No driver or device to run on
    Device(String),
    /// The driver would not load the kernels
    Load(String),
    /// The recording and the products do not fit the GPU; the caller can check on the CPU
    TooLarge(String),
    /// The recording's visited set of `slots` slots filled, although it has twice as many as
    /// the safety search found states
    TableFull { slots: u64 },
    /// The driver failed mid-run, or the pass broke one of its own invariants (a count other
    /// than the safety search's, a lasso the graph does not hold): a `checker error:` message
    Failed(String),
}

impl fmt::Display for LiveError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Device(m) | Self::Load(m) | Self::TooLarge(m) | Self::Failed(m) => f.write_str(m),
            Self::TableFull { slots } => write!(
                f,
                "the liveness recording's visited set of {slots} slots filled"
            ),
        }
    }
}

impl std::error::Error for LiveError {}

impl From<DriverError> for LiveError {
    fn from(e: DriverError) -> Self {
        if e.is_out_of_memory() {
            Self::TooLarge(format!(
                "the GPU has too little memory for the liveness pass: {e}"
            ))
        } else {
            Self::Failed(format!("CUDA: {e}"))
        }
    }
}

type R<T> = Result<T, LiveError>;

fn checker(why: impl fmt::Display) -> LiveError {
    LiveError::Failed(format!("checker error: {why}"))
}

/// A kernel argument: a scalar, or a buffer's device address
pub enum Arg<'a, B> {
    U64(u64),
    Buf(&'a B),
}

/// What the pass needs of a GPU: buffers of u64 words, and the liveness module's kernels by
/// name, each launched on one thread per item
///
/// # Safety
///
/// The pass's kernels index the buffers it allocates through the sizes it asked for, so an
/// implementation must give [`Device::alloc`] at least the words requested, and its buffers
/// and kernels must be the ones [`Device::launch`] runs: a buffer of another device, or a
/// kernel other than the liveness module's of the model [`run`] checks, lets a kernel read
/// and write past its buffers
pub unsafe trait Device {
    type Buf;

    /// The GPU's name, for reports
    fn name(&self) -> String;
    /// Device memory free for the pass's buffers, in bytes
    fn free_bytes(&self) -> R<u64>;
    /// A buffer of `words` u64s, its contents undefined
    fn alloc(&self, words: u64) -> R<Self::Buf>;
    fn zero(&self, b: &mut Self::Buf) -> R<()>;
    fn upload(&self, b: &mut Self::Buf, at: u64, data: &[u64]) -> R<()>;
    fn download(&self, b: &Self::Buf, at: u64, n: u64) -> R<Vec<u64>>;
    /// Runs kernel `name` on `n` threads with `args` in the kernel's parameter order
    ///
    /// # Safety
    ///
    /// `name` must be a kernel of the liveness module, `args` its parameters in number and
    /// order (`warpspec_ptx::live`'s `REC_PARAMS`, `RESOLVE_PARAMS` and `PROD_PARAMS`), and
    /// every buffer large enough for the items the kernel indexes given the other arguments
    unsafe fn launch(&self, name: &str, args: &[Arg<'_, Self::Buf>], n: u64) -> R<()>;
}

/// The liveness module of a model, written as PTX by warpspec-ptx
#[derive(Clone, Debug)]
pub struct LiveKernels {
    pub model: Model,
    pub ptx: String,
    pub arch: String,
    /// The cache key the PTX is stored under
    pub key: String,
    /// Whether the PTX came from the cache
    pub cached: bool,
    /// Whether this compile actually wrote a new cache file on disk
    pub cache_written: bool,
    pub compile_s: f64,
}

/// The liveness kernels of `model` for `arch`, from `rs`, the generator's Rust model, cached
/// in `cache` as [`crate::compile_direct`] caches the search's; a model the liveness kernels
/// do not cover fails with the [`CompileError::Direct`] blocker that says why
///
/// The host sizes its buffers and walks the checks from `model`'s metadata, and the kernels
/// index them by the tables they were written from, so the two must be the same tables: the
/// key covers the metadata's, freshly written PTX must come from IR whose tables equal them,
/// and cached PTX must carry the key in its first line
pub fn compile_direct_live(
    model: &Model,
    rs: &str,
    arch: &str,
    cache: Option<&CacheDir>,
) -> Result<LiveKernels, CompileError> {
    let start = Instant::now();
    let target = crate::compile::target(arch)?;
    let refuse = |why: String| CompileError::Direct(Blocker::construct(warpspec_ptx::BACKEND, why));
    let Some(live) = model.live_meta() else {
        return Err(refuse(
            "the model's metadata has no lowered liveness pass".into(),
        ));
    };
    let words = model.meta.words.to_string();
    let tables = serde_json::to_string(live).expect("liveness tables serialize");
    let key = {
        let mut h = Sha256::new();
        for part in [
            "warpspec-ptx-live",
            warpspec_ptx::SOURCES,
            arch,
            &words,
            &tables,
            rs,
        ] {
            h.update((part.len() as u64).to_le_bytes());
            h.update(part.as_bytes());
        }
        let d = h.finalize();
        d.iter()
            .take(10)
            .map(|b| format!("{b:02x}"))
            .collect::<String>()
    };
    let header = live_header(&key);
    let kernels = |ptx: String, cached: bool, cache_written: bool| LiveKernels {
        model: model.clone(),
        ptx,
        arch: arch.to_string(),
        key: key.clone(),
        cached,
        cache_written,
        compile_s: start.elapsed().as_secs_f64(),
    };
    // warpspec's own PTX under the key without the tables' line is written again; a file
    // without warpspec's cache header is kept, and the kernels are compiled in memory
    if let Some(dir) = cache
        && let Some((_, Some(ptx))) = read_cached_with_prefix(dir, &key, Some(&header))
    {
        return Ok(kernels(ptx, true, false));
    }
    let lir = warpspec_lir::lower(rs).map_err(CompileError::Direct)?;
    if lir.meta.words != model.meta.words as u64 {
        return Err(refuse(format!(
            "the IR has {} words per state and the metadata {}",
            lir.meta.words, model.meta.words
        )));
    }
    match &lir.live {
        warpspec_lir::ir::Liveness::Lowered(l) if l.meta().as_ref() == Ok(live) => {}
        _ => {
            return Err(refuse(
                "the IR's liveness tables are not the ones in the model's metadata".into(),
            ));
        }
    }
    let ptx = format!(
        "{header}{}",
        warpspec_ptx::emit_live(&lir, target).map_err(CompileError::Direct)?
    );
    // a cache that cannot be written costs nothing: the PTX is in hand
    let cache_written = cache.is_some_and(|dir| write_cached(dir, &key, None, Some(&ptx)).is_ok());
    Ok(kernels(ptx, false, cache_written))
}

/// Every kernel of the liveness module for the tables `live`, with the number of parameters
/// it declares
pub fn kernel_params(live: &LiveMeta) -> Vec<(String, usize)> {
    let mut names = vec![
        (abi::SEED.to_string(), abi::REC_PARAMS.len() + 1),
        (abi::EXPAND.to_string(), abi::REC_PARAMS.len() + 1),
        (abi::RESOLVE.to_string(), abi::RESOLVE_PARAMS.len()),
    ];
    for c in 0..live.checks.len() {
        names.extend(
            Sweep::ALL
                .iter()
                .map(|s| (s.kernel(c), abi::PROD_PARAMS.len())),
        );
    }
    names
}

/// The first line of the liveness PTX cached under `key`
fn live_header(key: &str) -> String {
    format!("// warpspec liveness tables {key}\n")
}

/// A CUDA device with a liveness module loaded
pub struct Cuda {
    dev: driver::Device,
    /// Each kernel, with the number of parameters it declares
    fns: HashMap<String, (Function, usize)>,
}

impl Cuda {
    /// Opens CUDA device `device` and loads `kernels`' module, every kernel of its checks
    pub fn open(kernels: &LiveKernels, device: usize) -> R<Self> {
        let live = kernels
            .model
            .live_meta()
            .ok_or_else(|| LiveError::Load("the model has no lowered liveness pass".into()))?;
        let drv = Driver::load().map_err(|e| LiveError::Device(e.to_string()))?;
        let dev = drv
            .device(device)
            .map_err(|e| LiveError::Device(e.to_string()))?;
        let image = Image::ptx(&kernels.ptx).map_err(|e| LiveError::Load(e.to_string()))?;
        let module = dev
            .load_module(image)
            .map_err(|e| LiveError::Load(e.to_string()))?;
        // the functions keep the module loaded
        let fns = kernel_params(live)
            .into_iter()
            .map(|(n, params)| {
                let f = module
                    .function(&n)
                    .map_err(|e| LiveError::Load(e.to_string()))?;
                Ok((n, (f, params)))
            })
            .collect::<R<_>>()?;
        Ok(Cuda { dev, fns })
    }
}

// SAFETY: buffers are the driver's allocations of the words asked for, on this device, and
// the kernels are the liveness module `open` loaded
unsafe impl Device for Cuda {
    type Buf = Buffer;

    fn name(&self) -> String {
        self.dev.name().to_string()
    }

    fn free_bytes(&self) -> R<u64> {
        Ok(self.dev.mem_info()?.0 as u64)
    }

    fn alloc(&self, words: u64) -> R<Buffer> {
        let words = usize::try_from(words)
            .map_err(|_| LiveError::TooLarge(format!("a buffer of {words} words")))?;
        Ok(self.dev.alloc(words)?)
    }

    fn zero(&self, b: &mut Buffer) -> R<()> {
        Ok(b.zero()?)
    }

    fn upload(&self, b: &mut Buffer, at: u64, data: &[u64]) -> R<()> {
        Ok(b.upload_at(at as usize, data)?)
    }

    fn download(&self, b: &Buffer, at: u64, n: u64) -> R<Vec<u64>> {
        let mut out = vec![0u64; n as usize];
        b.download_at(at as usize, &mut out)?;
        Ok(out)
    }

    unsafe fn launch(&self, name: &str, args: &[Arg<'_, Buffer>], n: u64) -> R<()> {
        let (f, params) = self
            .fns
            .get(name)
            .ok_or_else(|| LiveError::Load(format!("no kernel {name}")))?;
        // the driver reads one argument per declared parameter, whatever was passed
        if args.len() != *params {
            return Err(checker(format!(
                "{name} takes {params} parameters, and was given {}",
                args.len()
            )));
        }
        let args: Vec<driver::Arg<'_>> = args
            .iter()
            .map(|a| match a {
                Arg::U64(v) => driver::Arg::U64(*v),
                Arg::Buf(b) => driver::Arg::Buf(b),
            })
            .collect();
        let grid = n.div_ceil(u64::from(BLOCK)).clamp(1, u64::from(u32::MAX)) as u32;
        // SAFETY: every kernel of the module takes u64 parameters only, the count was checked
        // above, and the caller's contract gives them in order with buffers sized for `n`
        Ok(unsafe { self.dev.launch(f, grid, BLOCK, &args) }?)
    }
}

/// The recording's sizes, from a safety search of the same model
#[derive(Clone, Copy, Debug)]
pub struct Options {
    /// Distinct states the safety search found
    pub states: u64,
    /// Steps Next generated that passed the constraints, Init's states excluded
    pub edges: u64,
    /// Report a state with no successor as a deadlock, as the safety search did
    pub deadlock: bool,
    /// The CUDA device the safety search ran on
    pub device: usize,
}

impl Options {
    /// The recording's visited-set slots: twice the states at least, a power of two
    pub fn slots(&self) -> u64 {
        self.states
            .saturating_mul(2)
            .max(MIN_SLOTS)
            .checked_next_power_of_two()
            .unwrap_or(1 << 32)
            .min(1 << 32)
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
    /// The named PROPERTY's initial predicate is false on an initial state
    InitialViolated(String),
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
    /// The recording's visited-set slots
    pub slots: u64,
    /// Buffer allocation and clearing
    pub setup_s: f64,
    /// The recording search, and the checks after it
    pub search_s: f64,
    pub check_s: f64,
    /// Steps Next generated that the recording kept, stuttering steps aside; a run that
    /// stopped counts the steps up to its stop
    pub steps: u64,
    /// The most reachable product cells of any check
    pub product_nodes: u64,
    /// Kernel launches each check took
    pub launches: Vec<u64>,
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

/// What a seek through the lasso's component looks for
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
    fn code(self) -> (u64, u64) {
        match self {
            Need::Accept(i) => (NEED_ACCEPT, u64::from(i)),
            Need::Disabled(j) => (NEED_DISABLED, u64::from(j)),
            Need::Taken(j) => (NEED_TAKEN, u64::from(j)),
            Need::AnyEdge => (NEED_ANY_EDGE, 0),
            Need::Cell(v) => (NEED_CELL, u64::from(v)),
        }
    }
}

/// A product sweep's scalar arguments
#[derive(Clone, Copy, Default)]
struct Scalars {
    lo: u64,
    n: u64,
    round: u64,
    need: u64,
    need_x: u64,
}

/// u64 words that hold `n` u32s
fn words32(n: u64) -> u64 {
    n.div_ceil(2)
}

/// The u32s `lo .. hi` of words starting at u32 `2 * (lo / 2)`
fn unpack32(words: &[u64], lo: u64, hi: u64) -> Vec<u32> {
    let skip = (lo % 2) as usize;
    words
        .iter()
        .flat_map(|w| [*w as u32, (*w >> 32) as u32])
        .skip(skip)
        .take((hi - lo) as usize)
        .collect()
}

fn bit(words: &[u64], atom: u32) -> bool {
    words[atom as usize / 64] >> (atom % 64) & 1 != 0
}

/// One run's buffers
struct Run<'a, D: Device> {
    dev: &'a D,
    model: &'a Model,
    live: &'a LiveMeta,
    // the recording
    table: D::Buf,
    ids: D::Buf,
    states: D::Buf,
    sbits: D::Buf,
    src: D::Buf,
    dst: D::Buf,
    ebits: D::Buf,
    ctl: D::Buf,
    init_err: D::Buf,
    slots: u64,
    cap_states: u64,
    cap_edges: u64,
    // the products, sized for the largest tableau
    reach: D::Buf,
    par: D::Buf,
    lab: D::Buf,
    col: D::Buf,
    mark: D::Buf,
    comp: D::Buf,
    flags: D::Buf,
    pctl: D::Buf,
    /// States, real edges and initial states once recorded
    n: u32,
    m: u32,
    n_init: u32,
    /// For each kept state in `model.meta.init`, its deduplicated id in `0..n_init`
    kept_id: Vec<usize>,
    /// Every BFS level, and the bands the fixed points visit
    levels: Vec<Band>,
    bands: Vec<Band>,
    launches: u64,
}

impl<D: Device> Run<'_, D> {
    fn ctl(&self) -> R<Vec<u64>> {
        self.dev.download(&self.ctl, 0, R_WORDS as u64)
    }

    fn u32_at(&self, b: &D::Buf, i: u64) -> R<u32> {
        let w = self.dev.download(b, i / 2, 1)?[0];
        Ok(if i.is_multiple_of(2) {
            w as u32
        } else {
            (w >> 32) as u32
        })
    }

    /// The u32s `lo .. hi` of `b`
    fn u32s(&self, b: &D::Buf, lo: u64, hi: u64) -> R<Vec<u32>> {
        if lo >= hi {
            return Ok(Vec::new());
        }
        let (wlo, whi) = (lo / 2, words32(hi));
        let words = self.dev.download(b, wlo, whi - wlo)?;
        Ok(unpack32(&words, lo, hi))
    }

    fn pctl(&self, i: usize) -> R<u32> {
        self.u32_at(&self.pctl, i as u64)
    }

    fn set_pctl(&mut self, i: usize, v: u32) -> R<()> {
        let at = (i / 2) as u64;
        let w = self.dev.download(&self.pctl, at, 1)?[0];
        let w = if i.is_multiple_of(2) {
            (w & !0xffff_ffff) | u64::from(v)
        } else {
            (w & 0xffff_ffff) | (u64::from(v) << 32)
        };
        self.dev.upload(&mut self.pctl, at, &[w])
    }

    fn state_words(&self, s: u32) -> R<Vec<u64>> {
        let w = self.model.meta.words as u64;
        self.dev.download(&self.states, u64::from(s) * w, w)
    }

    fn state_bits(&self, s: u32) -> R<Vec<u64>> {
        let sw = self.live.state_words() as u64;
        self.dev.download(&self.sbits, u64::from(s) * sw, sw)
    }

    fn step_bits(&self, e: u64) -> R<Vec<u64>> {
        let ew = self.live.step_words() as u64;
        self.dev.download(&self.ebits, e * ew, ew)
    }

    /// Launches a recording kernel over `n` items from `lo`, with `extra` after the
    /// recording's parameters
    fn rec(&self, kernel: &str, lo: u64, n: u64, extra: Arg<'_, D::Buf>) -> R<()> {
        let mut args = vec![
            Arg::Buf(&self.table),
            Arg::U64(self.slots),
            Arg::Buf(&self.ids),
            Arg::Buf(&self.states),
            Arg::Buf(&self.sbits),
            Arg::Buf(&self.src),
            Arg::Buf(&self.dst),
            Arg::Buf(&self.ebits),
            Arg::Buf(&self.ctl),
            Arg::U64(self.cap_states),
            Arg::U64(self.cap_edges),
            Arg::U64(lo),
            Arg::U64(n),
        ];
        args.push(extra);
        // SAFETY: the recording's parameters in REC_PARAMS order and the kernel's one extra,
        // with every buffer allocated for cap_states states and cap_edges edges
        unsafe { self.dev.launch(kernel, &args, n) }
    }

    /// Launches `sweep` of check `c` over items `lo .. lo + n`
    fn sweep(&mut self, c: usize, sweep: Sweep, a: Scalars) -> R<()> {
        if a.n == 0 {
            return Ok(());
        }
        let args = [
            Arg::Buf(&self.src),
            Arg::Buf(&self.dst),
            Arg::Buf(&self.sbits),
            Arg::Buf(&self.ebits),
            Arg::Buf(&self.pctl),
            Arg::Buf(&self.reach),
            Arg::Buf(&self.par),
            Arg::Buf(&self.lab),
            Arg::Buf(&self.col),
            Arg::Buf(&self.mark),
            Arg::Buf(&self.comp),
            Arg::Buf(&self.flags),
            Arg::U64(a.lo),
            Arg::U64(a.n),
            Arg::U64(a.round),
            Arg::U64(a.need),
            Arg::U64(a.need_x),
        ];
        // SAFETY: PROD_PARAMS in order, the per-cell buffers allocated for n states times the
        // largest tableau and the graph's for its states and edges
        unsafe { self.dev.launch(&sweep.kernel(c), &args, a.n) }?;
        self.launches += 1;
        Ok(())
    }

    /// Runs `sweep` over every state, or every initial state
    fn over_states(&mut self, c: usize, sweep: Sweep, base: Scalars) -> R<()> {
        let n = if sweep == Sweep::ReachInit {
            self.n_init
        } else {
            self.n
        };
        self.sweep(
            c,
            sweep,
            Scalars {
                lo: 0,
                n: u64::from(n),
                ..base
            },
        )
    }

    /// Runs `sweep` over every edge, stuttering and real
    fn over_edges(&mut self, c: usize, sweep: Sweep, base: Scalars) -> R<()> {
        let n = u64::from(self.n) + u64::from(self.m);
        self.sweep(c, sweep, Scalars { lo: 0, n, ..base })
    }

    /// Runs `sweep` over the edges band by band until a pass changes nothing
    fn fixpoint(&mut self, c: usize, sweep: Sweep, order: Order) -> R<()> {
        loop {
            self.set_pctl(P_CHANGED, 0)?;
            let mut bands = self.bands.clone();
            if order == Order::Down {
                bands.reverse();
            }
            for band in bands {
                let stutter = Scalars {
                    lo: u64::from(band.states.0),
                    n: u64::from(band.states.1 - band.states.0),
                    ..Scalars::default()
                };
                // real edges follow the n stuttering ones
                let real = Scalars {
                    lo: u64::from(self.n) + u64::from(band.edges.0),
                    n: u64::from(band.edges.1 - band.edges.0),
                    ..Scalars::default()
                };
                let (first, second) = match order {
                    Order::Up => (stutter, real),
                    Order::Down => (real, stutter),
                };
                self.sweep(c, sweep, first)?;
                self.sweep(c, sweep, second)?;
            }
            if self.pctl(P_CHANGED)? == 0 {
                return Ok(());
            }
        }
    }

    /// Adds a level to the bands the fixed points visit, merging small ones
    fn bands_push(&mut self, level: Band) {
        self.levels.push(level);
        match self.bands.last_mut() {
            Some(b)
                if u64::from(b.edges.1 - b.edges.0) + u64::from(b.states.1 - b.states.0)
                    < BAND_EDGES =>
            {
                b.states.1 = level.states.1;
                b.edges.1 = level.edges.1;
            }
            _ => self.bands.push(level),
        }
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

/// Bytes of `n` entries of `words` u64s; None when they overflow
fn bytes(n: u64, words: u64) -> Option<u64> {
    n.checked_mul(words)?.checked_mul(8)
}

/// Records the state graph of `model` with `dev`'s liveness kernels and checks its liveness
/// properties; `opts` comes from a safety search of the same model
pub fn run<D: Device>(dev: &D, model: &Model, opts: &Options) -> R<Outcome> {
    let Some(live) = model.live_meta() else {
        return Err(LiveError::Load(
            "the model has no lowered liveness pass".into(),
        ));
    };
    let t_setup = Instant::now();
    let w = model.meta.words as u64;
    let (sw, ew) = (live.state_words() as u64, live.step_words() as u64);
    let (init, kept_id) = distinct_init(model);
    let n_init = init.len() as u64;
    let cap_states = opts.states.max(n_init);
    let k_max = live
        .checks
        .iter()
        .map(|c| c.nodes.len() as u64)
        .max()
        .unwrap_or(0);
    let fw_max = live
        .checks
        .iter()
        .map(|c| {
            u64::from(abi::flag_words(
                c.accept.len() as u32,
                live.fair.len() as u32,
            ))
        })
        .max()
        .unwrap_or(1);
    let total_edges = cap_states.checked_add(opts.edges);
    let cells = cap_states.checked_mul(k_max);
    let (Some(total_edges), Some(cells)) = (total_edges, cells) else {
        return Err(LiveError::TooLarge(
            "the liveness graph overflows its counters".into(),
        ));
    };
    // ids of states, edges and cells are 32 bits; NONE marks no cell
    if total_edges >= u64::from(u32::MAX) || cells >= u64::from(u32::MAX) {
        return Err(LiveError::TooLarge(format!(
            "{cap_states} states, {total_edges} edges and {cells} product cells exceed the CUDA liveness pass's 32-bit ids"
        )));
    }
    let slots = opts.slots();
    let sizes = [
        ("visited set", Some(slots)),
        ("state ids", Some(words32(slots))),
        ("states", cap_states.checked_mul(w)),
        ("state atoms", cap_states.checked_mul(sw)),
        ("edge sources", Some(words32(total_edges))),
        ("edge targets", Some(words32(total_edges))),
        ("step atoms", total_edges.checked_mul(ew)),
        ("product reachability", Some(words32(cells))),
        ("product parents", Some(words32(cells))),
        ("product labels", Some(words32(cells))),
        ("product colors", Some(words32(cells))),
        ("product marks", Some(words32(cells))),
        ("product components", Some(words32(cells))),
        ("component flags", cells.checked_mul(fw_max).map(words32)),
    ];
    let mut sum = 0u64;
    for (what, words) in sizes {
        let b = words
            .and_then(|n| bytes(n, 1))
            .ok_or_else(|| LiveError::TooLarge(format!("the liveness {what} overflow")))?;
        sum = sum.saturating_add(b);
    }
    let free = dev.free_bytes()?;
    if sum.saturating_add(HEADROOM) > free {
        return Err(LiveError::TooLarge(format!(
            "the liveness graph and products need {} MiB, and the GPU has {} MiB free",
            sum >> 20,
            free >> 20
        )));
    }

    let alloc = |words: u64| dev.alloc(words.max(1));
    let mut run = Run {
        dev,
        model,
        live,
        table: alloc(slots)?,
        ids: alloc(words32(slots))?,
        states: alloc(cap_states * w)?,
        sbits: alloc(cap_states * sw)?,
        src: alloc(words32(total_edges))?,
        dst: alloc(words32(total_edges))?,
        ebits: alloc(total_edges * ew)?,
        ctl: alloc(R_WORDS as u64)?,
        init_err: alloc(words32(n_init * 3))?,
        slots,
        cap_states,
        cap_edges: opts.edges,
        reach: alloc(words32(cells))?,
        par: alloc(words32(cells))?,
        lab: alloc(words32(cells))?,
        col: alloc(words32(cells))?,
        mark: alloc(words32(cells))?,
        comp: alloc(words32(cells))?,
        flags: alloc(words32(cells * fw_max))?,
        pctl: alloc(words32(P_WORDS as u64))?,
        n: 0,
        m: 0,
        n_init: n_init as u32,
        kept_id,
        levels: Vec::new(),
        bands: Vec::new(),
        launches: 0,
    };
    for b in [&mut run.table, &mut run.ctl, &mut run.init_err] {
        dev.zero(b)?;
    }
    let flat: Vec<u64> = init.concat();
    dev.upload(&mut run.states, 0, &flat)?;
    dev.upload(&mut run.ctl, R_STATES as u64, &[n_init])?;
    let setup_s = t_setup.elapsed().as_secs_f64();

    let start = Instant::now();
    let mut tot = Totals {
        gen_in: model.meta.init_states() as u64,
        gen_all: model.meta.init_generated,
        ..Totals::default()
    };
    let verdict = record(&mut run, &mut tot, opts.deadlock)?;
    let steps = run.ctl()?[abi::R_EDGES];
    let search_s = start.elapsed().as_secs_f64();
    let t_check = Instant::now();
    let mut product_nodes = 0;
    let mut launches = Vec::new();
    let verdict = match verdict {
        Some(v) => v,
        None => {
            if u64::from(run.n) != cap_states || u64::from(run.m) != opts.edges {
                return Err(checker(format!(
                    "the liveness search recorded {} states and {} steps, the safety search {cap_states} and {}",
                    run.n, run.m, opts.edges
                )));
            }
            // SAFETY: RESOLVE_PARAMS in order; the ids cover the table and the targets the m
            // edges recorded, which the check above bounds by what was allocated
            unsafe {
                run.dev.launch(
                    abi::RESOLVE,
                    &[
                        Arg::Buf(&run.ids),
                        Arg::Buf(&run.dst),
                        Arg::U64(u64::from(run.n)),
                        Arg::U64(u64::from(run.m)),
                    ],
                    u64::from(run.m),
                )
            }?;
            let mut found = Verdict::Holds;
            for (c, chk) in live.checks.iter().enumerate() {
                let before = run.launches;
                let (lasso, nodes) = check(&mut run, c, chk)?;
                launches.push(run.launches - before);
                product_nodes = product_nodes.max(nodes);
                if let Some(lasso) = lasso {
                    found = Verdict::Temporal {
                        property: chk.property.clone(),
                        check: c,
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
        device: dev.name(),
        slots,
        setup_s,
        search_s,
        check_s: t_check.elapsed().as_secs_f64(),
        steps,
        product_nodes,
        launches,
    })
}

/// [`run`] on CUDA device 0 with `kernels`
pub fn run_cuda(kernels: &LiveKernels, opts: &Options) -> R<Outcome> {
    let dev = Cuda::open(kernels, opts.device)?;
    run(&dev, &kernels.model, opts)
}

/// The least and greatest failure of one kind a level saw, or None
fn failures(c: &[u64], kind: usize) -> Option<(u64, u64)> {
    let (lo, hi) = (c[R_ACT_MIN + 2 * kind], c[R_ACT_MIN + 2 * kind + 1]);
    (hi != 0).then_some((lo, hi))
}

/// The search with the graph recorded; a verdict when it stopped before the checks
fn record<D: Device>(run: &mut Run<D>, tot: &mut Totals, deadlock: bool) -> R<Option<Verdict>> {
    let live = run.live;
    let model = run.model;
    let meta = &model.meta;
    let slots = run.slots;
    let stop = |c: &[u64]| -> R<Option<Verdict>> {
        let err = c[R_ERR];
        if err & FULL == ERR_TABLE_FULL {
            return Err(LiveError::TableFull { slots });
        }
        if err & FULL != 0 {
            return Err(checker(format!(
                "the liveness recording outgrew the safety search's sizes (error bits {err:#x})"
            )));
        }
        if err & ERR_INIT != 0 {
            return Err(checker("two initial states share a fingerprint"));
        }
        Ok((err & (ERR_INVARIANT | ERR_DEADLOCK | ERR_ENCODING) != 0)
            .then(|| Verdict::Stopped(Stop::new(err, inv_code(c[R_INV])))))
    };
    let atom = |base: u32, code: u64, phase: AtomPhase| {
        Verdict::AtomError(live.atom_error(base, code as u32, phase))
    };
    let reset_mins = |run: &mut Run<D>| {
        let mut pairs = Vec::new();
        for _ in 0..3 {
            pairs.extend([u64::MAX, 0]);
        }
        run.dev.upload(&mut run.ctl, R_ACT_MIN as u64, &pairs)
    };

    // Init, in Init's order, at ids 0..n_init
    reset_mins(run)?;
    let n_init = u64::from(run.n_init);
    run.rec(abi::SEED, 0, n_init, Arg::Buf(&run.init_err))?;
    let c = run.ctl()?;
    // capacity or duplicate-fingerprint errors abort before reading per-state Init arrays
    {
        let err = c[R_ERR];
        if err & FULL == ERR_TABLE_FULL {
            return Err(LiveError::TableFull { slots });
        }
        if err & FULL != 0 {
            return Err(checker(format!(
                "the liveness recording outgrew the safety search's sizes (error bits {err:#x})"
            )));
        }
        if err & ERR_INIT != 0 {
            return Err(checker("two initial states share a fingerprint"));
        }
    }
    tot.init = c[R_STATES];
    tot.distinct = tot.init;
    let init_err = run.u32s(&run.init_err, 0, n_init * 3)?;
    let sw = live.state_words();
    let init_bits = if !live.init.is_empty() && n_init > 0 {
        run.dev.download(&run.sbits, 0, n_init * sw as u64)?
    } else {
        Vec::new()
    };
    // walk kept and pruned initial states in Init's generation order (`init_at`), checking
    // temporal state atoms first (matching CPU `host/src/init_order.rs:LiveEval::first`), then
    // invariants and initial-state PROPERTY predicates as TLC does. A temporal atom's error
    // (`AtomPhase::Initial`) goes to the CPU, which replays TLC's second pass over Init
    let mut seen_ids = HashSet::with_capacity(n_init as usize);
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
                    return Ok(Some(atom(0, u64::from(temp_err), AtomPhase::Initial)));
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
                        InitPropCheck::Violated(k) => {
                            apply_cutoff(tot, cut, kept_seen);
                            return Ok(Some(Verdict::InitialViolated(live.init[k].0.clone())));
                        }
                        // `temp_err == 0` guarantees every ordinary temporal atom succeeded, so
                        // any error here is in a PROPERTY's initial predicate
                        InitPropCheck::Error(e) => {
                            apply_cutoff(tot, cut, kept_seen);
                            return Ok(Some(atom(0, u64::from(e), AtomPhase::Init(cut))));
                        }
                    }
                }
                if state_err != 0 {
                    return Ok(Some(atom(0, u64::from(state_err), AtomPhase::Initial)));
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
                        if let Some((k, is_err)) =
                            p.parse_property(code, meta.inv_eval_error, meta.inv_overflow)
                        {
                            if is_err {
                                let a = live.init.get(k).map_or(0, |&(_, a)| a + 1);
                                apply_cutoff(tot, cut, kept_seen);
                                return Ok(Some(atom(0, u64::from(a), AtomPhase::Init(cut))));
                            }
                            if let Some((name, _)) = live.init.get(k) {
                                apply_cutoff(tot, cut, kept_seen);
                                return Ok(Some(Verdict::InitialViolated(name.clone())));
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
    if let Some(e) = (0..n_init as usize)
        .map(|id| init_err[3 * id])
        .find(|&e| e != 0)
    {
        // an ordinary temporal atom on an initial state, whose error TLC follows with a second
        // pass over Init the CPU replays
        return Ok(Some(atom(0, u64::from(e), AtomPhase::Initial)));
    }

    let (mut lo, mut hi) = (0u64, c[R_STATES]);
    let mut edges = 0u64;
    while lo < hi {
        tot.depth += 1;
        tot.widest = tot.widest.max(hi - lo);
        reset_mins(run)?;
        let flags = if deadlock { abi::FLAG_DEADLOCK } else { 0 };
        run.rec(abi::EXPAND, lo, hi - lo, Arg::U64(flags))?;
        let c = run.ctl()?;
        tot.gen_all = meta.init_generated + c[R_GEN_ALL];
        tot.gen_in = meta.init_states() as u64 + c[R_GEN_IN];
        tot.distinct = c[R_STATES];
        let stopped = stop(&c)?;
        let depth = tot.depth;
        let unordered = |a: String, b: String| {
            Verdict::Unordered(format!("at depth {depth} one step {a} and another {b}"))
        };
        // a step failure key: 2k + 1 violates `[][A]_v` conjunct k, 2k + 2 errs in it
        let step = |key: u64| {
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
        let atom_err_msg = |base: u32, x: u64| {
            format!(
                "fails evaluating liveness atom {}",
                live.atom_name(base, x as u32)
            )
        };
        let step_err = failures(&c, 1);
        let state_err = failures(&c, 2);
        // TLC evaluates an atom no tableau reads on a state only as it expands the state, an
        // order the recording keeps no record of
        if let Some((a, b)) = state_err
            && !(live.only_found_on_admission(a as u32) && live.only_found_on_admission(b as u32))
        {
            return Ok(Some(Verdict::Unordered(format!(
                "at depth {depth} a new state {}, which TLC evaluates only as it expands the state",
                atom_err_msg(0, a)
            ))));
        }
        if let Some(v) = stopped {
            // TLC stops at the first failure it meets in source-state order: a step's failed
            // `[][A]_v` conjunct or an earlier source state's step/state atom error can come
            // before a later source state's error, failed invariant or deadlock
            if let Some((a, _)) = failures(&c, 0) {
                return Ok(Some(unordered(step(a), "stops the search".into())));
            }
            if let Some((a, _)) = step_err {
                return Ok(Some(unordered(
                    atom_err_msg(live.state_atoms, a),
                    "stops the search".into(),
                )));
            }
            if let Some((a, _)) = state_err {
                return Ok(Some(unordered(
                    atom_err_msg(0, a),
                    "stops the search".into(),
                )));
            }
            return Ok(Some(v));
        }
        // TLC checks a [][A]_v conjunct on each transition as it generates it, before it
        // evaluates any liveness predicate on the states reached, and counts the states only
        // up to the first step that fails one, which the GPU keeps no order to find
        if let Some((a, b)) = failures(&c, 0) {
            return Ok(Some(if a != b {
                unordered(step(a), step(b))
            } else {
                Verdict::Unordered(format!(
                    "at depth {depth} a step {}, and TLC counts the states only up to the first that does",
                    step(a)
                ))
            }));
        }
        if let (Some((a, _)), Some((b, _))) = (step_err, state_err) {
            return Ok(Some(unordered(
                atom_err_msg(live.state_atoms, a),
                atom_err_msg(0, b),
            )));
        }
        for (found, base) in [(step_err, live.state_atoms), (state_err, 0)] {
            if let Some((a, b)) = found {
                return Ok(Some(if a == b {
                    atom(base, a, AtomPhase::Search)
                } else {
                    unordered(atom_err_msg(base, a), atom_err_msg(base, b))
                }));
            }
        }
        let e_hi = c[abi::R_EDGES];
        run.bands_push(Band {
            states: (lo as u32, hi as u32),
            edges: (edges as u32, e_hi as u32),
        });
        edges = e_hi;
        (lo, hi) = (hi, c[R_STATES]);
    }
    run.n = hi as u32;
    run.m = edges as u32;
    Ok(None)
}

/// Searches check `c`'s product for a fair accepting cycle; returns the lasso through the
/// first one found and the number of reachable product cells
fn check<D: Device>(run: &mut Run<D>, c: usize, chk: &Check) -> R<(Option<Lasso>, u64)> {
    let dev = run.dev;
    for b in [
        &mut run.reach,
        &mut run.par,
        &mut run.lab,
        &mut run.col,
        &mut run.mark,
        &mut run.comp,
        &mut run.pctl,
    ] {
        dev.zero(b)?;
    }
    run.set_pctl(P_FOUND, NONE)?;
    let base = Scalars::default();

    run.over_states(c, Sweep::ReachInit, base)?;
    run.fixpoint(c, Sweep::ReachStep, Order::Up)?;
    run.over_states(c, Sweep::LabInit, base)?;
    let nodes = u64::from(run.pctl(P_NODES)?);
    if nodes == 0 {
        return Ok((None, 0));
    }

    loop {
        // decompose every active work set into components
        loop {
            if !trim(run, c)? {
                break;
            }
            run.over_states(c, Sweep::ColInit, base)?;
            run.fixpoint(c, Sweep::ColStep, Order::Up)?;
            run.over_states(c, Sweep::MarkInit, base)?;
            run.fixpoint(c, Sweep::MarkStep, Order::Down)?;
            run.set_pctl(P_ACTIVE, 0)?;
            run.over_states(c, Sweep::Settle, base)?;
            if run.pctl(P_ACTIVE)? == 0 {
                break;
            }
        }

        dev.zero(&mut run.flags)?;
        run.over_states(c, Sweep::FlagsCell, base)?;
        run.over_edges(c, Sweep::FlagsEdge, base)?;
        run.set_pctl(P_FOUND, NONE)?;
        run.set_pctl(P_AGAIN, 0)?;
        run.over_states(c, Sweep::Verdict, base)?;
        let found = run.pctl(P_FOUND)?;
        if found != NONE {
            return Ok((Some(lasso(run, c, chk, found)?), nodes));
        }
        if run.pctl(P_AGAIN)? == 0 {
            return Ok((None, nodes));
        }
        run.set_pctl(P_ACTIVE, 0)?;
        run.over_states(c, Sweep::Prune, base)?;
        if run.pctl(P_ACTIVE)? == 0 {
            return Ok((None, nodes));
        }
    }
}

/// Settles the active cells that are components of their own until none is left (see
/// warpspec_ptx::live on trimming); returns whether any cell is still active
fn trim<D: Device>(run: &mut Run<D>, c: usize) -> R<bool> {
    let base = Scalars::default();
    loop {
        run.set_pctl(P_CHANGED, 0)?;
        run.set_pctl(P_ACTIVE, 0)?;
        run.over_states(c, Sweep::TrimInit, base)?;
        run.over_edges(c, Sweep::TrimEdge, base)?;
        run.over_states(c, Sweep::TrimCell, base)?;
        if run.pctl(P_ACTIVE)? == 0 {
            return Ok(false);
        }
        if run.pctl(P_CHANGED)? == 0 {
            return Ok(true);
        }
    }
}

/// The lasso through the component rooted at `root`, as the CPU pass builds it: a stem to the
/// component's least cell, then a cycle from there through a cell of every acceptance set and
/// a witness of every fairness constraint, and back; checked against the recorded graph
fn lasso<D: Device>(run: &mut Run<D>, c: usize, chk: &Check, root: u32) -> R<Lasso> {
    let k = chk.nodes.len() as u32;
    let n_acc = chk.accept.len() as u32;
    let base = Scalars::default();
    run.set_pctl(P_ROOT, root)?;
    run.set_pctl(P_START, NONE)?;
    run.over_states(c, Sweep::Start, base)?;
    let start = run.pctl(P_START)?;
    let cells = u64::from(run.n) * u64::from(k);
    // a cell reach_init set holds 1, one reach_step reached holds its parent beside it
    let mut stem = vec![start];
    let mut v = start;
    while run.u32_at(&run.reach, u64::from(v))? != 1 {
        if stem.len() as u64 > cells {
            return Err(checker(
                "the liveness pass's reachability parents form a cycle",
            ));
        }
        v = run.u32_at(&run.par, u64::from(v))?;
        stem.push(v);
    }
    stem.reverse();

    let fw = abi::flag_words(n_acc, run.live.fair.len() as u32);
    let at = u64::from(root) * u64::from(fw);
    let flags = run.u32s(&run.flags, at, at + u64::from(fw))?;
    let flag = |b: u32| flags[(b / 32) as usize] >> (b % 32) & 1 != 0;
    let mut needs: Vec<Need> = (0..n_acc).map(Need::Accept).collect();
    for (j, f) in run.live.fair.iter().enumerate() {
        let j = j as u32;
        if flag(abi::fair_bit(n_acc, j, 2)) {
            needs.push(Need::Taken(j));
        } else if !f.strong {
            needs.push(Need::Disabled(j));
        }
    }
    if !flag(F_CYCLIC) {
        return Err(checker(
            "the liveness pass reported a component with no internal edge",
        ));
    }

    let mut cycle = vec![start];
    for need in needs {
        let cur = *cycle.last().expect("nonempty");
        cycle.extend(seek(run, c, k, cur, need)?);
    }
    if cycle.len() == 1 {
        cycle.extend(seek(run, c, k, start, Need::AnyEdge)?);
    }
    let cur = *cycle.last().expect("nonempty");
    cycle.extend(seek(run, c, k, cur, Need::Cell(start))?);

    let g = Sub::of(run, k, stem.iter().chain(&cycle))?;
    validate(&g, chk, &run.live.fair, &stem, &cycle).map_err(|e| {
        checker(format!(
            "the CUDA liveness pass found an invalid lasso: {e}"
        ))
    })?;
    let state = |v: &u32| v / k;
    let (stem, cycle): (Vec<u32>, Vec<u32>) = (
        stem.iter().map(state).collect(),
        cycle.iter().map(state).collect(),
    );
    states(run, &stem, &cycle)
}

/// The lasso through the state ids `stem` and `cycle` (closed: its last is its first) as
/// host/src/trace.rs `Lasso::new` keeps it: repeated states (a stuttering step) dropped, the
/// cycle's closing state dropped, and the stem's last state dropped when it starts the cycle
fn states<D: Device>(run: &Run<D>, stem: &[u32], cycle: &[u32]) -> R<Lasso> {
    let words = |ids: &[u32]| -> R<Vec<Vec<u64>>> {
        let mut v = ids
            .iter()
            .map(|&s| run.state_words(s))
            .collect::<R<Vec<_>>>()?;
        v.dedup();
        Ok(v)
    };
    let mut cycle = words(cycle)?;
    while cycle.len() > 1 && cycle[0] == cycle[cycle.len() - 1] {
        cycle.pop();
    }
    let mut stem = words(stem)?;
    if stem.last().is_some_and(|s| Some(s) == cycle.first()) {
        stem.pop();
    }
    Ok(Lasso { stem, cycle })
}

/// Breadth-first from `cur` inside the lasso's component to the nearest cell meeting `need`,
/// or across the nearest edge meeting it; returns the cells after `cur` on the way
fn seek<D: Device>(run: &mut Run<D>, c: usize, k: u32, cur: u32, need: Need) -> R<Vec<u32>> {
    let (kind, x) = need.code();
    let base = Scalars {
        need: kind,
        need_x: x,
        ..Scalars::default()
    };
    run.set_pctl(P_CUR, cur)?;
    run.set_pctl(P_HIT, 0)?;
    run.over_states(c, Sweep::SeekInit, base)?;
    let mut round = 1;
    while run.pctl(P_HIT)? == 0 {
        run.set_pctl(P_CHANGED, 0)?;
        run.over_edges(c, Sweep::SeekStep, Scalars { round, ..base })?;
        if run.pctl(P_HIT)? == 0 && run.pctl(P_CHANGED)? == 0 {
            return Err(checker(format!(
                "the CUDA liveness pass's lasso search found no {need:?} in its component"
            )));
        }
        round += 1;
    }
    let (v, u) = (run.pctl(P_HIT_V)?, run.pctl(P_HIT_U)?);
    if u == HERE {
        return Ok(Vec::new());
    }
    // the seek parents of this seek's cells are in `col`
    let cells = u64::from(run.n) * u64::from(k);
    let mut path = vec![v];
    let mut x = u;
    while x != cur {
        if path.len() as u64 > cells {
            return Err(checker(
                "the CUDA liveness pass's seek parents form a cycle",
            ));
        }
        path.push(x);
        x = run.u32_at(&run.col, u64::from(x))?;
    }
    path.reverse();
    Ok(path)
}

/// The part of the recorded graph a lasso walks, read back from the GPU: the atom bits of its
/// states, and every edge out of them with its target and step atom bits
struct Sub {
    k: u32,
    n_init: u32,
    sbits: HashMap<u32, Vec<u64>>,
    /// (target, step atom bits) of each edge out of a state
    out: HashMap<u32, Vec<(u32, Vec<u64>)>>,
}

impl Sub {
    fn of<'c, D: Device>(run: &Run<D>, k: u32, cells: impl Iterator<Item = &'c u32>) -> R<Self> {
        let states: HashSet<u32> = cells.map(|v| v / k).collect();
        let mut sub = Sub {
            k,
            n_init: run.n_init,
            sbits: HashMap::new(),
            out: HashMap::new(),
        };
        let n = u64::from(run.n);
        // real edges are grouped by their source's level, so only the lasso's levels are read
        let mut levels: Vec<usize> = states
            .iter()
            .filter_map(|&s| {
                run.levels
                    .iter()
                    .position(|l| (l.states.0..l.states.1).contains(&s))
            })
            .collect();
        levels.sort_unstable();
        levels.dedup();
        for &s in &states {
            sub.sbits.insert(s, run.state_bits(s)?);
            // the stuttering step is edge s
            sub.out
                .entry(s)
                .or_default()
                .push((s, run.step_bits(u64::from(s))?));
        }
        for l in levels {
            let band = run.levels[l];
            let (lo, hi) = (n + u64::from(band.edges.0), n + u64::from(band.edges.1));
            let src = run.u32s(&run.src, lo, hi)?;
            let dst = run.u32s(&run.dst, lo, hi)?;
            for (i, (&s, &t)) in src.iter().zip(&dst).enumerate() {
                if states.contains(&s) {
                    let e = lo + i as u64;
                    sub.out.entry(s).or_default().push((t, run.step_bits(e)?));
                }
            }
        }
        // a lasso's step may enter a state off the lasso only to fail the check below
        let targets: HashSet<u32> = sub.out.values().flatten().map(|(t, _)| *t).collect();
        for t in targets {
            if let std::collections::hash_map::Entry::Vacant(e) = sub.sbits.entry(t) {
                e.insert(run.state_bits(t)?);
            }
        }
        Ok(sub)
    }

    fn split(&self, v: u32) -> (u32, usize) {
        (v / self.k, (v % self.k) as usize)
    }

    fn state_ok(&self, chk: &Check, q: usize, s: u32) -> bool {
        let Some(bits) = self.sbits.get(&s) else {
            return false;
        };
        chk.nodes[q]
            .lits
            .iter()
            .all(|&l| l & 2 != 0 || bit(bits, l >> 2) == (l & 1 != 0))
    }

    fn step_ok(chk: &Check, q: usize, ebits: &[u64]) -> bool {
        chk.nodes[q]
            .lits
            .iter()
            .all(|&l| l & 2 == 0 || bit(ebits, l >> 2) == (l & 1 != 0))
    }

    /// The step atom bits of each graph edge the product step from cell `a` to cell `b` can
    /// take
    fn edges(&self, chk: &Check, a: u32, b: u32) -> Vec<&[u64]> {
        let ((s, q), (t, q2)) = (self.split(a), self.split(b));
        if !chk.nodes[q].succ.contains(&(q2 as u32)) || !self.state_ok(chk, q2, t) {
            return Vec::new();
        }
        self.out
            .get(&s)
            .into_iter()
            .flatten()
            .filter(|(d, eb)| *d == t && Self::step_ok(chk, q, eb))
            .map(|(_, eb)| eb.as_slice())
            .collect()
    }
}

/// Checks a lasso of product cells against the recorded graph: the stem starts at an initial
/// cell, each step is a product edge, and the cycle returns to its start, meets every
/// acceptance set and is fair
fn validate(
    g: &Sub,
    chk: &Check,
    fair: &[Fair],
    stem: &[u32],
    cycle: &[u32],
) -> Result<(), String> {
    let Some(&first) = stem.first() else {
        return Err("the stem is empty".into());
    };
    let (s0, q0) = g.split(first);
    if s0 >= g.n_init || !chk.nodes[q0].init || !g.state_ok(chk, q0, s0) {
        return Err(format!(
            "the stem starts at cell {first} (state {s0}, node {q0}), not an initial one"
        ));
    }
    if stem.last() != cycle.first() || cycle.first() != cycle.last() || cycle.len() < 2 {
        return Err(format!(
            "the cycle does not close at the stem's end: stem {stem:?}, cycle {cycle:?}"
        ));
    }
    for w in stem.windows(2).chain(cycle.windows(2)) {
        if g.edges(chk, w[0], w[1]).is_empty() {
            return Err(format!(
                "no product edge from cell {} to cell {}",
                w[0], w[1]
            ));
        }
    }
    let ring = &cycle[..cycle.len() - 1];
    for (i, set) in chk.accept.iter().enumerate() {
        if !ring.iter().any(|&v| set.contains(&(g.split(v).1 as u32))) {
            return Err(format!("the cycle misses acceptance set {i}"));
        }
    }
    for (j, f) in fair.iter().enumerate() {
        let taken = cycle
            .windows(2)
            .any(|w| g.edges(chk, w[0], w[1]).iter().any(|eb| bit(eb, f.step)));
        let mut enabled = ring.iter().map(|&v| {
            g.sbits
                .get(&g.split(v).0)
                .is_some_and(|b| bit(b, f.enabled))
        });
        let ok = taken
            || if f.strong {
                !enabled.any(|x| x)
            } else {
                enabled.any(|x| !x)
            };
        if !ok {
            return Err(format!(
                "the cycle is unfair to constraint {j} ({})",
                if f.strong { "SF" } else { "WF" }
            ));
        }
    }
    Ok(())
}
