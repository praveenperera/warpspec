//! The liveness pass on NVIDIA GPUs: thin CUDA PTX adapter delegating graph recording,
//! Init-order checking, SCC decomposition, fairness verdicts, and lasso validation to
//! `warpspec-gpu::live`.

use std::borrow::Cow;
use std::collections::HashMap;
use std::fmt;
use std::time::Instant;

use sha2::{Digest, Sha256};
use warpspec_cachefile::CacheDir;
use warpspec_gpu::ChecksRefusal;
use warpspec_gpu::abi::{NONE, P_FOUND, P_WORDS};
use warpspec_gpu::distinct_init;
use warpspec_gpu::live::{
    LiveDevice, ProductWalk, RecCtl, RunParams, Sweep as SharedSweep, SweepArgs,
    Verdict as SharedVerdict, graph_sizes, run as run_shared,
};
use warpspec_lir::gpu::Blocker;
use warpspec_lir::meta::{AtomError, Check, LiveMeta};
use warpspec_lir::{GpuModule, VerdictReady};
use warpspec_ptx::live::{
    self as abi, R_ACT_MIN, R_EDGES, R_ERR, R_GEN_ALL, R_GEN_IN, R_INV, R_STATES, R_WORDS,
    Sweep as PtxSweep,
};
use warpspec_trace::Lasso;

pub use warpspec_gpu::LiveError;

use crate::compile::{CompileError, read_cached_with_prefix, write_cached};
use crate::driver::{self, Buffer, Driver, DriverError, Function, Image};
use crate::search::Totals;
use crate::{Model, Stop};

/// Threads a block
const BLOCK: u32 = 256;
/// Fewest visited-set slots the recording takes
const MIN_SLOTS: u64 = 1 << 10;
/// Device memory the pass leaves free, for the driver's own and the JIT-compiled kernels
const HEADROOM: u64 = 256 << 20;

fn drv_live_err(e: DriverError) -> LiveError {
    if e.is_out_of_memory() {
        LiveError::TooLarge(format!(
            "the GPU has too little memory for the liveness pass: {e}"
        ))
    } else {
        LiveError::Failed(format!("CUDA: {e}"))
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

/// The sealed liveness PTX module of a model, bound to the [`Model`] it was compiled from.
/// Only [`compile_direct_live`] constructs one, so the PTX kernels and host metadata cannot
/// be mismatched.
///
/// ```compile_fail
/// use warpspec_cuda::Model;
/// use warpspec_cuda::live::LiveKernels;
/// fn forge(model: Model, ptx: String) -> LiveKernels {
///     LiveKernels {
///         model,
///         ptx,
///         arch: String::new(),
///         key: String::new(),
///         cached: false,
///         cache_written: false,
///         compile_s: 0.0,
///     }
/// }
/// ```
///
/// ```compile_fail
/// use warpspec_cuda::live::LiveKernels;
/// fn mutate(mut kernels: LiveKernels, other_ptx: String) {
///     kernels.ptx = other_ptx;
/// }
/// ```
#[derive(Clone, Debug)]
pub struct LiveKernels {
    model: Model,
    ptx: String,
    arch: String,
    /// The cache key the PTX is stored under
    key: String,
    /// Whether the PTX came from the cache
    cached: bool,
    /// Whether this compile actually wrote a new cache file on disk
    cache_written: bool,
    compile_s: f64,
}

impl LiveKernels {
    /// The sealed model these liveness kernels were compiled from
    pub fn model(&self) -> &Model {
        &self.model
    }

    /// The compiled liveness PTX source
    pub fn ptx(&self) -> &str {
        &self.ptx
    }

    /// The target architecture they were compiled for, such as `sm_120`
    pub fn arch(&self) -> &str {
        &self.arch
    }

    /// The cache key the PTX is stored under
    pub fn key(&self) -> &str {
        &self.key
    }

    /// Whether the PTX came from the cache
    pub fn cached(&self) -> bool {
        self.cached
    }

    /// Whether this compile actually wrote a new cache file on disk
    pub fn cache_written(&self) -> bool {
        self.cache_written
    }

    /// Seconds spent compiling, or reading the cache
    pub fn compile_s(&self) -> f64 {
        self.compile_s
    }
}

/// The liveness kernels of a sealed [`Model`] for `arch`, compiled directly from its verified
/// [`warpspec_lir::GpuModule`].
pub fn compile_direct_live(
    model: &Model,
    arch: &str,
    cache: Option<&CacheDir>,
) -> Result<LiveKernels, CompileError> {
    let lir = model.module().ok_or_else(|| {
        CompileError::Direct(Blocker::construct(
            warpspec_ptx::BACKEND,
            "the model has no sealed GPU module",
        ))
    })?;
    compile_direct_live_parts(model, lir, arch, cache)
}

fn compile_direct_live_parts(
    model: &Model,
    lir: &GpuModule<VerdictReady>,
    arch: &str,
    cache: Option<&CacheDir>,
) -> Result<LiveKernels, CompileError> {
    let start = Instant::now();
    let target = crate::compile::target(arch)?;
    let meta = model.meta();
    let refuse = |why: String| CompileError::Direct(Blocker::construct(warpspec_ptx::BACKEND, why));
    warpspec_gpu::check_model_checks(meta).map_err(|refusal| match refusal {
        ChecksRefusal::SkippedPruned if lir.meta.pruned_checks => {
            CompileError::Direct(Blocker::pruned_checks_in_liveness(warpspec_ptx::BACKEND))
        }
        ChecksRefusal::SkippedPruned
        | ChecksRefusal::Init(_)
        | ChecksRefusal::DroppedChecks
        | ChecksRefusal::MissingLiveness(_)
        | ChecksRefusal::PrunedLiveness
        | ChecksRefusal::SymmetryLiveness
        | ChecksRefusal::SafetyTemporal => {
            CompileError::Direct(refusal.into_blocker(warpspec_ptx::BACKEND))
        }
    })?;
    let Some(live) = model.live_meta() else {
        return Err(refuse(
            "the model's metadata has no lowered liveness pass".into(),
        ));
    };
    if lir.meta.words != meta.words as u64 {
        return Err(refuse(format!(
            "the IR has {} words per state and the metadata {}",
            lir.meta.words, meta.words
        )));
    }
    let ir_tables = warpspec_lir::meta::check_liveness_module(lir)
        .map_err(|e| CompileError::Direct(e.into_blocker(warpspec_ptx::BACKEND)))?;
    if &ir_tables != live {
        return Err(refuse(
            "the IR's liveness tables are not the ones in the model's metadata".into(),
        ));
    }
    let ir_digest = warpspec_lir::wire::module_digest(lir).map_err(refuse)?;
    let words = meta.words.to_string();
    let tables = serde_json::to_string(live).expect("liveness tables serialize");
    let key = {
        let mut h = Sha256::new();
        for part in [
            "warpspec-ptx-live-ir",
            warpspec_ptx::SOURCES,
            arch,
            &words,
            &tables,
            &ir_digest,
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
    if let Some(dir) = cache
        && let Some((_, Some(ptx))) = read_cached_with_prefix(dir, &key, Some(&header))
    {
        return Ok(kernels(ptx, true, false));
    }
    let ptx = format!(
        "{header}{}",
        warpspec_ptx::emit_live(lir, target).map_err(CompileError::Direct)?
    );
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
            PtxSweep::ALL
                .iter()
                .map(|s| (s.kernel(c), abi::PROD_PARAMS.len())),
        );
    }
    names
}

fn live_header(key: &str) -> String {
    format!("// warpspec liveness tables {key}\n")
}

/// A CUDA device with a liveness module loaded, bound to the [`Model`] its kernels were
/// compiled from.
///
/// ```compile_fail
/// use warpspec_cuda::Model;
/// use warpspec_cuda::live::{self, Cuda, Options};
/// fn mix_models(gpu: &Cuda, other: &Model, opts: &Options) {
///     let _ = live::run(gpu, other, opts);
/// }
/// ```
pub struct Cuda {
    dev: driver::Device,
    model: Model,
    fns: HashMap<String, (Function, usize)>,
}

struct BoundCuda<'a>(&'a Cuda);

fn checked_live_meta(model: &Model) -> R<&LiveMeta> {
    warpspec_gpu::checks_pruned(model.meta()).map_err(|e| LiveError::Load(e.to_string()))?;
    model
        .live_meta()
        .ok_or_else(|| LiveError::Load("the model has no lowered liveness pass".into()))
}

impl Cuda {
    /// Opens CUDA device `device` and loads `kernels`' module, every kernel of its checks
    pub fn open(kernels: &LiveKernels, device: usize) -> R<Self> {
        let live = checked_live_meta(kernels.model())?;
        let drv = Driver::load().map_err(|e| LiveError::Device(e.to_string()))?;
        let dev = drv
            .device(device)
            .map_err(|e| LiveError::Device(e.to_string()))?;
        let image = Image::ptx(kernels.ptx()).map_err(|e| LiveError::Load(e.to_string()))?;
        let module = dev
            .load_module(image)
            .map_err(|e| LiveError::Load(e.to_string()))?;
        let fns = kernel_params(live)
            .into_iter()
            .map(|(n, params)| {
                let f = module
                    .function(&n)
                    .map_err(|e| LiveError::Load(e.to_string()))?;
                Ok((n, (f, params)))
            })
            .collect::<R<_>>()?;
        Ok(Cuda {
            dev,
            model: kernels.model().clone(),
            fns,
        })
    }

    /// The sealed model bound to this loaded CUDA liveness module
    pub fn model(&self) -> &Model {
        &self.model
    }

    /// Records the state graph of the bound model on this CUDA device and checks its liveness
    /// properties
    pub fn run(&self, opts: &Options) -> R<Outcome> {
        run(&BoundCuda(self), &self.model, opts)
    }
}

// SAFETY: buffers are the driver's allocations of the words asked for, on this device, and
// the kernels are the liveness module `open` loaded for `self.0.model`
unsafe impl Device for BoundCuda<'_> {
    type Buf = Buffer;

    fn name(&self) -> String {
        self.0.dev.name().to_string()
    }

    fn free_bytes(&self) -> R<u64> {
        Ok(self.0.dev.mem_info().map_err(drv_live_err)?.0 as u64)
    }

    fn alloc(&self, words: u64) -> R<Buffer> {
        let words = usize::try_from(words)
            .map_err(|_| LiveError::TooLarge(format!("a buffer of {words} words")))?;
        self.0.dev.alloc(words).map_err(drv_live_err)
    }

    fn zero(&self, b: &mut Buffer) -> R<()> {
        b.zero().map_err(drv_live_err)
    }

    fn upload(&self, b: &mut Buffer, at: u64, data: &[u64]) -> R<()> {
        b.upload_at(at as usize, data).map_err(drv_live_err)
    }

    fn download(&self, b: &Buffer, at: u64, n: u64) -> R<Vec<u64>> {
        let mut out = vec![0u64; n as usize];
        b.download_at(at as usize, &mut out).map_err(drv_live_err)?;
        Ok(out)
    }

    unsafe fn launch(&self, name: &str, args: &[Arg<'_, Buffer>], n: u64) -> R<()> {
        let (f, params) = self
            .0
            .fns
            .get(name)
            .ok_or_else(|| LiveError::Load(format!("no kernel {name}")))?;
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
        // SAFETY: every kernel takes u64 parameters only, checked against `params` above
        unsafe { self.0.dev.launch(f, grid, BLOCK, &args) }.map_err(drv_live_err)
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
        /// The product cells the lasso walks, stuttering steps kept
        walk: ProductWalk,
    },
    /// At this depth several steps or states fail differently, and which one TLC names
    /// depends on the order a one-worker search meets them, which the GPU does not keep
    Unordered(String),
}

impl From<SharedVerdict> for Verdict {
    fn from(v: SharedVerdict) -> Self {
        match v {
            SharedVerdict::Holds => Self::Holds,
            SharedVerdict::Stopped(s) => Self::Stopped(s),
            SharedVerdict::AtomError(e) => Self::AtomError(e),
            SharedVerdict::InitialViolated { property, .. } => Self::InitialViolated(property),
            SharedVerdict::Temporal {
                property,
                check,
                lasso,
                walk,
            } => Self::Temporal {
                property,
                check,
                lasso,
                walk,
            },
            SharedVerdict::Unordered(why) => Self::Unordered(why),
        }
    }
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

fn words32(n: u64) -> u64 {
    n.div_ceil(2)
}

fn unpack32(words: &[u64], lo: u64, hi: u64) -> Vec<u32> {
    let skip = (lo % 2) as usize;
    words
        .iter()
        .flat_map(|w| [*w as u32, (*w >> 32) as u32])
        .skip(skip)
        .take((hi - lo) as usize)
        .collect()
}

fn bytes(n: u64, words: u64) -> Option<u64> {
    n.checked_mul(words)?.checked_mul(8)
}

fn ptx_sweep(s: SharedSweep) -> PtxSweep {
    match s {
        SharedSweep::ReachInit => PtxSweep::ReachInit,
        SharedSweep::ReachStep => PtxSweep::ReachStep,
        SharedSweep::LabInit => PtxSweep::LabInit,
        SharedSweep::ColInit => PtxSweep::ColInit,
        SharedSweep::ColStep => PtxSweep::ColStep,
        SharedSweep::MarkInit => PtxSweep::MarkInit,
        SharedSweep::MarkStep => PtxSweep::MarkStep,
        SharedSweep::Settle => PtxSweep::Settle,
        SharedSweep::FlagsCell => PtxSweep::FlagsCell,
        SharedSweep::FlagsEdge => PtxSweep::FlagsEdge,
        SharedSweep::Verdict => PtxSweep::Verdict,
        SharedSweep::Prune => PtxSweep::Prune,
        SharedSweep::Start => PtxSweep::Start,
        SharedSweep::SeekInit => PtxSweep::SeekInit,
        SharedSweep::SeekStep => PtxSweep::SeekStep,
        SharedSweep::TrimInit => PtxSweep::TrimInit,
        SharedSweep::TrimEdge => PtxSweep::TrimEdge,
        SharedSweep::TrimCell => PtxSweep::TrimCell,
    }
}

/// Thin CUDA/simulator adapter implementing `warpspec_gpu::live::LiveDevice`.
struct CudaLive<'a, D: Device> {
    dev: &'a D,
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
    reach: D::Buf,
    par: D::Buf,
    lab: D::Buf,
    col: D::Buf,
    mark: D::Buf,
    comp: D::Buf,
    flags: D::Buf,
    pctl: D::Buf,
}

impl<D: Device> CudaLive<'_, D> {
    fn u32_at(&self, b: &D::Buf, i: u64) -> R<u32> {
        let w = self.dev.download(b, i / 2, 1)?[0];
        Ok(if i.is_multiple_of(2) {
            w as u32
        } else {
            (w >> 32) as u32
        })
    }

    fn u32s(&self, b: &D::Buf, lo: u64, hi: u64) -> R<Vec<u32>> {
        if lo >= hi {
            return Ok(Vec::new());
        }
        let (wlo, whi) = (lo / 2, words32(hi));
        let words = self.dev.download(b, wlo, whi - wlo)?;
        Ok(unpack32(&words, lo, hi))
    }

    fn rec(&self, kernel: &str, lo: u64, n: u64, extra: Arg<'_, D::Buf>) -> R<()> {
        let args = [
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
            extra,
        ];
        // SAFETY: REC_PARAMS order + kernel's extra parameter; buffers sized for cap_states/cap_edges
        unsafe { self.dev.launch(kernel, &args, n) }
    }
}

impl<D: Device> LiveDevice for CudaLive<'_, D> {
    fn device_name(&self) -> String {
        self.dev.name()
    }

    fn backend_label(&self) -> &'static str {
        "CUDA"
    }

    fn slots(&self) -> u64 {
        self.slots
    }

    fn reset_act_mins(&mut self) -> R<()> {
        let pairs = [u64::MAX, 0, u64::MAX, 0, u64::MAX, 0];
        self.dev.upload(&mut self.ctl, R_ACT_MIN as u64, &pairs)
    }

    fn seed(&mut self, n_init: u64) -> R<()> {
        self.rec(abi::SEED, 0, n_init, Arg::Buf(&self.init_err))
    }

    fn expand(&mut self, lo: u64, n: u64, deadlock: bool) -> R<()> {
        let flags = if deadlock { abi::FLAG_DEADLOCK } else { 0 };
        self.rec(abi::EXPAND, lo, n, Arg::U64(flags))
    }

    fn resolve(&mut self, n: u32, m: u32) -> R<()> {
        // SAFETY: RESOLVE_PARAMS in order; ids cover table and targets cover m recorded edges
        unsafe {
            self.dev.launch(
                abi::RESOLVE,
                &[
                    Arg::Buf(&self.ids),
                    Arg::Buf(&self.dst),
                    Arg::U64(u64::from(n)),
                    Arg::U64(u64::from(m)),
                ],
                u64::from(m),
            )
        }
    }

    fn read_rec_ctl(&self) -> R<RecCtl> {
        let c = self.dev.download(&self.ctl, 0, R_WORDS as u64)?;
        Ok(RecCtl {
            states: c[R_STATES],
            edges: c[R_EDGES],
            gen_all: c[R_GEN_ALL],
            gen_in: c[R_GEN_IN],
            err: c[R_ERR],
            inv_key: c[R_INV] as u32,
            act_minmax: [
                (c[R_ACT_MIN], c[R_ACT_MIN + 1]),
                (c[R_ACT_MIN + 2], c[R_ACT_MIN + 3]),
                (c[R_ACT_MIN + 4], c[R_ACT_MIN + 5]),
            ],
        })
    }

    fn read_init_err(&self, n_init: u64) -> R<Cow<'_, [u32]>> {
        self.u32s(&self.init_err, 0, n_init * 3).map(Cow::Owned)
    }

    fn read_init_sbits(&self, n_init: u64, sw: usize) -> R<Cow<'_, [u64]>> {
        self.dev
            .download(&self.sbits, 0, n_init * sw as u64)
            .map(Cow::Owned)
    }

    fn prepare_check(&mut self, _c: usize, _chk: &Check) -> R<()> {
        for b in [
            &mut self.reach,
            &mut self.par,
            &mut self.lab,
            &mut self.col,
            &mut self.mark,
            &mut self.comp,
            &mut self.pctl,
        ] {
            self.dev.zero(b)?;
        }
        self.write_pctl(P_FOUND, NONE)
    }

    fn clear_flags(&mut self) -> R<()> {
        self.dev.zero(&mut self.flags)
    }

    fn read_pctl(&self, idx: usize) -> R<u32> {
        self.u32_at(&self.pctl, idx as u64)
    }

    fn write_pctl(&mut self, idx: usize, val: u32) -> R<()> {
        let at = (idx / 2) as u64;
        let w = self.dev.download(&self.pctl, at, 1)?[0];
        let w = if idx.is_multiple_of(2) {
            (w & !0xffff_ffff) | u64::from(val)
        } else {
            (w & 0xffff_ffff) | (u64::from(val) << 32)
        };
        self.dev.upload(&mut self.pctl, at, &[w])
    }

    fn run_sweeps(&mut self, c: usize, sweeps: &[(SharedSweep, SweepArgs)]) -> R<()> {
        for &(sweep, a) in sweeps {
            if a.n == 0 {
                continue;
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
                Arg::U64(u64::from(a.need)),
                Arg::U64(u64::from(a.need_x)),
            ];
            // SAFETY: PROD_PARAMS in order, buffers sized for largest tableau and recorded graph
            unsafe { self.dev.launch(&ptx_sweep(sweep).kernel(c), &args, a.n) }?;
        }
        Ok(())
    }

    fn read_reach(&self, cell: u32) -> R<u32> {
        self.u32_at(&self.reach, u64::from(cell))
    }

    fn read_par(&self, cell: u32) -> R<u32> {
        self.u32_at(&self.par, u64::from(cell))
    }

    fn read_col(&self, cell: u32) -> R<u32> {
        self.u32_at(&self.col, u64::from(cell))
    }

    fn read_flags(&self, root: u32, fw: u32) -> R<Vec<u32>> {
        let at = u64::from(root) * u64::from(fw);
        self.u32s(&self.flags, at, at + u64::from(fw))
    }

    fn read_state_words(&self, s: u32, w: usize) -> R<Vec<u64>> {
        let w = w as u64;
        self.dev.download(&self.states, u64::from(s) * w, w)
    }

    fn read_state_bits(&self, s: u32, sw: usize) -> R<Cow<'_, [u64]>> {
        let sw = sw as u64;
        self.dev
            .download(&self.sbits, u64::from(s) * sw, sw)
            .map(Cow::Owned)
    }

    fn read_step_bits(&self, e: u64, ew: usize) -> R<Cow<'_, [u64]>> {
        let ew = ew as u64;
        self.dev.download(&self.ebits, e * ew, ew).map(Cow::Owned)
    }

    fn scan_edges(&self, lo: u64, hi: u64, visit: &mut dyn FnMut(u64, u32, u32) -> R<()>) -> R<()> {
        // Stream in 1M-edge chunks (4 MiB per array) so wide levels never allocate gigabytes.
        const CHUNK: u64 = 1 << 20;
        let mut at = lo;
        while at < hi {
            let end = (at + CHUNK).min(hi);
            let src = self.u32s(&self.src, at, end)?;
            let dst = self.u32s(&self.dst, at, end)?;
            for (i, (&s, &t)) in src.iter().zip(&dst).enumerate() {
                visit(at + i as u64, s, t)?;
            }
            at = end;
        }
        Ok(())
    }
}

/// Records the state graph of `model` with `dev`'s liveness kernels and checks its liveness
/// properties; `opts` comes from a safety search of the same model.
pub fn run<D: Device>(dev: &D, model: &Model, opts: &Options) -> R<Outcome> {
    let live = checked_live_meta(model)?;
    let t_setup = Instant::now();
    let w = model.meta().words as u64;
    let (sw, ew) = (live.state_words() as u64, live.step_words() as u64);
    let (init, kept_id) = distinct_init(model.meta());
    let n_init = init.len() as u64;
    let sz = graph_sizes(live, n_init, opts.states, opts.edges, "CUDA")?;
    let slots = opts.slots();

    let sizes = [
        ("visited set", Some(slots)),
        ("state ids", Some(words32(slots))),
        ("states", sz.cap_states.checked_mul(w)),
        ("state atoms", sz.cap_states.checked_mul(sw)),
        ("edge sources", Some(words32(sz.total_edges))),
        ("edge targets", Some(words32(sz.total_edges))),
        ("step atoms", sz.total_edges.checked_mul(ew)),
        ("product reachability", Some(words32(sz.cells))),
        ("product parents", Some(words32(sz.cells))),
        ("product labels", Some(words32(sz.cells))),
        ("product colors", Some(words32(sz.cells))),
        ("product marks", Some(words32(sz.cells))),
        ("product components", Some(words32(sz.cells))),
        (
            "component flags",
            sz.cells.checked_mul(sz.fw_max).map(words32),
        ),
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
    let mut adapter = CudaLive {
        dev,
        table: alloc(slots)?,
        ids: alloc(words32(slots))?,
        states: alloc(sz.cap_states * w)?,
        sbits: alloc(sz.cap_states * sw)?,
        src: alloc(words32(sz.total_edges))?,
        dst: alloc(words32(sz.total_edges))?,
        ebits: alloc(sz.total_edges * ew)?,
        ctl: alloc(R_WORDS as u64)?,
        init_err: alloc(words32(n_init * 3))?,
        slots,
        cap_states: sz.cap_states,
        cap_edges: sz.cap_edges,
        reach: alloc(words32(sz.cells))?,
        par: alloc(words32(sz.cells))?,
        lab: alloc(words32(sz.cells))?,
        col: alloc(words32(sz.cells))?,
        mark: alloc(words32(sz.cells))?,
        comp: alloc(words32(sz.cells))?,
        flags: alloc(words32(sz.cells * sz.fw_max))?,
        pctl: alloc(words32(P_WORDS as u64))?,
    };
    for b in [&mut adapter.table, &mut adapter.ctl, &mut adapter.init_err] {
        dev.zero(b)?;
    }
    let flat: Vec<u64> = init.concat();
    dev.upload(&mut adapter.states, 0, &flat)?;
    dev.upload(&mut adapter.ctl, R_STATES as u64, &[n_init])?;
    let setup_s = t_setup.elapsed().as_secs_f64();

    let out = run_shared(
        &mut adapter,
        model.meta(),
        live,
        RunParams {
            cap_states: sz.cap_states,
            cap_edges: sz.cap_edges,
            n_init: n_init as u32,
            kept_id,
            deadlock: opts.deadlock,
            setup_s,
        },
    )?;
    Ok(Outcome {
        totals: out.totals,
        verdict: out.verdict.into(),
        device: out.device,
        slots: out.slots,
        setup_s: out.setup_s,
        search_s: out.search_s,
        check_s: out.check_s,
        steps: out.steps,
        product_nodes: out.product_nodes,
        launches: out.launches,
    })
}

/// [`run`] on CUDA device `opts.device` with `kernels`.
pub fn run_cuda(kernels: &LiveKernels, opts: &Options) -> R<Outcome> {
    Cuda::open(kernels, opts.device)?.run(opts)
}

#[cfg(test)]
mod tests {
    use serde_json::json;
    use warpspec_lir::meta::{ModelMeta, Pruned};

    use super::{
        Arg, Blocker, ChecksRefusal, CompileError, Device, GpuModule, LiveError, LiveKernels,
        Model, Options, R, VerdictReady, compile_direct_live_parts, run, run_cuda,
    };

    struct Untouched;

    // SAFETY: no operation returns a buffer or launches a kernel
    unsafe impl Device for Untouched {
        type Buf = ();
        fn name(&self) -> String {
            panic!("device name")
        }
        fn free_bytes(&self) -> R<u64> {
            panic!("device memory")
        }
        fn alloc(&self, _: u64) -> R<()> {
            panic!("allocation")
        }
        fn zero(&self, _: &mut ()) -> R<()> {
            panic!("zero")
        }
        fn upload(&self, _: &mut (), _: u64, _: &[u64]) -> R<()> {
            panic!("upload")
        }
        fn download(&self, _: &(), _: u64, _: u64) -> R<Vec<u64>> {
            panic!("download")
        }
        unsafe fn launch(&self, _: &str, _: &[Arg<'_, ()>], _: u64) -> R<()> {
            panic!("launch")
        }
    }

    #[test]
    fn incomplete_checks_stop_liveness_before_device_access() {
        let mut dropped = ModelMeta::parse(json!({
            "name": "M", "words": 1, "init": [0], "init_generated": 1,
            "check_deadlock": false, "invariant_names": [],
            "inv_eval_error": 1u32 << 31, "inv_overflow": 1u32 << 30, "liveness": null,
            "symmetry": false,
        }))
        .expect("metadata");
        let mut skipped = dropped.clone();
        dropped.dropped_checks = true;
        skipped.pruned = Pruned::Skipped;
        let opts = Options {
            states: 1,
            edges: 1,
            deadlock: false,
            device: 0,
        };
        for meta in [dropped, skipped] {
            let expected = warpspec_gpu::checks_pruned(&meta)
                .expect_err("incomplete checks")
                .to_string();
            let kernels = LiveKernels {
                model: Model::raw_for_test(meta, String::new()),
                ptx: String::new(),
                arch: String::new(),
                key: String::new(),
                cached: false,
                cache_written: false,
                compile_s: 0.0,
            };
            for result in [
                run(&Untouched, &kernels.model, &opts),
                run_cuda(&kernels, &opts),
            ] {
                let Err(LiveError::Load(why)) = result else {
                    panic!("expected a model refusal")
                };
                assert_eq!(why, expected);
            }
        }
    }

    fn minimal_gpu_module(pruned_checks: bool) -> GpuModule<VerdictReady> {
        use warpspec_lir::build::{ModuleBuilder, StagedVal};
        use warpspec_lir::ir::{Int, Pass, Ty};

        let mut mb = ModuleBuilder::new();
        mb.set_init(1, vec![0], 1);
        mb.add_u64_const("W", 1).expect("W");
        let st = Ty::Array(Box::new(Ty::Int(Int::U64)), 1);
        mb.func("successors", Ty::Int(Int::U32), true, |fb| {
            fb.param("s", st.clone(), Pass::Ref)?;
            fb.body().ret(StagedVal::u32(0))
        })
        .expect("successors");
        mb.func("invariants_hold", Ty::Int(Int::U32), false, |fb| {
            fb.param("s", st.clone(), Pass::Ref)?;
            fb.body().ret(StagedVal::u32(0))
        })
        .expect("invariants_hold");
        mb.func("fingerprint", Ty::Int(Int::U64), false, |fb| {
            let s = fb.param("s", st.clone(), Pass::Ref)?;
            fb.body().ret(s.get().index(StagedVal::u64(0))?)
        })
        .expect("fingerprint");
        let mut module = mb.finish().expect("module");
        if pruned_checks {
            module.meta.pruned_checks = true;
            module.meta.pruned_lowered = true;
        }
        let verified = warpspec_lir::verify::verify(module).expect("verified");
        GpuModule::try_from(verified).expect("gpu module")
    }

    #[test]
    fn compile_direct_live_preserves_pruned_and_dropped_refusal_kinds() {
        use warpspec_lir::gpu::Kind;

        let base_meta = ModelMeta::parse(json!({
            "name": "M", "words": 1, "init": [0], "init_generated": 1,
            "check_deadlock": false, "invariant_names": [],
            "inv_eval_error": 1u32 << 31, "inv_overflow": 1u32 << 30, "liveness": null,
            "symmetry": false,
        }))
        .expect("metadata");
        let plain_ir = minimal_gpu_module(false);
        let pruned_ir = minimal_gpu_module(true);

        let mut dropped = base_meta.clone();
        dropped.dropped_checks = true;
        let dropped_model = Model::raw_for_test(dropped, String::new());
        let Err(CompileError::Direct(blocker)) =
            compile_direct_live_parts(&dropped_model, &plain_ir, "sm_89", None)
        else {
            panic!("expected direct blocker for dropped checks");
        };
        assert_eq!(blocker.kind, Kind::UnsupportedConstruct);
        assert_eq!(
            blocker.reason,
            Blocker::construct(
                warpspec_ptx::BACKEND,
                ChecksRefusal::DroppedChecks.to_string(),
            )
            .reason
        );

        let mut skipped = base_meta;
        skipped.pruned = Pruned::Skipped;
        let skipped_model = Model::raw_for_test(skipped, String::new());
        let Err(CompileError::Direct(blocker)) =
            compile_direct_live_parts(&skipped_model, &plain_ir, "sm_89", None)
        else {
            panic!("expected direct blocker for skipped pruned checks");
        };
        assert_eq!(blocker.kind, Kind::PrunedChecks);
        assert_eq!(
            blocker.reason,
            Blocker::pruned_checks(warpspec_ptx::BACKEND).reason
        );

        let Err(CompileError::Direct(blocker)) =
            compile_direct_live_parts(&skipped_model, &pruned_ir, "sm_89", None)
        else {
            panic!("expected direct blocker for skipped pruned checks in liveness");
        };
        assert_eq!(blocker.kind, Kind::PrunedChecks);
        assert_eq!(
            blocker.reason,
            Blocker::pruned_checks_in_liveness(warpspec_ptx::BACKEND).reason
        );
    }
}
