//! The liveness pass on Apple silicon (msl/live.metal): thin Metal `LiveDevice` adapter
//! delegating graph recording, Init-order checking, SCC decomposition, fairness verdicts, and
//! lasso validation to `warpspec-gpu::live`.

use std::borrow::Cow;
use std::num::NonZeroUsize;
use std::time::Instant;

use eyre::{Result, bail, eyre};
use warpspec_gpu::abi::{NONE, P_FOUND, P_WORDS, flag_words};
use warpspec_gpu::distinct_init;
use warpspec_gpu::error::LiveError;
use warpspec_gpu::live::{
    LiveDevice, RecCtl, RunParams, Sweep, SweepArgs, Tableau, graph_sizes, run as run_shared,
};

pub use warpspec_gpu::abi::{ERR_EDGES_FULL, ERR_STATES_FULL};
pub use warpspec_gpu::live::{ProductWalk, Verdict};

use crate::bfs::{MAX_SLOTS_LOG2, MIN_SLOTS_LOG2, Totals};
use crate::runtime::{Arg, Batch, Buffer, Gpu, Kernel};
use crate::{Check, Model};

/// The recording's control words (msl/live.metal `R_*`)
const R_STATES: usize = 0;
const R_EDGES: usize = 1;
const R_GEN_ALL: usize = 2;
const R_GEN_IN: usize = 4;
const R_ERR: usize = 6;
const R_INV: usize = 7;
const R_ACT_MIN: usize = 8;
const R_WORDS: usize = 16;

/// The per-cell arrays, by index into `MetalLive::prod`
const REACH: usize = 0;
const PAR: usize = 1;
const COL: usize = 3;
const FLAGS: usize = 6;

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
    pub group: NonZeroUsize,
}

impl Options {
    /// The pass over a graph of `states` and `edges`, with twice the states' slots at least:
    /// the safety search's own table may be a dense bitmap, whose size says nothing here
    pub fn of_graph(states: u64, edges: u64, group: NonZeroUsize) -> Self {
        let slots_log2 = states
            .saturating_mul(2)
            .checked_next_power_of_two()
            .map_or(MAX_SLOTS_LOG2, u64::ilog2)
            .clamp(MIN_SLOTS_LOG2, MAX_SLOTS_LOG2);
        Self {
            slots_log2,
            states,
            edges,
            group,
        }
    }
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
/// held every state in the safety search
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
    /// Steps Next generated that the recording kept, stuttering steps aside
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

fn bytes_of<T: Copy>(v: &T) -> &[u8] {
    // SAFETY: T is plain data passed by value to a kernel
    unsafe { std::slice::from_raw_parts((v as *const T).cast(), size_of::<T>()) }
}

fn kernel_name(s: Sweep) -> &'static str {
    match s {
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

fn bytes(n: u64, words: u64, size: u64) -> Option<u64> {
    n.checked_mul(words)?
        .checked_mul(size)?
        .checked_next_multiple_of(16)
}

/// Checks the byte size of each named buffer (`None` where it overflowed) against the largest
/// buffer the GPU allows, and their sum against its working set
fn check_budget(
    sizes: impl IntoIterator<Item = (&'static str, Option<u64>)>,
    max_buffer: u64,
    working_set: u64,
) -> Result<(), TooLarge> {
    let mut sum = 0u64;
    for (what, b) in sizes {
        let b = b.ok_or_else(|| TooLarge(format!("the liveness {what} overflow")))?;
        if b > max_buffer {
            return Err(TooLarge(format!(
                "the liveness {what} need {b} bytes, over Metal's {max_buffer}-byte buffer limit"
            )));
        }
        sum = sum.saturating_add(b);
    }
    if sum > working_set {
        return Err(TooLarge(format!(
            "the liveness graph and products need {} MiB, over the GPU's {} MiB working set",
            sum >> 20,
            working_set >> 20
        )));
    }
    Ok(())
}

fn live_err(e: eyre::Report) -> LiveError {
    LiveError::Failed(format!("{e:#}"))
}

struct MetalLive {
    gpu: Gpu,
    group: NonZeroUsize,
    zero: Kernel,
    seed: Kernel,
    expand: Kernel,
    resolve: Kernel,
    sweeps: Vec<Kernel>,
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
    prod: [Buffer; 7],
    pctl: Buffer,
    fair: Buffer,
    n_fair: u32,
    tb: Option<[Buffer; 6]>,
    base: ProdArgs,
    gpu_s: f64,
}

impl MetalLive {
    fn clear(&self, b: &mut Batch, buf: &Buffer) {
        let blocks = (buf.bytes / 16) as u64;
        b.dispatch(
            &self.zero,
            &[Arg::Buf(buf), Arg::Bytes(bytes_of(&blocks))],
            blocks,
            self.zero
                .max_threads()
                .min(NonZeroUsize::new(1024).unwrap()),
        );
    }

    fn finish(&mut self, b: Batch) -> Result<(), LiveError> {
        self.gpu_s += b.finish().map_err(live_err)?.gpu_s;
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

    fn small_u32(&self, xs: &[u32], what: &str) -> Result<Buffer, LiveError> {
        let b = self
            .gpu
            .buffer(xs.len().max(1) * 4, what)
            .map_err(live_err)?;
        // SAFETY: nothing is queued on a new buffer
        unsafe { b.slice_mut::<u32>(xs.len()).copy_from_slice(xs) };
        Ok(b)
    }

    fn read_u32_checked(buf: &Buffer, idx: usize, what: &str) -> Result<u32, LiveError> {
        let end = idx
            .checked_add(1)
            .and_then(|n| n.checked_mul(size_of::<u32>()))
            .ok_or_else(|| {
                LiveError::Failed(format!("checker error: {what} index {idx} overflows"))
            })?;
        if end > buf.bytes {
            return Err(LiveError::Failed(format!(
                "checker error: {what} index {idx} exceeds buffer ({} bytes)",
                buf.bytes
            )));
        }
        // SAFETY: nothing is queued and `end <= buf.bytes`
        Ok(unsafe { buf.slice::<u32>(idx + 1)[idx] })
    }

    fn read_slice_checked<'a, T: Copy>(
        buf: &'a Buffer,
        start: usize,
        len: usize,
        what: &str,
    ) -> Result<&'a [T], LiveError> {
        let end = start
            .checked_add(len)
            .ok_or_else(|| LiveError::Failed(format!("checker error: {what} range overflows")))?;
        let bytes = end
            .checked_mul(size_of::<T>())
            .ok_or_else(|| LiveError::Failed(format!("checker error: {what} bytes overflow")))?;
        if bytes > buf.bytes {
            return Err(LiveError::Failed(format!(
                "checker error: {what} range {start}..{end} exceeds buffer ({} bytes)",
                buf.bytes
            )));
        }
        // SAFETY: nothing is queued and `end * size_of::<T>() <= buf.bytes`
        Ok(unsafe { &buf.slice::<T>(end)[start..end] })
    }

    fn read_vec_checked<T: Copy>(
        buf: &Buffer,
        start: usize,
        len: usize,
        what: &str,
    ) -> Result<Vec<T>, LiveError> {
        Self::read_slice_checked(buf, start, len, what).map(<[T]>::to_vec)
    }
}

impl LiveDevice for MetalLive {
    fn device_name(&self) -> String {
        self.gpu.name()
    }

    fn backend_label(&self) -> &'static str {
        "Metal"
    }

    fn slots(&self) -> u64 {
        1u64 << self.rec.k
    }

    fn reset_act_mins(&mut self) -> Result<(), LiveError> {
        // SAFETY: nothing is queued
        let c = unsafe { self.ctl.slice_mut::<u32>(R_WORDS) };
        for i in 0..3 {
            c[R_ACT_MIN + 2 * i] = u32::MAX;
            c[R_ACT_MIN + 2 * i + 1] = 0;
        }
        Ok(())
    }

    fn seed(&mut self, n_init: u64) -> Result<(), LiveError> {
        let mut b = self.gpu.batch().map_err(live_err)?;
        let args = RecArgs {
            lo: 0,
            n: n_init as u32,
            ..self.rec
        };
        self.rec_dispatch(&mut b, &self.seed, &args, Some(&self.init_err));
        self.finish(b)
    }

    fn expand(&mut self, lo: u64, n: u64, deadlock: bool) -> Result<(), LiveError> {
        let mut b = self.gpu.batch().map_err(live_err)?;
        let args = RecArgs {
            lo: lo as u32,
            n: n as u32,
            deadlock: u32::from(deadlock),
            ..self.rec
        };
        self.rec_dispatch(&mut b, &self.expand, &args, None);
        self.finish(b)
    }

    fn resolve(&mut self, n: u32, m: u32) -> Result<(), LiveError> {
        let mut b = self.gpu.batch().map_err(live_err)?;
        let args = RecArgs {
            lo: n,
            n: m,
            ..self.rec
        };
        self.rec_dispatch(&mut b, &self.resolve, &args, None);
        self.finish(b)
    }

    fn read_rec_ctl(&self) -> Result<RecCtl, LiveError> {
        // SAFETY: called only between command buffers
        let c = unsafe { self.ctl.slice::<u32>(R_WORDS) };
        let pair = |i: usize| u64::from(c[i]) | (u64::from(c[i + 1]) << 32);
        Ok(RecCtl {
            states: u64::from(c[R_STATES]),
            edges: u64::from(c[R_EDGES]),
            gen_all: pair(R_GEN_ALL),
            gen_in: pair(R_GEN_IN),
            err: u64::from(c[R_ERR]),
            inv_key: c[R_INV],
            act_minmax: [
                (u64::from(c[R_ACT_MIN]), u64::from(c[R_ACT_MIN + 1])),
                (u64::from(c[R_ACT_MIN + 2]), u64::from(c[R_ACT_MIN + 3])),
                (u64::from(c[R_ACT_MIN + 4]), u64::from(c[R_ACT_MIN + 5])),
            ],
        })
    }

    fn read_init_err(&self, n_init: u64) -> Result<Cow<'_, [u32]>, LiveError> {
        let len = usize::try_from(n_init)
            .ok()
            .and_then(|n| n.checked_mul(3))
            .ok_or_else(|| LiveError::Failed("checker error: init_err length overflows".into()))?;
        let bytes = len
            .checked_mul(size_of::<u32>())
            .ok_or_else(|| LiveError::Failed("checker error: init_err bytes overflow".into()))?;
        if bytes > self.init_err.bytes {
            return Err(LiveError::Failed(format!(
                "checker error: init_err length {len} exceeds buffer ({} bytes)",
                self.init_err.bytes
            )));
        }
        // SAFETY: nothing is queued and `bytes <= self.init_err.bytes`; borrow unified memory in place.
        Ok(Cow::Borrowed(unsafe { self.init_err.slice::<u32>(len) }))
    }

    fn read_init_sbits(&self, n_init: u64, sw: usize) -> Result<Cow<'_, [u64]>, LiveError> {
        let len = usize::try_from(n_init)
            .ok()
            .and_then(|n| n.checked_mul(sw))
            .ok_or_else(|| {
                LiveError::Failed("checker error: init sbits length overflows".into())
            })?;
        let bytes = len
            .checked_mul(size_of::<u64>())
            .ok_or_else(|| LiveError::Failed("checker error: init sbits bytes overflow".into()))?;
        if bytes > self.sbits.bytes {
            return Err(LiveError::Failed(format!(
                "checker error: init sbits length {len} exceeds buffer ({} bytes)",
                self.sbits.bytes
            )));
        }
        // SAFETY: nothing is queued and `bytes <= self.sbits.bytes`; borrow unified memory in place.
        Ok(Cow::Borrowed(unsafe { self.sbits.slice::<u64>(len) }))
    }

    fn prepare_check(&mut self, _c: usize, chk: &Check) -> Result<(), LiveError> {
        let t = Tableau::try_of(chk)?;
        self.tb = None;
        let tb = [
            self.small_u32(&t.init, "tableau")?,
            self.small_u32(&t.lo, "tableau")?,
            self.small_u32(&t.lits, "tableau")?,
            self.small_u32(&t.so, "tableau")?,
            self.small_u32(&t.succ, "tableau")?,
            self.small_u32(&t.acc, "tableau")?,
        ];
        self.tb = Some(tb);
        self.base = ProdArgs {
            k: t.k,
            n_acc: t.n_acc,
            accw: t.accw,
            n_fair: self.n_fair,
            fw: flag_words(t.n_acc, self.n_fair),
            ..ProdArgs::default()
        };
        let mut b = self.gpu.batch().map_err(live_err)?;
        for i in 0..7 {
            self.clear(&mut b, &self.prod[i]);
        }
        self.finish(b)?;
        // SAFETY: nothing is queued
        unsafe {
            let p = self.pctl.slice_mut::<u32>(P_WORDS);
            p.fill(0);
            p[P_FOUND] = NONE;
        }
        Ok(())
    }

    fn clear_flags(&mut self) -> Result<(), LiveError> {
        let mut b = self.gpu.batch().map_err(live_err)?;
        self.clear(&mut b, &self.prod[FLAGS]);
        self.finish(b)
    }

    fn read_pctl(&self, idx: usize) -> Result<u32, LiveError> {
        // SAFETY: nothing is queued
        Ok(unsafe { self.pctl.slice::<u32>(P_WORDS)[idx] })
    }

    fn write_pctl(&mut self, idx: usize, val: u32) -> Result<(), LiveError> {
        // SAFETY: nothing is queued
        unsafe { self.pctl.slice_mut::<u32>(P_WORDS)[idx] = val };
        Ok(())
    }

    fn run_sweeps(&mut self, _c: usize, sweeps: &[(Sweep, SweepArgs)]) -> Result<(), LiveError> {
        let t = self
            .tb
            .as_ref()
            .ok_or_else(|| LiveError::Failed("prepare_check not called".into()))?;
        let mut b = self.gpu.batch().map_err(live_err)?;
        let p = &self.prod;
        for &(sweep, a) in sweeps {
            if a.n == 0 {
                continue;
            }
            let args = ProdArgs {
                lo: a.lo as u32,
                n: a.n as u32,
                round: a.round as u32,
                need: a.need,
                need_x: a.need_x,
                ..self.base
            };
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
            let idx = Sweep::ALL
                .iter()
                .position(|&s| s == sweep)
                .expect("a sweep");
            b.dispatch(&self.sweeps[idx], &list, a.n, self.group);
        }
        self.finish(b)
    }

    fn read_reach(&self, cell: u32) -> Result<u32, LiveError> {
        Self::read_u32_checked(&self.prod[REACH], cell as usize, "liveness reach")
    }

    fn read_par(&self, cell: u32) -> Result<u32, LiveError> {
        Self::read_u32_checked(&self.prod[PAR], cell as usize, "liveness parent")
    }

    fn read_col(&self, cell: u32) -> Result<u32, LiveError> {
        Self::read_u32_checked(&self.prod[COL], cell as usize, "liveness seek parent")
    }

    fn read_flags(&self, root: u32, fw: u32) -> Result<Vec<u32>, LiveError> {
        let at = (root as usize).checked_mul(fw as usize).ok_or_else(|| {
            LiveError::Failed("checker error: liveness flags offset overflows".into())
        })?;
        Self::read_vec_checked(&self.prod[FLAGS], at, fw as usize, "liveness flags")
    }

    fn read_state_words(&self, s: u32, w: usize) -> Result<Vec<u64>, LiveError> {
        let at = (s as usize).checked_mul(w).ok_or_else(|| {
            LiveError::Failed("checker error: liveness state offset overflows".into())
        })?;
        Self::read_vec_checked(&self.states, at, w, "liveness state")
    }

    fn read_state_bits(&self, s: u32, sw: usize) -> Result<Cow<'_, [u64]>, LiveError> {
        let at = (s as usize).checked_mul(sw).ok_or_else(|| {
            LiveError::Failed("checker error: liveness state-bits offset overflows".into())
        })?;
        Self::read_slice_checked(&self.sbits, at, sw, "liveness state bits").map(Cow::Borrowed)
    }

    fn read_step_bits(&self, e: u64, ew: usize) -> Result<Cow<'_, [u64]>, LiveError> {
        let at = usize::try_from(e)
            .ok()
            .and_then(|e| e.checked_mul(ew))
            .ok_or_else(|| {
                LiveError::Failed("checker error: liveness step-bits offset overflows".into())
            })?;
        Self::read_slice_checked(&self.ebits, at, ew, "liveness step bits").map(Cow::Borrowed)
    }

    fn scan_edges(
        &self,
        lo: u64,
        hi: u64,
        visit: &mut dyn FnMut(u64, u32, u32) -> Result<(), LiveError>,
    ) -> Result<(), LiveError> {
        if lo >= hi {
            return Ok(());
        }
        let lo_i = usize::try_from(lo)
            .map_err(|_| LiveError::Failed("checker error: liveness edge lo overflows".into()))?;
        let hi_i = usize::try_from(hi)
            .map_err(|_| LiveError::Failed("checker error: liveness edge hi overflows".into()))?;
        let bytes = hi_i.checked_mul(size_of::<u32>()).ok_or_else(|| {
            LiveError::Failed("checker error: liveness edge range overflows".into())
        })?;
        if bytes > self.src.bytes || bytes > self.dst.bytes {
            return Err(LiveError::Failed(format!(
                "checker error: liveness edge range {lo}..{hi} exceeds buffers"
            )));
        }
        // SAFETY: nothing is queued and `hi_i * 4` fits inside both `src` and `dst`.
        let (src, dst) = unsafe {
            (
                &self.src.slice::<u32>(hi_i)[lo_i..hi_i],
                &self.dst.slice::<u32>(hi_i)[lo_i..hi_i],
            )
        };
        for (i, (&s, &t)) in src.iter().zip(dst).enumerate() {
            visit(lo + i as u64, s, t)?;
        }
        Ok(())
    }
}

/// Records the state graph of `model` and checks its liveness properties
pub fn run(model: &Model, opts: &Options) -> Result<Outcome> {
    warpspec_gpu::checks_pruned(model.meta()).map_err(|e| eyre!("{e}"))?;
    crate::check_live_slots_log2(opts.slots_log2).map_err(|e| eyre!(e))?;
    let Some(live) = model.live_meta() else {
        bail!("the model has no lowered liveness pass");
    };
    let w = model.meta().words as u64;
    let (sw, ew) = (live.state_words() as u64, live.step_words() as u64);
    let (init, kept_id) = distinct_init(model.meta());
    let n_init = init.len() as u64;
    let sz = match graph_sizes(live, n_init, opts.states, opts.edges, "Metal") {
        Ok(s) => s,
        Err(LiveError::TooLarge(m)) => return Err(TooLarge(m).into()),
        Err(e) => return Err(eyre!("{e}")),
    };

    let cell_arrays = [
        "product reachability",
        "product parents",
        "product labels",
        "product colors",
        "product marks",
        "product components",
    ]
    .map(|what| (what, bytes(sz.cells, 1, 4)));
    let tableau = sz
        .tableau
        .map(|(what, words)| (what, bytes(words.max(1), 1, 4)));
    let sizes = [
        ("visited set", bytes(1 << opts.slots_log2, 1, 8)),
        ("state ids", bytes(1 << opts.slots_log2, 1, 4)),
        ("states", bytes(sz.cap_states, w, 8)),
        ("state atoms", bytes(sz.cap_states, sw, 8)),
        ("edge sources", bytes(sz.total_edges, 1, 4)),
        ("edge targets", bytes(sz.total_edges, 1, 4)),
        ("step atoms", bytes(sz.total_edges, ew, 8)),
        ("component flags", bytes(sz.cells, sz.fw_max, 4)),
    ];
    let gpu = Gpu::new()?;
    check_budget(
        sizes.into_iter().chain(cell_arrays).chain(tableau),
        gpu.max_buffer() as u64,
        gpu.working_set(),
    )?;

    let t_compile = Instant::now();
    let lib = gpu.compile_cached(&model.live_source(), model.pipeline_cache())?;
    let sweeps = Sweep::ALL
        .iter()
        .map(|&s| gpu.kernel(&lib, kernel_name(s)))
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
        .fold(opts.group, NonZeroUsize::min);

    let t_setup = Instant::now();
    let buf = |n: u64, words: u64, size: u64, what: &str| -> Result<Buffer> {
        let b = bytes(n, words, size).ok_or_else(|| eyre!("{what}: overflow"))?;
        gpu.buffer(usize::try_from(b)?, what)
    };
    let cell_words = |i: usize| if i == FLAGS { sz.fw_max } else { 1 };
    let prod: Vec<Buffer> = (0..7)
        .map(|i| buf(sz.cells.max(1), cell_words(i), 4, "liveness product"))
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
    let mut adapter = MetalLive {
        group,
        table: buf(1 << opts.slots_log2, 1, 8, "liveness visited set")?,
        ids: buf(1 << opts.slots_log2, 1, 4, "liveness state ids")?,
        states: buf(sz.cap_states, w, 8, "liveness states")?,
        sbits: buf(sz.cap_states, sw, 8, "liveness state atoms")?,
        src: buf(sz.total_edges, 1, 4, "liveness edge sources")?,
        dst: buf(sz.total_edges, 1, 4, "liveness edge targets")?,
        ebits: buf(sz.total_edges, ew, 8, "liveness step atoms")?,
        ctl: gpu.buffer(R_WORDS * 4, "liveness control")?,
        act: small(&act, "liveness actions")?,
        init_err: gpu.buffer(init.len().max(1) * 12, "liveness init errors")?,
        rec: RecArgs {
            lo: 0,
            n: 0,
            k: opts.slots_log2,
            cap_states: sz.cap_states as u32,
            cap_edges: sz.cap_edges as u32,
            n_action: act.len() as u32,
            deadlock: u32::from(model.meta().check_deadlock),
        },
        prod: prod.try_into().map_err(|_| eyre!("seven product arrays"))?,
        pctl: gpu.buffer(P_WORDS * 4, "liveness product control")?,
        fair: small(&fair, "liveness fairness")?,
        n_fair: live.fair.len() as u32,
        tb: None,
        base: ProdArgs::default(),
        gpu_s: 0.0,
        sweeps,
        zero,
        seed,
        expand,
        resolve,
        gpu,
    };
    let mut b = adapter.gpu.batch()?;
    adapter.clear(&mut b, &adapter.table);
    adapter.gpu_s += b.finish()?.gpu_s;
    // SAFETY: nothing is queued
    unsafe {
        let st = adapter.states.slice_mut::<u64>(init.len() * w as usize);
        for (i, s) in init.iter().enumerate() {
            st[i * w as usize..(i + 1) * w as usize].copy_from_slice(s);
        }
        let c = adapter.ctl.slice_mut::<u32>(R_WORDS);
        c.fill(0);
        c[R_STATES] = n_init as u32;
    }
    let setup_s = t_setup.elapsed().as_secs_f64();

    let out = match run_shared(
        &mut adapter,
        model.meta(),
        live,
        RunParams {
            cap_states: sz.cap_states,
            cap_edges: sz.cap_edges,
            n_init: n_init as u32,
            kept_id,
            deadlock: model.meta().check_deadlock,
            setup_s,
        },
    ) {
        Ok(o) => o,
        Err(LiveError::TableFull { .. }) => {
            return Err(TableFull {
                slots_log2: opts.slots_log2,
            }
            .into());
        }
        Err(LiveError::TooLarge(m)) => return Err(TooLarge(m).into()),
        Err(e) => return Err(eyre!("{e}")),
    };

    Ok(Outcome {
        totals: out.totals,
        verdict: out.verdict,
        device: out.device,
        compile_s,
        setup_s: out.setup_s,
        search_s: out.search_s,
        check_s: out.check_s,
        gpu_s: adapter.gpu_s,
        steps: out.steps,
        product_nodes: out.product_nodes,
        dispatches: out.launches,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn buffers_over_the_gpu_limits_are_refused() {
        let need = |words| {
            [
                ("states", Some(64)),
                ("tableau acceptance words", bytes(words, 1, 4)),
            ]
        };
        check_budget(need(16), 64, 128).unwrap();
        assert_eq!(
            check_budget(need(17), 64, 1 << 20).unwrap_err().0,
            "the liveness tableau acceptance words need 80 bytes, over Metal's 64-byte buffer limit"
        );
        // 2^32 - 1 words, the longest array the kernels can index
        assert_eq!(
            check_budget(need(u64::from(u32::MAX)), 1 << 33, 1 << 40)
                .unwrap_err()
                .0,
            "the liveness tableau acceptance words need 17179869184 bytes, over Metal's 8589934592-byte buffer limit"
        );
        assert_eq!(
            check_budget(need(16), 64, 127).unwrap_err().0,
            "the liveness graph and products need 0 MiB, over the GPU's 0 MiB working set"
        );
        assert_eq!(
            check_budget([("states", None)], 64, 128).unwrap_err().0,
            "the liveness states overflow"
        );
    }
}
