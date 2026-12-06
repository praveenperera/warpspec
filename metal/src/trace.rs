//! Counterexample traces on the GPU: the successor function `warpspec_trace::reconstruct`
//! searches with, run by msl/trace.metal over a lowered model, so a trace needs no rustc
//!
//! A run of states expands in two dispatches (`warpspec_trace::twopass`): ws_tr_count counts
//! each state's successors, failed pruned successors and first overflowing slot, the host
//! turns the counts into offsets, and ws_tr_emit writes each state's successors at its offset
//! with their fingerprints, invariant codes and slots, and its failed pruned successors with
//! their codes, slots and cursors. The successors therefore come back grouped by parent in the
//! run's order and in Next's order within a parent, the order the CPU runner expands a level
//! in, so the search keeps the same states it does

use std::time::Instant;

use eyre::{Result, eyre};
use warpspec_lir::meta::PrunedFail;
use warpspec_trace::twopass::{Counted, Emitted};
use warpspec_trace::{Expand, Expansion, PrunedPlaces, States};

use crate::Model;
use crate::runtime::{Arg, Buffer, Gpu, Kernel};

/// The most states one expansion takes
pub const MAX_RUN: usize = 1 << 18;
/// The most bytes of successors and pruned records one expansion holds; a run that needs
/// more is expanded in parts
const KIDS_BYTES: u64 = 256 << 20;

/// msl/trace.metal's `TrArgs`
#[repr(C)]
#[derive(Clone, Copy)]
struct TrArgs {
    n: u64,
}

fn bytes_of<T: Copy>(v: &T) -> &[u8] {
    // SAFETY: T is plain data passed by value to a kernel
    unsafe { std::slice::from_raw_parts((v as *const T).cast(), size_of::<T>()) }
}

/// A lowered model's trace kernels, compiled
pub struct Tracer {
    gpu: Gpu,
    count: Kernel,
    emit: Kernel,
    eval: Kernel,
    words: usize,
    init: Vec<u64>,
    /// Init's pruned states' invariant codes, 0 for any other check they fail
    init_pruned: Vec<u32>,
    /// Where each of `init_pruned` falls among Init's kept states, when the model says
    init_pruned_at: Option<Vec<u32>>,
    cursor_words: usize,
    check_deadlock: bool,
    max_run: usize,
    /// MSL compile and pipeline creation
    pub compile_s: f64,
    /// GPU time over every expansion so far
    pub gpu_s: f64,
}

impl Tracer {
    /// Compiles `model` with the trace kernels
    pub fn new(model: &Model) -> Result<Self> {
        Self::with_run(model, MAX_RUN)
    }

    /// `new`, expanding at most `max_run` states at once
    pub fn with_run(model: &Model, max_run: usize) -> Result<Self> {
        let gpu = Gpu::new()?;
        let t = Instant::now();
        let lib = gpu.compile_cached(&model.trace_source(), model.pipeline_cache.as_ref())?;
        let count = gpu.kernel(&lib, "ws_tr_count")?;
        let emit = gpu.kernel(&lib, "ws_tr_emit")?;
        let eval = gpu.kernel(&lib, "ws_tr_eval")?;
        let codes = model.meta.pruned.codes();
        Ok(Self {
            gpu,
            count,
            emit,
            eval,
            words: model.meta.words,
            init: model.meta.init.clone(),
            init_pruned: codes.map_or_else(Vec::new, |c| {
                c.init
                    .iter()
                    .map(|&x| match c.parse(x) {
                        PrunedFail::Invariant(x) => x,
                        PrunedFail::Property | PrunedFail::Truncated => 0,
                    })
                    .collect()
            }),
            // with no codes there is no pruned state to place
            init_pruned_at: codes.map_or(Some(Vec::new()), |c| c.init_at.clone()),
            cursor_words: codes.map_or(1, |c| c.cursor_words.max(1)),
            check_deadlock: model.meta.check_deadlock,
            max_run: max_run.clamp(1, MAX_RUN),
            compile_s: t.elapsed().as_secs_f64(),
            gpu_s: 0.0,
        })
    }

    /// A buffer holding `words`
    fn upload(&self, words: &[u64], what: &str) -> Result<Buffer> {
        let b = self.gpu.buffer(words.len() * 8, what)?;
        // SAFETY: a new buffer no command uses yet, `words.len()` u64s long
        unsafe { b.slice_mut::<u64>(words.len()).copy_from_slice(words) };
        Ok(b)
    }
}

/// Runs `k` over `n` threads with `args` and waits for it; the GPU time it took
fn run(gpu: &Gpu, k: &Kernel, args: &[Arg], n: usize) -> Result<f64> {
    let mut b = gpu.batch()?;
    b.dispatch(k, args, n as u64, k.max_threads().min(256));
    Ok(b.finish()?.gpu_s)
}

/// `n` values of `T` copied out of `b`
///
/// # Safety
/// No queued command may write `b`, which holds at least `n` values
unsafe fn read<T: Copy>(b: &Buffer, n: usize) -> Vec<T> {
    // SAFETY: the caller's contract
    unsafe { b.slice::<T>(n) }.to_vec()
}

impl Expand for Tracer {
    type Error = eyre::Report;

    fn words(&self) -> usize {
        self.words
    }

    fn max_run(&self) -> usize {
        self.max_run
    }

    fn init(&mut self) -> Result<States> {
        let n = self.init.len() / self.words.max(1);
        let cur = self.upload(&self.init, "Init's states")?;
        let fp = self.gpu.buffer(n * 8, "fingerprints")?;
        let code = self.gpu.buffer(n * 4, "invariant codes")?;
        let args = TrArgs { n: n as u64 };
        if n > 0 {
            self.gpu_s += run(
                &self.gpu,
                &self.eval,
                &[
                    Arg::Buf(&cur),
                    Arg::Buf(&fp),
                    Arg::Buf(&code),
                    Arg::Bytes(bytes_of(&args)),
                ],
                n,
            )?;
        }
        // SAFETY: the dispatch finished
        let (fingerprints, codes) = unsafe { (read(&fp, n), read(&code, n)) };
        Ok(States {
            words: self.init.clone(),
            fingerprints,
            codes,
        })
    }

    fn init_pruned(&self) -> &[u32] {
        &self.init_pruned
    }

    fn init_pruned_places(&self) -> PrunedPlaces<'_> {
        self.init_pruned_at
            .as_deref()
            .map_or(PrunedPlaces::Unknown, PrunedPlaces::Known)
    }

    fn expand(&mut self, states: &[u64]) -> Result<Expansion> {
        let w = self.words.max(1);
        let n = states.len() / w;
        if n == 0 || n > self.max_run {
            return Err(eyre!("a trace expansion of {n} states"));
        }
        let cur = self.upload(states, "trace level")?;
        let kids = self.gpu.buffer(n * 4, "successor counts")?;
        let generated = self.gpu.buffer(n * 4, "generated counts")?;
        let over = self.gpu.buffer(n * 4, "overflowing slots")?;
        let site = self.gpu.buffer(n * 8, "overflow sites")?;
        let npruned = self.gpu.buffer(n * 4, "pruned counts")?;
        let args = TrArgs { n: n as u64 };
        self.gpu_s += run(
            &self.gpu,
            &self.count,
            &[
                Arg::Buf(&cur),
                Arg::Buf(&kids),
                Arg::Buf(&generated),
                Arg::Buf(&over),
                Arg::Buf(&site),
                Arg::Buf(&npruned),
                Arg::Bytes(bytes_of(&args)),
            ],
            n,
        )?;
        // SAFETY: the dispatch finished
        let counts = unsafe {
            (
                read(&kids, n),
                read(&generated, n),
                read(&over, n),
                read(&site, n),
                read(&npruned, n),
            )
        };
        // a saturated count stops here, before the emit pass's buffers are sized from it
        let counted = Counted::new(counts.0, counts.1, counts.2, counts.3, counts.4)?;
        let cw = self.cursor_words;
        // a successor's words, fingerprint, code and slot; a pruned record's code, slot and
        // cursor
        let o = counted.offsets((w as u64) * 8 + 16, (cw as u64) * 8 + 8, KIDS_BYTES);
        let mut e = Emitted::default();
        if o.total_kids + o.total_pruned > 0 {
            // a buffer of at least one element each, as the kernel binds them all
            let (k, p) = (o.total_kids.max(1), o.total_pruned.max(1));
            let starts = self.upload(&o.kids, "successor offsets")?;
            let pstarts = self.upload(&o.pruned, "pruned offsets")?;
            let words = self.gpu.buffer(k * w * 8, "successors")?;
            let fp = self.gpu.buffer(k * 8, "fingerprints")?;
            let code = self.gpu.buffer(k * 4, "invariant codes")?;
            let slot = self.gpu.buffer(k * 4, "slots")?;
            let pcode = self.gpu.buffer(p * 4, "pruned codes")?;
            let pslot = self.gpu.buffer(p * 4, "pruned slots")?;
            let pit = self.gpu.buffer(p * cw * 8, "pruned cursors")?;
            let args = TrArgs { n: o.done as u64 };
            self.gpu_s += run(
                &self.gpu,
                &self.emit,
                &[
                    Arg::Buf(&cur),
                    Arg::Buf(&starts),
                    Arg::Buf(&words),
                    Arg::Buf(&fp),
                    Arg::Buf(&code),
                    Arg::Buf(&slot),
                    Arg::Buf(&pstarts),
                    Arg::Buf(&pcode),
                    Arg::Buf(&pslot),
                    Arg::Buf(&pit),
                    Arg::Bytes(bytes_of(&args)),
                ],
                o.done,
            )?;
            let (k, p) = (o.total_kids, o.total_pruned);
            // SAFETY: the dispatch finished
            unsafe {
                e = Emitted {
                    kids: States {
                        words: read(&words, k * w),
                        fingerprints: read(&fp, k),
                        codes: read(&code, k),
                    },
                    slots: read(&slot, k),
                    pruned_codes: read(&pcode, p),
                    pruned_slots: read(&pslot, p),
                    pruned_its: read(&pit, p * cw),
                };
            }
        }
        Ok(counted.expansion(&o, self.check_deadlock, cw, e))
    }
}
