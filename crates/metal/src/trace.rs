//! Counterexample traces on Apple silicon: thin Metal `TraceDevice` adapter delegating the
//! two-pass trace orchestration to `warpspec-gpu::trace::Tracer`.

use std::time::Instant;

use eyre::{Result, eyre};
use warpspec_gpu::SearchError;
use warpspec_gpu::trace::{OrderedRecords, TraceCounts, TraceDevice, Tracer as SharedTracer};
use warpspec_trace::twopass::{Emitted, Offsets, OrderedOffsets};
use warpspec_trace::{Build, Candidate, Expand, Expansion, Row, States};

pub use warpspec_gpu::trace::MAX_RUN;

use crate::Model;
use crate::runtime::{Arg, Buffer, Gpu, Kernel};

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

fn run(gpu: &Gpu, k: &Kernel, args: &[Arg], n: usize) -> Result<f64> {
    let mut b = gpu.batch()?;
    b.dispatch(k, args, n as u64, k.max_threads().min(crate::DEFAULT_GROUP));
    Ok(b.finish()?.gpu_s)
}

/// # Safety
/// No queued command may write `b`, which holds at least `n` values.
unsafe fn read<T: Copy>(b: &Buffer, n: usize) -> Vec<T> {
    // SAFETY: the caller's contract
    unsafe { b.slice::<T>(n) }.to_vec()
}

struct MetalTraceDev {
    gpu: Gpu,
    count: Kernel,
    emit: Kernel,
    ordered: Kernel,
    eval: Kernel,
    gpu_s: f64,
}

impl MetalTraceDev {
    fn upload(&self, words: &[u64], what: &str) -> Result<Buffer> {
        let b = self.gpu.buffer(words.len() * 8, what)?;
        // SAFETY: a new buffer no command uses yet, `words.len()` u64s long
        unsafe { b.slice_mut::<u64>(words.len()).copy_from_slice(words) };
        Ok(b)
    }
}

impl TraceDevice for MetalTraceDev {
    type Uploaded = Buffer;
    type Error = eyre::Report;

    fn stopped_error(msg: String) -> eyre::Report {
        eyre!("{msg}")
    }

    // `fingerprint` is one ulong, which ws_tr_eval reads back whole
    fn wide_keys(&self) -> bool {
        false
    }

    // Init's kept states come from the model's table and ws_tr_eval
    fn initial_stream(&mut self) -> Result<Option<Vec<Candidate>>> {
        Ok(None)
    }

    fn emit_ordered(
        &mut self,
        cur: &Buffer,
        o: &OrderedOffsets,
        w: usize,
        cw: usize,
    ) -> Result<Vec<Build>> {
        let (n, total) = (o.ends().len(), o.total());
        let room = total.max(1);
        let starts = self.upload(&o.starts(), "ordered record offsets")?;
        let slot = self.gpu.buffer(room * 4, "build slots")?;
        let copy = self.gpu.buffer(room * 4, "build copies")?;
        let outcome = self.gpu.buffer(room * 4, "build outcomes")?;
        let code = self.gpu.buffer(room * 4, "build codes")?;
        let site = self.gpu.buffer(room * 8, "build sites")?;
        let cursor = self.gpu.buffer(room * cw * 8, "build cursors")?;
        let words = self.gpu.buffer(room * w * 8, "build successors")?;
        let key = self.gpu.buffer(room * 8, "kept fingerprints")?;
        let inv = self.gpu.buffer(room * 4, "kept invariant codes")?;
        let args = TrArgs { n: n as u64 };
        self.gpu_s += run(
            &self.gpu,
            &self.ordered,
            &[
                Arg::Buf(cur),
                Arg::Buf(&starts),
                Arg::Buf(&slot),
                Arg::Buf(&copy),
                Arg::Buf(&outcome),
                Arg::Buf(&code),
                Arg::Buf(&site),
                Arg::Buf(&cursor),
                Arg::Buf(&words),
                Arg::Buf(&key),
                Arg::Buf(&inv),
                Arg::Bytes(bytes_of(&args)),
            ],
            n,
        )?;
        // SAFETY: the dispatch finished
        let records = unsafe {
            OrderedRecords {
                slot: read(&slot, total),
                copy: read(&copy, total),
                outcome: read(&outcome, total),
                code: read(&code, total),
                site: read(&site, total),
                cursor: read(&cursor, total * cw),
                words: read(&words, total * w),
                key: read(&key, total),
                inv: read(&inv, total),
            }
        };
        records.builds(w, cw).map_err(eyre::Report::new)
    }

    fn eval(&mut self, states: &[u64], n: usize) -> Result<(Vec<u64>, Vec<u32>)> {
        let cur = self.upload(states, "Init's states")?;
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
        Ok(unsafe { (read(&fp, n), read(&code, n)) })
    }

    fn count(&mut self, states: &[u64], n: usize) -> Result<(Buffer, TraceCounts)> {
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
            TraceCounts {
                kids: read(&kids, n),
                generated: read(&generated, n),
                over: read(&over, n),
                site: read(&site, n),
                npruned: read(&npruned, n),
            }
        };
        Ok((cur, counts))
    }

    fn emit(&mut self, cur: &Buffer, o: &Offsets, w: usize, cw: usize) -> Result<Emitted> {
        let (k, p) = (o.total_kids.max(1), o.total_pruned.max(1));
        let starts = self.upload(&o.kids, "successor offsets")?;
        let pstarts = self.upload(&o.pruned, "pruned offsets")?;
        let words = self.gpu.buffer(k * w * 8, "successors")?;
        let fp = self.gpu.buffer(k * 8, "fingerprints")?;
        let code = self.gpu.buffer(k * 4, "invariant codes")?;
        let slot = self.gpu.buffer(k * 4, "slots")?;
        let pcode = self.gpu.buffer(p * 4, "pruned codes")?;
        let pslot = self.gpu.buffer(p * 4, "pruned slots")?;
        let pafter = self.gpu.buffer(p * 4, "pruned kept-before counts")?;
        let pit = self.gpu.buffer(p * cw * 8, "pruned cursors")?;
        let args = TrArgs { n: o.done as u64 };
        self.gpu_s += run(
            &self.gpu,
            &self.emit,
            &[
                Arg::Buf(cur),
                Arg::Buf(&starts),
                Arg::Buf(&words),
                Arg::Buf(&fp),
                Arg::Buf(&code),
                Arg::Buf(&slot),
                Arg::Buf(&pstarts),
                Arg::Buf(&pcode),
                Arg::Buf(&pslot),
                Arg::Buf(&pafter),
                Arg::Buf(&pit),
                Arg::Bytes(bytes_of(&args)),
            ],
            o.done,
        )?;
        let (k, p) = (o.total_kids, o.total_pruned);
        // SAFETY: the dispatch finished
        Ok(unsafe {
            Emitted {
                kids: States {
                    words: read(&words, k * w),
                    fingerprints: read::<u64>(&fp, k).into_iter().map(u128::from).collect(),
                    codes: read(&code, k),
                },
                slots: read(&slot, k),
                pruned_codes: read(&pcode, p),
                pruned_slots: read(&pslot, p),
                pruned_after: read(&pafter, p),
                pruned_its: read(&pit, p * cw),
            }
        })
    }
}

/// A lowered model's trace kernels, compiled
pub struct Tracer {
    inner: SharedTracer<MetalTraceDev>,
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

    /// `new`, expanding at most `max_run` states at once. A failure keeps its typed source
    /// for downcasting: `runtime::CompileError` for MSL or a pipeline Metal refused,
    /// `runtime::AllocError` for a buffer it could not give, else a [`SearchError`]
    pub fn with_run(model: &Model, max_run: usize) -> Result<Self> {
        warpspec_gpu::checks_pruned(model.meta()).map_err(eyre::Report::new)?;
        let gpu = Gpu::new().map_err(|e| eyre::Report::new(SearchError::Device(e.to_string())))?;
        let t = Instant::now();
        let lib = gpu.compile_cached(&model.trace_source(), model.pipeline_cache())?;
        let dev = MetalTraceDev {
            count: gpu.kernel(&lib, "ws_tr_count")?,
            emit: gpu.kernel(&lib, "ws_tr_emit")?,
            ordered: gpu.kernel(&lib, "ws_tr_ordered")?,
            eval: gpu.kernel(&lib, "ws_tr_eval")?,
            gpu,
            gpu_s: 0.0,
        };
        Ok(Self {
            inner: SharedTracer::new(dev, model.meta(), max_run)?,
            compile_s: t.elapsed().as_secs_f64(),
            gpu_s: 0.0,
        })
    }

    /// `with_run`, with why it failed typed as the device boundary settles it: a model whose
    /// metadata cannot support a verdict, no device, kernels that would not load, a buffer
    /// that did not fit, or a tracer that refused the model's Init evidence
    pub fn open(model: &Model, max_run: usize) -> Result<Self, SearchError> {
        Self::with_run(model, max_run).map_err(crate::bfs::search_error)
    }
}

impl Tracer {
    /// `r` with the GPU time the walk has taken so far, its failure typed as the device
    /// boundary settles it
    fn timed<T>(&mut self, r: Result<T>) -> Result<T, SearchError> {
        self.gpu_s = self.inner.dev().gpu_s;
        r.map_err(crate::bfs::search_error)
    }
}

// typed as CUDA's tracer is, so a buffer the walk had no memory for stays a capacity failure
// and a record it could not decode stays that record's error
impl Expand for Tracer {
    type Error = SearchError;

    fn ordered_init(&mut self) -> Result<Option<Vec<Candidate>>, SearchError> {
        let r = self.inner.ordered_init();
        self.timed(r)
    }

    fn ordered_expand(&mut self, states: &[u64]) -> Result<Option<Vec<Row>>, SearchError> {
        let r = self.inner.ordered_expand(states);
        self.timed(r)
    }

    fn action_ids(&self) -> &[u32] {
        self.inner.action_ids()
    }

    fn check_deadlock(&self) -> bool {
        self.inner.check_deadlock()
    }

    fn recovery_counts(&self) -> Option<warpspec_trace::search::RecoveryCounts> {
        self.inner.recovery_counts()
    }

    fn words(&self) -> usize {
        self.inner.words()
    }

    fn max_run(&self) -> usize {
        self.inner.max_run()
    }

    fn init_pruned(&self) -> &[u32] {
        self.inner.init_pruned()
    }

    fn init_at(&self) -> &[u32] {
        self.inner.init_at()
    }

    fn init(&mut self) -> Result<States, SearchError> {
        let r = self.inner.init();
        self.timed(r)
    }

    fn expand(&mut self, states: &[u64]) -> Result<Expansion, SearchError> {
        let r = self.inner.expand(states);
        self.timed(r)
    }
}
