//! Counterexample traces on NVIDIA GPUs: thin CUDA `TraceDevice` adapter delegating the
//! two-pass trace orchestration to `warpspec-gpu::trace::Tracer`.

use std::time::Instant;

use warpspec_gpu::trace::{OrderedRecords, TraceCounts, TraceDevice, Tracer as SharedTracer};
use warpspec_trace::twopass::{Emitted, Offsets, OrderedOffsets};
use warpspec_trace::{Build, Candidate, Expand, Expansion, Row, States};

pub use warpspec_gpu::trace::MAX_RUN;

use crate::compile::Kernels;
use crate::driver::{Arg, Buffer, Device, Driver, Function, Image};
use crate::search::{R, SearchError, drv_err};
use crate::{Model, Program};

/// Threads a block
const BLOCK: u32 = 256;

fn grid(n: usize) -> u32 {
    n.div_ceil(BLOCK as usize).clamp(1, u32::MAX as usize) as u32
}

struct CudaTraceDev {
    dev: Device,
    count: Function,
    emit: Function,
    ordered: Function,
    eval: Function,
}

impl CudaTraceDev {
    fn upload(&self, words: &[u64]) -> R<Buffer> {
        let mut b = self.dev.alloc(words.len().max(1)).map_err(drv_err)?;
        if !words.is_empty() {
            b.upload(words).map_err(drv_err)?;
        }
        Ok(b)
    }

    fn u32s(&self, n: usize) -> R<Buffer> {
        self.dev.alloc(n.div_ceil(2).max(1)).map_err(drv_err)
    }

    /// # Safety
    /// `args` must match `f`'s parameters, with every buffer sized for `n` threads.
    unsafe fn run(&self, f: &Function, n: usize, args: &[Arg]) -> R<()> {
        // SAFETY: the caller's contract
        unsafe { self.dev.launch(f, grid(n), BLOCK, args) }.map_err(drv_err)?;
        self.dev.synchronize().map_err(drv_err)
    }
}

fn read_u32s(b: &Buffer, n: usize) -> R<Vec<u32>> {
    let words = b.download_prefix(n.div_ceil(2)).map_err(drv_err)?;
    Ok(words
        .iter()
        .flat_map(|&w| [w as u32, (w >> 32) as u32])
        .take(n)
        .collect())
}

impl TraceDevice for CudaTraceDev {
    type Uploaded = Buffer;
    type Error = SearchError;

    fn stopped_error(msg: String) -> SearchError {
        SearchError::Stopped(msg)
    }

    // `fingerprint` is one u64 word, which ws_tr_eval reads back whole
    fn wide_keys(&self) -> bool {
        false
    }

    // Init's kept states come from the model's table and ws_tr_eval
    fn initial_stream(&mut self) -> R<Option<Vec<Candidate>>> {
        Ok(None)
    }

    fn emit_ordered(
        &mut self,
        cur: &Buffer,
        o: &OrderedOffsets,
        w: usize,
        cw: usize,
    ) -> R<Vec<Build>> {
        let (n, total) = (o.ends().len(), o.total());
        let starts = self.upload(&o.starts())?;
        let (slot, copy, outcome, code) = (
            self.u32s(total)?,
            self.u32s(total)?,
            self.u32s(total)?,
            self.u32s(total)?,
        );
        let site = self.dev.alloc(total.max(1)).map_err(drv_err)?;
        let cursor = self.dev.alloc((total * cw).max(1)).map_err(drv_err)?;
        let words = self.dev.alloc((total * w).max(1)).map_err(drv_err)?;
        let key = self.dev.alloc(total.max(1)).map_err(drv_err)?;
        let inv = self.u32s(total)?;
        // SAFETY: ws_tr_ordered(cur, n, first, slot, copy, outcome, code, site, cursor, words,
        // key, inv), each record buffer sized for the `total` records the counts lay out
        unsafe {
            self.run(
                &self.ordered,
                n,
                &[
                    Arg::Buf(cur),
                    Arg::U64(n as u64),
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
                ],
            )
        }?;
        let records = OrderedRecords {
            slot: read_u32s(&slot, total)?,
            copy: read_u32s(&copy, total)?,
            outcome: read_u32s(&outcome, total)?,
            code: read_u32s(&code, total)?,
            site: site.download_prefix(total).map_err(drv_err)?,
            cursor: cursor.download_prefix(total * cw).map_err(drv_err)?,
            words: words.download_prefix(total * w).map_err(drv_err)?,
            key: key.download_prefix(total).map_err(drv_err)?,
            inv: read_u32s(&inv, total)?,
        };
        records
            .builds(w, cw)
            .map_err(|e| SearchError::Stopped(e.to_string()))
    }

    fn eval(&mut self, states: &[u64], n: usize) -> R<(Vec<u64>, Vec<u32>)> {
        let cur = self.upload(states)?;
        let fp = self.dev.alloc(n.max(1)).map_err(drv_err)?;
        let code = self.u32s(n)?;
        if n > 0 {
            // SAFETY: ws_tr_eval(cur, n, fp, code)
            unsafe {
                self.run(
                    &self.eval,
                    n,
                    &[
                        Arg::Buf(&cur),
                        Arg::U64(n as u64),
                        Arg::Buf(&fp),
                        Arg::Buf(&code),
                    ],
                )
            }?;
        }
        Ok((
            fp.download_prefix(n).map_err(drv_err)?,
            read_u32s(&code, n)?,
        ))
    }

    fn count(&mut self, states: &[u64], n: usize) -> R<(Buffer, TraceCounts)> {
        let cur = self.upload(states)?;
        let (kids, generated, over, npruned) =
            (self.u32s(n)?, self.u32s(n)?, self.u32s(n)?, self.u32s(n)?);
        let site = self.dev.alloc(n).map_err(drv_err)?;
        // SAFETY: ws_tr_count(cur, n, kids, generated, over, over_site, npruned)
        unsafe {
            self.run(
                &self.count,
                n,
                &[
                    Arg::Buf(&cur),
                    Arg::U64(n as u64),
                    Arg::Buf(&kids),
                    Arg::Buf(&generated),
                    Arg::Buf(&over),
                    Arg::Buf(&site),
                    Arg::Buf(&npruned),
                ],
            )
        }?;
        let counts = TraceCounts {
            kids: read_u32s(&kids, n)?,
            generated: read_u32s(&generated, n)?,
            over: read_u32s(&over, n)?,
            site: site.download_prefix(n).map_err(drv_err)?,
            npruned: read_u32s(&npruned, n)?,
        };
        Ok((cur, counts))
    }

    fn emit(&mut self, cur: &Buffer, o: &Offsets, w: usize, cw: usize) -> R<Emitted> {
        let (k, p) = (o.total_kids, o.total_pruned);
        let starts = self.upload(&o.kids)?;
        let pstarts = self.upload(&o.pruned)?;
        let words = self.dev.alloc((k * w).max(1)).map_err(drv_err)?;
        let fp = self.dev.alloc(k.max(1)).map_err(drv_err)?;
        let (code, slot) = (self.u32s(k)?, self.u32s(k)?);
        let (pcode, pslot, pafter) = (self.u32s(p)?, self.u32s(p)?, self.u32s(p)?);
        let pit = self.dev.alloc((p * cw).max(1)).map_err(drv_err)?;
        // SAFETY: ws_tr_emit(cur, n, first, out, fp, code, slot, pfirst, pcode, pslot, pafter, pit)
        unsafe {
            self.run(
                &self.emit,
                o.done,
                &[
                    Arg::Buf(cur),
                    Arg::U64(o.done as u64),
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
                ],
            )
        }?;
        let fps: Vec<u64> = fp.download_prefix(k).map_err(drv_err)?;
        Ok(Emitted {
            kids: States {
                words: words.download_prefix(k * w).map_err(drv_err)?,
                fingerprints: fps.into_iter().map(u128::from).collect(),
                codes: read_u32s(&code, k)?,
            },
            slots: read_u32s(&slot, k)?,
            pruned_codes: read_u32s(&pcode, p)?,
            pruned_slots: read_u32s(&pslot, p)?,
            pruned_after: read_u32s(&pafter, p)?,
            pruned_its: pit.download_prefix(p * cw).map_err(drv_err)?,
        })
    }
}

/// A model's trace kernels loaded on a CUDA device.
pub struct Tracer {
    inner: SharedTracer<CudaTraceDev>,
    /// Loading the kernels
    pub setup_s: f64,
}

impl Tracer {
    /// Loads the trace kernels of `kernels`, which must be the search's ([`Program::Search`]),
    /// on CUDA device `device`.
    pub fn open(kernels: &Kernels, device: usize) -> R<Self> {
        Self::with_run(kernels, device, MAX_RUN)
    }

    /// `open`, expanding at most `max_run` states at once.
    pub fn with_run(kernels: &Kernels, device: usize, max_run: usize) -> R<Self> {
        if kernels.program() != Program::Search {
            return Err(SearchError::Load(
                "the trace needs the search's kernels, not the simulation's".into(),
            ));
        }
        let t = Instant::now();
        let model: &Model = kernels.model();
        warpspec_gpu::checks_pruned(model.meta())?;
        let drv = Driver::load().map_err(|e| SearchError::Device(e.to_string()))?;
        let dev = drv
            .device(device)
            .map_err(|e| SearchError::Device(e.to_string()))?;
        let image = match (kernels.cubin(), kernels.ptx()) {
            (Some(c), _) => Image::cubin(c),
            (None, Some(p)) => Image::ptx(p),
            (None, None) => return Err(SearchError::Load("no kernels to load".into())),
        }
        .map_err(|e| SearchError::Load(e.to_string()))?;
        let module = dev
            .load_module(image)
            .map_err(|e| SearchError::Load(e.to_string()))?;
        let f = |name: &str| {
            module
                .function(name)
                .map_err(|e| SearchError::Load(e.to_string()))
        };
        let dev = CudaTraceDev {
            dev,
            count: f("ws_tr_count")?,
            emit: f("ws_tr_emit")?,
            ordered: f("ws_tr_ordered")?,
            eval: f("ws_tr_eval")?,
        };
        Ok(Self {
            inner: SharedTracer::new(dev, model.meta(), max_run)?,
            setup_s: t.elapsed().as_secs_f64(),
        })
    }

    /// The GPU's name.
    pub fn device(&self) -> &str {
        self.inner.dev().dev.name()
    }
}

impl Expand for Tracer {
    type Error = SearchError;
    fn ordered_init(&mut self) -> R<Option<Vec<Candidate>>> {
        self.inner.ordered_init()
    }
    fn ordered_expand(&mut self, states: &[u64]) -> R<Option<Vec<Row>>> {
        self.inner.ordered_expand(states)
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

    fn init(&mut self) -> R<States> {
        self.inner.init()
    }

    fn expand(&mut self, states: &[u64]) -> R<Expansion> {
        self.inner.expand(states)
    }
}
