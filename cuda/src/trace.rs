//! Counterexample traces on the GPU: the successor function `warpspec_trace::reconstruct` and
//! `warpspec_trace::label` search with, run by the search module's trace kernels (cu/bfs.cuh's
//! `ws_tr_*`, or warpspec-ptx's of the same names), so a trace needs no rustc and no CPU
//! rerun. metal/src/trace.rs is the same over msl/trace.metal
//!
//! A run of states expands in two launches (`warpspec_trace::twopass`): ws_tr_count counts
//! each state's successors, failed pruned successors and first overflowing slot with its
//! overflow site, the host
//! turns the counts into offsets, and ws_tr_emit writes each state's successors at its offset
//! with their fingerprints, invariant codes and slots, and its failed pruned successors with
//! their codes, slots and cursors. The successors come back grouped by parent in the run's
//! order and in Next's order within a parent, the order the CPU runner expands a level in

use std::time::Instant;

use warpspec_lir::meta::PrunedFail;
use warpspec_trace::twopass::{Counted, Emitted};
use warpspec_trace::{Expand, Expansion, PrunedPlaces, States};

use crate::compile::Kernels;
use crate::driver::{Arg, Buffer, Device, Driver, Function, Image};
use crate::search::{R, SearchError};
use crate::{Model, Program};

/// The most states one expansion takes
pub const MAX_RUN: usize = 1 << 18;
/// The most bytes of successors and pruned records one expansion holds; a run that needs
/// more is expanded in parts
const KIDS_BYTES: u64 = 256 << 20;
/// Threads a block
const BLOCK: u32 = 256;

fn grid(n: usize) -> u32 {
    n.div_ceil(BLOCK as usize).clamp(1, u32::MAX as usize) as u32
}

/// A model's trace kernels loaded on a CUDA device
pub struct Tracer {
    dev: Device,
    count: Function,
    emit: Function,
    eval: Function,
    words: usize,
    init: Vec<u64>,
    /// Init's pruned states' invariant codes, 0 for any other check they fail
    init_pruned: Vec<u32>,
    /// Where each of `init_pruned` falls among Init's kept states, when the model says
    init_pruned_at: Option<Vec<u32>>,
    cursor_words: usize,
    check_deadlock: bool,
    max_run: usize,
    /// Loading the kernels
    pub setup_s: f64,
}

impl Tracer {
    /// Loads the trace kernels of `kernels`, which must be the search's ([`Program::Search`]),
    /// on CUDA device `device`
    pub fn open(kernels: &Kernels, device: usize) -> R<Self> {
        Self::with_run(kernels, device, MAX_RUN)
    }

    /// `open`, expanding at most `max_run` states at once
    pub fn with_run(kernels: &Kernels, device: usize, max_run: usize) -> R<Self> {
        if kernels.program() != Program::Search {
            return Err(SearchError::Load(
                "the trace needs the search's kernels, not the simulation's".into(),
            ));
        }
        let t = Instant::now();
        let model: &Model = kernels.model();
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
        let (count, emit, eval) = (f("ws_tr_count")?, f("ws_tr_emit")?, f("ws_tr_eval")?);
        let codes = model.meta.pruned.codes();
        Ok(Self {
            dev,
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
            setup_s: t.elapsed().as_secs_f64(),
        })
    }

    /// The GPU's name
    pub fn device(&self) -> &str {
        self.dev.name()
    }

    /// A buffer holding `words`, at least one word long
    fn upload(&self, words: &[u64]) -> R<Buffer> {
        let mut b = self.dev.alloc(words.len().max(1))?;
        if !words.is_empty() {
            b.upload(words)?;
        }
        Ok(b)
    }

    /// A buffer of `n` u32s, at least one word long
    fn u32s(&self, n: usize) -> R<Buffer> {
        Ok(self.dev.alloc(n.div_ceil(2).max(1))?)
    }

    /// Launches `f` over `n` threads with `args` and waits for it
    ///
    /// # Safety
    /// `args` must follow `f`'s parameters, every buffer as long as `n` threads index it
    unsafe fn run(&self, f: &Function, n: usize, args: &[Arg]) -> R<()> {
        // SAFETY: the caller's contract
        unsafe { self.dev.launch(f, grid(n), BLOCK, args) }?;
        Ok(self.dev.synchronize()?)
    }
}

/// The first `n` u32s of `b`, two to a word, low half first
fn read_u32s(b: &Buffer, n: usize) -> R<Vec<u32>> {
    let words = b.download_prefix(n.div_ceil(2))?;
    Ok(words
        .iter()
        .flat_map(|&w| [w as u32, (w >> 32) as u32])
        .take(n)
        .collect())
}

impl Expand for Tracer {
    type Error = SearchError;

    fn words(&self) -> usize {
        self.words
    }

    fn max_run(&self) -> usize {
        self.max_run
    }

    fn init_pruned(&self) -> &[u32] {
        &self.init_pruned
    }

    fn init_pruned_places(&self) -> PrunedPlaces<'_> {
        self.init_pruned_at
            .as_deref()
            .map_or(PrunedPlaces::Unknown, PrunedPlaces::Known)
    }

    fn init(&mut self) -> R<States> {
        let n = self.init.len() / self.words.max(1);
        let cur = self.upload(&self.init)?;
        let fp = self.dev.alloc(n.max(1))?;
        let code = self.u32s(n)?;
        if n > 0 {
            // SAFETY: ws_tr_eval(cur, n, fp, code), all 8 bytes; `cur` holds `n` states,
            // `fp` a word and `code` a u32 for each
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
        Ok(States {
            words: self.init.clone(),
            fingerprints: fp.download_prefix(n)?,
            codes: read_u32s(&code, n)?,
        })
    }

    fn expand(&mut self, states: &[u64]) -> R<Expansion> {
        let w = self.words.max(1);
        let n = states.len() / w;
        if n == 0 || n > self.max_run {
            return Err(SearchError::Stopped(format!(
                "a trace expansion of {n} states"
            )));
        }
        let cur = self.upload(states)?;
        let (kids, generated, over, npruned) =
            (self.u32s(n)?, self.u32s(n)?, self.u32s(n)?, self.u32s(n)?);
        let site = self.dev.alloc(n)?;
        // SAFETY: ws_tr_count(cur, n, kids, generated, over, over_site, npruned), all 8 bytes;
        // `cur` holds `n` states, `site` a u64 for each and the rest a u32 for each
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
        // a saturated count stops here, before the emit pass's buffers are sized from it
        let counted = Counted::new(
            read_u32s(&kids, n)?,
            read_u32s(&generated, n)?,
            read_u32s(&over, n)?,
            site.download_prefix(n)?,
            read_u32s(&npruned, n)?,
        )
        .map_err(|e| SearchError::Stopped(e.to_string()))?;
        let cw = self.cursor_words;
        // a successor's words, fingerprint, code and slot; a pruned record's code, slot and
        // cursor
        let o = counted.offsets((w as u64) * 8 + 16, (cw as u64) * 8 + 8, KIDS_BYTES);
        let mut e = Emitted::default();
        if o.total_kids + o.total_pruned > 0 {
            let (k, p) = (o.total_kids, o.total_pruned);
            let starts = self.upload(&o.kids)?;
            let pstarts = self.upload(&o.pruned)?;
            let words = self.dev.alloc((k * w).max(1))?;
            let fp = self.dev.alloc(k.max(1))?;
            let (code, slot) = (self.u32s(k)?, self.u32s(k)?);
            let (pcode, pslot) = (self.u32s(p)?, self.u32s(p)?);
            let pit = self.dev.alloc((p * cw).max(1))?;
            // SAFETY: ws_tr_emit(cur, n, first, out, fp, code, slot, pfirst, pcode, pslot,
            // pit), all 8 bytes; the offsets of the first `o.done` states index within the
            // `k` successors and `p` pruned records the counts total
            unsafe {
                self.run(
                    &self.emit,
                    o.done,
                    &[
                        Arg::Buf(&cur),
                        Arg::U64(o.done as u64),
                        Arg::Buf(&starts),
                        Arg::Buf(&words),
                        Arg::Buf(&fp),
                        Arg::Buf(&code),
                        Arg::Buf(&slot),
                        Arg::Buf(&pstarts),
                        Arg::Buf(&pcode),
                        Arg::Buf(&pslot),
                        Arg::Buf(&pit),
                    ],
                )
            }?;
            e = Emitted {
                kids: States {
                    words: words.download_prefix(k * w)?,
                    fingerprints: fp.download_prefix(k)?,
                    codes: read_u32s(&code, k)?,
                },
                slots: read_u32s(&slot, k)?,
                pruned_codes: read_u32s(&pcode, p)?,
                pruned_slots: read_u32s(&pslot, p)?,
                pruned_its: pit.download_prefix(p * cw)?,
            };
        }
        Ok(counted.expansion(&o, self.check_deadlock, cw, e))
    }
}
