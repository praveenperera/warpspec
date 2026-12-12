//! CUDA safety expansion without a lossy 64-bit candidate table
//!
//! The count and emit kernels produce every successor. The host computes the
//! independent high word on the packed state before any key comparison.

use std::collections::HashMap;
use std::time::Instant;

use crate::driver::{Device, Driver, Image};
use crate::search::{Options, R, SearchError, Searched, finish};
use crate::trace::CudaTraceDev;
use crate::{Kernels, ModelMeta, Program, Stop};
use eyre::{Result, ensure};
use serde_json::json;
use warpspec_gpu::abi::{ERR_DEADLOCK, ERR_ENCODING, ERR_INVARIANT, ERR_TABLE_FULL};
use warpspec_gpu::trace::{KIDS_BYTES, MAX_RUN, TraceDevice};
use warpspec_gpu::{Totals, checks_pruned};
use warpspec_store::cset::Geo;
use warpspec_store::fp::{Fp128, FpKey};
use warpspec_store::spill::{
    self, Config, Counts, Engine, Expanded, Faults, KeyCache, Misses, Overflowed, SeedChecks, Shape,
};
use warpspec_trace::twopass::{Counted, NO_SLOT, SATURATED};

fn key(lo: u64, words: &[u64]) -> Fp128 {
    let mut h = 0x6a09_e667_f3bc_c909u64;
    for &word in words {
        let x = h ^ word;
        let x = (x ^ (x >> 33)).wrapping_mul(0xff51_afd7_ed55_8ccd);
        let x = (x ^ (x >> 33)).wrapping_mul(0xc4ce_b9fe_1a85_ec53);
        h = x ^ (x >> 33);
    }
    Fp128 { lo, hi: h.max(1) }
}

/// An expansion engine for packed states with full-width keys
pub struct Packed<K: FpKey> {
    dev: CudaTraceDev,
    width: usize,
    cursor: usize,
    chunk: usize,
    hot: KeyCache<K>,
    deadlock: bool,
    progress: Option<warpspec_gpu::Progress>,
}

/// The packed engine with two independent fingerprint words
pub type Wide = Packed<Fp128>;

impl<K: FpKey> Packed<K> {
    /// Loads broadcast PTX or cubin without compiling on this rank
    ///
    /// # Safety
    /// The image must implement the search kernel ABI for exactly this model
    /// and metadata, including state and cursor widths
    pub unsafe fn from_image(
        device: Device,
        image: Image,
        meta: &ModelMeta,
        opts: &Options,
    ) -> R<Self> {
        checks_pruned(meta)?;
        if !(1..=crate::search::MAX_SLOTS).contains(&opts.slots)
            || opts.frontier == 0
            || !matches!(K::WORDS, 1 | 2)
        {
            return Err(SearchError::Stopped(
                "invalid CUDA expansion capacity or key width".into(),
            ));
        }
        if meta.symmetry
            || meta.view
            || meta.runtime.is_some()
            || meta.words == 0
            || meta.words > 512
            || !meta.init.len().is_multiple_of(meta.words)
        {
            return Err(SearchError::Stopped("CUDA expansion requires packed safety states without SYMMETRY, VIEW or runtime operators".into()));
        }
        let hot = KeyCache::new(opts.compact.unwrap_or(1 << 16))
            .map_err(|e| SearchError::Stopped(e.to_string()))?;
        Ok(Self {
            dev: CudaTraceDev::load(device, image)?,
            width: meta.words,
            cursor: meta.pruned.codes().map_or(1, |c| c.cursor_words.max(1)),
            chunk: opts.frontier.min(opts.slots).min(MAX_RUN as u64) as usize,
            hot,
            deadlock: opts.deadlock,
            progress: opts.progress,
        })
    }

    /// Loads the same kernels on a framework-owned stream and allocator
    pub fn open(device: Device, kernels: &Kernels, opts: &Options) -> R<Self> {
        if kernels.program() != Program::Search {
            return Err(SearchError::Load("expected CUDA search kernels".into()));
        }
        let image = match (kernels.cubin(), kernels.ptx()) {
            (Some(bytes), _) => Image::cubin(bytes),
            (None, Some(text)) => Image::ptx(text),
            _ => return Err(SearchError::Load("missing CUDA image".into())),
        }
        .map_err(|e| SearchError::Load(e.to_string()))?;
        // SAFETY: Kernels owns both the compiled program and its model
        unsafe { Self::from_image(device, image, &kernels.model().meta, opts) }
    }

    fn append(&self, words: &[u64], fps: &[u64], out: &mut Misses<K>) {
        for (state, &lo) in words.chunks_exact(self.width).zip(fps) {
            let fp = if K::WORDS == 1 {
                K::get(&[lo])
            } else {
                K::get(&[lo, key(lo, state).hi])
            };
            if !self.hot.has(fp) {
                out.words.extend_from_slice(state);
                out.fps.push(fp);
            }
        }
    }
}

impl<K: FpKey> Engine<K> for Packed<K> {
    fn chunk(&self) -> usize {
        self.chunk
    }
    fn geo(&self) -> Geo {
        self.hot.geometry
    }
    fn progress(&self, depth: u64, generated: u64, distinct: u64, queue: u64) {
        if let Some(f) = self.progress {
            f(depth, generated, distinct, queue);
        }
    }
    fn end_level(&mut self) -> Result<()> {
        Ok(())
    }
    fn insert(&mut self, _: &[u64], fps: &[K]) -> Result<u64> {
        self.hot.insert(fps)
    }
    fn flush_hot(&mut self, piece: u64, f: &mut dyn FnMut(Vec<K>) -> Result<()>) -> Result<()> {
        self.hot.flush(piece, f)
    }
    fn checks_new(&self) -> bool {
        true
    }
    fn check_new(&mut self, words: &[u64]) -> Result<Faults> {
        ensure!(words.len().is_multiple_of(self.width), "partial CUDA state");
        let mut faults = Faults::default();
        for part in words.chunks(self.chunk * self.width) {
            let (_, codes) = self.dev.eval(part, part.len() / self.width)?;
            for inv in codes.into_iter().filter(|&c| c != 0) {
                faults.add(Faults {
                    err: ERR_INVARIANT,
                    inv,
                });
            }
        }
        Ok(faults)
    }
    fn expand(&mut self, words: &[u64], seed: bool, out: &mut Misses<K>) -> Result<Expanded> {
        let (w, cw) = (self.width, self.cursor);
        ensure!(
            words.len().is_multiple_of(w) && words.len() / w <= self.chunk,
            "invalid CUDA expansion span"
        );
        let mut c = Counts::default();
        if seed {
            let n = words.len() / w;
            let (fps, _) = self.dev.eval(words, n)?;
            self.append(words, &fps, out);
            c.gen_in = n as u64;
            return Ok(Expanded::Done(c));
        }
        if !words.is_empty() {
            let (buf, counts) = self.dev.count(words, words.len() / w)?;
            let counted = Counted::new(
                counts.kids,
                counts.generated.clone(),
                counts.over.clone(),
                counts.site,
                counts.npruned,
            )?;
            let offsets = counted.offsets(w as u64 * 8 + 16, cw as u64 * 8 + 12, KIDS_BYTES);
            let done = offsets.done;
            // retry a shorter input before materializing more than one output buffer
            if done < words.len() / w {
                return Ok(Expanded::Overflow(Overflowed::default()));
            }
            for &n in &counts.generated[..done] {
                ensure!(n != SATURATED, "CUDA generated count saturated");
                c.gen_all += u64::from(n);
                if n == 0 && self.deadlock {
                    c.expand.err |= ERR_DEADLOCK;
                }
            }
            if counts.over[..done].iter().any(|&slot| slot != NO_SLOT) {
                c.expand.err |= ERR_ENCODING;
            }
            if offsets.total_kids + offsets.total_pruned != 0 {
                let emitted = self.dev.emit(&buf, &offsets, w, cw)?;
                c.gen_in += offsets.total_kids as u64;
                self.append(&emitted.kids.words, &emitted.kids.fingerprints, out);
                for inv in emitted.pruned_codes {
                    c.expand.add(Faults {
                        err: ERR_INVARIANT,
                        inv,
                    });
                }
            }
        }
        Ok(Expanded::Done(c))
    }
}

/// Evaluates Init's packed states `width` words each, at most `batch` at a time so no upload
/// outgrows the frontier the run was given, and returns their fingerprints and invariant codes
/// in Init's order, which decides the failure TLC reports
fn eval_init(
    init: &[u64],
    width: usize,
    batch: usize,
    mut eval: impl FnMut(&[u64], usize) -> R<(Vec<u64>, Vec<u32>)>,
) -> R<(Vec<u64>, Vec<u32>)> {
    let n = init.len() / width.max(1);
    let (mut fps, mut codes) = (Vec::with_capacity(n), Vec::with_capacity(n));
    for part in init.chunks(batch.max(1) * width.max(1)) {
        let states = part.len() / width;
        let (f, c) = eval(part, states)?;
        if f.len() != states || c.len() != states {
            return Err(SearchError::Stopped(
                "CUDA Init evaluation returned a partial batch".into(),
            ));
        }
        fps.extend(f);
        codes.extend(c);
    }
    Ok((fps, codes))
}

#[derive(Debug)]
struct LevelStop(Stop);

impl std::fmt::Display for LevelStop {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("CUDA level stopped")
    }
}

impl std::error::Error for LevelStop {}

/// Runs a wide CUDA safety check, spilling full keys to the required `opts.spill` directory
pub fn run(kernels: &Kernels, opts: &Options) -> R<Searched> {
    let dev = Driver::load()
        .and_then(|d| d.device(opts.device))
        .map_err(|e| SearchError::Device(e.to_string()))?;
    run_on(kernels, opts, dev)
}

/// Searches on the supplied device with an optional framework stream and required `opts.spill`
pub fn run_on(kernels: &Kernels, opts: &Options, dev: Device) -> R<Searched> {
    let start = Instant::now();
    let name = dev.name().to_owned();
    let meta = &kernels.model().meta;
    let spill = opts.spill.as_ref().ok_or_else(|| {
        SearchError::Stopped("wide CUDA search requires a spill directory and memory budget".into())
    })?;
    let cfg = Config {
        dir: spill.dir.clone(),
        ram: spill.ram,
    };
    let mut eng = Wide::open(dev, kernels, opts)?;
    let setup = start.elapsed().as_secs_f64();
    let start = Instant::now();
    let chunk = eng.chunk;
    let extra = |spill| json!({"fingerprint_bits":128,"spill":spill,"frontier":chunk});
    let (fps, codes) = eval_init(&meta.init, meta.words, chunk, |states, n| {
        eng.dev.eval(states, n)
    })?;
    // assign dense ids to full keys for the existing Init order and cutoff calculation
    let mut ids = HashMap::new();
    let init: Vec<_> = meta
        .init
        .chunks_exact(meta.words)
        .zip(fps)
        .map(|(state, lo)| {
            let id = ids.len() as u64;
            *ids.entry(key(lo, state)).or_insert(id)
        })
        .collect();
    if let Some(f) = meta.first_init_failure(&codes, Some(&init)) {
        return Ok(finish(
            Totals::default(),
            Some(f.stop),
            name,
            setup,
            start,
            vec![],
            extra(json!(null)),
        ));
    }
    let check = |err, inv| {
        if err != 0 {
            return Err(LevelStop(Stop::new(err, inv)).into());
        }
        Ok(())
    };
    let shape = Shape {
        w: meta.words,
        init: &meta.init,
        init_generated: meta.init_generated,
        check: &check,
        table_full: ERR_TABLE_FULL,
        init_faults: Faults::default(),
        orbits: false,
        seed_checks: SeedChecks::Checked,
    };
    match spill::search(&mut eng, &shape, &cfg, opts.threads, opts.levels, None) {
        Ok((t, report, _)) => {
            let totals = Totals {
                init: t.init,
                gen_all: t.gen_all,
                gen_in: t.gen_in,
                distinct: t.distinct,
                depth: t.depth,
                widest: t.widest,
            };
            Ok(finish(
                totals,
                None,
                name,
                setup,
                start,
                vec![],
                extra(report),
            ))
        }
        Err(e) => match e.downcast::<LevelStop>() {
            Ok(LevelStop(stop)) => Ok(finish(
                Totals::default(),
                Some(stop),
                name,
                setup,
                start,
                vec![],
                extra(json!(null)),
            )),
            Err(e) => Err(e
                .downcast::<SearchError>()
                .unwrap_or_else(|e| SearchError::Stopped(format!("{e:#}")))),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use warpspec_lir::meta::Pruned;

    #[test]
    fn init_is_evaluated_in_bounded_batches_in_init_order() {
        // two-word states; state i fails invariant `bad[i]` (0 for none)
        let bad = [0, 0, 2, 0, 1];
        let init: Vec<u64> = (0..bad.len() as u64).flat_map(|i| [i, 100 + i]).collect();
        let mut batches = Vec::new();
        let (fps, codes) = eval_init(&init, 2, 2, |states, n| {
            assert_eq!(states.len(), n * 2);
            batches.push(n);
            let ids: Vec<u64> = states.as_chunks::<2>().0.iter().map(|s| s[0]).collect();
            Ok((
                ids.iter().map(|&i| 10 + i).collect(),
                ids.iter().map(|&i| bad[i as usize]).collect(),
            ))
        })
        .unwrap();
        assert_eq!(batches, [2, 2, 1]);
        assert_eq!(fps, [10, 11, 12, 13, 14]);
        assert_eq!(codes, bad);
        // the third initial state fails invariant 2 before the fifth fails invariant 1
        let meta = ModelMeta {
            name: "m".into(),
            words: 2,
            init,
            init_generated: bad.len() as u64,
            check_deadlock: true,
            invariant_names: vec!["A".into(), "B".into()],
            inv_eval_error: 1 << 30,
            inv_overflow: 1 << 29,
            liveness: None,
            runtime: None,
            pruned: Pruned::None,
            init_at: Vec::new(),
            symmetry: false,
            view: false,
            view_init_error: false,
            inv_one_code: false,
            dense_key_bits: 0,
            int_bits: 64,
        };
        let stop = meta.first_init_failure(&codes, Some(&fps)).unwrap();
        assert_eq!((stop.at, stop.stop.inv), (2, 2));
    }

    #[test]
    fn a_short_init_batch_is_refused() {
        let err = eval_init(&[1, 2, 3], 1, 2, |_, n| Ok((vec![0; n], vec![0; n - 1]))).unwrap_err();
        assert!(err.to_string().contains("partial batch"), "{err}");
    }
}
