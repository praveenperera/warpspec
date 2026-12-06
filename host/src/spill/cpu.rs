//! The CPU engine: the compact search's level table and compact set in host memory, standing in
//! for the device ones, so `gen-cpu-bfs --spill` runs the level loop `gen-gpu-bfs --spill` runs

use std::marker::PhantomData;
use std::sync::atomic::Ordering;
use std::time::Instant;

use color_eyre::eyre::Result;
use serde_json::{Value, json};

use super::{Config, Counts, Engine, Expanded, Faults, Handed, MIN_PIECE, Misses, Overflowed, Store, decode, par_sort, search};
use crate::checkpoint::{CheckpointArgs, Mode, Session};
use crate::cset;
use crate::generated::{Auto, CSet, FpTable, GenSink, LevelSink, Spec, par_over, peak_rss, summary};
use crate::{ERR_DEADLOCK, ERR_ENCODING, ERR_INVARIANT, ERR_TABLE_FULL, MAX_PROBE};

/// Probes after which a level-table insert overflows the span; linear probing at half load
/// averages under three
const PROBES: u32 = 64;

pub(crate) struct Cpu<P: Spec> {
    level: FpTable,
    hot: CSet,
    threads: usize,
    inline: bool,
    chunk: usize,
    /// Whether the level table doubles when one state's successors overflow it, as a search
    /// with an auto-sized table does, rather than stopping the run as `--slots` sets it
    grow: bool,
    _p: PhantomData<P>,
}

/// The filter's worker state: misses, packed, with their fingerprints
#[derive(Default)]
struct Fresh {
    words: Vec<u64>,
    fps: Vec<u64>,
}

impl<P: Spec> Engine for Cpu<P> {
    fn chunk(&self) -> usize {
        self.chunk
    }

    fn geo(&self) -> cset::Geo {
        self.hot.g
    }

    fn begin_level(&mut self, depth: u64) {
        crate::rt::set_level(depth);
    }

    fn progress(&self, depth: u64, generated: u64, distinct: u64, queue: u64) {
        crate::progress::level(depth, generated, distinct, queue);
    }

    fn expand(&mut self, words: &[u64], seed: bool, out: &mut Misses) -> Result<Expanded> {
        let states = [words.chunks_exact(P::W).map(P::load).collect::<Vec<P::St>>()];
        // a span of one state has nowhere smaller to go, so it may probe the whole table
        let probes = if states[0].len() == 1 { MAX_PROBE } else { PROBES };
        let (level, inline) = (&self.level, self.inline);
        let sinks = if seed {
            let mut s = LevelSink::<P>::bounded(level, probes);
            for st in &states[0] {
                s.emit(st);
            }
            vec![s]
        } else {
            par_over(
                &states,
                self.threads,
                || LevelSink::<P>::bounded(level, probes),
                |sink, s| {
                    if P::successors(s, inline, sink) == 0 && P::meta().check_deadlock {
                        sink.deadlock();
                    }
                },
            )
        };

        let mut c = Counts::default();
        let mut full = false;
        let mut cands = Vec::with_capacity(sinks.len());
        for s in sinks {
            full |= s.err & ERR_TABLE_FULL != 0;
            c.gen_all += s.gen_all;
            c.gen_in += s.gen_in;
            // a successor CONSTRAINT pruned failed an invariant TLC still checks on it
            c.expand.add(Faults { err: s.err, inv: s.inv });
            c.late.add(s.late);
            cands.extend(s.cand.0);
        }

        let hot = &self.hot;
        if full {
            // every key in the level table came from this chunk, so clearing their slots
            // empties it. The successors it kept that the hot tier lacks go out as misses,
            // which the tier keeps only when this state runs no more, so their invariants are
            // checked once the runs show which are new and a failed one still outranks the
            // full table
            for &(ref s, fp, slot) in cands.iter().flatten() {
                level.0[slot].store(0, Ordering::Relaxed);
                if !hot.has(fp) {
                    out.words.extend_from_slice(s.as_ref());
                    out.fps.push(fp);
                }
            }

            // a pruned successor is never a miss, so the invariant it failed rides along here,
            // and the first failure past the full table after every kept successor's
            let spec = ERR_DEADLOCK | ERR_ENCODING | ERR_INVARIANT;
            return Ok(Expanded::Overflow(Overflowed { before: Faults { err: c.expand.err & spec, inv: c.expand.inv }, after: Faults { err: c.late.err & spec, inv: c.late.inv } }));
        }

        // the misses' invariants are checked once the runs show which are new, in `check_new`
        let fresh = par_over(&cands, self.threads, Fresh::default, |f, &(s, fp, slot)| {
            level.0[slot].store(0, Ordering::Relaxed);
            if !hot.has(fp) {
                f.words.extend_from_slice(s.as_ref());
                f.fps.push(fp);
            }
        });
        for f in fresh {
            out.words.extend(f.words);
            out.fps.extend(f.fps);
        }

        Ok(Expanded::Done(c))
    }

    fn check_new(&mut self, words: &[u64]) -> Result<Faults> {
        let faults = par_over(&[words.chunks_exact(P::W).collect::<Vec<_>>()], self.threads, Faults::default, |f, w| {
            let code = P::invariants_hold(&P::load(w));
            if code != 0 {
                f.add(Faults { err: ERR_INVARIANT, inv: code });
            }
        });
        Ok(faults.into_iter().fold(Faults::default(), |mut a, f| {
            a.add(f);
            a
        }))
    }

    fn checks_new(&self) -> bool {
        true
    }

    fn grow_level(&mut self) -> Result<bool> {
        // slot_of's multiply-shift takes 32 bits
        let slots = self.level.0.len() as u64 * 2;
        if !self.grow || slots > 1 << 32 {
            return Ok(false);
        }

        eprintln!("one state's successors overflow the level table; growing it to {slots} slots");
        // the overflow left the table empty
        self.level = FpTable::new(slots);
        Ok(true)
    }

    fn end_level(&mut self) -> Result<()> {
        // `expand` leaves the level table empty
        Ok(())
    }

    fn insert(&mut self, _words: &[u64], fps: &[u64]) -> Result<u64> {
        let hot = &self.hot;
        Ok(par_over(&[fps], self.threads, || 0u64, |lost, &fp| *lost += u64::from(!hot.add(fp))).into_iter().sum())
    }

    fn flush_hot(&mut self, piece: u64, f: &mut dyn FnMut(Vec<u64>) -> Result<()>) -> Result<()> {
        let g = self.hot.g;
        let step = (piece / g.per as u64).max(1);
        let hot = &self.hot;
        let mut j = 0;
        while j < g.nb {
            let n = step.min(g.nb - j);
            f(decode(&g, j, n, |b| std::array::from_fn(|k| hot.word(b, k).load(Ordering::Relaxed)), self.threads))?;
            j += n;
        }

        let words: &[_] = &self.hot.w;
        par_over(&[words], self.threads, || (), |_, a| a.store(0, Ordering::Relaxed));
        Ok(())
    }
}

/// The largest power of two at most `n`, and at least `lo`
fn floor_pow2(n: u64, lo: u64) -> u64 {
    let n = n.max(lo).max(1);
    1 << (63 - n.leading_zeros())
}

/// Carries on with the compact set and the spill tier a plain CPU search (`gen-cpu-bfs`
/// without `--slots`) whose table can grow no further within `a.ram`: the table's keys become
/// sorted runs a piece at a time, then the table is freed for a level table of `a.ram / 16`
/// bytes (2^20..=2^26 slots) and a hot tier of `a.ram / 4` bytes, and runs and frontier chunks may take
/// `a.ram / 4` before they go to files under `a.dir`. The table and the frontier filled the
/// budget, so while the keys move the runs in memory come on top of it `start` is when the search began, and
/// `extra` its summary's extra fields so far
pub(crate) fn resume<P: Spec>(inline: bool, threads: usize, table: FpTable, r: Handed<P>, a: &Auto, start: Instant, mut extra: Value) -> Result<Value> {
    let cfg = Config { dir: a.dir.clone(), ram: a.ram / 4 };
    let mut store = Store::new(&cfg, threads)?;
    // each slot holds its key at most once, so the pieces need no dedup, and runs that share
    // no key never drop one merging
    let piece = (cfg.ram / 4 / 8).max(MIN_PIECE) as usize;
    let t_runs = Instant::now();
    for slots in table.0.chunks(piece) {
        let mut keys: Vec<u64> = par_over(&[slots], threads, Vec::new, |v, s| {
            let k = s.load(Ordering::Relaxed);
            if k != 0 {
                v.push(k);
            }
        })
        .concat();
        par_sort(&mut keys, |&k| k, threads);
        store.add_run(keys)?;
    }

    drop(table);
    let runs_s = t_runs.elapsed().as_secs_f64();
    // 8 bytes a slot
    let slots = floor_pow2(a.ram / 16 / 8, 1 << 20).min(1 << 26);
    let nb = floor_pow2(a.ram / 4 / cset::WORDS as u64 / 8, cset::MIN_NB).min(1 << 32);
    let mut eng = Cpu::<P> { level: FpTable::new(slots), hot: CSet::new(nb)?, threads, inline, chunk: (slots / 8) as usize, grow: true, _p: PhantomData };
    let (tot, spill) = super::resume::<P, _>(&mut eng, store, cfg.ram, threads, r)?;
    let secs = start.elapsed().as_secs_f64();
    let g = eng.hot.g;
    extra["level_slots"] = json!(slots);
    extra["auto"]["table_to_runs_s"] = json!(runs_s);
    extra["compact"] = json!({"buckets": g.nb, "entry_bits": g.wbits, "per_bucket": g.per, "bytes": g.bytes()});
    extra["spill"] = spill;
    extra["peak_rss"] = json!(peak_rss());
    Ok(summary::<P>("cpu", &tot, secs, extra))
}

/// The sizes of the spill tier's tables
#[derive(Clone, Copy, Debug)]
pub(crate) struct Tables {
    /// The level table's slots, a frontier chunk holding an eighth as many states
    pub slots: u64,
    /// The hot tier's buckets (`--compact <nb>`)
    pub buckets: u64,
}

/// `gen-cpu-bfs --compact <nb> --spill`, its tables sized by `tables`
pub(crate) fn run<P: Spec>(inline: bool, threads: usize, tables: Tables, cfg: &Config, ck: &CheckpointArgs, deadlock: bool, gate: crate::init_order::Gate) -> Result<Value> {
    let Tables { slots, buckets: nb } = tables;
    let mut ck = Session::open::<P>(ck, Mode::Spill, deadlock)?;
    let t_alloc = Instant::now();
    let mut eng = Cpu::<P> { level: FpTable::new(slots), hot: CSet::new(nb)?, threads, inline, chunk: (slots / 8).max(1) as usize, grow: false, _p: PhantomData };
    let alloc_s = t_alloc.elapsed().as_secs_f64();
    let start = Instant::now();
    let (tot, spill, paused) = search::<P, _>(&mut eng, cfg, threads, false, ck.as_mut(), deadlock, gate)?;
    let secs = start.elapsed().as_secs_f64();
    let g = eng.hot.g;
    let out = summary::<P>("cpu", &tot, secs, json!({"threads": threads, "level_slots": slots, "alloc_s": alloc_s, "inline": inline, "compact": {"buckets": g.nb, "entry_bits": g.wbits, "per_bucket": g.per, "bytes": g.bytes()}, "spill": spill}));
    Ok(crate::checkpoint::reported(ck, out, paused))
}

#[cfg(all(test, not(feature = "sweep")))]
mod tests {
    use std::path::PathBuf;

    use super::*;
    use crate::generated::{Cause, Stopped, lm_c6, trace_diehard};

    /// The spill tier's search of `P` on a level table of `slots` slots that doubles when one
    /// state's successors overflow it if `grow`, with every run in host memory under `dir`
    fn tiny<P: Spec>(slots: u64, grow: bool, dir: &str) -> Result<(u64, u64, u64)> {
        let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../target/spill-tests").join(dir);
        std::fs::create_dir_all(&dir)?;
        let cfg = Config { dir, ram: 1 << 30 };
        let mut eng = Cpu::<P> { level: FpTable::new(slots), hot: CSet::new(1 << 16)?, threads: 4, inline: false, chunk: 1024, grow, _p: PhantomData };
        let (t, _, _) = search::<P, _>(&mut eng, &cfg, 4, false, None, P::meta().check_deadlock, crate::init_order::Gate::Muted(crate::trace::PrunedChecks::Checked))?;
        Ok((t.distinct, t.gen_all, t.depth))
    }

    fn stopped(r: Result<(u64, u64, u64)>) -> Stopped {
        r.expect_err("a stopped run").downcast::<Stopped>().expect("a spec error")
    }

    #[test]
    fn a_level_table_one_states_successors_overflow_grows_and_keeps_the_counts() {
        let want = tiny::<lm_c6::Params>(1 << 16, false, "grow-lm-fixed").expect("lm_c6 holds");
        assert_eq!(want, (724_274, 2_729_079, 61));
        assert_eq!(tiny::<lm_c6::Params>(2, true, "grow-lm-tiny").expect("lm_c6 holds"), want);

        let err = tiny::<lm_c6::Params>(2, false, "grow-lm-off").expect_err("a full level table");
        assert!(err.to_string().contains("table full"), "{err:#}");
    }

    #[test]
    fn a_violation_among_one_states_overflowing_successors_is_found() {
        let want = stopped(tiny::<trace_diehard::Params>(1 << 16, false, "grow-dh-fixed"));
        assert!(matches!(want.cause, Cause::Invariant { .. }), "{:?}", want.cause);
        let got = stopped(tiny::<trace_diehard::Params>(2, true, "grow-dh-tiny"));
        assert_eq!(got.cause, want.cause);
        assert_eq!(got.other, 0);

        // without growing, the overflowing states' successors are dropped and the jugs never
        // reach 4 gallons
        let err = tiny::<trace_diehard::Params>(2, false, "grow-dh-off").expect_err("a full level table");
        assert!(err.downcast_ref::<Stopped>().is_none_or(|s| !matches!(s.cause, Cause::Invariant { .. })), "{err:#}");
        assert!(err.to_string().contains("table full"), "{err:#}");
    }
}
