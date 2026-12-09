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
use crate::generated::{Auto, CSet, FpTable, GenSink, Late, LevelSink, Spec, SymChunkSink, par_chunks_ordered, par_over, peak_rss, summary};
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

/// Sink shared by [`Cpu::expand_by`]'s non-SYMMETRY (`LevelSink`) and ordered SYMMETRY
/// (`SymChunkSink`) paths
pub(crate) trait SpillSink<St>: GenSink<St> {
    fn deadlock(&mut self);
}

impl<P: Spec> SpillSink<P::St> for LevelSink<'_, P> {
    fn deadlock(&mut self) {
        LevelSink::deadlock(self);
    }
}

impl<P: Spec, V: Fn(u64) -> bool> SpillSink<P::St> for SymChunkSink<'_, P, V> {
    fn deadlock(&mut self) {
        SymChunkSink::deadlock(self);
    }
}

/// Per-state expansion callback for [`Cpu::expand_by`], polymorphic over the sink so
/// non-SYMMETRY runs keep monomorphized `LevelSink` with zero overhead
pub(crate) trait ExpandWork<P: Spec>: Sync {
    type Extra: Default + Send;
    fn expand<S: SpillSink<P::St>>(&self, sink: &mut S, x: &mut Self::Extra, s: &P::St);
}

struct SafetyWork {
    inline: bool,
}

impl<P: Spec> ExpandWork<P> for SafetyWork {
    type Extra = ();
    fn expand<S: SpillSink<P::St>>(&self, sink: &mut S, (): &mut (), s: &P::St) {
        if P::successors(s, self.inline, sink) == 0 && P::meta().check_deadlock {
            sink.deadlock();
        }
    }
}

impl<P: Spec> Cpu<P> {
    /// `Engine::expand`, with `work` expanding each state of a level past Init's into its
    /// worker's sink beside the worker's own `X`; with the workers' `X`s once the chunk ran
    /// whole, and none when it overflowed and runs again
    pub(crate) fn expand_by<W: ExpandWork<P>>(&mut self, words: &[u64], seed: bool, out: &mut Misses, work: &W) -> Result<(Expanded, Vec<W::Extra>)> {
        let states = [words.chunks_exact(P::W).map(P::load).collect::<Vec<P::St>>()];
        // a span of one state has nowhere smaller to go, so it may probe the whole table
        let probes = if states[0].len() == 1 { MAX_PROBE } else { PROBES };
        let level = &self.level;
        let hot = &self.hot;

        if P::meta().symmetry && !seed && self.threads > 1 && states[0].len() > 1 && P::meta().runtime.is_none() {
            // Under SYMMETRY, expand bounded batches of indexed chunks in parallel against the
            // read-only hot set, capping each batch by both chunk count and candidate
            // memory/slots budget so high-fanout spans trigger overflow promptly without
            // exhausting host RAM.
            const CHUNK: usize = 256;
            let mut c = Counts::default();
            let mut full = false;
            let mut ordered: Vec<(P::St, u64, usize)> = Vec::new();
            let mut xs = Vec::new();
            let n_chunks = states[0].len().div_ceil(CHUNK);
            let max_chunks = (self.threads * 4).max(16);
            let cand_bytes = std::mem::size_of::<(P::St, u64)>().max(1) as u64;
            let slot_cap = level.0.len();
            let cand_budget = (slot_cap as u64).min((64 << 20) / cand_bytes).max(1);
            let mut from = 0usize;
            while from < n_chunks && !full {
                let batch_end = (from + max_chunks).min(n_chunks);
                let idx = std::sync::atomic::AtomicUsize::new(from);
                let held = std::sync::atomic::AtomicU64::new(0);
                let workers = self.threads.min(batch_end - from).max(1);
                let mut parts: Vec<(usize, crate::generated::SymChunk<P::St>, W::Extra)> = std::thread::scope(|sc| {
                    let all = &states[0];
                    let handles: Vec<_> = (0..workers)
                        .map(|_| {
                            sc.spawn(|| {
                                let mut seen = crate::trace::FpSet::default();
                                let mut mine = Vec::new();
                                while held.load(Ordering::Relaxed) < cand_budget {
                                    let k = idx.fetch_add(1, Ordering::Relaxed);
                                    if k >= batch_end {
                                        break;
                                    }
                                    let a = k * CHUNK;
                                    let slice = &all[a..(a + CHUNK).min(all.len())];
                                    let mut sink = SymChunkSink::<P, _>::capped(
                                        |fp| hot.has(fp),
                                        &mut seen,
                                        slot_cap,
                                    );
                                    let mut x = W::Extra::default();
                                    for s in slice {
                                        if sink.overflowed {
                                            break;
                                        }
                                        work.expand(&mut sink, &mut x, s);
                                    }
                                    held.fetch_add(sink.chunk.cands.len() as u64, Ordering::Relaxed);
                                    mine.push((k, sink.chunk, x));
                                }
                                mine
                            })
                        })
                        .collect();
                    handles
                        .into_iter()
                        .flat_map(|h| h.join().expect("spill symmetry worker panicked"))
                        .collect()
                });
                parts.sort_by_key(|(k, _, _)| *k);
                for (k, chunk, x) in parts {
                    if full {
                        break;
                    }
                    from = k + 1;
                    xs.push(x);
                    c.gen_all += chunk.gen_all;
                    c.gen_in += chunk.gen_in;
                    if chunk.err != 0 && Late::of::<P>(c.expand.err, c.late) == Late::Open {
                        c.expand.add(Faults { err: chunk.err, inv: chunk.inv });
                    }
                    for (s, fp) in chunk.cands {
                        match level.insert_within::<P>(fp, probes.into()) {
                            (0, _) => {}
                            (1, slot) => ordered.push((s, fp, slot)),
                            _ => {
                                full = true;
                                c.expand.add(Faults { err: ERR_TABLE_FULL, inv: 0 });
                                break;
                            }
                        }
                    }
                    if chunk.err & ERR_TABLE_FULL != 0 {
                        full = true;
                    }
                }
            }

            // Every candidate in `ordered` already missed `hot` and is in exact frontier order.
            for (s, fp, slot) in ordered {
                level.0[slot].store(0, Ordering::Relaxed);
                out.words.extend_from_slice(s.as_ref());
                out.fps.push(fp);
            }
            if full {
                let spec = ERR_DEADLOCK | ERR_ENCODING | ERR_INVARIANT;
                return Ok((Expanded::Overflow(Overflowed { before: Faults { err: c.expand.err & spec, inv: c.expand.inv }, after: Faults { err: c.late.err & spec, inv: c.late.inv } }), Vec::new()));
            }
            return Ok((Expanded::Done(c), xs));
        }

        let expand_threads = if P::meta().symmetry && P::meta().runtime.is_some() { 1 } else { self.threads };
        let (sinks, xs): (Vec<LevelSink<'_, P>>, Vec<W::Extra>) = if seed {
            let mut s = LevelSink::<P>::bounded(level, probes);
            for st in &states[0] {
                s.emit(st);
            }
            (vec![s], Vec::new())
        } else {
            par_over(&states, expand_threads, || (LevelSink::<P>::bounded(level, probes), W::Extra::default()), |(sink, x), s| work.expand(sink, x, s)).into_iter().unzip()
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
            return Ok((Expanded::Overflow(Overflowed { before: Faults { err: c.expand.err & spec, inv: c.expand.inv }, after: Faults { err: c.late.err & spec, inv: c.late.inv } }), Vec::new()));
        }

        // the misses' invariants are checked once the runs show which are new, in `check_new`.
        // A chunk of candidates is freed once filtered, so one state's many wide successors
        // are held about once, not as candidates, filtered copies and misses at the same time
        for c in cands {
            let fresh = if P::meta().symmetry && self.threads > 1 {
                par_chunks_ordered(&[&c[..]], 1024, self.threads, |(): &mut (), _, slice| {
                    let mut f = Fresh::default();
                    for &(s, fp, slot) in slice {
                        level.0[slot].store(0, Ordering::Relaxed);
                        if !hot.has(fp) {
                            f.words.extend_from_slice(s.as_ref());
                            f.fps.push(fp);
                        }
                    }
                    f
                })
            } else {
                par_over(&[&c[..]], self.threads, Fresh::default, |f, &(s, fp, slot)| {
                    level.0[slot].store(0, Ordering::Relaxed);
                    if !hot.has(fp) {
                        f.words.extend_from_slice(s.as_ref());
                        f.fps.push(fp);
                    }
                })
            };
            drop(c);
            for f in fresh {
                out.words.extend(f.words);
                out.fps.extend(f.fps);
            }
        }

        Ok((Expanded::Done(c), xs))
    }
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
        let work = SafetyWork { inline: self.inline };
        let (e, _) = self.expand_by(words, seed, out, &work)?;
        Ok(e)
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
        self.level = FpTable::new(slots)?;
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

/// Most bytes of packed states a frontier chunk gathers in host memory before it seals into the
/// store, whose budget holds only sealed chunks: an eighth of the level table's slots of
/// 512-word states would hold 512 MiB
const CHUNK_BYTES: u64 = 16 << 20;

/// States a frontier chunk of `P`'s states holds beside a level table of `slots` slots: an
/// eighth of the slots, and no more than `CHUNK_BYTES` holds
fn chunk_len<P: Spec>(slots: u64) -> usize {
    let state = 8 * (P::W as u64).max(1);
    (slots / 8).min(CHUNK_BYTES / state).max(1) as usize
}

/// The largest power of two at most `n`, and at least `lo`
fn floor_pow2(n: u64, lo: u64) -> u64 {
    let n = n.max(lo).max(1);
    1 << (63 - n.leading_zeros())
}

/// The spill tier an auto-sized search moves to within `a.ram`: runs and frontier chunks may
/// take `a.ram / 4` before they go to files under `a.dir`, beside a level table of `a.ram / 16`
/// bytes (2^20..=2^26 slots) and a hot tier of `a.ram / 4` bytes, the level table doubling when
/// one state's successors overflow it
pub(crate) fn auto_engine<P: Spec>(inline: bool, threads: usize, a: &Auto) -> Result<(Config, Cpu<P>)> {
    let cfg = Config { dir: a.dir.clone(), ram: a.ram / 4 };
    // 8 bytes a slot
    let slots = floor_pow2(a.ram / 16 / 8, 1 << 20).min(1 << 26);
    let nb = floor_pow2(a.ram / 4 / cset::WORDS as u64 / 8, cset::MIN_NB).min(1 << 32);
    let eng = Cpu::<P> { level: FpTable::new(slots)?, hot: CSet::new(nb)?, threads, inline, chunk: chunk_len::<P>(slots), grow: true, _p: PhantomData };
    Ok((cfg, eng))
}

/// The summary's fields for the spill tier `eng` ran on
pub(crate) fn tier_extra<P: Spec>(eng: &Cpu<P>, spill: Value, extra: &mut Value) {
    let g = eng.hot.g;
    extra["level_slots"] = json!(eng.level.0.len());
    extra["compact"] = json!({"buckets": g.nb, "entry_bits": g.wbits, "per_bucket": g.per, "bytes": g.bytes()});
    extra["spill"] = spill;
    extra["peak_rss"] = json!(peak_rss());
}

/// Carries on with the compact set and the spill tier (`auto_engine`) a plain CPU search
/// (`gen-cpu-bfs` without `--slots`) whose table can grow no further within `a.ram`,
/// checkpointing through `ck` from the next level boundary on: the table's keys become sorted
/// runs a piece at a time, then the table is freed for the tier's. The table and the frontier
/// filled the budget, so while the keys move the runs in memory come on top of it. `start` is
/// when the search began, and `extra` its summary's extra fields so far
#[allow(clippy::too_many_arguments)]
pub(crate) fn resume<P: Spec>(inline: bool, threads: usize, table: FpTable, r: Handed<P>, a: &Auto, start: Instant, mut extra: Value, mut ck: Option<Session>) -> Result<Value> {
    let (store, ram, runs_s) = runs_of(table, a, threads)?;
    let (_, mut eng) = auto_engine::<P>(inline, threads, a)?;
    if let Some(ck) = &mut ck {
        ck.set_mode(Mode::Spill);
    }
    let (tot, spill, paused) = super::resume::<P, _>(&mut eng, store, ram, threads, r, ck.as_mut())?;
    let secs = start.elapsed().as_secs_f64();
    extra["auto"]["table_to_runs_s"] = json!(runs_s);
    tier_extra(&eng, spill, &mut extra);
    Ok(crate::checkpoint::reported(ck, summary::<P>("cpu", &tot, secs, extra), paused))
}

/// The keys of `table`, an auto-sized search's, as the sorted runs of a store under `a.dir`
/// that may keep `a.ram / 4` in host memory, a piece at a time, freeing the table; the store,
/// that budget and the seconds it took
pub(crate) fn runs_of(table: FpTable, a: &Auto, threads: usize) -> Result<(Store, u64, f64)> {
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
    Ok((store, cfg.ram, t_runs.elapsed().as_secs_f64()))
}

/// Resumes, with `--recover` under an auto-sized table, a checkpoint whose visited set and
/// frontier would not fit `a.ram` in the plain table: the search goes on in the spill tier
/// (`auto_engine`) from the checkpoint's runs, as one that spilled before it was saved
pub(crate) fn recover<P: Spec>(inline: bool, threads: usize, a: &Auto, mut ck: Session, deadlock: bool) -> Result<Value> {
    ck.set_mode(Mode::Spill);
    let (depth, held) = ck.resuming().map_or((0, 0), |l| (l.tot.depth, l.tot.distinct));
    let (cfg, mut eng) = auto_engine::<P>(inline, threads, a)?;
    let start = Instant::now();
    // the checkpointed run checked Init's states and did their effects before it was saved
    let gate = crate::init_order::Gate::Muted(crate::trace::PrunedChecks::Checked);
    let (tot, spill, paused) = search::<P, _>(&mut eng, &cfg, threads, false, Some(&mut ck), deadlock, gate)?;
    let secs = start.elapsed().as_secs_f64();
    let mut extra = json!({"threads": threads, "slots": 0, "alloc_s": 0.0, "inline": inline, "auto": {"start_slots": a.start, "grows": 0, "grow_s": 0.0, "ram_budget": a.ram, "spilled": true, "spill_depth": depth, "spill_states": held}});
    tier_extra(&eng, spill, &mut extra);
    Ok(crate::checkpoint::reported(Some(ck), summary::<P>("cpu", &tot, secs, extra), paused))
}

/// The sizes of the spill tier's tables
#[derive(Clone, Copy, Debug)]
pub(crate) struct Tables {
    /// The level table's slots, a frontier chunk holding an eighth as many states, fewer for
    /// a wide state (`chunk_len`)
    pub slots: u64,
    /// The hot tier's buckets (`--compact <nb>`)
    pub buckets: u64,
}

/// `gen-cpu-bfs --compact <nb> --spill`, its tables sized by `tables`
pub(crate) fn run<P: Spec>(inline: bool, threads: usize, tables: Tables, cfg: &Config, ck: &CheckpointArgs, deadlock: bool, gate: crate::init_order::Gate) -> Result<Value> {
    let Tables { slots, buckets: nb } = tables;
    let mut ck = Session::open::<P>(ck, Mode::Spill, deadlock)?;
    let t_alloc = Instant::now();
    let mut eng = Cpu::<P> { level: FpTable::new(slots)?, hot: CSet::new(nb)?, threads, inline, chunk: chunk_len::<P>(slots), grow: false, _p: PhantomData };
    let alloc_s = t_alloc.elapsed().as_secs_f64();
    let start = Instant::now();
    let (tot, spill, paused) = search::<P, _>(&mut eng, cfg, threads, false, ck.as_mut(), deadlock, gate)?;
    let secs = start.elapsed().as_secs_f64();
    let g = eng.hot.g;
    let out = summary::<P>("cpu", &tot, secs, json!({"threads": threads, "level_slots": slots, "alloc_s": alloc_s, "inline": inline, "compact": {"buckets": g.nb, "entry_bits": g.wbits, "per_bucket": g.per, "bytes": g.bytes()}, "spill": spill, "peak_rss": peak_rss()}));
    Ok(crate::checkpoint::reported(ck, out, paused))
}

#[cfg(all(test, warpspec_repo_models))]
mod tests {
    use std::path::PathBuf;

    use super::*;
    use crate::generated::{Cause, Stopped, lm_c6, trace_diehard};

    /// The spill tier's search of `P` on a level table of `slots` slots that doubles when one
    /// state's successors overflow it if `grow`, with every run in host memory under `dir`
    fn tiny<P: Spec>(slots: u64, grow: bool, dir: &str) -> Result<(u64, u64, u64)> {
        let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/spill-tests").join(dir);
        std::fs::create_dir_all(&dir)?;
        let cfg = Config { dir, ram: 1 << 30 };
        let mut eng = Cpu::<P> { level: FpTable::new(slots)?, hot: CSet::new(1 << 16)?, threads: 4, inline: false, chunk: 1024, grow, _p: PhantomData };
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
