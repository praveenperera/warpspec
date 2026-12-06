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

impl<P: Spec> Cpu<P> {
    /// `Engine::expand`, with `work` expanding each state of a level past Init's into its
    /// worker's sink beside the worker's own `X`; with the workers' `X`s once the chunk ran
    /// whole, and none when it overflowed and runs again
    pub(crate) fn expand_by<X: Default + Send>(&mut self, words: &[u64], seed: bool, out: &mut Misses, work: impl Fn(&mut LevelSink<'_, P>, &mut X, &P::St) + Sync) -> Result<(Expanded, Vec<X>)> {
        let states = [words.chunks_exact(P::W).map(P::load).collect::<Vec<P::St>>()];
        // a span of one state has nowhere smaller to go, so it may probe the whole table
        let probes = if states[0].len() == 1 { MAX_PROBE } else { PROBES };
        let level = &self.level;
        let (sinks, xs): (Vec<LevelSink<'_, P>>, Vec<X>) = if seed {
            let mut s = LevelSink::<P>::bounded(level, probes);
            for st in &states[0] {
                s.emit(st);
            }
            (vec![s], Vec::new())
        } else {
            par_over(&states, self.threads, || (LevelSink::<P>::bounded(level, probes), X::default()), |(sink, x), s| work(sink, x, s)).into_iter().unzip()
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
            return Ok((Expanded::Overflow(Overflowed { before: Faults { err: c.expand.err & spec, inv: c.expand.inv }, after: Faults { err: c.late.err & spec, inv: c.late.inv } }), Vec::new()));
        }

        // the misses' invariants are checked once the runs show which are new, in `check_new`.
        // A chunk of candidates is freed once filtered, so one state's many wide successors
        // are held about once, not as candidates, filtered copies and misses at the same time
        for c in cands {
            let fresh = par_over(&[&c[..]], self.threads, Fresh::default, |f, &(s, fp, slot)| {
                level.0[slot].store(0, Ordering::Relaxed);
                if !hot.has(fp) {
                    f.words.extend_from_slice(s.as_ref());
                    f.fps.push(fp);
                }
            });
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
        let inline = self.inline;
        let (e, _) = self.expand_by(words, seed, out, |sink, (), s| {
            if P::successors(s, inline, sink) == 0 && P::meta().check_deadlock {
                sink.deadlock();
            }
        })?;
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

/// The level table's slots in the spill tier an auto-sized search moves to within `a.ram`:
/// `a.ram / 16` bytes, 8 a slot, 2^20..=2^26 of them
fn level_slots(a: &Auto) -> u64 {
    floor_pow2(a.ram / 16 / 8, 1 << 20).min(1 << 26)
}

/// The spill tier an auto-sized search moves to within `a.ram`: runs and frontier chunks may
/// take `a.ram / 4` before they go to files under `a.dir`, beside a level table of `a.ram / 16`
/// bytes (2^20..=2^26 slots) and a hot tier of `a.ram / 4` bytes, the level table doubling when
/// one state's successors overflow it
pub(crate) fn auto_engine<P: Spec>(inline: bool, threads: usize, a: &Auto) -> Result<(Config, Cpu<P>)> {
    let cfg = Config { dir: a.dir.clone(), ram: a.ram / 4 };
    let slots = level_slots(a);
    let nb = floor_pow2(a.ram / 4 / cset::WORDS as u64 / 8, cset::MIN_NB).min(1 << 32);
    let eng = Cpu::<P> { level: FpTable::new(slots), hot: CSet::new(nb)?, threads, inline, chunk: chunk_len::<P>(slots), grow: true, _p: PhantomData };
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

/// Carries on with the compact set and the spill tier (`tier_of`) a plain CPU search
/// (`gen-cpu-bfs` without `--slots`) whose table can grow no further within `a.ram`,
/// checkpointing through `ck` from the next level boundary on. `start` is when the search
/// began, and `extra` its summary's extra fields so far
#[allow(clippy::too_many_arguments)]
pub(crate) fn resume<P: Spec>(inline: bool, threads: usize, table: FpTable, mut r: Handed<P>, a: &Auto, start: Instant, mut extra: Value, mut ck: Option<Session>) -> Result<Value> {
    let (mut eng, store, ram) = tier_of::<P>(inline, threads, table, &mut r, a, &mut extra)?;
    if let Some(ck) = &mut ck {
        ck.set_mode(Mode::Spill);
    }
    let (tot, spill, paused) = super::resume::<P, _>(&mut eng, store, ram, threads, r, ck.as_mut())?;
    let secs = start.elapsed().as_secs_f64();
    tier_extra(&eng, spill, &mut extra);
    Ok(crate::checkpoint::reported(ck, summary::<P>("cpu", &tot, secs, extra), paused))
}

/// Load at most at which the table's keys go into a hot tier of their own: the hot tier
/// flushes at 0.85, so this leaves room for the search to go on in memory
const HOT_TAKES_LOAD: f64 = 0.7;

/// The spill tier a search hands `table`, an auto-sized table that can grow no further within
/// `a.ram`, over to with the rest of `r`, as the plain search and `--continue` do: the engine,
/// under a level table of `a.ram / 16` bytes (2^20..=2^26 slots), its store, and the quarter of
/// the budget the level loop sizes its batches and flush pieces from. The fields it adds to
/// `extra.auto` say which way the keys went and how long they took.
///
/// When the budget leaves room beside the table, the frontier, the level table and the level
/// loop's working memory for a hot tier that holds the table's keys at most `HOT_TAKES_LOAD`
/// full, as it does when the table filled at its most slots with memory to spare, the hot tier
/// takes that room, up to what leaves a quarter of the budget for runs and frontier chunks, and
/// the keys go into it (`hot_of`), so the visited set stays in memory at about 6 bytes a state
/// rather than the table's 8 bytes a slot; a key it finds no entry for goes to a run, and
/// `r.held` counts the rest. Otherwise the table's keys become sorted runs a piece at a time
/// (`runs_of`) and the hot tier takes `a.ram / 4` (`auto_engine`), and runs and frontier chunks
/// may take what the budget leaves beside the tier's tables and the level loop's working memory
/// (`tier_budget`). Either way the table is freed
pub(crate) fn tier_of<P: Spec>(inline: bool, threads: usize, table: FpTable, r: &mut Handed<P>, a: &Auto, extra: &mut Value) -> Result<(Cpu<P>, Store, u64)> {
    let sizing = a.ram / 4;
    let slots = level_slots(a);
    let chunk = chunk_len::<P>(slots) as u64;
    let keys: u64 = par_over(&[&table.0[..]], threads, || 0u64, |n, s| *n += u64::from(s.load(Ordering::Relaxed) != 0)).into_iter().sum();
    // the hot tier is allocated while the table still holds its keys, and leaves runs and
    // frontier chunks at least a quarter of the budget once the table is freed, as the frontier
    // grows level by level
    let loop_ram = working(slots, 0, chunk, P::W, sizing);
    let room = a.ram.saturating_sub(table.0.len() as u64 * 8 + r.frontier_bytes() + loop_ram).min(a.ram.saturating_sub(sizing + loop_ram));
    let nb = (room / (cset::WORDS as u64 * 8)).min(1 << 32);
    if nb >= cset::MIN_NB && keys as f64 <= (nb * cset::Geo::new(nb).per as u64) as f64 * HOT_TAKES_LOAD {
        return hot_of::<P>(inline, threads, table, keys, nb, r, a, extra);
    }

    let (mut store, ram, runs_s) = runs_of(table, a, threads, r.frontier_bytes())?;
    let (_, eng) = auto_engine::<P>(inline, threads, a)?;
    tier_budget(&mut store, &eng, a, ram);
    r.held = 0;
    extra["auto"]["table_to_runs_s"] = json!(runs_s);
    Ok((eng, store, ram))
}

/// `tier_of` with a hot tier of `nb` buckets that takes the table's `keys` keys
#[allow(clippy::too_many_arguments)]
fn hot_of<P: Spec>(inline: bool, threads: usize, table: FpTable, keys: u64, nb: u64, r: &mut Handed<P>, a: &Auto, extra: &mut Value) -> Result<(Cpu<P>, Store, u64)> {
    let sizing = a.ram / 4;
    let slots = level_slots(a);
    let chunk = chunk_len::<P>(slots);
    let t_hot = Instant::now();
    let hot = CSet::new(nb)?;
    // the table's keys are distinct, as the hot tier's inserts need; one it finds no entry for
    // goes to a run, which the level loop looks up as any other
    let mut lost: Vec<u64> = par_over(&[&table.0[..]], threads, Vec::new, |v, s| {
        let k = s.load(Ordering::Relaxed);
        if k != 0 && !hot.add(k) {
            v.push(k);
        }
    })
    .concat();
    drop(table);
    // at least a quarter of the budget, as the hot tier left it
    let cfg = Config { dir: a.dir.clone(), ram: a.ram.saturating_sub(working(slots, nb, chunk as u64, P::W, sizing)) };
    let mut store = Store::new(&cfg, threads)?;
    let n_lost = lost.len() as u64;
    par_sort(&mut lost, |&k| k, threads);
    store.add_run(lost)?;
    // the successors kept aside are misses of the table, which the level loop sifts through
    // the runs only, so those the hot tier now holds are dropped here
    r.pending.retain(|s| !hot.has(P::fingerprint(s)));
    r.held = keys - n_lost;
    extra["auto"]["table_to_hot_s"] = json!(t_hot.elapsed().as_secs_f64());
    extra["auto"]["hot_keys"] = json!(keys - n_lost);
    let eng = Cpu::<P> { level: FpTable::new(slots), hot, threads, inline, chunk, grow: true, _p: PhantomData };
    Ok((eng, store, sizing))
}

/// The keys of `table`, an auto-sized search's, as the sorted runs of a store under `a.dir`, a
/// piece at a time, freeing the table. While the keys move, the runs stay in host memory within
/// what the table and the `frontier` bytes beside it leave of `a.ram`, or a quarter of it if
/// that is more, and the rest go to files. The store, the quarter the spill tier's level loop
/// sizes its batches and flush pieces from, and the seconds it took
fn runs_of(table: FpTable, a: &Auto, threads: usize, frontier: u64) -> Result<(Store, u64, f64)> {
    let sizing = a.ram / 4;
    let moving = a.ram.saturating_sub(table.0.len() as u64 * 8 + frontier).max(sizing);
    let cfg = Config { dir: a.dir.clone(), ram: moving };
    let mut store = Store::new(&cfg, threads)?;
    // each slot holds its key at most once, so the pieces need no dedup, and runs that share
    // no key never drop one merging
    let piece = (sizing / 4 / 8).max(MIN_PIECE) as usize;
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
    Ok((store, sizing, t_runs.elapsed().as_secs_f64()))
}

/// Lets `store`'s runs and frontier chunks take what `a.ram` leaves beside `eng`'s tables and
/// the level loop's working memory (`working`), and at least `sizing`, the quarter the loop
/// sizes its batches from. What the store holds past it stays where it is
fn tier_budget<P: Spec>(store: &mut Store, eng: &Cpu<P>, a: &Auto, sizing: u64) {
    let work = working(eng.level.0.len() as u64, eng.hot.g.nb, eng.chunk as u64, P::W, sizing);
    store.set_budget(a.ram.saturating_sub(work).max(sizing));
}

/// The host memory the spill tier's level loop takes beside its store, for a level table of
/// `slots` slots, a hot tier of `nb` buckets, chunks of `chunk` states of `w` words, and a
/// loop that sizes its batches and flush pieces from `sizing` bytes: the two tables, one chunk
/// of whole states being expanded, a batch of misses with up to one more span's worth past it
/// (their words and 16 bytes each to sort them), and one flush piece
fn working(slots: u64, nb: u64, chunk: u64, w: usize, sizing: u64) -> u64 {
    let per_miss = w as u64 * 8 + 16;
    let batch = (chunk * per_miss).max(sizing / 4);
    slots * 8 + nb * cset::WORDS as u64 * 8 + chunk * w as u64 * 8 + batch + chunk * per_miss + sizing / 4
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
    let mut eng = Cpu::<P> { level: FpTable::new(slots), hot: CSet::new(nb)?, threads, inline, chunk: chunk_len::<P>(slots), grow: false, _p: PhantomData };
    let alloc_s = t_alloc.elapsed().as_secs_f64();
    let start = Instant::now();
    let (tot, spill, paused) = search::<P, _>(&mut eng, cfg, threads, false, ck.as_mut(), deadlock, gate)?;
    let secs = start.elapsed().as_secs_f64();
    let g = eng.hot.g;
    let out = summary::<P>("cpu", &tot, secs, json!({"threads": threads, "level_slots": slots, "alloc_s": alloc_s, "inline": inline, "compact": {"buckets": g.nb, "entry_bits": g.wbits, "per_bucket": g.per, "bytes": g.bytes()}, "spill": spill, "peak_rss": peak_rss()}));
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
