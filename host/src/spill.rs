//! The host's side of the spill tier (`--spill`): its command-line flags, the `Shape` a
//! generated model gives the shared level loop in model/spill.rs, the checkpoint format the
//! loop saves through, and the two engines it drives, the CPU twins of the kernels (`cpu.rs`)
//! and the kernels themselves (`gpu.rs`). docs/architecture.md, "Spilling to host memory and
//! disk", has the design

pub(crate) mod cpu;
#[cfg(feature = "gpu")]
pub(crate) mod gpu;

// shared with the in-process CUDA backend, which has no Rust model
#[path = "../../model/spill.rs"]
mod tier;

use std::path::PathBuf;

use color_eyre::eyre::{Result, eyre};
use serde_json::Value;

use crate::Totals;
use crate::checkpoint::{Kind, Loaded, Out, Session, Stage};
use crate::generated::{Spec, StopReplay, check, check_level_stop, init_error, mask_deadlock, recount_stop};
use tier::{Checkpoints, Handover, Put, Resume, Save, Shape};
pub(crate) use tier::{Config, Counts, Engine, Expanded, Faults, MIN_PIECE, Misses, Overflowed, SeedChecks, SpillTotals, Store, as_bytes, as_bytes_mut, decode, first_failure, par_sort};

/// `--spill` and `--spill-ram`, as the command line gives them
#[derive(clap::Args, Clone, Debug, Default)]
pub struct SpillArgs {
    /// With --compact: once the visited set or the frontier outgrows the compact set and its
    /// buffers, keep the rest in host memory and then in files under this directory (put it on
    /// a fast disk). Exact, and off by default
    #[arg(long, value_name = "DIR")]
    pub spill: Option<PathBuf>,
    /// Host memory the spilled fingerprints and frontier chunks may take before they go to
    /// files, in bytes with an optional K, M, G or T suffix [default: half the memory
    /// available when the run starts]
    #[arg(long, value_name = "BYTES", requires = "spill", value_parser = parse_bytes)]
    pub spill_ram: Option<u64>,
}

impl SpillArgs {
    /// The tier's settings, or None without `--spill`
    pub fn config(&self) -> Result<Option<Config>> {
        let Some(dir) = &self.spill else { return Ok(None) };
        let ram = match self.spill_ram {
            Some(r) => r,
            None => crate::memory::available().map(|a| a / 2).ok_or_else(|| eyre!("cannot read the memory available on this system; pass --spill-ram"))?,
        };
        Ok(Some(Config { dir: dir.clone(), ram }))
    }
}

/// A byte count such as `0`, `4096`, `512M`, `64G` or `1TiB`
pub fn parse_bytes(s: &str) -> Result<u64, String> {
    let t = s.trim();
    let t = t.strip_suffix("iB").or_else(|| t.strip_suffix('B')).unwrap_or(t);
    let (num, shift) = match t.chars().last() {
        Some('K' | 'k') => (&t[..t.len() - 1], 10),
        Some('M' | 'm') => (&t[..t.len() - 1], 20),
        Some('G' | 'g') => (&t[..t.len() - 1], 30),
        Some('T' | 't') => (&t[..t.len() - 1], 40),
        _ => (t, 0),
    };
    num.replace('_', "").parse::<u64>().ok().and_then(|n| n.checked_mul(1 << shift)).ok_or_else(|| format!("expected a byte count such as 512M or 64G, not {s:?}"))
}

/// The fingerprints of the states `words` holds, across `threads`
#[cfg(feature = "gpu")]
pub(crate) fn fingerprints<P: Spec>(words: &[u64], threads: usize) -> Vec<u64> {
    let n = words.len() / P::W;
    let part = n.div_ceil(tier::workers(n, threads)).max(1);
    let pieces: Vec<Vec<u64>> = std::thread::scope(|sc| {
        let hs: Vec<_> = words.chunks(part * P::W).map(|c| sc.spawn(move || c.chunks_exact(P::W).map(|s| P::fingerprint(&P::load(s))).collect())).collect();
        hs.into_iter().map(|h| h.join().expect("fingerprint worker panicked")).collect()
    });
    pieces.concat()
}

/// Runs the shared level loop on `eng` for the model `P`, as `tier::search` describes,
/// reporting deadlocks when `deadlock`; the engines find them as the cfg says. `gate` says how
/// Init's walk runs before the seed: with Init's effects, or muted, checking Init's pruned
/// states when the engine checks the states CONSTRAINT prunes
#[allow(clippy::too_many_arguments)]
pub(crate) fn search<P: Spec, E: Engine>(eng: &mut E, cfg: &Config, threads: usize, levels: bool, ck: Option<&mut Session>, deadlock: bool, gate: crate::init_order::Gate) -> Result<(Totals, Value, bool)> {
    let init: Vec<u64> = P::init().iter().flat_map(|x| x.as_ref().iter().copied()).collect();
    // the first level the tier checks is Init's, after which TLC stops where a later branch
    // of Init raises its error, or evaluating the VIEW of the next initial state fails
    let seeded = std::cell::Cell::new(false);
    let found = std::cell::OnceCell::new();
    let check = |err: u64, inv: u32| {
        let err = mask_deadlock(err, deadlock);
        if seeded.get() {
            return stop_level::<P>(&found, err, inv, deadlock);
        }
        check::<P>(err, inv)?;
        if !seeded.replace(true) {
            init_error::<P>()?;
        }
        Ok(())
    };
    // the tier checks a level's states in no fixed order, so Init's walk stops the run at the
    // first of Init's failures in TLC's order first, pruned ones too when the engine checks them
    let seed_checks = crate::init_order::stop_first::<P>(gate)?;
    let init_faults = Faults { err: 0, inv: 0 };
    let shape = Shape { w: P::W, init: &init, init_generated: P::meta().init_generated, check: &check, table_full: crate::ERR_TABLE_FULL, init_faults, orbits: orbits::<P>(), seed_checks };
    let (t, report, paused) = tier::search(eng, &shape, cfg, threads, levels, ck.map(|c| c as &mut dyn Checkpoints))?;
    Ok((totals(&t), report, paused))
}

/// Stops a level past Init on the first failure TLC meets, with TLC's totals there: the tier
/// no longer holds the level's states, so a search from Init finds it once (`recount_stop`),
/// kept in `found` across the tier's checks of the level
fn stop_level<P: Spec>(found: &std::cell::OnceCell<StopReplay>, err: u64, inv: u32, deadlock: bool) -> Result<()> {
    check_level_stop::<P>(err, inv, P::meta().invariant_names.len() > 1, || *found.get_or_init(|| recount_stop::<P>(deadlock)))
}

/// A search the plain CPU search began with an auto-sized table and hands over partway through
/// a level, once its table can grow no further within the memory budget. Its visited states
/// are the table's keys, which go to the spill tier's runs
pub(crate) struct Handed<P: Spec> {
    /// The levels before this one, with this one's depth and width counted
    pub tot: Totals,
    /// Whether this level is Init's, whose states go through the emit site unexpanded
    pub seed: bool,
    /// This level's states and the first of them not yet expanded: (segment, index)
    pub cur: Vec<Vec<P::St>>,
    pub at: (usize, usize),
    /// The next level's states found so far, all in the table
    pub next: Vec<Vec<P::St>>,
    /// Successors found so far that the table had no room for, which may be new or not
    pub pending: Vec<P::St>,
    /// Waiting successors the level's end found new, whose invariants it checked
    pub checked: Vec<P::St>,
    /// What expanding the states before `at` counted, its errors as expansion errors
    pub acc: Counts,
    /// Whether the run reports a state with no successor as a deadlock
    pub deadlock: bool,
}

/// Carries on the search `r` hands over on `eng`, whose `store` holds every state visited so
/// far in its runs while the hot tier is empty, checkpointing through `ck`; the totals, the
/// tier's report and whether the run paused at a checkpoint
pub(crate) fn resume<P: Spec, E: Engine>(eng: &mut E, store: Store, ram: u64, threads: usize, r: Handed<P>, ck: Option<&mut Session>) -> Result<(Totals, Value, bool)> {
    // the waiting successors are misses of the empty hot tier, whose invariants the tier checks
    // once the runs show which are new
    let mut pending = Misses::default();
    for st in &r.pending {
        pending.words.extend_from_slice(st.as_ref());
        pending.fps.push(P::fingerprint(st));
    }

    drop(r.pending);
    let mut checked = Misses::default();
    for st in &r.checked {
        checked.words.extend_from_slice(st.as_ref());
        checked.fps.push(P::fingerprint(st));
    }
    drop(r.checked);
    let (g0, a0) = r.at;
    let cur = r.cur;
    let next = r.next;
    let h = Handover {
        tot: spill_totals(&r.tot),
        seed: r.seed,
        // each segment is freed once it is in the frontier
        cur: Box::new(move |out| {
            for (g, seg) in cur.into_iter().enumerate().skip(g0) {
                put_states::<P>(out, &seg[if g == g0 { a0 } else { 0 }..])?;
            }
            Ok(())
        }),
        next: Box::new(move |out| {
            for seg in next {
                put_states::<P>(out, &seg)?;
            }
            Ok(())
        }),
        pending,
        checked,
        acc: r.acc,
    };
    let deadlock = r.deadlock;
    let at_init = std::cell::Cell::new(r.seed);
    let found = std::cell::OnceCell::new();
    // a later branch of Init that raises, or a VIEW that fails on the next initial state, stops
    // TLC once Init's level is checked, as `search` stops; a later level's failure replays in
    // TLC's order for its totals
    let check = |err: u64, inv: u32| {
        let err = mask_deadlock(err, deadlock);
        if !at_init.get() {
            return stop_level::<P>(&found, err, inv, deadlock);
        }
        check::<P>(err, inv)?;
        init_error::<P>()?;
        at_init.set(false);
        Ok(())
    };
    // Init's pruned failures, when this is Init's level, are among the handed-over counts, and
    // the plain search's walk over Init checked its states with their effects before it
    let shape = Shape { w: P::W, init: &[], init_generated: 0, check: &check, table_full: crate::ERR_TABLE_FULL, init_faults: Faults::default(), orbits: orbits::<P>(), seed_checks: SeedChecks::Checked };
    let (t, report, paused) = tier::resume(eng, &shape, store, ram, threads, h, ck.map(|c| c as &mut dyn Checkpoints))?;
    Ok((totals(&t), report, paused))
}

/// Puts `states` packed 2^16 at a time
/// Whether one fingerprint of `P` stands for several states, under the cfg's SYMMETRY or VIEW
fn orbits<P: Spec>() -> bool {
    P::meta().symmetry || P::meta().view
}

fn put_states<P: Spec>(out: &mut dyn Put, states: &[P::St]) -> Result<()> {
    // cap the packing buffer at ~16 MiB so wide states (up to 512 words) stay bounded
    let piece = ((16 << 20) / (P::W * 8).max(1)).clamp(1, 1 << 16);
    let mut words = Vec::with_capacity(piece.min(states.len()) * P::W);
    for part in states.chunks(piece) {
        words.clear();
        for st in part {
            words.extend_from_slice(st.as_ref());
        }

        out.put(&words)?;
    }

    Ok(())
}

fn totals(t: &SpillTotals) -> Totals {
    Totals { init: t.init, gen_all: t.gen_all, gen_in: t.gen_in, distinct: t.distinct, depth: t.depth, widest: t.widest }
}

fn spill_totals(t: &Totals) -> SpillTotals {
    SpillTotals { init: t.init, gen_all: t.gen_all, gen_in: t.gen_in, distinct: t.distinct, depth: t.depth, widest: t.widest }
}

impl Checkpoints for Session {
    fn take_resume(&mut self) -> Option<Box<dyn Resume>> {
        Session::take_resume(self).map(|l| Box::new(l) as Box<dyn Resume>)
    }

    fn boundary(&mut self, tot: &SpillTotals, write: &mut dyn FnMut(&mut dyn Save) -> Result<()>) -> Result<bool> {
        Session::boundary(self, &totals(tot), |st| write(st))
    }
}

impl Resume for Loaded {
    fn totals(&self) -> SpillTotals {
        spill_totals(&self.tot)
    }

    fn segments(&self) -> Vec<Option<u64>> {
        Loaded::segments(self).iter().map(|seg| (seg.kind == Kind::Sorted).then(|| seg.words())).collect()
    }

    fn read_keys(&self, i: usize, threads: usize, f: &mut dyn FnMut(&[u64]) -> Result<()>) -> Result<()> {
        Loaded::read_keys(self, &Loaded::segments(self)[i], threads, f)
    }

    fn read_frontier(&self, w: usize, f: &mut dyn FnMut(&[u64]) -> Result<()>) -> Result<()> {
        Loaded::read_frontier(self, w, f)
    }
}

impl Save for Stage {
    fn sorted(&mut self, f: &mut dyn FnMut(&mut dyn Put) -> Result<()>) -> Result<()> {
        self.visited(Kind::Sorted, |out| f(out))
    }

    fn frontier(&mut self, w: usize, f: &mut dyn FnMut(&mut dyn Put) -> Result<()>) -> Result<()> {
        Stage::frontier(self, w, |out| f(out))
    }
}

impl Put for Out {
    fn put(&mut self, words: &[u64]) -> Result<()> {
        Out::put(self, words)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn byte_counts_parse_with_suffixes() {
        assert_eq!(parse_bytes("0"), Ok(0));
        assert_eq!(parse_bytes("4096"), Ok(4096));
        assert_eq!(parse_bytes("512M"), Ok(512 << 20));
        assert_eq!(parse_bytes("64G"), Ok(64 << 30));
        assert_eq!(parse_bytes("64GiB"), Ok(64 << 30));
        assert_eq!(parse_bytes("2T"), Ok(2 << 40));
        assert_eq!(parse_bytes("1_000k"), Ok(1000 << 10));
        assert!(parse_bytes("lots").is_err());
        assert!(parse_bytes("20000000000T").is_err());
    }
}
