//! The host-chunked compact search and its spill tier, over one mock span device.

use std::collections::{BTreeSet, HashSet};
use std::ops::Range;
use std::time::Instant;

use eyre::{Result, bail};
use warpspec_store::cset;
use warpspec_store::spill::{Config as SpillConfig, Faults, Misses};

use super::bfs::MockBfsModel;
use super::compact::MockDeviceCompact;
use super::{FpFn, SuccFn, admit, base_meta, plain_cfg};
use crate::abi::{ERR_DEADLOCK, ERR_FRONTIER_FULL, ERR_INVARIANT, ERR_TABLE_FULL};
use crate::bfs::{PlainConfig, run_plain};
use crate::compact::{
    DeviceCompactConfig, HostCompactOutcome, run_device_compact, run_host_compact,
};
use crate::error::{Full, Limit};
use crate::spill::{SpanExpand, SpillAdapter, SpillDevice, SpillOutcome, run_spill};

/// Where a span's new states and their keys come from
enum Source {
    /// Successor `i` of `s` is [`spill_miss`], on the seed level too
    Misses(fn(u64) -> Range<u64>),
    /// The same model the plain and compact mocks run, whose seed level keeps the states given
    Graph { succ: SuccFn, fp: FpFn },
}

impl Source {
    fn emits(&self, s: u64, seed: bool) -> Vec<(u64, u64)> {
        match *self {
            Self::Misses(succ) => succ(s).map(|i| spill_miss(s, i)).collect(),
            Self::Graph { fp, .. } if seed => vec![(s, fp(s))],
            Self::Graph { succ, fp } => succ(s).into_iter().map(|t| (t, fp(t))).collect(),
        }
    }
}

pub(super) struct MockSpill {
    source: Source,
    chunk_size: usize,
    cap: u64,
    level_slots: u64,
    check_deadlock: bool,
    failing_writes: bool,
    fail_expand_on_call: Option<usize>,
    room: usize,
    nb: u64,
    hot: BTreeSet<u64>,
    level_table: HashSet<u64>,
    kept_cands: Vec<(u64, u64)>,
    checked: Vec<usize>,
    failed: bool,
    inserts: usize,
    flushes: usize,
    expand_calls: usize,
    /// Tracks a span that hit ERR_TABLE_FULL on a nonempty table and was immediately retried
    /// with the exact same words after clearing the level table.
    last_stale_full_words: Option<Vec<u64>>,
    stale_retries_seen: usize,
}

fn spill_miss(s: u64, i: u64) -> (u64, u64) {
    (s << 32 | i, (s & !0xff) << 32 | i)
}

impl MockSpill {
    pub(super) fn new(succ: fn(u64) -> Range<u64>, cap: u64) -> Self {
        Self::over(Source::Misses(succ), cap)
    }

    fn over(source: Source, cap: u64) -> Self {
        Self {
            source,
            chunk_size: 256,
            cap,
            level_slots: u64::MAX / 2,
            check_deadlock: true,
            failing_writes: false,
            fail_expand_on_call: None,
            room: usize::MAX,
            nb: 1 << 24,
            hot: BTreeSet::new(),
            level_table: HashSet::new(),
            kept_cands: Vec::new(),
            checked: Vec::new(),
            failed: false,
            inserts: 0,
            flushes: 0,
            expand_calls: 0,
            last_stale_full_words: None,
            stale_retries_seen: 0,
        }
    }
}

impl SpillDevice for MockSpill {
    type Error = eyre::Report;

    fn words(&self) -> usize {
        1
    }

    fn chunk(&self) -> usize {
        self.chunk_size
    }

    fn cands(&self) -> u64 {
        self.cap
    }

    fn level_slots(&self) -> u64 {
        self.level_slots
    }

    fn geo(&self) -> cset::Geo {
        cset::Geo::new(self.nb)
    }

    fn insert_batch_limit(&self) -> usize {
        self.cap.max(1) as usize
    }

    fn clear_level_table(&mut self) -> Result<()> {
        self.level_table.clear();
        Ok(())
    }

    fn expand_span(&mut self, words: &[u64], seed: bool, out: &mut Misses) -> Result<SpanExpand> {
        self.expand_calls += 1;
        if self.fail_expand_on_call == Some(self.expand_calls) {
            bail!("simulated GPU device error mid-level");
        }
        if let Some(prev) = self.last_stale_full_words.take()
            && prev == words
            && self.level_table.is_empty()
        {
            self.stale_retries_seen += 1;
        }
        let had_prior_keys = !self.level_table.is_empty();
        self.kept_cands.clear();
        let mut generated = 0u64;
        let mut added = 0u64;
        let mut err = 0u64;
        for &s in words {
            let emitted = self.source.emits(s, seed);
            if emitted.is_empty() && self.check_deadlock {
                err |= ERR_DEADLOCK;
            }
            for (w, f) in emitted {
                generated += u64::from(!seed);
                if self.level_table.contains(&f) {
                    continue;
                }
                if (self.level_table.len() as u64) >= self.level_slots {
                    err |= ERR_TABLE_FULL;
                    continue;
                }
                self.level_table.insert(f);
                added += 1;
                if (self.kept_cands.len() as u64) < self.cap {
                    self.kept_cands.push((w, f));
                }
            }
        }
        if added > self.cap || err & ERR_TABLE_FULL != 0 {
            if had_prior_keys && err & ERR_TABLE_FULL != 0 {
                self.last_stale_full_words = Some(words.to_vec());
            }
            return Ok(SpanExpand {
                n_cand: added,
                gen_all: generated,
                gen_in: generated,
                added,
                err,
                inv: 0,
                misses_collected: false,
            });
        }
        for &(w, f) in &self.kept_cands {
            if !self.hot.contains(&f) {
                out.words.push(w);
                out.fps.push(f);
            }
        }
        Ok(SpanExpand {
            n_cand: added,
            gen_all: generated,
            gen_in: generated,
            added,
            err,
            inv: 0,
            misses_collected: true,
        })
    }

    fn filter_misses(&mut self, n_cand: u64, out: &mut Misses) -> Result<()> {
        for &(w, f) in self.kept_cands.iter().take(n_cand as usize) {
            if !self.hot.contains(&f) {
                out.words.push(w);
                out.fps.push(f);
            }
        }
        Ok(())
    }

    fn check_chunk(&mut self, words: &[u64]) -> Result<Faults> {
        self.checked.push(words.len());
        let mut f = Faults::default();
        for &w in words {
            let code = ((w >> 32) & 0xff) as u32;
            if code != 0 {
                f.add(Faults {
                    err: ERR_INVARIANT,
                    inv: code,
                });
            }
        }
        self.failed |= f.err != 0;
        Ok(f)
    }

    fn insert_batch(&mut self, _words: &[u64], fps: &[u64]) -> Result<u64> {
        self.inserts += 1;
        if self.failing_writes && self.failed {
            bail!("disk full");
        }
        let fit = fps.len().min(self.room.saturating_sub(self.hot.len()));
        self.hot.extend(&fps[..fit]);
        Ok((fps.len() - fit) as u64)
    }

    fn flush_hot_buckets(
        &mut self,
        _piece: u64,
        f: &mut dyn FnMut(Vec<u64>) -> Result<()>,
    ) -> Result<()> {
        self.flushes += 1;
        f(std::mem::take(&mut self.hot).into_iter().collect())
    }

    fn eval_init(&self, init: &[u64]) -> Result<(Vec<u64>, Vec<u32>)> {
        Ok((init.to_vec(), vec![0; init.len()]))
    }
}

#[test]
fn spill_and_host_compact_overflow_symmetry_and_blind_invariants() {
    const MIN_BATCH: usize = 1 << 16;

    // 1. Repeated single-state overflows drain in bounded batches under --spill
    {
        let dir = tempfile::tempdir().unwrap();
        let init: Vec<u64> = (1..=129).map(|i| i << 8).collect();
        let meta = base_meta(init, vec!["Inv"]);
        let mut adapter = SpillAdapter::new(MockSpill::new(|_| 0..4096, 1024));
        let cfg = SpillConfig {
            dir: dir.path().to_path_buf(),
            ram: 0,
        };
        let res = run_spill(&mut adapter, admit(&meta), &cfg, 2, false).unwrap();
        assert!(matches!(
            res,
            SpillOutcome::SpanLimit(Limit::Span(Full::Candidates))
        ));
        assert_eq!(adapter.dev().checked.iter().sum::<usize>(), 129 * 1024);
    }

    // 2. Failed write after a level failure keeps the failure found first (blinded)
    {
        let dir = tempfile::tempdir().unwrap();
        let mut meta = base_meta(
            vec![1 << 8 | 5, 1 << 8 | 2],
            vec!["I1", "I2", "I3", "I4", "I5"],
        );
        meta.symmetry = true;
        let mut mock = MockSpill::new(|_| 0..MIN_BATCH as u64, MIN_BATCH as u64);
        mock.failing_writes = true;
        let mut adapter = SpillAdapter::new(mock);
        let cfg = SpillConfig {
            dir: dir.path().to_path_buf(),
            ram: 0,
        };
        let res = run_spill(&mut adapter, admit(&meta), &cfg, 2, false).unwrap();
        let SpillOutcome::Stopped(stop) = res else {
            panic!("expected invariant stop");
        };
        assert_eq!((stop.err, stop.inv), (ERR_INVARIANT, 5));
    }

    // 3. Without --spill, a full compact set under SYMMETRY never checks a copy of a lost state
    {
        const BATCH: usize = 4 * MIN_BATCH;
        let mut meta = base_meta(vec![1 << 8, 1 << 8 | 2], vec!["I1", "I2"]);
        meta.symmetry = true;
        let mut mock = MockSpill::new(|_| 0..BATCH as u64, BATCH as u64);
        mock.room = BATCH - 1;
        let mut adapter = SpillAdapter::new(mock);
        let err = run_host_compact(&mut adapter, admit(&meta), 2, false)
            .err()
            .expect("full set stops search");
        let Some(&Limit::SetFull { lost, .. }) = err.downcast_ref::<Limit>() else {
            panic!("expected Limit::SetFull, got {err:#}");
        };
        assert_eq!(lost, 1);
    }

    // 4. Overflow under SYMMETRY never checks a copy of a dropped successor
    {
        fn succ(s: u64) -> Range<u64> {
            if s & 0xff == 0 { 0..4 } else { 3..4 }
        }
        let dir = tempfile::tempdir().unwrap();
        let cfg = SpillConfig {
            dir: dir.path().to_path_buf(),
            ram: 0,
        };
        for init in [vec![1 << 8, 1 << 8 | 2], vec![1 << 8 | 2, 1 << 8]] {
            let mut meta = base_meta(init, vec!["I1", "I2"]);
            meta.symmetry = true;
            let mut a1 = SpillAdapter::new(MockSpill::new(succ, 2));
            let err = run_host_compact(&mut a1, admit(&meta), 2, false)
                .err()
                .unwrap();
            assert_eq!(
                err.downcast_ref::<Limit>(),
                Some(&Limit::Span(Full::Candidates))
            );
            assert!(a1.dev().checked.is_empty());

            let mut a2 = SpillAdapter::new(MockSpill::new(succ, 2));
            let out = run_spill(&mut a2, admit(&meta), &cfg, 2, false).unwrap();
            assert!(matches!(
                out,
                SpillOutcome::SpanLimit(Limit::Span(Full::Candidates))
            ));
            assert!(a2.dev().checked.is_empty());
        }
    }

    // 5. Stale level table hitting ERR_TABLE_FULL clears and retries the same span to completion
    {
        // chunk_size=1, level_slots=5:
        // - State 1<<8 adds 2 keys (fill=2 <= 5/2=2, so level table stays nonempty).
        // - State 2<<8 needs 4 keys (2+4=6 > 5 -> ERR_TABLE_FULL on stale table -> clears table
        //   -> retries state 2<<8 with the exact same span -> all 4 keys fit in 5 slots!).
        // Depth 1 states have s >> 32 != 0 and emit no successors (check_deadlock=false).
        fn two_then_four(s: u64) -> Range<u64> {
            match s {
                x if x == (1 << 8) => 0..2,
                x if x == (2 << 8) => 0..4,
                _ => 0..0,
            }
        }
        let dir = tempfile::tempdir().unwrap();
        let mut meta = base_meta(vec![1 << 8, 2 << 8], vec![]);
        meta.check_deadlock = false;
        let mut mock = MockSpill::new(two_then_four, 16);
        mock.chunk_size = 1;
        mock.level_slots = 5;
        mock.check_deadlock = false;
        let mut adapter = SpillAdapter::new(mock);
        let cfg = SpillConfig {
            dir: dir.path().to_path_buf(),
            ram: 0,
        };
        let out = run_spill(&mut adapter, admit(&meta), &cfg, 1, false).unwrap();
        match out {
            SpillOutcome::Done { totals, .. } => {
                // Seed level emits 2 + 4 = 6 distinct states; depth 1 emits 0.
                assert_eq!(totals.distinct, 6);
            }
            _ => panic!("expected SpillOutcome::Done after stale-table retry"),
        }
        assert_eq!(adapter.dev().stale_retries_seen, 1);
    }

    // 6. A device/IO error after an intermediate fault propagates as Err, never as a spec verdict
    {
        let dir = tempfile::tempdir().unwrap();
        let meta = base_meta(vec![1 << 8 | 1, 2 << 8], vec!["Inv"]);
        let mut mock = MockSpill::new(|_| 0..MIN_BATCH as u64, MIN_BATCH as u64);
        mock.chunk_size = 1;
        // Chunk 1 drains a full batch failing invariant 1 (triggering intermediate `stops()`
        // check), then chunk 2 fails with a simulated GPU error.
        mock.fail_expand_on_call = Some(2);
        let mut adapter = SpillAdapter::new(mock);
        let cfg = SpillConfig {
            dir: dir.path().to_path_buf(),
            ram: 0,
        };
        let err = run_spill(&mut adapter, admit(&meta), &cfg, 1, false)
            .err()
            .expect("GPU device error must propagate, not turn into a spec verdict");
        assert!(
            err.to_string().contains("simulated GPU device error"),
            "{err:#}"
        );
        // Reusing a consumed SpillAdapter is refused rather than silently reading stale hot keys
        let reuse = run_spill(&mut adapter, admit(&meta), &cfg, 1, false)
            .err()
            .expect("reusing SpillAdapter must fail");
        assert!(reuse.to_string().contains("cannot be reused"), "{reuse:#}");
    }

    // 7. A deadlock found after a single-state overflow is preserved beside an earlier invariant
    //    violation so ambiguous GPU levels always route to the CPU for TLC ordering
    {
        fn inv_then_overflow_then_deadlock(s: u64) -> Range<u64> {
            match s >> 8 {
                1 => 0..1,  // emits 1 successor failing invariant 1
                2 => 0..10, // overflows cap=2
                _ => 0..0,  // deadlocks
            }
        }
        let dir = tempfile::tempdir().unwrap();
        let meta = base_meta(vec![1 << 8 | 1, 2 << 8, 3 << 8], vec!["Inv"]);
        let mut mock = MockSpill::new(inv_then_overflow_then_deadlock, 2);
        mock.chunk_size = 1;
        let mut adapter = SpillAdapter::new(mock);
        let cfg = SpillConfig {
            dir: dir.path().to_path_buf(),
            ram: 0,
        };
        let out = run_spill(&mut adapter, admit(&meta), &cfg, 1, false).unwrap();
        let SpillOutcome::Stopped(stop) = out else {
            panic!("expected Stopped with both ERR_INVARIANT and ERR_DEADLOCK");
        };
        assert_ne!(stop.err & ERR_INVARIANT, 0, "{stop:?}");
        assert_ne!(stop.err & ERR_DEADLOCK, 0, "{stop:?}");
    }

    // 8. Reverse GPU order: overflow -> deadlock -> invariant failure must still report BOTH
    //    ERR_DEADLOCK and ERR_INVARIANT even though `tier::search::past_overflow` skips sifting
    //    after recording the deadlock as a late fault
    {
        fn overflow_then_deadlock_then_inv(s: u64) -> Range<u64> {
            match s >> 8 {
                1 => 0..10, // overflows cap=2
                2 => 0..0,  // deadlocks
                _ => 0..1,  // emits 1 successor failing invariant 1
            }
        }
        let dir = tempfile::tempdir().unwrap();
        let meta = base_meta(vec![1 << 8, 2 << 8, 3 << 8 | 1], vec!["Inv"]);
        let mut mock = MockSpill::new(overflow_then_deadlock_then_inv, 2);
        mock.chunk_size = 1;
        let mut adapter = SpillAdapter::new(mock);
        let cfg = SpillConfig {
            dir: dir.path().to_path_buf(),
            ram: 0,
        };
        let out = run_spill(&mut adapter, admit(&meta), &cfg, 1, false).unwrap();
        let SpillOutcome::Stopped(stop) = out else {
            panic!("expected Stopped with both ERR_DEADLOCK and ERR_INVARIANT");
        };
        assert_ne!(stop.err & ERR_DEADLOCK, 0, "{stop:?}");
        assert_ne!(stop.err & ERR_INVARIANT, 0, "{stop:?}");
        assert_ne!(stop.err & ERR_FRONTIER_FULL, 0, "{stop:?}");
        assert_eq!(stop.inv, 1);
    }

    // 9. Single-state candidate or level-table overflow beside a deadlock preserves the exact
    //    capacity bit in both run_host_compact and run_spill (with and without SYMMETRY) so
    //    the CLI settles the incomplete level instead of reporting a bogus Deadlock.
    {
        fn overflow_and_deadlock(s: u64) -> Range<u64> {
            match s >> 8 {
                1 => 0..10, // overflows cap=2 or level_slots=2
                _ => 0..0,  // deadlocks
            }
        }
        let dir = tempfile::tempdir().unwrap();
        let cfg = SpillConfig {
            dir: dir.path().to_path_buf(),
            ram: 0,
        };
        for sym in [false, true] {
            for (cap, level_slots, want_bit, want_full) in [
                (2u64, 1 << 16, ERR_FRONTIER_FULL, Full::Candidates),
                (16u64, 2u64, ERR_TABLE_FULL, Full::LevelTable),
            ] {
                let mut meta = base_meta(vec![1 << 8, 2 << 8], vec!["Inv"]);
                meta.symmetry = sym;

                let mut m1 = MockSpill::new(overflow_and_deadlock, cap);
                m1.chunk_size = 1;
                m1.level_slots = level_slots;
                let mut a1 = SpillAdapter::new(m1);
                if sym {
                    // Under SYMMETRY, once an overflowing single-state span drops orbits
                    // unchecked, later parents are skipped so the capacity limit stops cleanly.
                    let err = run_host_compact(&mut a1, admit(&meta), 1, false)
                        .err()
                        .expect("expected capacity limit for sym host compact");
                    assert_eq!(err.downcast_ref::<Limit>(), Some(&Limit::Span(want_full)));
                } else {
                    let out1 = run_host_compact(&mut a1, admit(&meta), 1, false).unwrap();
                    let HostCompactOutcome::Stopped { stop } = out1 else {
                        panic!("expected Stopped for host compact (sym={sym}, want={want_bit})");
                    };
                    assert_ne!(stop.err & ERR_DEADLOCK, 0, "{stop:?}");
                    assert_ne!(stop.err & want_bit, 0, "{stop:?}");
                }

                let mut m2 = MockSpill::new(overflow_and_deadlock, cap);
                m2.chunk_size = 1;
                m2.level_slots = level_slots;
                let mut a2 = SpillAdapter::new(m2);
                let out2 = run_spill(&mut a2, admit(&meta), &cfg, 1, false).unwrap();
                if sym {
                    assert!(
                        matches!(out2, SpillOutcome::SpanLimit(Limit::Span(f)) if f == want_full),
                        "expected SpanLimit({want_full:?}) for sym spill"
                    );
                } else {
                    let SpillOutcome::Stopped(stop) = out2 else {
                        panic!("expected Stopped for spill (sym={sym}, want={want_bit})");
                    };
                    assert_ne!(stop.err & ERR_DEADLOCK, 0, "{stop:?}");
                    assert_ne!(stop.err & want_bit, 0, "{stop:?}");
                }
            }
        }
    }

    // 10. Under SYMMETRY, a full compact set (Limit::SetFull) beside a deadlock never lets the
    //     deadlock mask the capacity stop in run_host_compact.
    {
        const BATCH: usize = 4 * MIN_BATCH;
        fn fill_set_then_deadlock(s: u64) -> Range<u64> {
            match s >> 8 {
                1 => 0..BATCH as u64,
                _ => 0..0,
            }
        }
        let mut meta = base_meta(vec![1 << 8, 2 << 8], vec!["Inv"]);
        meta.symmetry = true;
        let mut mock = MockSpill::new(fill_set_then_deadlock, BATCH as u64);
        mock.chunk_size = 1;
        mock.room = BATCH - 1;
        let mut adapter = SpillAdapter::new(mock);
        let err = run_host_compact(&mut adapter, admit(&meta), 1, false)
            .err()
            .expect("expected SetFull capacity stop, not later deadlock");
        assert!(
            matches!(err.downcast_ref::<Limit>(), Some(Limit::SetFull { .. })),
            "expected Limit::SetFull, got {err:?}"
        );
    }

    // 11. Under SYMMETRY, if parent A emits an unchecked invariant-violating successor,
    //     parent B deadlocks, and parent C overflows before the pending batch is checked,
    //     both host-compact and --spill must return capacity (SpanLimit) rather than
    //     reporting B's deadlock while A's violation went unchecked
    {
        fn inv_then_deadlock_then_overflow(s: u64) -> Range<u64> {
            match s >> 8 {
                1 => 0..1,  // emits 1 successor failing Inv (stays unchecked in `out`)
                2 => 0..0,  // deadlocks
                _ => 0..10, // overflows cap=2
            }
        }
        let dir = tempfile::tempdir().unwrap();
        let mut meta = base_meta(vec![1 << 8 | 1, 2 << 8, 3 << 8], vec!["Inv"]);
        meta.symmetry = true;
        let cfg = SpillConfig {
            dir: dir.path().to_path_buf(),
            ram: 0,
        };

        let mut mock1 = MockSpill::new(inv_then_deadlock_then_overflow, 2);
        mock1.chunk_size = 1;
        let mut a1 = SpillAdapter::new(mock1);
        let err = run_host_compact(&mut a1, admit(&meta), 1, false)
            .err()
            .expect("host-compact must return capacity when unchecked misses precede deadlock");
        assert_eq!(
            err.downcast_ref::<Limit>(),
            Some(&Limit::Span(Full::Candidates))
        );

        let mut mock2 = MockSpill::new(inv_then_deadlock_then_overflow, 2);
        mock2.chunk_size = 1;
        let mut a2 = SpillAdapter::new(mock2);
        let out = run_spill(&mut a2, admit(&meta), &cfg, 1, false).unwrap();
        assert!(
            matches!(out, SpillOutcome::SpanLimit(Limit::Span(Full::Candidates))),
            "spill must return SpanLimit, not deadlock from B while A's misses went unchecked"
        );
    }
}

/// A 32 by 32 grid whose steps raise one coordinate, so most states have two predecessors on
/// the level before and the last row and column step to themselves
fn grid(s: u64) -> Vec<u64> {
    let (x, y) = (s >> 8, s & 0xff);
    vec![(x + 1).min(31) << 8 | y, x << 8 | (y + 1).min(31)]
}

#[test]
fn plain_compact_and_spilled_searches_count_the_same_states() {
    let fp: FpFn = |s| (s + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    let meta = base_meta(vec![0, 5, 1 << 8], vec![]);

    let dev = MockBfsModel {
        succ: grid,
        fp,
        deadlock: true,
        ..MockBfsModel::default()
    };
    let cfg = PlainConfig {
        max_frontier: 64,
        ..plain_cfg(2048, 2048)
    };
    let plain = run_plain(&dev, admit(&meta), &cfg, Instant::now()).unwrap();
    assert_eq!(plain.stop, None);
    let want = plain.totals;
    assert_eq!(
        (want.init, want.gen_all, want.distinct, want.depth),
        (3, 3 + 2 * 1024, 1024, 58)
    );

    let mut dev = MockDeviceCompact::new(grid, fp, |_| 0, 2048, 2048, 128);
    let cfg = DeviceCompactConfig {
        slots: 2048,
        frontier: 64,
        cands: 128,
        buckets: cset::MIN_NB,
        levels: false,
        progress: None,
    };
    let compact = run_device_compact(&mut dev, admit(&meta), &cfg, Instant::now()).unwrap();
    assert_eq!(compact.stop, None);
    assert_eq!(compact.totals, want, "device compact");

    let chunked = || {
        let mut dev = MockSpill::over(Source::Graph { succ: grid, fp }, 16);
        dev.chunk_size = 12;
        SpillAdapter::new(dev)
    };
    let host = run_host_compact(&mut chunked(), admit(&meta), 2, false).unwrap();
    let HostCompactOutcome::Done { totals, .. } = host else {
        panic!("the host compact search stopped");
    };
    assert_eq!(totals, want, "host compact");

    for ram in [0, 1 << 20] {
        let dir = tempfile::tempdir().unwrap();
        let cfg = SpillConfig {
            dir: dir.path().to_path_buf(),
            ram,
        };
        let spilled = run_spill(&mut chunked(), admit(&meta), &cfg, 2, false).unwrap();
        let SpillOutcome::Done { totals, .. } = spilled else {
            panic!("the spilled search stopped with {ram} bytes of memory");
        };
        assert_eq!(totals, want, "spill with {ram} bytes of memory");
    }
}
