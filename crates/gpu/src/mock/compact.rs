//! The device-resident compact search.

use std::collections::HashSet;
use std::time::Instant;

use warpspec_abi::INV_OVERFLOW;
use warpspec_lir::meta::ModelMeta;
use warpspec_store::cset;

use super::bfs::MockBfsModel;
use super::{FpFn, InvFn, PLAIN, SuccFn, admit, base_meta};
use crate::abi::{
    ERR_DEADLOCK, ERR_ENCODING, ERR_FRONTIER_FULL, ERR_INVARIANT, ERR_SET_FULL, ERR_TABLE_FULL,
    inv_code, inv_key,
};
use crate::bfs::{BfsStats, PlainConfig, run_plain};
use crate::compact::{CompactDevice, DeviceCompactConfig, SetStats, run_device_compact};
use crate::error::SearchError;

pub(super) struct MockDeviceCompact {
    succ: SuccFn,
    fp: FpFn,
    inv: InvFn,
    /// The state whose fingerprint traps
    pub(super) keyless: Option<u64>,
    set_cap: usize,
    table_cap: usize,
    cands_cap: usize,
    set: HashSet<u64>,
    table: HashSet<u64>,
    cur: Vec<u64>,
    cand: Vec<u64>,
    cand_fp: Vec<u64>,
    cand_key: Vec<u64>,
    next: Vec<u64>,
    n_cand: u64,
    stats: BfsStats,
    fstats: SetStats,
    checked_calls: usize,
}

impl MockDeviceCompact {
    pub(super) fn new(
        succ: SuccFn,
        fp: FpFn,
        inv: InvFn,
        set_cap: usize,
        table_cap: usize,
        cands_cap: usize,
    ) -> Self {
        Self {
            succ,
            fp,
            inv,
            keyless: None,
            set_cap,
            table_cap,
            cands_cap,
            set: HashSet::new(),
            table: HashSet::new(),
            cur: Vec::new(),
            cand: Vec::new(),
            cand_fp: Vec::new(),
            cand_key: Vec::new(),
            next: Vec::new(),
            n_cand: 0,
            stats: BfsStats::default(),
            fstats: SetStats::default(),
            checked_calls: 0,
        }
    }

    /// A state's key, or None when evaluating it traps
    fn key(&self, s: u64) -> Option<u64> {
        (self.keyless != Some(s)).then(|| (self.fp)(s))
    }
}

impl CompactDevice for MockDeviceCompact {
    type Error = SearchError;

    fn device_name(&self) -> String {
        "mock-compact".into()
    }

    fn stopped_error(msg: String) -> SearchError {
        SearchError::Stopped(msg)
    }

    fn seed_init(&mut self, meta: &ModelMeta) -> Result<(), SearchError> {
        self.cur = meta.init.clone();
        let p = crate::init_pruned_stats(meta)?;
        self.stats.err = p[0];
        self.stats.inv = inv_code(p[1]);
        Ok(())
    }

    fn expand(&mut self, seed: bool, n: u64) -> Result<(), SearchError> {
        self.cand.clear();
        self.n_cand = 0;
        let inputs: Vec<u64> = self.cur[..n as usize].to_vec();
        let emit = |s: u64, me: &mut Self| {
            let Some(fp) = me.key(s) else {
                me.stats.err |= ERR_ENCODING;
                return;
            };
            if me.table.contains(&fp) {
                return;
            }
            if me.table.len() >= me.table_cap {
                me.stats.err |= ERR_TABLE_FULL;
                return;
            }
            me.table.insert(fp);
            me.n_cand += 1;
            if me.cand.len() < me.cands_cap {
                me.cand.push(s);
            } else {
                me.stats.err |= ERR_FRONTIER_FULL;
            }
        };
        if seed {
            for s in inputs {
                emit(s, self);
            }
        } else {
            for s in inputs {
                let succs = (self.succ)(s);
                if succs.is_empty() {
                    self.stats.err |= ERR_DEADLOCK;
                }
                self.stats.gen_all += succs.len() as u64;
                self.stats.gen_in += succs.len() as u64;
                for t in succs {
                    emit(t, self);
                }
            }
        }
        Ok(())
    }

    fn read_expand_header(&self) -> Result<(u64, u64), SearchError> {
        Ok((self.n_cand, self.stats.err))
    }

    fn zero_next_len(&mut self) -> Result<(), SearchError> {
        self.next.clear();
        Ok(())
    }

    fn filter(&mut self, n_cand: u64) -> Result<u64, SearchError> {
        for &s in &self.cand[..n_cand as usize] {
            if !self.set.contains(&(self.fp)(s)) {
                self.next.push(s);
                self.fstats.added += 1;
            }
        }
        Ok(self.next.len() as u64)
    }

    fn check(&mut self, n_next: u64) -> Result<(), SearchError> {
        if n_next == 0 {
            return Ok(());
        }
        self.checked_calls += 1;
        for &s in &self.next[..n_next as usize] {
            let c = (self.inv)(s);
            if c != 0 {
                self.stats.err |= ERR_INVARIANT;
                self.stats.inv = inv_code(u64::from(inv_key(self.stats.inv).max(inv_key(c))));
            }
        }
        Ok(())
    }

    fn read_stats(&self) -> Result<(BfsStats, SetStats), SearchError> {
        Ok((self.stats, self.fstats))
    }

    fn vinsert(&mut self, n_next: u64) -> Result<SetStats, SearchError> {
        let mut lost = 0u64;
        for &s in &self.next[..n_next as usize] {
            let fp = (self.fp)(s);
            if self.set.len() < self.set_cap {
                self.set.insert(fp);
            } else {
                lost += 1;
            }
        }
        if lost > 0 {
            self.fstats.lost += lost;
            self.fstats.err |= ERR_SET_FULL;
        }
        Ok(self.fstats)
    }

    fn zero_table(&mut self) -> Result<(), SearchError> {
        self.table.clear();
        Ok(())
    }

    fn synchronize(&self) -> Result<(), SearchError> {
        Ok(())
    }

    fn swap_frontiers(&mut self) -> Result<(), SearchError> {
        std::mem::swap(&mut self.cur, &mut self.next);
        self.n_cand = 0;
        Ok(())
    }

    fn eval_init(&self, init: &[u64]) -> Result<(Vec<u64>, Vec<u32>), SearchError> {
        Ok(init
            .iter()
            .map(|&s| {
                self.key(s)
                    .map_or((0, INV_OVERFLOW), |fp| (fp, (self.inv)(s)))
            })
            .unzip())
    }

    fn sym_seed_to_next(&mut self, n_cand: u64) -> Result<(), SearchError> {
        self.next = self.cand[..n_cand as usize].to_vec();
        Ok(())
    }

    fn sym_expand(&mut self, n: u64) -> Result<(), SearchError> {
        self.cand.clear();
        self.cand_fp.clear();
        self.cand_key.clear();
        self.n_cand = 0;
        let inputs: Vec<u64> = self.cur[..n as usize].to_vec();
        // Deliberately expand in REVERSE parent order to simulate GPU warp races.
        for parent_i in (0..inputs.len()).rev() {
            let s = inputs[parent_i];
            let succs = (self.succ)(s);
            if succs.is_empty() {
                self.stats.err |= ERR_DEADLOCK;
            }
            self.stats.gen_all += succs.len() as u64;
            self.stats.gen_in += succs.len() as u64;
            let mut ord = 0u32;
            for t in succs {
                let Some(fp) = self.key(t) else {
                    self.stats.err |= ERR_ENCODING;
                    continue;
                };
                if self.set.contains(&fp) {
                    continue;
                }
                let my_ord = ord;
                ord = ord.saturating_add(1);
                self.n_cand += 1;
                if self.cand.len() < self.cands_cap {
                    self.cand.push(t);
                    self.cand_fp.push(fp);
                    self.cand_key
                        .push(crate::symmetry::pack_key(parent_i as u32, my_ord));
                } else {
                    self.stats.err |= ERR_FRONTIER_FULL;
                }
            }
        }
        Ok(())
    }

    fn sym_read_candidates(&self, n_cand: u64) -> Result<(Vec<u64>, Vec<u64>), SearchError> {
        let n = n_cand as usize;
        Ok((self.cand_fp[..n].to_vec(), self.cand_key[..n].to_vec()))
    }

    fn sym_gather_and_check(&mut self, winners: &[u32]) -> Result<(), SearchError> {
        self.checked_calls += 1;
        self.next.clear();
        for &src in winners {
            let s = self.cand[src as usize];
            let c = (self.inv)(s);
            if c != 0 {
                self.stats.err |= ERR_INVARIANT;
                self.stats.inv = inv_code(u64::from(inv_key(self.stats.inv).max(inv_key(c))));
            }
            self.next.push(s);
        }
        Ok(())
    }
}

#[test]
fn device_compact_counts_and_set_full_and_symmetry_skip() {
    let mut dev = MockDeviceCompact::new(
        |s| if s < 15 { vec![s + 1] } else { vec![s] },
        |s| s + 1,
        |_| 0,
        100,
        100,
        100,
    );
    let meta = base_meta(vec![0], vec![]);
    let cfg = DeviceCompactConfig {
        slots: 100,
        frontier: 100,
        cands: 100,
        buckets: cset::MIN_NB,
        levels: false,
        progress: None,
    };
    let out = run_device_compact(&mut dev, admit(&meta), &cfg, Instant::now()).unwrap();
    assert_eq!(out.stop, None);
    assert_eq!(out.totals.distinct, 16);
    assert_eq!(out.totals.depth, 16);

    // Compact set full stops with "compact set full at depth"
    let mut full_dev = MockDeviceCompact::new(
        |s| if s < 15 { vec![s + 1] } else { vec![s] },
        |s| s + 1,
        |_| 0,
        5,
        100,
        100,
    );
    let err = run_device_compact(&mut full_dev, admit(&meta), &cfg, Instant::now()).unwrap_err();
    assert!(
        err.to_string().contains("compact set full at depth"),
        "{err}"
    );

    // Under SYMMETRY, a candidate overflow skips gather+check so dropped-orbit copies are never checked
    let mut sym_dev = MockDeviceCompact::new(
        |s| if s == 0 { vec![1, 2, 3, 4] } else { vec![s] },
        |s| s + 1,
        |s| if s == 0 { 0 } else { 1 },
        100,
        100,
        2, // forces ERR_FRONTIER_FULL (candidate overflow) at level 1
    );
    let mut sym_meta = base_meta(vec![0], vec!["Inv"]);
    sym_meta.symmetry = true;
    let sym_cfg = DeviceCompactConfig { cands: 2, ..cfg };
    let out = run_device_compact(&mut sym_dev, admit(&sym_meta), &sym_cfg, Instant::now()).unwrap();
    let stop = out.stop.expect("stops on ERR_FRONTIER_FULL");
    assert_eq!(stop.err, ERR_FRONTIER_FULL);
    // Only checked level 0 (init), NOT level 1 where candidates overflowed!
    assert_eq!(sym_dev.checked_calls, 1);

    // Candidate or frontier overflow beside a deadlock preserves ERR_FRONTIER_FULL in stop.err
    // (both with and without SYMMETRY), even if the device did not set ERR_FRONTIER_FULL in fstats.
    for sym in [false, true] {
        let mut dl_dev = MockDeviceCompact::new(
            |s| match s {
                0 => vec![1, 2],
                1 => vec![10, 11, 12, 99], // 4 candidates > cands/frontier=2, dropping 99 (breaks Inv)
                2 => vec![],               // deadlocks
                _ => vec![s],
            },
            |s| s + 1,
            |s| if s == 99 { 1 } else { 0 },
            100,
            100,
            2,
        );
        let mut m = base_meta(vec![0], vec!["Inv"]);
        m.symmetry = sym;
        let tight_cfg = DeviceCompactConfig {
            slots: 100,
            frontier: 2,
            cands: 2,
            buckets: cset::MIN_NB,
            levels: false,
            progress: None,
        };
        let out = run_device_compact(&mut dl_dev, admit(&m), &tight_cfg, Instant::now()).unwrap();
        let stop = out.stop.expect("stops at level 2");
        assert_ne!(stop.err & ERR_FRONTIER_FULL, 0, "sym={sym}: {stop:?}");
        if sym {
            // Under SYMMETRY, an overflowing level skips candidate invariant checks, so
            // run_device_compact reports the capacity stop alone without a later deadlock.
            assert_eq!(stop.err & ERR_DEADLOCK, 0, "sym={sym}: {stop:?}");
            assert_eq!(stop.inv, 0, "sym={sym}: {stop:?}");
        } else {
            assert_ne!(stop.err & ERR_DEADLOCK, 0, "sym={sym}: {stop:?}");
        }
    }

    // Even if `filter` exceeds `cfg.frontier` without setting fstats.err, run_device_compact
    // still ORs ERR_FRONTIER_FULL into stop.err when another error stops the level.
    let mut over_next = MockDeviceCompact::new(
        |s| match s {
            0 => vec![1, 2],
            1 => vec![10, 11, 12, 99], // fits in cands=10, exceeds frontier=2
            2 => vec![],               // sets ERR_DEADLOCK
            _ => vec![s],
        },
        |s| s + 1,
        |s| if s == 99 { 1 } else { 0 },
        100,
        100,
        10,
    );
    let m = base_meta(vec![0], vec!["Inv"]);
    let over_cfg = DeviceCompactConfig {
        slots: 100,
        frontier: 2,
        cands: 10,
        buckets: cset::MIN_NB,
        levels: false,
        progress: None,
    };
    let out = run_device_compact(&mut over_next, admit(&m), &over_cfg, Instant::now()).unwrap();
    let stop = out.stop.expect("stops at level 2");
    assert_ne!(stop.err & ERR_DEADLOCK, 0, "{stop:?}");
    assert_ne!(stop.err & ERR_FRONTIER_FULL, 0, "{stop:?}");
}

#[test]
fn plain_and_compact_symmetry_c2c_tie_breaking_and_asymmetric_inv() {
    // C2c-like model with reverse-order GPU parent expansion:
    // State encoding: (x << 16) | y, where x in {0=a, 1=b, 2=c, 3=d}, y in 1..=64.
    // Init: (c, 1..=64) followed by (d, 1..=64) -> 128 states.
    // Next:
    //   c -> (a, y) and Stay
    //   d -> (b, y) and Stay
    //   a -> Stay (1 succ)
    //   b -> Stay and Extra (2 succs)
    // Perms({a, b}): fp((a, y)) == fp((b, y)).
    // 1-worker TLC order keeps (a, y) for every y ->
    //   Init: 128 distinct, 128 generated
    //   Depth 1: 128*2 = 256 generated, 64 distinct ((a, y))
    //   Depth 2: 64*1 = 64 generated (if (b, y) won, it would be 128!)
    //   Total: 448 generated, 192 distinct, depth 2.
    fn c2c_succ(s: u64) -> Vec<u64> {
        let (x, y) = (s >> 16, s & 0xffff);
        match x {
            2 => vec![y, s],             // c -> (a, y), Stay
            3 => vec![(1 << 16) | y, s], // d -> (b, y), Stay
            0 => vec![s],                // a -> Stay
            1 => vec![s, s],             // b -> Stay, Extra
            _ => unreachable!(),
        }
    }
    fn c2c_fp(s: u64) -> u64 {
        let (x, y) = (s >> 16, s & 0xffff);
        let canon_x = if x == 1 { 0 } else { x };
        ((canon_x << 16) | y) + 1
    }
    // Asymmetric invariant: x != b (holds for (a, y), fails for (b, y)!).
    // Since (c, y) precedes (d, y), 1-worker TLC only visits (a, y) and NEVER fails Inv.
    fn asym_inv(s: u64) -> u32 {
        if (s >> 16) == 1 { 1 } else { 0 }
    }

    let mut init = Vec::with_capacity(128);
    for y in 1..=64u64 {
        init.push((2 << 16) | y); // (c, y)
    }
    for y in 1..=64u64 {
        init.push((3 << 16) | y); // (d, y)
    }
    let mut meta = base_meta(init, vec!["AsymInv"]);
    meta.symmetry = true;

    // 1. Plain BFS with small table + small candidate staging (triggers table growth + span halving!)
    let dev = MockBfsModel {
        succ: c2c_succ,
        fp: c2c_fp,
        inv: asym_inv,
        deadlock: true,
        ..MockBfsModel::default()
    };
    let cfg = PlainConfig {
        slots: 64,
        max_slots: 1024,
        frontier: 128,
        max_frontier: 512,
        batch: 4,
        grow_load: 0.5,
        fourfold_below: 1 << 26,
        ..PLAIN
    };
    let out = run_plain(&dev, admit(&meta), &cfg, Instant::now()).unwrap();
    assert_eq!(
        out.stop, None,
        "asymmetric invariant must hold when (a, y) wins"
    );
    assert_eq!(out.totals.distinct, 192);
    assert_eq!(out.totals.gen_all, 448);
    assert_eq!(out.totals.depth, 2);

    // 2. Device-resident compact BFS with reverse parent expansion
    let mut cdev = MockDeviceCompact::new(c2c_succ, c2c_fp, asym_inv, 512, 512, 512);
    let ccfg = DeviceCompactConfig {
        slots: 512,
        frontier: 512,
        cands: 512,
        buckets: cset::MIN_NB,
        levels: false,
        progress: None,
    };
    let cout = run_device_compact(&mut cdev, admit(&meta), &ccfg, Instant::now()).unwrap();
    assert_eq!(cout.stop, None);
    assert_eq!(cout.totals.distinct, 192);
    assert_eq!(cout.totals.gen_all, 448);
    assert_eq!(cout.totals.depth, 2);

    // 3. Reversing Init order puts (d, y) before (c, y) -> (b, y) wins -> AsymInv MUST fail!
    let mut rev_init = Vec::with_capacity(128);
    for y in 1..=64u64 {
        rev_init.push((3 << 16) | y); // (d, y) first
    }
    for y in 1..=64u64 {
        rev_init.push((2 << 16) | y); // (c, y) second
    }
    let mut rev_meta = base_meta(rev_init, vec!["AsymInv"]);
    rev_meta.symmetry = true;
    let out_fail = run_plain(&dev, admit(&rev_meta), &cfg, Instant::now()).unwrap();
    let stop = out_fail
        .stop
        .expect("when (b, y) comes first, AsymInv must fail");
    assert_eq!((stop.err, stop.inv), (ERR_INVARIANT, 1));
}

#[test]
fn device_compact_symmetry_overflow_never_reports_later_parent_deadlock() {
    // Parent 0 (state 10) emits 3 candidates in 2 orbits, with the first violating Inv;
    // Parent 1 (state 20) deadlocks. With cands = 2, raw candidates overflow before dedup:
    // the search must stop with ERR_FRONTIER_FULL (capacity), NEVER ERR_DEADLOCK!
    let mut dev = MockDeviceCompact::new(
        |s| match s {
            10 => vec![100, 101, 200],
            20 => vec![],
            _ => vec![s],
        },
        |s| match s {
            100 | 101 => 1000,
            _ => s + 1,
        },
        |s| if s == 100 { 1 } else { 0 },
        64,
        64,
        2,
    );
    let mut meta = base_meta(vec![10, 20], vec!["Inv"]);
    meta.symmetry = true;
    let cfg = DeviceCompactConfig {
        slots: 64,
        frontier: 2,
        cands: 2,
        buckets: cset::MIN_NB,
        levels: false,
        progress: None,
    };
    let out = run_device_compact(&mut dev, admit(&meta), &cfg, Instant::now()).unwrap();
    let stop = out.stop.expect("must stop on candidate overflow");
    assert_eq!(
        stop.err, ERR_FRONTIER_FULL,
        "must not mask overflow with deadlock: {stop:?}"
    );
    assert_eq!(stop.inv, 0);
}
