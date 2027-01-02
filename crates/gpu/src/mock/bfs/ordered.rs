//! Which state of a class a search keeps under `SYMMETRY` or `VIEW`, and what stops it.

use std::time::{Duration, Instant};

use warpspec_lir::meta::{InitCutoff, Stop};

use super::super::{PLAIN, admit, base_meta};
use super::MockBfsModel;
use crate::abi::{ERR_INVARIANT, ERR_TABLE_FULL};
use crate::bfs::{PlainConfig, run_plain};

#[test]
fn plain_bfs_symmetry_dedups_init_and_respects_first_representative() {
    // Under SYMMETRY, states 0 and 1 share orbit fingerprint (s >> 1 == 0).
    // State 0 passes Inv, state 1 would fail Inv (code 1), so ordered seeding keeps state 0
    // and never checks state 1, yielding init_distinct == 1 and no violation!
    let dev = MockBfsModel {
        succ: |s| vec![s],
        fp: |s| (s >> 1) + 1,
        inv: |s| if s & 1 == 1 { 1 } else { 0 },
        deadlock: true,
        ..MockBfsModel::default()
    };
    let mut meta = base_meta(vec![0, 1, 2, 3], vec!["Inv"]);
    meta.symmetry = true;
    let cfg = PlainConfig {
        slots: 16,
        max_slots: 64,
        frontier: 8,
        max_frontier: 64,
        batch: 4,
        grow_load: 0.5,
        fourfold_below: 1 << 26,
        ..PLAIN
    };
    let out = run_plain(&dev, admit(&meta), &cfg, Instant::now()).unwrap();
    assert_eq!(out.stop, None);
    assert_eq!(out.totals.init, 2);
    assert_eq!(out.totals.distinct, 2);
}

#[test]
fn plain_bfs_view_dup_init_selects_earliest_init_state() {
    // State encoding: (x << 4) | h, with VIEW = x so fp = (s >> 4) + 1.
    // Init has x = 0, h in 0..8 (all sharing VIEW = 0).
    // Only h = 0 reaches x = 2; h = 1..7 stop at x = 1.
    let succ = |s: u64| {
        let x = s >> 4;
        let h = s & 0xf;
        if h == 0 {
            if x < 2 {
                vec![((x + 1) << 4) | h]
            } else {
                vec![]
            }
        } else if x < 1 {
            vec![((x + 1) << 4) | h]
        } else {
            vec![]
        }
    };
    let fp = |s: u64| (s >> 4) + 1;
    let init: Vec<u64> = (0..8).collect();
    let cfg = PlainConfig {
        slots: 16,
        max_slots: 64,
        frontier: 16,
        max_frontier: 64,
        batch: 4,
        grow_load: 0.5,
        fourfold_below: 1 << 26,
        ..PLAIN
    };

    // Case A: Inv == x < 2. Init state 0 (0, 0) wins VIEW=0 and reaches (2, 0), violating Inv;
    // Init states 1..7 stop at x = 1 and would NOT violate Inv.
    let dev_a = MockBfsModel {
        succ,
        fp,
        inv: |s| if (s >> 4) >= 2 { 1 } else { 0 },
        deadlock: false,
        ..MockBfsModel::default()
    };
    let mut meta_a = base_meta(init.clone(), vec!["Inv"]);
    meta_a.check_deadlock = false;
    meta_a.view = true;
    let out_a = run_plain(&dev_a, admit(&meta_a), &cfg, Instant::now()).unwrap();
    assert_eq!(out_a.stop, Some(Stop::new(ERR_INVARIANT, 1)));
    assert_eq!(out_a.totals.init, 1);
    assert_eq!(out_a.totals.distinct, 3);
    assert_eq!(out_a.totals.gen_all, 10);

    // Case B: Inv == h = 0. Init state 0 (0, 0) wins VIEW=0 and passes; Init states 1..7 fail.
    let dev_b = MockBfsModel {
        succ,
        fp,
        inv: |s| if (s & 0xf) != 0 { 1 } else { 0 },
        deadlock: false,
        ..MockBfsModel::default()
    };
    let out_b = run_plain(&dev_b, admit(&meta_a), &cfg, Instant::now()).unwrap();
    assert_eq!(out_b.stop, None);
    assert_eq!(out_b.totals.init, 1);
    assert_eq!(out_b.totals.distinct, 3);
    assert_eq!(out_b.totals.gen_all, 10);
    assert_eq!(out_b.totals.depth, 3);

    // Depth-0 Init fail: Inv == h != 0. Init state 0 (0, 0) wins and fails at depth 0;
    // Init states 1..7 would pass.
    let dev_fail0 = MockBfsModel {
        succ: |s| vec![s],
        fp,
        inv: |s| if (s & 0xf) == 0 { 1 } else { 0 },
        deadlock: false,
        ..MockBfsModel::default()
    };
    let out_fail0 = run_plain(&dev_fail0, admit(&meta_a), &cfg, Instant::now()).unwrap();
    assert_eq!(
        out_fail0.stop,
        Some(Stop::in_init(
            ERR_INVARIANT,
            1,
            InitCutoff {
                generated: 1,
                distinct: 1,
            },
        ))
    );
    assert_eq!(out_fail0.totals.distinct, 1);
    assert_eq!(out_fail0.totals.depth, 0);
    assert_eq!(out_fail0.totals.init, 0);
}

#[test]
fn plain_bfs_view_asym_selects_earliest_parent_and_succ_ord() {
    // State encoding: (x << 8) | (y << 4) | h, with VIEW = <<x, y>> so fp = (s >> 4) + 1.
    // Level 0: (0, 0, 0).
    // Level 1: (1, y, 0) for y in 0..8.
    // Level 2: each (1, y, 0) emits (2, 0, y) then (2, 0, y + 8) — all 16 collide on <<2, 0>>.
    // Level 3: (2, 0, 0) -> (3, 0, 0); (2, 0, 1..15) stutter.
    let succ = |s: u64| {
        let x = (s >> 8) & 0xf;
        let y = (s >> 4) & 0xf;
        let h = s & 0xf;
        match x {
            0 => (0..8).map(|ny| (1 << 8) | (ny << 4)).collect(),
            1 => vec![(2 << 8) | y, (2 << 8) | (y + 8)],
            2 if h == 0 => vec![3 << 8],
            2 => vec![s],
            _ => vec![],
        }
    };
    let fp = |s: u64| (s >> 4) + 1;
    let mut meta = base_meta(vec![0], vec!["Inv"]);
    meta.check_deadlock = false;
    meta.view = true;
    let cfg = PlainConfig {
        slots: 32,
        max_slots: 128,
        frontier: 16,
        max_frontier: 64,
        batch: 4,
        grow_load: 0.5,
        fourfold_below: 1 << 26,
        ..PLAIN
    };

    // Case A: Inv == x < 3. Earliest winner (parent=0, succ_ord=0) -> (2,0,0) advances to
    // (3,0,0) and violates Inv; all 15 later candidates would stutter and never violate.
    let dev_a = MockBfsModel {
        succ,
        fp,
        inv: |s| if ((s >> 8) & 0xf) >= 3 { 1 } else { 0 },
        deadlock: false,
        ..MockBfsModel::default()
    };
    let out_a = run_plain(&dev_a, admit(&meta), &cfg, Instant::now()).unwrap();
    assert_eq!(out_a.stop, Some(Stop::new(ERR_INVARIANT, 1)));
    assert_eq!(out_a.totals.distinct, 11);
    assert_eq!(out_a.totals.gen_all, 26);

    // Case B: Inv == h = 0. Earliest winner (2,0,0) passes; all 15 later candidates fail Inv.
    let dev_b = MockBfsModel {
        succ,
        fp,
        inv: |s| if (s & 0xf) != 0 { 1 } else { 0 },
        deadlock: false,
        ..MockBfsModel::default()
    };
    let out_b = run_plain(&dev_b, admit(&meta), &cfg, Instant::now()).unwrap();
    assert_eq!(out_b.stop, None);
    assert_eq!(out_b.totals.distinct, 11);
    assert_eq!(out_b.totals.gen_all, 26);
    assert_eq!(out_b.totals.depth, 4);
}

#[test]
fn plain_bfs_view_init_error_stops_after_init_even_with_growth_trigger() {
    // Next would fail Inv at depth 1, which view_init_error must never reach.
    let dev = MockBfsModel {
        succ: |_| vec![99],
        fp: |s| s + 1,
        inv: |s| if s == 99 { 1 } else { 0 },
        deadlock: true,
        ..MockBfsModel::default()
    };
    let mut meta = base_meta(vec![0, 1, 2, 3], vec!["Inv"]);
    meta.view = true;
    meta.view_init_error = true;
    let cfg = PlainConfig {
        slots: 8,
        max_slots: 32,
        frontier: 8,
        max_frontier: 32,
        batch: 4,
        grow_load: 0.25, // triggers pause after 2 states (Init has 4)
        fourfold_below: 1 << 26,
        max_in_flight: 2,
        progress_every: Duration::ZERO,
        levels: false,
        progress: None,
        log2_grows: true,
        log_post_level: true,
    };
    let out = run_plain(&dev, admit(&meta), &cfg, Instant::now()).unwrap();
    let cut = InitCutoff {
        generated: 4,
        distinct: 4,
    };
    assert_eq!(out.stop, Some(Stop::init_view(cut)));
    assert_eq!(out.totals.distinct, 4);
}

#[test]
fn plain_symmetry_fixed_frontier_one_handles_duplicate_orbit_from_single_parent() {
    // Fixed --frontier 1: single parent 0 emits two members (10 and 11) of the SAME new orbit.
    // The deduplicated next frontier has size 1 (fits in --frontier 1!), so it must succeed.
    let dev = MockBfsModel {
        succ: |s| if s == 0 { vec![10, 11] } else { vec![s] },
        fp: |s| if s == 0 { 1 } else { 2 },
        inv: |_| 0,
        deadlock: true,
        ..MockBfsModel::default()
    };
    let mut meta = base_meta(vec![0], vec![]);
    meta.symmetry = true;
    let cfg = PlainConfig {
        slots: 16,
        max_slots: 16,
        frontier: 1,
        max_frontier: 1,
        batch: 4,
        grow_load: 0.5,
        fourfold_below: 1 << 26,
        ..PLAIN
    };
    let out = run_plain(&dev, admit(&meta), &cfg, Instant::now()).unwrap();
    assert_eq!(out.stop, None);
    assert_eq!(out.totals.distinct, 2);
    assert_eq!(out.totals.gen_all, 4); // 1 init + 2 from 0 + 1 self-loop from 10
    assert_eq!(out.totals.depth, 2); // depth 1 = Init (state 0), depth 2 = state 10
}

#[test]
fn plain_symmetry_terminal_table_full_never_masks_with_later_parent_deadlock() {
    // Fixed table of 2 slots holds Init {10, 20} (2 distinct states, 0 slots left).
    // At level 1: Parent 0 (state 10) emits winner 100 (violates Inv, dropped by ERR_TABLE_FULL);
    // Parent 1 (state 20) deadlocks. Because Parent 0's winner could not be checked, the search
    // must report ERR_TABLE_FULL alone, NEVER ERR_DEADLOCK!
    let dev = MockBfsModel {
        succ: |s| match s {
            10 => vec![100],
            20 => vec![],
            _ => vec![s],
        },
        fp: |s| s + 1,
        inv: |s| if s == 100 { 1 } else { 0 },
        deadlock: true,
        ..MockBfsModel::default()
    };
    let mut meta = base_meta(vec![10, 20], vec!["Inv"]);
    meta.symmetry = true;
    let cfg = PlainConfig {
        slots: 2,
        max_slots: 2,
        frontier: 8,
        max_frontier: 8,
        batch: 4,
        grow_load: 0.5,
        fourfold_below: 1 << 26,
        ..PLAIN
    };
    let out = run_plain(&dev, admit(&meta), &cfg, Instant::now()).unwrap();
    let stop = out
        .stop
        .expect("fixed 2-slot table stops on ERR_TABLE_FULL");
    assert_eq!(
        stop.err, ERR_TABLE_FULL,
        "must report capacity alone, not later parent's deadlock: {stop:?}"
    );
    assert_eq!(stop.inv, 0);

    // Reverse mixed case: fixed 4-slot table holds 3 Init states (1 slot left).
    // Parent 0 (state 10) deadlocks; Parent 1 (state 20) emits 2 distinct states both violating
    // Inv (1 fits, 1 hits ERR_TABLE_FULL). Must report ERR_TABLE_FULL alone, never hiding
    // Parent 0's deadlock behind Parent 1's partial commit invariant failure!
    let dev2 = MockBfsModel {
        succ: |s| match s {
            10 => vec![],
            20 => vec![100, 101],
            _ => vec![s],
        },
        fp: |s| s + 1,
        inv: |s| if s >= 100 { 1 } else { 0 },
        deadlock: true,
        ..MockBfsModel::default()
    };
    let mut meta2 = base_meta(vec![10, 20, 30], vec!["Inv"]);
    meta2.symmetry = true;
    let cfg2 = PlainConfig {
        slots: 4,
        max_slots: 4,
        ..cfg
    };
    let out2 = run_plain(&dev2, admit(&meta2), &cfg2, Instant::now()).unwrap();
    let stop2 = out2
        .stop
        .expect("mixed deadlock + partial commit overflow stops on capacity");
    assert_eq!(
        stop2.err, ERR_TABLE_FULL,
        "must report capacity alone, not partial-commit invariant over earlier deadlock: {stop2:?}"
    );
    assert_eq!(stop2.inv, 0);
}
