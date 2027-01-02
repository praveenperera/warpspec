//! Growth, refill and restart where equal keys are equal states.

use std::time::{Duration, Instant};

use super::super::{PLAIN, admit, base_meta};
use super::MockBfsModel;
use crate::abi::{ERR_DEADLOCK, ERR_FRONTIER_FULL, ERR_INVARIANT, ERR_TABLE_FULL};
use crate::bfs::{PlainConfig, run_plain};
use crate::error::SearchError;

#[test]
fn plain_bfs_exact_and_pipelined_match_counts() {
    // Chain 0 -> 1 -> ... -> 20 with branching to 100+x
    let dev = MockBfsModel {
        succ: |s| {
            if s < 20 {
                vec![s + 1, 100 + s]
            } else {
                vec![s]
            }
        },
        fp: |s| s.wrapping_mul(0x9e37_79b9_7f4a_7c15),
        inv: |_| 0,
        deadlock: true,
        ..MockBfsModel::default()
    };
    let meta = base_meta(vec![0], vec![]);
    for (max_in_flight, log2_grows) in [(1, false), (2, true)] {
        let cfg = PlainConfig {
            slots: 16,
            max_slots: 256,
            frontier: 8,
            max_frontier: 64,
            batch: 4,
            grow_load: 0.5,
            fourfold_below: 1 << 26,
            max_in_flight,
            progress_every: Duration::ZERO,
            levels: false,
            progress: None,
            log2_grows,
            log_post_level: max_in_flight > 1,
        };
        let out = run_plain(&dev, admit(&meta), &cfg, Instant::now()).unwrap();
        assert_eq!(out.stop, None);
        // 0..=20 (21 states) + 100..=119 (20 states) = 41 distinct states
        assert_eq!(out.totals.distinct, 41);
        assert_eq!(out.totals.init, 1);
        assert_eq!(out.totals.depth, 21);
        assert!(!out.table_grows.is_empty());
    }
}

#[test]
fn plain_bfs_table_full_refill_and_fixed_stop() {
    let dev = MockBfsModel {
        succ: |s| if s < 30 { vec![s + 1] } else { vec![s] },
        fp: |s| s + 1,
        inv: |_| 0,
        deadlock: true,
        ..MockBfsModel::default()
    };
    let meta = base_meta(vec![0], vec![]);

    // Fixed tiny table stops with ERR_TABLE_FULL
    let fixed = PlainConfig {
        slots: 8,
        max_slots: 8,
        frontier: 16,
        max_frontier: 16,
        batch: 4,
        grow_load: 2.0,
        fourfold_below: 1 << 26,
        ..PLAIN
    };
    let out = run_plain(&dev, admit(&meta), &fixed, Instant::now()).unwrap();
    let stop = out.stop.expect("fixed table stops on ERR_TABLE_FULL");
    assert_ne!(stop.err & ERR_TABLE_FULL, 0);

    // Growable table with proactive growth disabled (grow_load=2.0) refills on ERR_TABLE_FULL
    let refill = PlainConfig {
        max_slots: 128,
        ..fixed
    };
    let out = run_plain(&dev, admit(&meta), &refill, Instant::now()).unwrap();
    assert_eq!(out.stop, None);
    assert_eq!(out.totals.distinct, 31);
    assert!(
        out.table_grows.iter().all(|g| g[3] == true),
        "every growth should be a forced refill: {:?}",
        out.table_grows
    );
}

/// A search starts only on a device with room for its first buffers, takes half of a growth
/// that does not fit, and ends with a full table once no growth fits
#[test]
fn device_memory_bounds_the_first_buffers_and_each_growth() {
    // 8 slots and two frontiers of 16 states take 40 words
    let device = |mem_words| MockBfsModel {
        succ: |s| if s < 30 { vec![s + 1] } else { vec![s] },
        fp: |s| s + 1,
        inv: |_| 0,
        deadlock: true,
        mem_words,
        ..MockBfsModel::default()
    };
    let meta = base_meta(vec![0], vec![]);
    let cfg = PlainConfig {
        slots: 8,
        max_slots: 128,
        ..PLAIN
    };
    let run = |mem_words| run_plain(&device(mem_words), admit(&meta), &cfg, Instant::now());

    let refused = run(39).expect_err("the first buffers do not fit");
    assert!(matches!(refused, SearchError::Capacity(_)), "{refused}");

    // the old table and a new one of 32 slots fit side by side
    let roomy = run(72).unwrap();
    assert_eq!(roomy.stop, None);
    assert_eq!(roomy.totals.distinct, 31);
    assert_eq!(roomy.slots, 32);

    let tight = run(56).unwrap();
    assert_eq!(tight.slots, 16);
    assert_eq!(tight.table_grows.len(), 1);
    let stop = tight.stop.expect("a full table that cannot grow");
    assert_ne!(stop.err & ERR_TABLE_FULL, 0);
}

#[test]
fn plain_bfs_frontier_overflow_restarts_with_larger_frontier() {
    // State 0 fans out to 20 states in level 1. With frontier=8, front_at(8, 64)=2,
    // so level 0 (n=1 < 2) does not pause, and level 1 overflows 8 -> restarts at 32!
    let dev = MockBfsModel {
        succ: |s| if s == 0 { (1..=20).collect() } else { vec![s] },
        fp: |s| s + 1,
        inv: |_| 0,
        deadlock: true,
        ..MockBfsModel::default()
    };
    let meta = base_meta(vec![0], vec![]);
    let cfg = PlainConfig {
        slots: 64,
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
    assert_eq!(out.totals.distinct, 21);
    assert_eq!(out.frontier_restarts.len(), 1);
    assert_eq!(out.frontier_restarts[0][1], 32);
    assert_eq!(out.frontier, 64);

    let mut ordered = meta.clone();
    ordered.symmetry = true;
    let restarted = run_plain(&dev, admit(&ordered), &cfg, Instant::now()).unwrap();
    assert_eq!(restarted.stop, None);
    assert_eq!(restarted.frontier_restarts.len(), 1);
    assert_eq!(restarted.totals.init, 1);
    assert_eq!(restarted.totals.distinct, 21);
    assert_eq!(restarted.totals.gen_all, 41);
    assert_eq!(restarted.totals.widest, 20);
    assert_eq!(restarted.totals.depth, 2);

    // With frontier=4, front_at(4, 64)=1, so level 0 proactively grows the frontier in place.
    let proactive = PlainConfig { frontier: 4, ..cfg };
    let out2 = run_plain(&dev, admit(&meta), &proactive, Instant::now()).unwrap();
    assert_eq!(out2.stop, None);
    assert_eq!(out2.totals.distinct, 21);
    assert!(!out2.frontier_grows.is_empty());
}

#[test]
fn plain_bfs_restarts_and_refills_when_table_and_frontier_overflow_beside_deadlock() {
    // Level 0: state 0 -> level 1: states 1 and 2.
    // Level 2: state 1 emits 10..=29 (overflowing initial slots=16 and frontier=8) plus state 99
    // which breaks Inv (skipped when ERR_TABLE_FULL triggers); state 2 deadlocks.
    let dev = MockBfsModel {
        succ: |s| match s {
            0 => vec![1, 2],
            1 => (10..=29).chain(std::iter::once(99)).collect(),
            2 => vec![],
            _ => vec![s],
        },
        fp: |s| s + 1,
        inv: |s| if s == 99 { 1 } else { 0 },
        deadlock: true,
        ..MockBfsModel::default()
    };
    let meta = base_meta(vec![0], vec!["Inv"]);

    // With frontier=12, front_at(12, 64)=3 > 2, so level 1 (n=2) does not proactively grow the
    // frontier and level 2 overflows BOTH slots=16 and frontier=12 beside ERR_DEADLOCK.
    let growing = PlainConfig {
        slots: 16,
        max_slots: 128,
        frontier: 12,
        max_frontier: 64,
        batch: 4,
        grow_load: 2.0,
        fourfold_below: 1 << 26,
        ..PLAIN
    };
    let out = run_plain(&dev, admit(&meta), &growing, Instant::now()).unwrap();
    let stop = out
        .stop
        .expect("stops once level 2 finishes with complete checks");
    assert_eq!(stop.err & ERR_TABLE_FULL, 0, "{stop:?}");
    assert_ne!(stop.err & ERR_DEADLOCK, 0, "{stop:?}");
    assert_ne!(stop.err & ERR_INVARIANT, 0, "{stop:?}");
    assert_eq!(stop.inv, 1);
    assert!(!out.frontier_restarts.is_empty());
    assert!(!out.table_grows.is_empty());

    // With fixed sizes, the stop retains both capacity bits beside ERR_DEADLOCK so the CLI
    // knows invariant checks were skipped.
    let fixed = PlainConfig {
        max_slots: 16,
        max_frontier: 12,
        ..growing
    };
    let out = run_plain(&dev, admit(&meta), &fixed, Instant::now()).unwrap();
    let stop = out.stop.expect("fixed search stops");
    assert_ne!(stop.err & ERR_TABLE_FULL, 0, "{stop:?}");
    assert_ne!(stop.err & ERR_FRONTIER_FULL, 0, "{stop:?}");
    assert_ne!(stop.err & ERR_DEADLOCK, 0, "{stop:?}");
}
