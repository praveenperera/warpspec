//! The Metal runtime against the hand-ported EWD998 (msl/golden_ewd998.metal), whose counts
//! TLC gives for EWD998_N3_safety.cfg: exact distinct, generated and depth
#![cfg(target_os = "macos")]

use warpspec_metal::bfs::{self, Options};
use warpspec_metal::{GOLDEN_EWD998, Model, ModelMeta};

/// Init's states of host/src/shared/ewd998.rs for `n` nodes: every active and color map and token
/// position, counters 0 and a black token with q = 0
fn ewd998_init(n: u32) -> Vec<u64> {
    let put = |s: u64, off: u32, width: u32, v: u64| {
        let m = ((1u64 << width) - 1) << off;
        (s & !m) | ((v << off) & m)
    };
    let mask = (1u64 << n) - 1;
    (0..(1u64 << n) * (1u64 << n) * u64::from(n))
        .map(|k| {
            let mut s = (k & mask) | (((k >> n) & mask) << 5);
            for i in 0..n {
                s = put(s, 10 + 5 * i, 5, 16);
            }
            s = put(s, 50, 3, k >> (2 * n));
            s = put(s, 53, 7, 64);
            put(s, 60, 1, 1)
        })
        .collect()
}

fn golden(n: u32) -> Model {
    let init = ewd998_init(n);
    Model {
        meta: ModelMeta {
            dropped_checks: false,
            name: format!("golden_ewd998_n{n}"),
            words: 1,
            init_generated: init.len() as u64,
            init,
            check_deadlock: false,
            invariant_names: vec!["Inv".into()],
            inv_eval_error: 1 << 30,
            inv_overflow: 1 << 29,
            liveness: None,
            runtime: None,
            invariant_failed: false,
            pruned: Default::default(),
            init_at: Vec::new(),
            tlc_action_ids: Vec::new(),
            symmetry: false,
            view: false,
            view_init_error: false,
            inv_one_code: false,
            dense_key_bits: 0,
            int_bits: 64,
        },
        msl: GOLDEN_EWD998.to_string(),
        defines: vec![("EWD_N".into(), n.to_string())],
        pipeline_cache: None,
    }
}

#[test]
fn golden_ewd998_n3_matches_tlc() {
    let opts = Options::fixed(22, 1 << 20);
    let out = bfs::run(&golden(3), &opts).expect("search");
    assert_eq!(out.stop, None);
    assert_eq!(
        (out.totals.distinct, out.totals.gen_all, out.totals.depth),
        (1_520_618, 11_238_019, 59),
        "{:?}",
        out.totals
    );
    // the same search again: a fresh table must give the same counts
    let again = bfs::run(&golden(3), &opts).expect("search");
    assert_eq!(again.totals, out.totals);
}

/// A table too small for the state space reports itself full rather than a wrong count
/// when it may not grow
#[test]
fn golden_ewd998_n3_reports_a_full_table() {
    let opts = Options::fixed(18, 1 << 20);
    let out = bfs::run(&golden(3), &opts).expect("search");
    let stop = out.stop.expect("a stop");
    assert_ne!(stop.err & bfs::ERR_TABLE_FULL, 0, "{stop:?}");
}

/// A table that may grow ends with the same counts from any start: from 2^18 slots it
/// grows before levels that would fill it, and with the load trigger off (`grow_load` 2.0)
/// only after a level filled it, which then runs again
#[test]
fn golden_ewd998_n3_grows_its_table_exactly() {
    for grow_load in [0.5, 2.0] {
        let opts = Options {
            max_slots_log2: 24,
            grow_load,
            ..Options::fixed(18, 1 << 20)
        };
        let out = bfs::run(&golden(3), &opts).expect("search");
        assert_eq!(out.stop, None, "grow_load {grow_load}");
        assert_eq!(
            (out.totals.distinct, out.totals.gen_all, out.totals.depth),
            (1_520_618, 11_238_019, 59),
            "grow_load {grow_load}: {:?}",
            out.grows
        );
        assert!(out.slots_log2 > 18, "{:?}", out.grows);
        // the load trigger grows ahead of every fill; without it every growth is a refill
        let refills = out.grows.iter().filter(|g| g[3] == true).count();
        if grow_load < 1.0 {
            assert_eq!(refills, 0, "{:?}", out.grows);
        } else {
            assert_eq!(refills, out.grows.len(), "{:?}", out.grows);
        }
    }
}

/// EWD998 N = 4: 248,006,200 states and a 4 GiB table; `cargo test -- --ignored`
#[test]
#[ignore]
fn golden_ewd998_n4_matches_tlc() {
    let opts = Options::fixed(29, 1 << 25);
    let out = bfs::run(&golden(4), &opts).expect("search");
    eprintln!(
        "N=4: {:?} search {:.3} s gpu {:.3} s compile {:.3} s setup {:.3} s",
        out.totals, out.seconds, out.gpu_s, out.compile_s, out.setup_s
    );
    assert_eq!(out.stop, None);
    assert_eq!(
        (out.totals.distinct, out.totals.gen_all, out.totals.depth),
        (248_006_200, 2_696_907_118, 104)
    );
}
