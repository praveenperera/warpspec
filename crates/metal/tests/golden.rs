//! The Metal runtime against the hand-ported EWD998 (msl/golden_ewd998.metal), whose counts
//! TLC gives for EWD998_N3_safety.cfg: exact distinct, generated and depth
#![cfg(target_os = "macos")]

use warpspec_lir::admission::Admitted;
use warpspec_metal::Model;
use warpspec_metal::bfs::{self, Options};

fn golden(n: u32) -> Model {
    Model::golden_ewd998(n).expect("valid golden_ewd998 node count")
}

#[test]
fn golden_ewd998_n3_matches_tlc() {
    let opts = Options::fixed(22, 1 << 20);
    let out = bfs::run(Admitted::check(&golden(3)).unwrap(), &opts).expect("search");
    assert_eq!(out.stop, None);
    assert_eq!(
        (out.totals.distinct, out.totals.gen_all, out.totals.depth),
        (1_520_618, 11_238_019, 59),
        "{:?}",
        out.totals
    );
    // the same search again: a fresh table must give the same counts
    let again = bfs::run(Admitted::check(&golden(3)).unwrap(), &opts).expect("search");
    assert_eq!(again.totals, out.totals);
}

/// A table too small for the state space reports itself full rather than a wrong count
/// when it may not grow
#[test]
fn golden_ewd998_n3_reports_a_full_table() {
    let opts = Options::fixed(18, 1 << 20);
    let out = bfs::run(Admitted::check(&golden(3)).unwrap(), &opts).expect("search");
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
        let out = bfs::run(Admitted::check(&golden(3)).unwrap(), &opts).expect("search");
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
    let out = bfs::run(Admitted::check(&golden(4)).unwrap(), &opts).expect("search");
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
