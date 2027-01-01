//! `--fp128`: a search keyed on 128-bit fingerprints must end as the 64-bit search does on
//! every model whose 64-bit fingerprints do not collide, with the same verdict, counts, trace
//! and liveness pass, and the compact set, which keeps 64-bit keys, must refuse it

mod support;

use support::{Counts, End, Job, Ran, fresh, listing, path};
use warpspec_abi::wire::claim::{DfidExit, Search, SearchExit};

/// Runs `job` keyed on 64 bits and then on 128: both must end the same way with the same
/// counts, whatever index each kept, and the runs come back in that order
fn same(name: &str, job: &Job) -> (Ran, Ran) {
    let (narrow, wide) = (job.run(), job.clone().flags(&["--fp128"]).run());
    assert_eq!(wide.end(), narrow.end(), "{name}");
    assert_eq!(wide.counts(), narrow.counts(), "{name}");
    assert_eq!(wide.index()["kind"], "wide", "{name}");
    assert_ne!(narrow.index()["kind"], "wide", "{name}");
    (narrow, wide)
}

fn safety(model: &str) -> Job {
    Job::new(model).request(|r| r.liveness = false).workers(4)
}

#[test]
fn wide_keys_match_the_plain_search_on_the_committed_models() {
    // TLC v1.8.0: results/tlc/lm-c6-w24.log and ewd998big-n2-w8.log; then SYMMETRY and VIEW
    let passing: [(&str, Counts); 5] = [
        ("lm_c6", (724_274, 2_729_079, 61)),
        ("ewd998big_n2", (16_354, 83_308, 35)),
        ("sym_sparse", (7, 13, 3)),
        ("sym_wide_split", (24, 27, 17)),
        ("german_cmp", (1107, 3281, 19)),
    ];
    for (model, want) in passing {
        assert_eq!(same(model, &safety(model)).0.passed(), want, "{model}");
    }
    // a limit counts states, whatever their keys' width
    let fixed = safety("ewd998big_n2").flags(&["--slots", "65536"]);
    assert_eq!(same("ewd998big_n2 fixed", &fixed).0.passed(), (16_354, 83_308, 35));
}

#[test]
fn wide_keys_match_the_plain_counterexamples() {
    for (model, want, states) in [
        ("trace_diehard", "invariant NotSolved", 7),
        ("trace_hanoi", "invariant NotSolved", 32),
        ("trace_deadlock", "deadlock", 3),
        ("trace_samelevel", "invariant Inv", 62),
        ("view_init_inv", "invariant Inv", 1),
    ] {
        let (narrow, _) = same(model, &safety(model));
        let (what, trace) = narrow.safety();
        assert_eq!((what.as_str(), trace.len()), (want, states), "{model}");
    }
}

#[test]
fn wide_keys_match_the_plain_liveness_pass_in_memory_and_in_files() {
    for (model, holds) in [("live_counter", true), ("live_strong", true), ("live_weak", false), ("live_unfair", false), ("live_loop", false)] {
        let job = Job::new(model).workers(4);
        let (narrow, wide) = same(model, &job);
        match narrow.end() {
            End::Pass => assert!(holds, "{model}"),
            End::Lasso(_) => assert!(!holds, "{model}"),
            other => panic!("{model}: {other:?}"),
        }
        for field in ["states", "edges", "checks", "fairness"] {
            assert_eq!(wide.liveness()[field], narrow.liveness()[field], "{model}: {field}");
        }
        // the same pass with its graph spilled to files, the map's runs keyed on 128 bits
        let dir = fresh("fp128", model);
        let spilled = job.flags(&["--fp128", "--spill", path(&dir), "--spill-ram", "0"]).run();
        assert_eq!(spilled.liveness()["spilled"], true, "{model}");
        assert_eq!((spilled.end(), spilled.counts()), (narrow.end(), narrow.counts()), "{model}");
    }
}

/// A one-word model whose word is its own key searches with a dense bitmap on 64 bits, where
/// `--fp128` keeps a table and must still end the same way
#[test]
fn wide_keys_keep_the_table_where_64_bits_go_dense() {
    let (narrow, _) = same("ewd998big_n2", &safety("ewd998big_n2"));
    assert_eq!(narrow.index()["kind"], "bitmap");
    let (narrow, _) = same("trace_diehard", &safety("trace_diehard"));
    assert_eq!(narrow.index()["kind"], "bitmap");
    assert_eq!(narrow.counts().0, 14);
}

#[test]
fn wide_keys_match_the_plain_search_under_dfid() {
    for (model, want) in [("trace_diehard", "NotSolved"), ("trace_deadlock", "Deadlock")] {
        let job = safety(model).request(|r| r.search = Search::Dfid { bound: 10.try_into().unwrap(), max_set_size: 1_000_000.try_into().unwrap() });
        let (narrow, wide) = (job.run(), job.clone().flags(&["--fp128"]).run());
        assert_eq!(wide.claim.outcome(), narrow.claim.outcome(), "{model}");
        let SearchExit::Dfid(exit) = narrow.claim.outcome() else { panic!("{model}: {:?}", narrow.claim) };
        assert!(!matches!(exit, DfidExit::Finished { .. }), "{model}: {exit:?}");
        assert!(format!("{exit:?}").contains(want), "{model}: {exit:?}");
    }
}

#[test]
fn the_compact_set_refuses_wide_keys() {
    let dir = fresh("fp128", "refusals");
    for spill in [&[][..], &["--spill", path(&dir), "--spill-ram", "0"]] {
        let why = safety("lm_c6").flags(&["--fp128", "--compact", "131072"]).flags(spill).refused();
        assert!(why.contains("'--fp128' cannot be used with '--compact <COMPACT>'"), "{why}");
    }
    assert_eq!(listing(&dir), [""; 0]);
}
