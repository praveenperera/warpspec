//! The spill tier on the CPU: a compact set of 16 buckets (about 100 states) moves to sorted
//! runs early in every search, and `--spill-ram 0` starts there and puts every run and state in
//! a file. Counts, verdicts and counterexamples must match TLC's and the search in memory

mod support;

use support::{Counts, End, Job, Ran, fresh, listing, path};

/// A run of `model` on four workers with every spill path of the visited set forced, whose
/// files must go when it ends
fn forced(model: &str, slots: u64, ram: u64) -> Ran {
    let dir = fresh("spill", &format!("{model}-{ram}"));
    let flags = ["--compact", "16", "--slots", &slots.to_string(), "--spill", path(&dir), "--spill-ram", &ram.to_string()];
    let ran = Job::new(model).workers(4).flags(&flags).run();
    assert_eq!(listing(&dir), Vec::<String>::new(), "{model} --spill-ram {ram}");
    ran
}

#[test]
fn forced_spills_keep_tlc_counts() {
    const ROOMY: u64 = 1 << 30;
    // TLC v1.8.0: results/tlc/ewd998big-n2-w8.log, lm-c6-w24.log and kvs-safety-small-w8.log
    let cases: [(&str, u64, &[u64], Counts); 3] = [
        ("ewd998big_n2", 64, &[0, 64 << 10, ROOMY], (16_354, 83_308, 35)),
        ("lm_c6", 64, &[0, ROOMY], (724_274, 2_729_079, 61)),
        ("kvs_small", 256, &[0], (3_409_605, 56_349_379, 23)),
    ];
    for (model, slots, rams, want) in cases {
        for &ram in rams {
            let ran = forced(model, slots, ram);
            assert_eq!(ran.passed(), want, "{model} --spill-ram {ram}");
            let index = ran.index();
            assert_eq!(index["kind"], "spill", "{model}: {index}");
            let (flushes, files) = (index["flushes"].as_u64().unwrap(), index["file_runs"].as_u64().unwrap());
            assert!(ram == ROOMY || flushes > 0, "{model} --spill-ram {ram}: {index}");
            match ram {
                0 => assert!(files > 0, "{model}: {index}"),
                ROOMY => assert_eq!(files, 0, "{model}: {index}"),
                _ => {}
            }
        }
    }
}

#[test]
fn forced_spills_stop_where_the_search_in_memory_stops() {
    // the failure each fixture's TLC log reports
    // trace_pruned_init fails on an initial state CONSTRAINT prunes, which TLC checks, and
    // spill_all_pruned prunes every initial state, so no state is ever expanded
    for (model, want) in [
        ("trace_diehard", "invariant NotSolved"),
        ("trace_deadlock", "deadlock"),
        ("trace_twoinv", "invariant B"),
        ("trace_pruned_init", "invariant Low"),
        ("spill_all_pruned", "invariant Inv"),
    ] {
        let memory = Job::new(model).workers(4).run();
        let spilled = forced(model, 64, 0);
        let (what, trace) = memory.safety();
        assert_eq!(what, want, "{model}");
        assert!(!trace.is_empty(), "{model}");
        assert_eq!(spilled.end(), memory.end(), "{model}");
        assert_eq!(spilled.counts(), memory.counts(), "{model}");
    }
}

/// The kinds of temporal answer a liveness model below gives
#[derive(Clone, Copy, Debug, PartialEq)]
enum Live {
    Holds,
    Lasso,
    Property,
}

#[test]
fn forced_liveness_spills_match_the_graph_in_memory() {
    // passing properties under weak and strong fairness, lassos on a cycle and on stuttering,
    // and properties that fail on a step or an initial state
    for (model, want) in [
        ("live_counter", Live::Holds),
        ("live_term", Live::Holds),
        ("live_strong", Live::Holds),
        ("live_ewd998_atd", Live::Holds),
        ("live_review_enabled", Live::Holds),
        ("live_strong_only", Live::Lasso),
        ("live_weak", Live::Lasso),
        ("live_unfair", Live::Lasso),
        ("live_loop", Live::Lasso),
        ("live_idle", Live::Lasso),
        ("live_eachdone", Live::Lasso),
        ("live_stayslow", Live::Lasso),
        ("live_anglestutter", Live::Lasso),
        ("live_review_mixed", Live::Property),
        ("live_counter_action", Live::Property),
        ("live_counter_init", Live::Property),
        ("live_action_order", Live::Property),
    ] {
        let dir = fresh("spill", &format!("live-{model}"));
        for fp128 in [&[][..], &["--fp128"]] {
            let job = Job::new(model).workers(4).flags(fp128);
            let memory = job.run();
            let spilled = job.flags(&["--spill", path(&dir), "--spill-ram", "0"]).run();
            let end = memory.end();
            let got = match &end {
                End::Pass => Live::Holds,
                End::Lasso(_) => Live::Lasso,
                End::Property { .. } => Live::Property,
                End::Safety { .. } | End::Paused | End::Stopped(_) => panic!("{model}: {end:?}"),
            };
            assert_eq!(got, want, "{model}");
            assert_eq!(spilled.end(), end, "{model} {fp128:?}");
            assert_eq!(spilled.counts(), memory.counts(), "{model} {fp128:?}");
            // a search that stopped before the graph was whole may have recorded no graph
            if want != Live::Property {
                assert_eq!(memory.liveness()["spilled"], false, "{model} {fp128:?}");
                let live = spilled.liveness();
                assert_eq!((&live["spilled"], &live["ram_budget"]), (&true.into(), &0.into()), "{model} {fp128:?}");
                assert!(live["spill_bytes"].as_u64().unwrap() > 0, "{model} {fp128:?}: {live}");
                for field in ["states", "edges", "checks", "fairness"] {
                    assert_eq!(live[field], memory.liveness()[field], "{model} {fp128:?}: {field}");
                }
            }
            assert_eq!(listing(&dir), Vec::<String>::new(), "{model} {fp128:?}");
        }
    }
}

#[test]
fn a_bad_liveness_budget_stops_only_the_searches_that_record_a_graph() {
    let bad = |model: &str| Job::new(model).env("WARPSPEC_LIVE_SPILL_RAM", "lots");
    let End::Stopped(stop) = bad("live_counter").run().end() else { panic!("a bad budget was accepted") };
    let why = serde_json::to_string(&stop).unwrap();
    assert!(why.contains(r#"WARPSPEC_LIVE_SPILL_RAM: expected a byte count such as 512M or 64G, not \"lots\""#), "{why}");
    // TLC v1.8.0: results/tlc/ewd998big-n2-w8.log
    assert_eq!(bad("ewd998big_n2").run().passed(), (16_354, 83_308, 35));
}
