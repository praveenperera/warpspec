//! A split may replace current-state reads, but a primed LET still reads the
//! successor, even when both uses share the same definition

use crate::harness::{closing, counts, json, repo, run};
use crate::support::{BACKENDS, arg};

/// TLC: 4 states generated, 2 distinct, depth 1 (results/tlc/regress/split_prime-w1.log), in
/// every storage mode
#[test]
fn a_split_domain_keeps_its_definition_for_primed_reads() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill).to_string();
    let tla = repo().join("specs/regress/SplitPrime.tla");
    let cfg = repo().join("specs/regress/SplitPrime.cfg");
    let modes: [&[&str]; 3] = [
        &[],
        &["--compact", "16"],
        &[
            "--compact",
            "16",
            "--slots",
            "64",
            "--spill",
            &spill,
            "--spill-ram",
            "0",
        ],
    ];
    for backend in BACKENDS {
        for (i, mode) in modes.iter().enumerate() {
            if i == 2 {
                // each spilling run starts from an empty directory
                let _ = std::fs::remove_dir_all(&spill);
            }
            let mut args = vec![
                "check",
                arg(&tla),
                arg(&cfg),
                "--cpu",
                "--threads",
                "1",
                "--cpu-backend",
                backend,
                "--json",
            ];
            args.extend_from_slice(mode);
            let out = run(&args);
            let v = json(&out);
            let at = format!("{backend} {mode:?}");
            assert_eq!(out.status.code(), Some(0), "{at}: {v}");
            assert_eq!(counts(&v), (2, 4, 1), "{at}: {v}");
        }
    }
}

#[test]
fn changing_the_primed_guard_changes_both_initial_states() {
    let dir = tempfile::tempdir().unwrap();
    let spec = include_str!("../../specs/regress/SplitPrime.tla");
    for (guard, exit, totals) in [("D' = {1}", 0, (2, 4, 1)), ("D' = {0}", 11, (2, 2, 1))] {
        let (tla, cfg) = crate::support::write_spec(
            dir.path(),
            "SplitPrime",
            &spec.replace("D' = {1}", guard),
            include_str!("../../specs/regress/SplitPrime.cfg"),
        );
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let (code, v) = crate::support::check(&tla, &cfg, backend, &[]);
            assert_eq!(code, Some(exit), "{backend}: {v}");
            assert_eq!(counts(&v), totals);
            assert_eq!(closing(&v)["init"], 2, "{backend}: {v}");
            assert!(v["error"].is_null());
            if exit == 11 {
                assert_eq!(v["trace"].as_array().unwrap().len(), 1);
                assert_eq!(v["trace"][0]["vars"]["s"], serde_json::json!([0]));
            } else {
                assert!(v["trace"].is_null());
            }
        }
    }
}
