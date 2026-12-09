//! A set filter over `[D -> S]` whose domain `D` is a LET of the current state splits into one
//! case per value `D` may hold, each binding `D` to that value. A primed read of `D` in the
//! filter's predicate then read the current value, where TLC evaluates `D'` from the
//! definition in the next state, and the check reported a deadlock TLC does not; a filter
//! that reads a prime no longer splits

use crate::harness::{counts, json, repo, run};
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
