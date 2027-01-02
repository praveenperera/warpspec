//! A layout holds every value a run computes, and not only those some state keeps or the spec
//! text shows beside a prime. Counts are TLC's distinct and generated states and depth

#[path = "support/harness.rs"]
mod harness;

use harness::{AUTO_COLD, counts, json, run};

/// How a spec is checked beside the plain JIT search
#[derive(Clone, Copy, PartialEq, Eq)]
enum Modes {
    /// Also under `--compact`
    All,
    /// Without `--compact`, which a VIEW refuses
    Viewed,
}

/// Checks `name` of `tests/specs/inferred`, whose first layout must hold every value
fn holds(name: &str, modes: Modes, totals: (u64, u64, u64)) {
    let spec = format!("tests/specs/inferred/{name}.tla");
    let spill = tempfile::tempdir().unwrap();
    let spill = spill.path().to_str().unwrap();
    let plain = ["--spill", spill];
    let compact = ["--compact", "65536"];
    let spilled = ["--compact", "65536", "--spill", spill];
    let mut runs = vec![
        ("jit", &[][..]),
        (AUTO_COLD, &[]),
        ("interp", &[]),
        ("jit", &plain),
        ("jit", &["--continue"]),
    ];
    if modes == Modes::All {
        runs.extend([
            ("jit", &compact[..]),
            ("auto", &compact),
            ("auto", &spilled),
        ]);
    }
    for (backend, flags) in runs {
        let mut args = vec!["check", &spec, "--cpu", "--json", "--cpu-backend", backend];
        args.extend_from_slice(flags);
        let out = run(&args);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{args:?}: {v}");
        assert_eq!(counts(&v), totals, "{args:?}");
        assert!(v["auto_widen"].is_null(), "{args:?}: {v}");
        if backend == "jit" {
            assert_eq!(v["cpu_backend"], "jit");
        }
    }
}

/// An action passed to an operator assigns its variables wherever its primes are written
#[test]
fn an_action_passed_to_an_operator_widens_what_it_assigns() {
    for (name, totals) in [
        ("ActCall", (4, 9, 3)),
        ("ActCallDeep", (4, 9, 3)),
        ("ActFun", (16, 33, 7)),
        ("ActIf", (8, 17, 5)),
        ("ActInit", (4, 6, 3)),
        ("ActLambda", (4, 17, 2)),
        ("ActLet", (4, 9, 3)),
        ("ActLetCall", (4, 9, 3)),
        ("ActParam", (4, 17, 3)),
        ("ActSym", (19, 58, 8)),
    ] {
        holds(name, Modes::All, totals);
    }
}

/// A set computed on the way may hold a member no state variable of its sort does
#[test]
fn a_computed_set_holds_members_no_state_keeps() {
    for (name, totals) in [
        ("PickSubset", (20, 30, 4)),
        ("NewRecords", (71, 71, 71)),
        ("NewRecordsSwap", (71, 71, 71)),
        ("NewTuples", (21, 21, 21)),
        ("NewInTuple", (21, 21, 21)),
        ("NewInRecord", (21, 21, 21)),
        ("NewInFun", (8191, 8191, 13)),
        ("NewInSet", (6, 6, 6)),
        ("NewSym", (23, 28, 5)),
    ] {
        holds(name, Modes::All, totals);
    }
    for (name, totals) in [
        ("PickSubsetView", (10, 17, 4)),
        ("NewRecordsView", (71, 71, 71)),
    ] {
        holds(name, Modes::Viewed, totals);
    }
}
