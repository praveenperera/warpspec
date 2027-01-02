//! A layout holds every value a run computes, and not only those some state keeps or the spec
//! text shows beside a prime. Counts are TLC's distinct and generated states and depth

#[path = "support/harness.rs"]
mod harness;

use harness::{AUTO_COLD, counts, json, run};

/// Checks `name` of `tests/specs/inferred`, whose first layout must hold every value
fn holds(name: &str, totals: (u64, u64, u64)) {
    let spec = format!("tests/specs/inferred/{name}.tla");
    let spill = tempfile::tempdir().unwrap();
    let spill = spill.path().to_str().unwrap();
    let plain = ["--spill", spill];
    let compact = ["--compact", "65536"];
    let spilled = ["--compact", "65536", "--spill", spill];
    let runs = [
        ("jit", &[][..]),
        (AUTO_COLD, &[]),
        ("interp", &[]),
        ("jit", &plain),
        ("jit", &["--continue"]),
        ("jit", &compact),
        ("auto", &compact),
        ("auto", &spilled),
    ];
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
        holds(name, totals);
    }
}
