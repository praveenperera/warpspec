//! Exercise closure reclamation through the interpreter search.

use std::fs;
use warpspec_interp::{Limits, Options, Verdict, check};

fn run(next: &str, invariant: &str, limit: u32, workers: u32, counts: (u64, u64, u64)) {
    let dir = std::env::temp_dir().join(format!(
        "warpspec_retention_{}_{}",
        std::process::id(),
        std::thread::current().name().unwrap()
    ));
    fs::create_dir_all(&dir).unwrap();
    let spec = dir.join("Retention.tla");
    let cfg = spec.with_extension("cfg");
    fs::write(
        &spec,
        format!(
            r"---- MODULE Retention ----
EXTENDS Integers
VARIABLE x
Wrap(f) == <<f>>
Inv == {invariant}
Init == x = 0
Next == {next}
====
"
        ),
    )
    .unwrap();
    fs::write(&cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
    let options = Options {
        workers,
        ..Options::default()
    };
    let limits = Limits {
        max_distinct: Some(u64::from(limit)),
        ..Limits::default()
    };
    let report = check(&spec, &cfg, &options, limits);
    fs::remove_dir_all(dir).unwrap();
    let report = report.unwrap();
    assert_eq!(report.verdict, Verdict::Passed);
    assert_eq!(
        (
            report.stats.generated,
            report.stats.distinct,
            report.stats.depth
        ),
        counts
    );
}

#[test]
fn a_suspended_next_walk_can_reuse_its_function_after_an_invariant() {
    for workers in [1, 4] {
        run(
            r"LET f == Wrap([j \in {1} |-> x]) IN \E n \in 1..64 :
                   x' = (f[1][1] + n) % 64",
            r"Wrap([j \in {1} |-> x])[1][1] = x",
            64,
            workers,
            (4097, 64, 2),
        );
    }
}

#[test]
fn wrapped_and_inline_functions_agree_over_a_chain() {
    for invariant in [
        r"Wrap([j \in {1} |-> x])[1][1] = x",
        r"<<[j \in {1} |-> x]>>[1][1] = x",
    ] {
        run(
            "x' = IF x < 999 THEN x + 1 ELSE x",
            invariant,
            1000,
            1,
            (1001, 1000, 1000),
        );
    }
}
