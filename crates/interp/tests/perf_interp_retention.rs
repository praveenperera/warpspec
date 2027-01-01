//! What the interpreter's search holds from one state to the next: the closures its states
//! need, and one copy of each value they share

use std::fs;
use std::sync::atomic::{AtomicUsize, Ordering};

use warpspec_interp::{Limits, Options, Report, Verdict, check};

/// Checks `body`, whose definitions end with `Init`, `Next` and `Inv`
fn run_spec(body: &str, cfg: &str, workers: u32, limits: Limits) -> Report {
    static CASE: AtomicUsize = AtomicUsize::new(0);
    let dir = std::env::temp_dir().join(format!(
        "warpspec_retention_{}_{}",
        std::process::id(),
        CASE.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir_all(&dir).unwrap();
    let spec = dir.join("Retention.tla");
    let config = spec.with_extension("cfg");
    fs::write(&spec, format!("---- MODULE Retention ----\n{body}\n====\n")).unwrap();
    fs::write(
        &config,
        format!("INIT Init\nNEXT Next\nINVARIANT Inv\n{cfg}"),
    )
    .unwrap();
    let options = Options {
        workers,
        ..Options::default()
    };
    let report = check(&spec, &config, &options, limits);
    fs::remove_dir_all(dir).unwrap();
    report.unwrap()
}

/// The most resident memory the process has held, where the system reports it
fn peak_resident_kib() -> Option<u64> {
    let status = fs::read_to_string("/proc/self/status").ok()?;
    let peak = status.lines().find_map(|l| l.strip_prefix("VmHWM:"))?;
    peak.trim().strip_suffix(" kB")?.parse().ok()
}

/// Passed with these generated and distinct states, to this depth
fn assert_passed(report: &Report, counts: (u64, u64, u64)) {
    assert_eq!(report.verdict, Verdict::Passed);
    let stats = &report.stats;
    assert_eq!((stats.generated, stats.distinct, stats.depth), counts);
}

fn run(next: &str, invariant: &str, limit: u32, workers: u32, counts: (u64, u64, u64)) {
    let report = run_spec(
        &format!(
            r"EXTENDS Integers
VARIABLE x
Wrap(f) == <<f>>
Inv == {invariant}
Init == x = 0
Next == {next}"
        ),
        "",
        workers,
        Limits {
            max_distinct: Some(u64::from(limit)),
            ..Limits::default()
        },
    );
    assert_passed(&report, counts);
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

/// Functions the cfg's VIEW leaves unfingerprinted stay unbuilt in the states that hold them,
/// each needed when its state is expanded a level of 300 states later
#[test]
fn kept_states_keep_the_functions_they_hold() {
    for workers in [1, 4] {
        let report = run_spec(
            r"EXTENDS Integers
VARIABLES x, f
Init == x \in 0..299 /\ f = [i \in 1..3 |-> x + i]
Next == /\ x < 900 /\ f[1] = x + 1
        /\ x' = x + 300
        /\ f' = <<[i \in 1..3 |-> x + 300 + i]>>[1]
View == x
Inv == f[3] = x + 3",
            "VIEW View\nCHECK_DEADLOCK FALSE\n",
            workers,
            Limits::default(),
        );
        assert_passed(&report, (1200, 1200, 4));
    }
}

/// Every state writes its set of 512 members out again, in the state and in its VIEW. A copy
/// a state takes 100 MB on one thread and 40 MB on two
#[test]
fn a_view_search_holds_each_set_its_states_repeat_once() {
    let members = |x: &str| {
        let members: Vec<String> = (0..512).rev().map(|i| format!("({x} % 2) + {i}")).collect();
        members.join(", ")
    };
    let spec = format!(
        r"EXTENDS Integers
VARIABLES x, s
Init == x \in 0..3999 /\ s = {{{}}}
Next == x < 8000 /\ x' = x + 4000 /\ s' = {{{}}}
View == <<x, s>>
Inv == (x % 2) + 7 \in s",
        members("x"),
        members("x'")
    );
    for workers in [1, 2] {
        let before = peak_resident_kib();
        let report = run_spec(
            &spec,
            "VIEW View\nCHECK_DEADLOCK FALSE\n",
            workers,
            Limits::default(),
        );
        assert_passed(&report, (12000, 12000, 3));
        if let (Some(before), Some(after)) = (before, peak_resident_kib()) {
            let grew = after - before;
            assert!(grew < 24 << 10, "{workers} workers grew {grew} KiB");
        }
    }
}
