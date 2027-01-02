//! `--continue` reports the invariants TLC's `-continue` reports: every invariant an initial
//! state fails, whether the CONSTRAINT keeps or prunes it, and on a later state only the
//! first in the cfg's order that fails. A run without `--continue` stops on the first
//! failure in Init's order alone

use std::path::Path;
use std::process::Command;

use serde_json::Value;

use crate::harness::{SelectCpu, cache_dir, counts, json, repo, run, stdout};
use crate::support::{BACKENDS, arg, write_spec};

fn refused(v: &Value, code: Option<i32>) {
    assert_eq!(code, Some(1), "{v}");
    assert_eq!(v["result"], "stopped", "{v}");
    assert_eq!(v["error"]["reason"], "unsupported", "{v}");
    for key in [
        "stats",
        "trace",
        "violation",
        "violations",
        "invariants_before_stop",
    ] {
        assert!(v[key].is_null(), "{key}: {v}");
    }
    assert_eq!(v["prints"], serde_json::json!([]));
}

/// x counts 0..3 from `init`; First and Second both fail at x = 1, Third at x = 2, and
/// `small` is the CONSTRAINT, when there is one
fn spec(name: &str, init: &str, small: bool) -> (String, String) {
    let tla = format!(
        "---- MODULE {name} ----
EXTENDS Naturals
VARIABLE x
Init == {init}
Next == x < 3 /\\ x' = x + 1
First == x # 1
Second == x # 1
Third == x # 2
Small == x < 1
====
"
    );
    let constraint = if small { "CONSTRAINT Small\n" } else { "" };
    let cfg = format!(
        "INIT Init\nNEXT Next\n{constraint}INVARIANT First\nINVARIANT Second\nINVARIANT Third\nCHECK_DEADLOCK FALSE\n"
    );
    (tla, cfg)
}

/// Each failure `--continue` lists: its invariant, how many states failed it, the least
/// depth of one and the `x`s of its trace
type Failures = Vec<(String, u64, u64, Vec<i64>)>;

fn check(dir: &Path, name: &str, init: &str, small: bool, backend: &str, extra: &[&str]) -> Value {
    let (tla, cfg) = spec(name, init, small);
    let (spec, conf) = write_spec(dir, name, &tla, &cfg);
    let mut args = vec![
        "check",
        arg(&spec),
        arg(&conf),
        "--cpu",
        "--cpu-backend",
        backend,
        "--json",
    ];
    args.extend_from_slice(extra);
    let out = run(&args);
    let v = json(&out);
    assert_eq!(
        out.status.code(),
        Some(12),
        "{name} {backend} {extra:?}: {v}"
    );
    v
}

fn xs(trace: &Value) -> Vec<i64> {
    trace
        .as_array()
        .unwrap_or_else(|| panic!("a trace: {trace}"))
        .iter()
        .map(|s| s["vars"]["x"].as_i64().expect("x"))
        .collect()
}

fn failures(v: &Value) -> Failures {
    v["violations"]
        .as_array()
        .unwrap_or_else(|| panic!("violations: {v}"))
        .iter()
        .map(|f| {
            let n = |k: &str| f[k].as_u64().unwrap_or_else(|| panic!("{k}: {f}"));
            (
                f["name"].as_str().expect("a name").to_string(),
                n("states"),
                n("depth"),
                match &f["trace"] {
                    Value::Null => Vec::new(),
                    trace => xs(trace),
                },
            )
        })
        .collect()
}

fn f(name: &str, states: u64, depth: u64, trace: &[i64]) -> (String, u64, u64, Vec<i64>) {
    (name.to_string(), states, depth, trace.to_vec())
}

/// TLC 2026.11.28 and 2026.12.01 (`-continue -workers 1`) on each case: the invariants it
/// reports, in order, its `(distinct, generated, depth)` counts, and the trace a stopping run
/// gives
#[test]
fn continue_reports_what_tlc_continue_reports() {
    struct Case {
        name: &'static str,
        init: &'static str,
        small: bool,
        counts: (u64, u64, u64),
        want: Failures,
        stop: &'static [i64],
    }
    let dir = tempfile::tempdir().expect("temp dir");
    let cases = [
        // a kept successor failing First and Second: First, then Third one level deeper
        Case {
            name: "TwoKept",
            init: "x = 0",
            small: false,
            counts: (4, 4, 4),
            want: vec![f("First", 1, 2, &[0, 1]), f("Third", 1, 3, &[0, 1, 2])],
            stop: &[0, 1],
        },
        // a pruned successor failing both: First alone
        Case {
            name: "TwoPruned",
            init: "x = 0",
            small: true,
            counts: (1, 2, 1),
            want: vec![f("First", 1, 2, &[0, 1])],
            stop: &[0, 1],
        },
        // a kept initial state failing both: each, then Third
        Case {
            name: "TwoKeptInit",
            init: "x \\in {0, 1}",
            small: false,
            counts: (4, 5, 3),
            want: vec![
                f("First", 1, 1, &[1]),
                f("Second", 1, 1, &[1]),
                f("Third", 1, 2, &[1, 2]),
            ],
            stop: &[1],
        },
        // a pruned initial state failing both: each, and First again on the pruned
        // successor x = 1 of x = 0
        Case {
            name: "TwoPrunedInit",
            init: "x \\in {0, 1}",
            small: true,
            counts: (1, 3, 1),
            want: vec![f("First", 2, 1, &[1]), f("Second", 1, 1, &[1])],
            stop: &[1],
        },
    ];
    for c in cases {
        for b in BACKENDS.into_iter().chain(["interp"]) {
            let v = check(dir.path(), c.name, c.init, c.small, b, &["--continue"]);
            assert_eq!(counts(&v), c.counts, "{} {b}: {v}", c.name);
            assert_eq!(failures(&v), c.want, "{} {b}: {v}", c.name);
            let v = check(dir.path(), c.name, c.init, c.small, b, &[]);
            assert_eq!(v["violation"]["property"], "First", "{} {b}: {v}", c.name);
            assert_eq!(xs(&v["trace"]), c.stop, "{} {b}: {v}", c.name);
        }
    }
}

/// Two of three initial states are one state under SYMMETRY, and both fail the invariant.
/// TLC `-continue` counts the second copy as generated, keeps the first alone and reports it
/// once: 3 generated, 2 distinct
#[test]
fn a_symmetric_copy_of_an_initial_state_is_not_reported_again() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, conf) = write_spec(
        dir.path(),
        "SymInitCont",
        "---- MODULE SymInitCont ----
EXTENDS TLC
CONSTANTS a, b
VARIABLE x
S == Permutations({a, b})
Init == x \\in {{a}, {b}, {}}
Next == FALSE /\\ UNCHANGED x
Inv == x = {}
====
",
        "INIT Init\nNEXT Next\nCONSTANTS a = a b = b\nSYMMETRY S\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    for b in BACKENDS.into_iter().chain(["interp"]) {
        let out = run(&[
            "check",
            arg(&spec),
            arg(&conf),
            "--cpu",
            "--cpu-backend",
            b,
            "--json",
            "--continue",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{b}: {v}");
        assert_eq!(counts(&v), (2, 3, 1), "{b}: {v}");
        let found = v["violations"].as_array().expect("the violations");
        assert_eq!(found.len(), 1, "{b}: {v}");
        assert_eq!(found[0]["name"], "Inv", "{b}: {v}");
        assert_eq!(found[0]["states"], 1, "{b}: {v}");
        assert_eq!(
            found[0]["trace"][0]["vars"],
            serde_json::json!({"x": ["a"]}),
            "{b}: {v}"
        );
    }
}

/// An evaluation error in an initial state's invariant — whether the CONSTRAINT prunes or
/// keeps that initial state — stops TLC `-continue` inside Init with exit 75, without
/// checking later invariants or initial states or expanding Next, without printing an
/// Init-completion line, and with the distinct initial states still left on the queue. TLC
/// names the state that violates First but none for the division by zero (verified against TLC 2026.11.28 `-workers 1 -continue`)
#[test]
fn an_initial_invariant_error_stops_init_under_continue() {
    struct Case {
        name: &'static str,
        constraint: Option<&'static str>,
        invs: &'static str,
        counts: (u64, u64, u64),
        cont_exit: i32,
        stop_exit: i32,
    }
    let dir = tempfile::tempdir().expect("temp dir");
    let cases = [
        // x = 1 pruned, fails First then divides by zero in Bad: TLC exits 75 (2 gen, 1 dist)
        Case {
            name: "PrunedError",
            constraint: Some("x # 1"),
            invs: "First Bad Last",
            counts: (1, 2, 1),
            cont_exit: 75,
            stop_exit: 12,
        },
        // x = 1 kept (no CONSTRAINT), fails First then divides by zero in Bad: 2 gen, 2 dist
        Case {
            name: "KeptError",
            constraint: None,
            invs: "First Bad Last",
            counts: (2, 2, 1),
            cont_exit: 75,
            stop_exit: 12,
        },
        // x = 0 pruned, x = 1 kept by CONSTRAINT, fails First then Bad: 2 gen, 1 dist
        Case {
            name: "KeptErrorConstrained",
            constraint: Some("x # 0"),
            invs: "First Bad Last",
            counts: (1, 2, 1),
            cont_exit: 75,
            stop_exit: 12,
        },
        // only Bad configured on pruned x = 1: check --continue also exits 75
        Case {
            name: "PrunedOnlyBad",
            constraint: Some("x # 1"),
            invs: "Bad",
            counts: (1, 2, 1),
            cont_exit: 75,
            stop_exit: 75,
        },
        // only Bad configured on kept x = 1: check --continue also exits 75
        Case {
            name: "KeptOnlyBad",
            constraint: None,
            invs: "Bad",
            counts: (2, 2, 1),
            cont_exit: 75,
            stop_exit: 75,
        },
    ];

    for c in cases {
        let (name, constraint, invs, want_counts, cont_exit, stop_exit) = (
            c.name,
            c.constraint,
            c.invs,
            c.counts,
            c.cont_exit,
            c.stop_exit,
        );
        let small = constraint
            .map(|c| format!("Small == {c}\n"))
            .unwrap_or_default();
        let tla = format!(
            "---- MODULE {name} ----
EXTENDS Integers
VARIABLE x
Init == x \\in 0..2
Next == UNCHANGED x
{small}First == x # 1
Bad == IF x = 1 THEN (1 \\div (x - 1) = 1) ELSE TRUE
Last == x # 1
====
"
        );
        let con_cfg = if constraint.is_some() {
            "CONSTRAINT Small\n"
        } else {
            ""
        };
        let cfg =
            format!("INIT Init\nNEXT Next\n{con_cfg}INVARIANTS {invs}\nCHECK_DEADLOCK FALSE\n");
        let (spec, conf) = write_spec(dir.path(), name, &tla, &cfg);
        let has_first = invs.contains("First");
        let want_failures = if has_first {
            vec![f("First", 1, 1, &[1]), f("Bad", 1, 1, &[])]
        } else {
            vec![f("Bad", 1, 1, &[])]
        };

        for b in BACKENDS.into_iter().chain(["interp"]) {
            // `warpspec check --continue`
            let out = run(&[
                "check",
                arg(&spec),
                arg(&conf),
                "--cpu",
                "--cpu-backend",
                b,
                "--continue",
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(cont_exit), "{name} {b}: {v}");
            assert_eq!(
                crate::harness::continued_counts(&v),
                want_counts,
                "{name} {b}: {v}"
            );
            assert_eq!(failures(&v), want_failures, "{name} {b}: {v}");

            // `warpspec tlc -continue`: TLC exits 75 in Init with no Init-completion line and
            // distinct states left on the queue
            let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
                .args([
                    "tlc",
                    "-workers",
                    "1",
                    "-continue",
                    "-config",
                    arg(&conf),
                    arg(&spec),
                ])
                .env("WARPSPEC_CACHE_DIR", cache_dir())
                .env("WARPSPEC_NO_GPU", "1")
                .cpu_backend_env(b)
                .current_dir(repo())
                .output()
                .expect("run warpspec tlc");
            let text = stdout(&out);
            assert_eq!(
                out.status.code(),
                Some(75),
                "{name} {b} tlc -continue:\n{text}\n{}",
                String::from_utf8_lossy(&out.stderr)
            );
            assert!(
                !text.contains("Finished computing initial states"),
                "{name} {b}: Init did not finish:\n{text}"
            );
            assert!(
                text.contains("Evaluating invariant Bad failed on an initial state"),
                "{name} {b}:\n{text}"
            );
            if has_first {
                assert!(
                    text.contains("Error: Invariant First is violated by the initial state:"),
                    "{name} {b}:\n{text}"
                );
            }
            assert!(
                !text.contains("Invariant Last"),
                "{name} {b}: Last should not be checked after Bad:\n{text}"
            );
            let (dist, gen_n, depth) = want_counts;
            let stats_line = format!(
                "{gen_n} states generated, {dist} distinct states found, {dist} states left on queue."
            );
            assert!(text.contains(&stats_line), "{name} {b}:\n{text}");
            assert!(
                text.contains(&format!(
                    "The depth of the complete state graph search is {depth}."
                )),
                "{name} {b}:\n{text}"
            );

            // normal stopping `warpspec check`
            let out = run(&[
                "check",
                arg(&spec),
                arg(&conf),
                "--cpu",
                "--cpu-backend",
                b,
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(stop_exit), "{name} {b} stop: {v}");
            if has_first {
                assert_eq!(xs(&v["trace"]), vec![1], "{name} {b} stop: {v}");
                assert_eq!(v["violation"]["property"], "First", "{name} {b} stop: {v}");
            } else {
                // a stopping module error reports the evaluation and counts without a state
                assert!(v["trace"].is_null(), "{name} {b} stop: {v}");
                assert_eq!(crate::harness::continued_counts(&v), want_counts);
                assert_eq!(v["error"]["invariant"], "Bad", "{name} {b} stop: {v}");
            }
        }
    }
}

/// A failure `--continue` lists: its kind, its invariant, how many states failed it, the
/// least depth of one and the `x`s of its trace
type Listed = (String, Option<String>, u64, u64, Vec<i64>);

/// Init generates x = 0 and x = 1, then a branch that raises. TLC 2026.12.01 (`-continue
/// -workers 1`) on `UnreachedInit` stops on the division by zero in Inv at x = 1 and never
/// generates the raising branch; on `ReachedInit` Inv is false at x = 1, which -continue goes
/// past, so Init's walk reaches the branch and its Assert stops TLC after it reports the
/// violation. Both exit 75 with 2 generated, 2 distinct, 2 left on the queue and depth 1. The
/// native `--continue` lists the failures in order and exits 75 in both cases
#[test]
fn an_initial_invariant_error_stops_init_before_a_later_raising_branch() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spec = |name: &str, inv: &str| {
        format!(
            "---- MODULE {name} ----
EXTENDS Integers, TLC
VARIABLE x
Init == \\/ x = 0
        \\/ x = 1
        \\/ x = 2 /\\ Assert(FALSE, \"unreached\")
Next == UNCHANGED x
Inv == {inv}
====
"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let listed = |v: &Value| -> Vec<Listed> {
        v["violations"]
            .as_array()
            .unwrap_or_else(|| panic!("violations: {v}"))
            .iter()
            .map(|f| {
                let n = |k: &str| f[k].as_u64().unwrap_or_else(|| panic!("{k}: {f}"));
                let trace = if f["trace"].is_null() {
                    Vec::new()
                } else {
                    xs(&f["trace"])
                };
                (
                    f["kind"].as_str().expect("a kind").to_string(),
                    f["name"].as_str().map(str::to_string),
                    n("states"),
                    n("depth"),
                    trace,
                )
            })
            .collect()
    };
    let inv = |kind: &str, trace| (kind.to_string(), Some("Inv".to_string()), 1, 1, trace);
    let init = ("init_evaluation".to_string(), None, 0, 0, Vec::new());
    let cases = [
        (
            "UnreachedInit",
            "IF x = 1 THEN 1 \\div (x - 1) = 0 ELSE TRUE",
            75,
            vec![inv("evaluation", vec![])],
        ),
        (
            "ReachedInit",
            "x # 1",
            75,
            vec![inv("invariant", vec![1]), init],
        ),
    ];
    for (name, body, exit, want) in cases {
        let (spec, conf) = write_spec(dir.path(), name, &spec(name, body), cfg);
        let reached = want.len() == 2;
        for b in BACKENDS.into_iter().chain(["interp"]) {
            let out = run(&[
                "check",
                arg(&spec),
                arg(&conf),
                "--cpu",
                "--cpu-backend",
                b,
                "--threads",
                "1",
                "--continue",
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(exit), "{name} {b}: {v}");
            assert_eq!(
                crate::harness::continued_counts(&v),
                (2, 2, 1),
                "{name} {b}: {v}"
            );
            assert_eq!(listed(&v), want, "{name} {b}: {v}");

            let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
                .args([
                    "tlc",
                    "-workers",
                    "1",
                    "-continue",
                    "-config",
                    arg(&conf),
                    arg(&spec),
                ])
                .env("WARPSPEC_CACHE_DIR", cache_dir())
                .env("WARPSPEC_NO_GPU", "1")
                .cpu_backend_env(b)
                .current_dir(repo())
                .output()
                .expect("run warpspec tlc");
            let text = stdout(&out);
            assert_eq!(
                out.status.code(),
                Some(75),
                "{name} {b} tlc -continue:\n{text}"
            );
            assert_eq!(
                text.contains("Evaluating Init failed"),
                reached,
                "{name} {b} tlc -continue:\n{text}"
            );
            assert!(
                text.contains(
                    "2 states generated, 2 distinct states found, 2 states left on queue."
                ),
                "{name} {b} tlc -continue:\n{text}"
            );
        }
    }
}

/// Models with TLC runtime operators (`PrintT`, `TLCSet`, `TLCGet`) in `Init`, `Next`, or
/// invariants still check every invariant on an initial state under `--continue`, in cfg
/// order, running each invariant's effects and stopping on the first evaluation error.
/// Verified against TLC 2026.11.28 (`-workers 1 -continue`).
#[test]
fn continue_reports_every_initial_invariant_with_runtime_effects() {
    struct Case {
        name: &'static str,
        tla: &'static str,
        cfg: &'static str,
        exit: i32,
        counts: (u64, u64, u64),
        want: Failures,
        prints: &'static [&'static str],
    }
    let dir = tempfile::tempdir().expect("temp dir");
    let cases = [
        Case {
            name: "RtInitTwoInv",
            tla: "---- MODULE RtInitTwoInv ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \\in {0, 1} /\\ PrintT(<<\"init\", x>>)
Next == x < 2 /\\ x' = x + 1
First == x # 1
Second == x # 1
====
",
            cfg: "INIT Init\nNEXT Next\nINVARIANT First\nINVARIANT Second\nCHECK_DEADLOCK FALSE\n",
            exit: 12,
            counts: (3, 4, 2),
            want: vec![f("First", 1, 1, &[1]), f("Second", 1, 1, &[1])],
            prints: &["<<\"init\", 0>>", "<<\"init\", 1>>"],
        },
        Case {
            name: "RtNextPrintTwoInv",
            tla: "---- MODULE RtNextPrintTwoInv ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \\in {0, 1}
Next == x < 2 /\\ x' = x + 1 /\\ PrintT(<<\"next\", x>>)
First == x # 1
Second == x # 1
====
",
            cfg: "INIT Init\nNEXT Next\nINVARIANT First\nINVARIANT Second\nCHECK_DEADLOCK FALSE\n",
            exit: 12,
            counts: (3, 4, 2),
            want: vec![f("First", 1, 1, &[1]), f("Second", 1, 1, &[1])],
            prints: &["<<\"next\", 0>>", "<<\"next\", 1>>"],
        },
        Case {
            name: "RtInvPrintTwoInv",
            tla: "---- MODULE RtInvPrintTwoInv ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \\in {0, 1}
Next == x < 2 /\\ x' = x + 1
First == PrintT(<<\"first\", x>>) /\\ x # 1
Second == PrintT(<<\"second\", x>>) /\\ x # 1
====
",
            cfg: "INIT Init\nNEXT Next\nINVARIANT First\nINVARIANT Second\nCHECK_DEADLOCK FALSE\n",
            exit: 12,
            counts: (3, 4, 2),
            want: vec![f("First", 1, 1, &[1]), f("Second", 1, 1, &[1])],
            prints: &[
                "<<\"first\", 0>>",
                "<<\"second\", 0>>",
                "<<\"first\", 1>>",
                "<<\"second\", 1>>",
                "<<\"first\", 2>>",
                "<<\"second\", 2>>",
            ],
        },
        Case {
            name: "RtRegTwoInv",
            tla: "---- MODULE RtRegTwoInv ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \\in {0, 1}
Next == x < 2 /\\ x' = x + 1
First == TLCSet(1, x + 10) /\\ x # 1
Second == PrintT(<<\"reg\", x, TLCGet(1)>>) /\\ x # 1
====
",
            cfg: "INIT Init\nNEXT Next\nINVARIANT First\nINVARIANT Second\nCHECK_DEADLOCK FALSE\n",
            exit: 12,
            counts: (3, 4, 2),
            want: vec![f("First", 1, 1, &[1]), f("Second", 1, 1, &[1])],
            prints: &[
                "<<\"reg\", 0, 10>>",
                "<<\"reg\", 1, 11>>",
                "<<\"reg\", 2, 12>>",
            ],
        },
        Case {
            name: "RtInvPrintErr",
            tla: "---- MODULE RtInvPrintErr ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \\in {0, 1}
Next == x < 2 /\\ x' = x + 1
First == PrintT(<<\"first\", x>>) /\\ x # 1
Bad == PrintT(<<\"bad\", x>>) /\\ (x = 0 \\/ 1 \\div (x - 1) = 0)
Last == PrintT(<<\"last\", x>>) /\\ x # 1
====
",
            cfg: "INIT Init\nNEXT Next\nINVARIANT First\nINVARIANT Bad\nINVARIANT Last\nCHECK_DEADLOCK FALSE\n",
            exit: 75,
            counts: (2, 2, 1),
            want: vec![f("First", 1, 1, &[1]), f("Bad", 1, 1, &[])],
            prints: &[
                "<<\"first\", 0>>",
                "<<\"bad\", 0>>",
                "<<\"last\", 0>>",
                "<<\"first\", 1>>",
                "<<\"bad\", 1>>",
            ],
        },
        Case {
            name: "RtPrunedInitTwoInv",
            tla: "---- MODULE RtPrunedInitTwoInv ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \\in {0, 1} /\\ PrintT(<<\"init\", x>>)
Next == x < 2 /\\ x' = x + 1
Small == x < 1
First == x # 1
Second == x # 1
====
",
            cfg: "INIT Init\nNEXT Next\nCONSTRAINT Small\nINVARIANT First\nINVARIANT Second\nCHECK_DEADLOCK FALSE\n",
            exit: 12,
            counts: (1, 3, 1),
            want: vec![f("First", 2, 1, &[1]), f("Second", 1, 1, &[1])],
            prints: &["<<\"init\", 0>>", "<<\"init\", 1>>"],
        },
    ];
    for c in cases {
        let (spec, conf) = write_spec(dir.path(), c.name, c.tla, c.cfg);
        for b in BACKENDS.into_iter().chain(["interp"]) {
            let out = run(&[
                "check",
                arg(&spec),
                arg(&conf),
                "--cpu",
                "--cpu-backend",
                b,
                "--threads",
                "1",
                "--continue",
                "--json",
            ]);
            let v = json(&out);
            if matches!(b, "jit" | "rustc") {
                refused(&v, out.status.code());
                continue;
            }
            assert_eq!(out.status.code(), Some(c.exit), "{} {b}: {v}", c.name);
            assert_eq!(
                if c.exit == 75 {
                    crate::harness::continued_counts(&v)
                } else {
                    counts(&v)
                },
                c.counts,
                "{} {b}: {v}",
                c.name
            );
            assert_eq!(failures(&v), c.want, "{} {b}: {v}", c.name);
            let got_prints: Vec<&str> = v["prints"]
                .as_array()
                .unwrap_or_else(|| panic!("{} {b} prints: {v}", c.name))
                .iter()
                .map(|p| p.as_str().expect("print string"))
                .collect();
            assert_eq!(got_prints, c.prints, "{} {b}: {v}", c.name);
        }
    }
}

#[test]
fn continued_recovery_uses_the_first_action_for_identical_pruned_states() {
    let dir = tempfile::tempdir().unwrap();
    let pair = r"A == x < 3 /\ x' = x + 1
B == x < 3 /\ x' = 1 + x
Next == A \/ B";
    let send = r"Procs == 1..2
Send(p) == x < 3 /\ x' = x + p - p + 1
Next == \E p \in Procs : Send(p)";
    for (name, actions, constraint, key, label) in [
        ("Twin", pair, "CONSTRAINT", "x", "A"),
        ("Senders", send, "CONSTRAINT", "x", "Send(1)"),
        ("Actions", pair, "ACTION_CONSTRAINT", "x'", "A"),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\n{actions}\nK == {key} < 2\nInv == x # 2\n====\n"
        );
        let cfg = format!("INIT Init NEXT Next INVARIANT Inv {constraint} K CHECK_DEADLOCK FALSE");
        let (spec, conf) = write_spec(dir.path(), name, &tla, &cfg);
        for b in ["auto", "interp", "jit"] {
            let out = run(&[
                "check",
                arg(&spec),
                arg(&conf),
                "--cpu",
                "--continue",
                "--cpu-backend",
                b,
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(12), "{name} {b}: {v}");
            assert_eq!(v["result"], "violation");
            assert_eq!(counts(&v), (2, 5, 2));
            assert_eq!(v["stats"]["queue"], 0);
            assert_eq!(failures(&v), [f("Inv", 2, 3, &[0, 1, 2])]);
            let out = run(&["tlc", "-tool", "-continue", "--cpu-backend", b, arg(&spec)]);
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(0), "{name} {b}: {text}");
            assert_eq!(text.matches("Invariant Inv is violated.").count(), 2);
            assert_eq!(text.matches(&format!("<{label}>")).count(), 4, "{text}");
            assert_eq!(
                text.lines()
                    .filter_map(|l| l.strip_prefix("x = "))
                    .collect::<Vec<_>>(),
                ["0", "1", "2", "0", "1", "2"]
            );
            assert!(
                text.contains(
                    "5 states generated, 2 distinct states found, 0 states left on queue."
                )
            );
        }
    }
}

#[test]
fn continued_recovery_refuses_an_oversized_prefix_action() {
    let dir = tempfile::tempdir().unwrap();
    let (spec, conf) = write_spec(
        dir.path(),
        "Wide",
        r"---- MODULE Wide ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \/ x = 0 /\ x' \in 1..8
        \/ x = 1 /\ x' = 9
Inv == x # 9
====
",
        "INIT Init NEXT Next INVARIANT Inv CHECK_DEADLOCK FALSE",
    );
    for b in crate::harness::active_backends(&["interp", "jit", "rustc"]) {
        let check = |cap| {
            run(&[
                "check",
                arg(&spec),
                arg(&conf),
                "--cpu",
                "--cpu-backend",
                b,
                "--continue",
                "--max-set-size",
                cap,
                "--json",
            ])
        };
        let out = check("4");
        refused(&json(&out), out.status.code());
        let out = check("8");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{b}: {v}");
        assert_eq!(counts(&v), (10, 10, 3));
        assert_eq!(failures(&v), [f("Inv", 1, 3, &[0, 1, 9])]);
    }
}

#[test]
fn continued_recovery_refuses_a_different_concrete_state_in_the_same_view() {
    let dir = tempfile::tempdir().unwrap();
    let (spec, conf) = write_spec(
        dir.path(),
        "Twins",
        r"---- MODULE Twins ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' \in IF x = 0 THEN 1..2 ELSE {3}
Inv == x # 3
C == x # 1
V == IF x = 1 THEN 2 ELSE x
====
",
        "INIT Init NEXT Next INVARIANT Inv CONSTRAINT C VIEW V CHECK_DEADLOCK FALSE",
    );
    for b in ["auto", "interp"] {
        let out = run(&[
            "check",
            arg(&spec),
            arg(&conf),
            "--cpu",
            "--cpu-backend",
            b,
            "--continue",
            "--json",
        ]);
        refused(&json(&out), out.status.code());
    }
}

/// The only path to the deadlock crosses the excluded endpoint
#[test]
fn a_violating_parent_still_generates_its_successor() {
    let dir = tempfile::tempdir().unwrap();
    let (spec, cfg) = write_spec(
        dir.path(),
        "Expand",
        r"---- MODULE Expand ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \/ x < 2 /\ x' = x + 1
        \/ x = 2 /\ x' = x + 32
Inv == x # 2
====
",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let (code, v) = crate::support::check(&spec, &cfg, backend, &["--continue".into()]);
        assert_eq!(code, Some(11), "{backend}: {v}");
        assert_eq!(v["result"], "deadlock");
        assert_eq!(crate::harness::continued_counts(&v), (4, 4, 4));
        assert_eq!(v["invariants_before_stop"], serde_json::json!(["Inv"]));
        assert_eq!(xs(&v["trace"]), [0, 1, 2, 34]);
    }
}

/// Folding the first constraint and splitting the second must preserve its identity
#[test]
fn a_raising_constraint_preserves_the_earlier_initial_violation() {
    let dir = tempfile::tempdir().unwrap();
    let (spec, cfg) = write_spec(
        dir.path(),
        "InitSplit",
        r#"---- MODULE InitSplit ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in 0..1
Next == UNCHANGED x
Inv == x # 0
Pass == x <= 1
C == /\ x <= 1
     /\ IF x = 1 THEN Assert(FALSE, "C-ERR") ELSE TRUE
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT Pass C\n",
    );
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let (code, v) = crate::support::check(&spec, &cfg, backend, &["--continue".into()]);
        assert_eq!(code, Some(75), "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "init_evaluation");
        assert_eq!(crate::harness::continued_counts(&v), (1, 2, 1));
        assert_eq!(crate::harness::continued_stop(&v)["queue"], 1);
        let events = v["violations"].as_array().unwrap();
        assert_eq!(events.len(), 2);
        assert_eq!(events[0]["name"], "Inv");
        assert_eq!(xs(&events[0]["trace"]), [0]);
        assert_eq!(events[1]["kind"], "init_evaluation");
        assert!(events[1]["trace"].is_null());
    }
}
