//! `warpspec check --dfid` end to end, against `tlc2.TLC -dfid N -workers 1`. TLC's logs are
//! in results/tlc/dfid/<spec>-dfid<N>.log. TLC takes initial states and successors in a random
//! order, which changes its `generated` count from run to run once a state is done (all its
//! successors fully explored), so `generated` is compared only where TLC's is the same on
//! every run; `distinct`, the verdict and the counterexample's length never depend on it

#[path = "support/harness.rs"]
mod harness;

use std::path::PathBuf;
use std::process::{Command, Output};

use serde_json::Value;

fn repo() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

/// The workspace's target directory, where the tests keep their cache
fn target() -> PathBuf {
    std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo().join("target"))
}

fn cache_dir() -> PathBuf {
    std::env::var_os("WARPSPEC_TEST_CACHE_DIR")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| target().join("cli-test-cache"))
}

fn run(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .env("WARPSPEC_TIER0", "off")
        .args(args)
        .arg("--cache-dir")
        .arg(cache_dir())
        .env_remove("WARPSPEC_CACHE_DIR")
        .current_dir(repo())
        .output()
        .expect("run warpspec")
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).into_owned()
}

/// The JSON report of `warpspec check <spec> [cfg] --dfid <depth> --json`
fn dfid(spec: &[&str], depth: u32) -> (Output, Value) {
    let depth = depth.to_string();
    let out = run(&[&["check"], spec, &["--dfid", &depth, "--json"]].concat());
    let v = serde_json::from_str(stdout(&out).trim()).unwrap_or_else(|e| {
        panic!(
            "stdout is not one JSON object ({e}): {}\nstderr: {}",
            stdout(&out),
            String::from_utf8_lossy(&out.stderr)
        )
    });
    (out, v)
}

/// A passing run's (generated, distinct, depth, complete)
fn passed(spec: &[&str], depth: u32) -> (u64, u64, u64, bool) {
    let (out, v) = dfid(spec, depth);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(v["result"], "ok", "{v}");
    assert_eq!(v["threads"], 1, "{v}");
    assert_eq!(v["mode"], "dfid", "{v}");
    let s = &v["stats"];
    assert_eq!(s["dfid"]["max_depth"], depth, "{v}");
    (
        s["generated"].as_u64().expect("generated"),
        s["distinct"].as_u64().expect("distinct"),
        s["depth"].as_u64().expect("depth"),
        s["dfid"]["complete"].as_bool().expect("complete"),
    )
}

/// Each step of a counterexample in a JSON report: its action and its variables
fn steps(v: &Value) -> Vec<(String, Value)> {
    v["trace"]
        .as_array()
        .expect("a trace")
        .iter()
        .map(|s| {
            (
                s["action"].as_str().expect("an action").to_string(),
                s["vars"].clone(),
            )
        })
        .collect()
}

const TCOMMIT: &[&str] = &["specs/paxos_commit/TCommit.tla", "tests/specs/TCommit.cfg"];
const EWD998_N3: &[&str] = &[
    "specs/ewd998/EWD998.tla",
    "specs/ewd998/EWD998_N3_safety.cfg",
];
const JUGS: &[&str] = &["tests/specs/Jugs.tla"];
const COUNTDOWN: &[&str] = &["tests/specs/Countdown.tla"];
const SHORTCUT: &[&str] = &["tests/specs/Shortcut.tla"];

#[test]
fn tcommit_matches_tlc_below_and_past_its_diameter() {
    // TLC: tcommit-dfid{2,3,5}.log; no state is done this shallow, so generated matches too
    assert_eq!(passed(TCOMMIT, 2), (7, 7, 2, false));
    assert_eq!(passed(TCOMMIT, 3), (40, 19, 3, false));
    assert_eq!(passed(TCOMMIT, 5), (193, 30, 5, false));
    // every one of the 34 states is within 7 (tcommit-dfid7.log), the breadth-first depth, but
    // only a search to 8 expands the deepest and finds nothing left
    let (_, distinct, depth, complete) = passed(TCOMMIT, 7);
    assert_eq!((distinct, depth, complete), (34, 7, false));
    let (generated, distinct, depth, complete) = passed(TCOMMIT, 9);
    assert_eq!((distinct, depth, complete), (34, 7, true));
    // done states make TLC's generated count here depend on its random order (405 in
    // tcommit-dfid9.log, 384 to 430 over twelve runs); this search's order is fixed
    assert_eq!(generated, 431);

    let human = run(&[&["check"], TCOMMIT, &["--dfid", "9"]].concat());
    let text = stdout(&human);
    assert_eq!(human.status.code(), Some(0), "{text}");
    assert!(text.contains("on the CPU (1 thread)"), "{text}");
    assert!(
        text.contains("Model checking completed. No error has been found.\n431 states generated, 34 distinct states found.\nThe depth of the complete state graph search is 7."),
        "{text}"
    );
    // TLC's -dfid takes one worker; warpspec says so rather than refusing --threads
    let one = run(&[
        &["check"],
        TCOMMIT,
        &["--dfid", "3", "--threads", "4", "--json"],
    ]
    .concat());
    let v: Value = serde_json::from_str(stdout(&one).trim()).expect("one JSON object");
    assert_eq!(v["threads"], 1, "{v}");
    assert!(
        v["notes"].as_array().is_some_and(|ns| ns.iter().any(|n| n
            .as_str()
            .is_some_and(|n| n.contains("--threads is ignored")))),
        "{v}"
    );

    let bounded = stdout(&run(&[&["check"], TCOMMIT, &["--dfid", "3"]].concat()));
    assert!(
        bounded.contains("No error has been found in behaviors of up to 3 states; deeper states were not explored.\n40 states generated, 19 distinct states found."),
        "{bounded}"
    );
}

#[test]
fn ewd998_n3_matches_tlc_at_partial_depth() {
    // ewd998_n3-dfid{3,5}.log: the token ring cycles, so no state is done and every count is
    // TLC's
    assert_eq!(passed(EWD998_N3, 3), (6_912, 3_064, 3, false));
    assert_eq!(passed(EWD998_N3, 5), (106_080, 23_154, 5, false));
}

/// The jug moves from (small, big), the 3- and 5-gallon jugs
fn jug_moves(small: i64, big: i64) -> Vec<(i64, i64)> {
    let to_big = small.min(5 - big);
    let to_small = big.min(3 - small);
    vec![
        (3, big),
        (small, 5),
        (0, big),
        (small, 0),
        (small - to_big, big + to_big),
        (small + to_small, big - to_small),
    ]
}

#[test]
fn invariant_violation_appears_at_its_depth_with_a_valid_trace() {
    // jugs-dfid6.log: no behavior of 6 states reaches 4 gallons
    assert_eq!(passed(JUGS, 6), (169, 12, 6, false));

    // jugs-dfid7.log: one of 7 states does
    let (out, v) = dfid(JUGS, 7);
    assert_eq!(out.status.code(), Some(12), "{v}");
    assert_eq!(v["result"], "violation");
    assert_eq!(v["violation"]["property"], "NotSolved");
    let trace = steps(&v);
    assert_eq!(trace.len(), 7, "{v}");
    let jugs = |vars: &Value| {
        (
            vars["small"].as_i64().expect("small"),
            vars["big"].as_i64().expect("big"),
        )
    };
    assert_eq!(trace[0].0, "Initial predicate");
    assert_eq!(jugs(&trace[0].1), (0, 0));
    for w in trace.windows(2) {
        let (from, to) = (jugs(&w[0].1), jugs(&w[1].1));
        assert!(
            jug_moves(from.0, from.1).contains(&to),
            "{from:?} -> {to:?} is no move"
        );
    }
    assert_eq!(jugs(&trace[6].1).1, 4);
    assert!(trace[..6].iter().all(|(_, vars)| jugs(vars).1 != 4));

    let human = stdout(&run(&["check", "tests/specs/Jugs.tla", "--dfid", "7"]));
    assert!(human.contains("Error: Invariant NotSolved is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n"), "{human}");
    assert!(human.contains("State 7: <"), "{human}");
}

#[test]
fn deadlock_needs_the_deadlocked_state_expanded() {
    // countdown-dfid4.log: x = 0 is found three steps from Init, but only a search to 5
    // expands it and sees it has no successor (countdown-dfid5.log)
    assert_eq!(passed(COUNTDOWN, 4), (7, 4, 4, false));
    let bounded = stdout(&run(&[&["check"], COUNTDOWN, &["--dfid", "4"]].concat()));
    assert!(
        bounded.contains("No error has been found in behaviors of up to 4 states (a deadlock only in their first 3); deeper states were not explored."),
        "{bounded}"
    );
    let (out, v) = dfid(COUNTDOWN, 5);
    assert_eq!(out.status.code(), Some(11), "{v}");
    assert_eq!(v["result"], "deadlock");
    let xs: Vec<i64> = steps(&v)
        .iter()
        .map(|(_, vars)| vars["x"].as_i64().expect("x"))
        .collect();
    assert_eq!(xs, [3, 2, 1, 0]);
}

#[test]
fn shortcut_reexpands_a_state_reached_the_long_way_first() {
    // Walk reaches x = 3 three steps deep before Jump reaches it in one; Leave then makes 10,
    // two steps from Init. A depth-first search that skipped a state it had seen would miss 10
    // within 4 states; this one walks only shortest paths, as TLC's does (shortcut-dfid*.log)
    assert_eq!(passed(SHORTCUT, 2), (3, 3, 2, false));
    for depth in [3, 4, 9] {
        let (out, v) = dfid(SHORTCUT, depth);
        assert_eq!(out.status.code(), Some(12), "{v}");
        assert_eq!(v["violation"]["property"], "Safe");
        let trace: Vec<(String, i64)> = steps(&v)
            .into_iter()
            .map(|(a, vars)| (a, vars["x"].as_i64().expect("x")))
            .collect();
        assert_eq!(
            trace,
            [
                ("Initial predicate".to_string(), 0),
                ("Jump".to_string(), 3),
                ("Leave".to_string(), 10)
            ],
            "depth {depth}"
        );
    }
}

#[test]
fn startup_reads_the_selected_checkers_counters() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("DfidStartup.tla");
    std::fs::write(
        &spec,
        r#"---- MODULE DfidStartup ----
EXTENDS Integers, TLC
VARIABLE x
ASSUME TLCGet("generated") = -1 /\ TLCGet("distinct") = -1 /\ TLCGet("queue") = -1 /\ TLCGet("diameter") = -1 /\ TLCGet("level") = 0
Init == x = 0
Next == x' = x
Post == FALSE
===="#,
    ).unwrap();
    std::fs::write(
        spec.with_extension("cfg"),
        "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
    )
    .unwrap();
    for cpu in crate::harness::active_backends(&["interp", "jit", "rustc", "auto"]) {
        let args = [spec.to_str().unwrap(), "--cpu", "--cpu-backend", cpu];
        assert_eq!(passed(&args, 3), (2, 1, 1, true));
        let bfs = run(&[&["check", "--json"][..], &args].concat());
        assert_eq!(bfs.status.code(), Some(10), "{cpu}: {}", stdout(&bfs));
    }
}

#[test]
fn dfid_assumptions_run_before_worker_registers_exist() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("RegCase.tla");
    let path = spec.to_str().unwrap();
    let write = |assume: &str, next: &str| {
        std::fs::write(
            &spec,
            format!(
                r#"---- MODULE RegCase ----
EXTENDS Naturals, TLC, TLCExt
VARIABLE x
Put(k) == TLCSet(k, Print("before", 5))
ASSUME {assume}
Init == PrintT("init") /\ x = 0
Next == {next}
===="#
            ),
        )
        .unwrap();
    };
    for (assume, prints) in [
        ("TLCSet(1, Nat)", vec![]),
        ("TLCSet(1, 5)", vec![]),
        ("TLCGet(1) = 5", vec![]),
        (r#"TLCSet("s:r", 5)"#, vec![]),
        (r#"TLCGet("s:r") = 5"#, vec![]),
        (r#"TLCGet("all") = <<>>"#, vec![]),
        (r#"TLCGet("all:named") = <<>>"#, vec![]),
        ("TLCGetOrDefault(1, 5) = 5", vec![]),
        (r#"TLCGetOrDefault("s:r", 5) = 5"#, vec![]),
        (r#"TLCSet("exit", TRUE)"#, vec![]),
        (r#"Put(1) /\ PrintT("late")"#, vec![r#""before"  5"#]),
    ] {
        write(assume, "x' = x");
        for (cfg, depth) in [("INIT Init", 2), ("INIT Init NEXT Next", 3)] {
            std::fs::write(spec.with_extension("cfg"), cfg).unwrap();
            for cpu in ["interp", "jit", "auto"] {
                let (out, v) = dfid(&[path, "--cpu", "--cpu-backend", cpu], depth);
                assert_eq!(out.status.code(), Some(10), "{assume} {cpu}: {v}");
                assert_eq!(v["error"]["kind"], "assumption", "{v}");
                assert!(v["stats"].is_null() && v["trace"].is_null(), "{v}");
                assert_eq!(v["prints"], serde_json::json!(prints), "{v}");
            }
        }
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args(["tlc", "-tool", "-dfid", "4", path])
            .output()
            .unwrap();
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(10), "{text}");
        assert!(
            text.contains("STARTMSG 2105:1") && !text.contains("states generated"),
            "{text}"
        );
    }
    write(r#"Put(1) /\ PrintT("late")"#, "x' = x");
    let bfs = run(&["check", path, "--cpu-backend", "interp", "--json"]);
    assert_eq!(bfs.status.code(), Some(0), "{}", stdout(&bfs));
    let v: Value = serde_json::from_slice(&bfs.stdout).unwrap();
    assert_eq!(
        v["prints"],
        serde_json::json!([r#""before"  5"#, r#""late""#, r#""init""#])
    );
    for assume in [
        r#"TLCGet("level") = 0 /\ TLCSet("exit", FALSE) /\ (TRUE \/ TLCSet(1, Nat))"#,
        r#"TLCGetOrDefault("foo", 5) = 5"#,
        r#"TLCSet("pause", TRUE)"#,
    ] {
        write(assume, r"TLCSet(1, 5) /\ TLCGet(1) = 5 /\ x' = x");
        assert_eq!(
            passed(&[path, "--cpu-backend", "interp"], 3),
            (2, 1, 1, true)
        );
    }
    write("TRUE", r#"TLCSet("exit", TRUE) /\ x' = x"#);
    let (out, v) = dfid(&[path, "--cpu-backend", "interp"], 2);
    assert_eq!(out.status.code(), Some(255), "{v}");
    assert_eq!(v["trace"][0]["vars"]["x"], 0, "{v}");
    assert_eq!(v["prints"], serde_json::json!([r#""init""#]), "{v}");
}

#[test]
fn dfid_refuses_an_init_batch_that_would_need_effectful_replay() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Early.tla");
    std::fs::write(
        &spec,
        r#"---- MODULE Early ----
EXTENDS TLC
VARIABLE x
Init == TLCSet(1, Print("before", 5)) /\ x = 0
Next == x' = x
===="#,
    )
    .unwrap();
    std::fs::write(spec.with_extension("cfg"), "INIT Init NEXT Next").unwrap();
    let (out, v) = dfid(&[spec.to_str().unwrap(), "--cpu-backend", "interp"], 2);
    assert_eq!(out.status.code(), Some(1), "{v}");
    assert_eq!(v["result"], "stopped", "{v}");
    assert_eq!(v["error"]["reason"], "unsupported", "{v}");
    assert!(v["stats"].is_null() && v["trace"].is_null(), "{v}");
    assert_eq!(v["prints"], serde_json::json!([]), "{v}");
}

#[test]
fn incomplete_successors_name_only_split_actions() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Incomplete.tla");
    std::fs::write(
        &spec,
        r"---- MODULE Incomplete ----
VARIABLES x, y
Init == x = 0 /\ y = 0
A == UNCHANGED <<x, y>>
C == x' = 1
Next == A \/ C
====",
    )
    .unwrap();
    for (next, subject, generated) in [
        ("Next", "action C of the next-state relation", 3),
        ("C", "the next-state action", 2),
    ] {
        std::fs::write(spec.with_extension("cfg"), format!("INIT Init NEXT {next}")).unwrap();
        for mode in [&[][..], &["-dfid", "3"]] {
            let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
                .args(["tlc", "-tool", "--cpu-backend", "interp"])
                .args(mode)
                .arg(&spec)
                .output()
                .unwrap();
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(75), "{text}");
            assert!(text.contains(&format!("STARTMSG 2109:1 @!@!@\nSuccessor state is not completely specified by {subject}. The following variable is not defined: y.")), "{text}");
            assert!(
                text.contains(&format!(
                    "{generated} states generated, 1 distinct states found"
                )),
                "{text}"
            );
            assert!(
                text.contains("x = 1") && text.contains("y = null"),
                "{text}"
            );
        }
    }
}

#[test]
fn a_deeper_iteration_records_the_first_failed_check_on_replay() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("DfidReplay.tla");
    std::fs::write(
        &spec,
        r#"---- MODULE DfidReplay ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' \in 1..2
Inv == IF x = 1 THEN <<1>>[2] = 1 ELSE x # 2
===="#,
    )
    .unwrap();
    std::fs::write(
        spec.with_extension("cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();
    for cpu in ["interp", "auto"] {
        for (depth, exit, generated, distinct) in [(2, 76, 3, 2), (3, 12, 5, 3)] {
            let (out, v) = dfid(
                &[spec.to_str().unwrap(), "--cpu", "--cpu-backend", cpu],
                depth,
            );
            assert_eq!(out.status.code(), Some(exit), "{cpu}: {v}");
            assert_eq!(v["stats"]["generated"], generated, "{v}");
            assert_eq!(v["stats"]["distinct"], distinct, "{v}");
            assert_eq!(v["error"]["invariant"], "Inv");
            let trace = steps(&v);
            assert_eq!(trace.len(), 2);
            assert_eq!(trace[0].1["x"], 0);
            assert_eq!(trace[1].1["x"], 1);
        }
    }
}

#[test]
fn tlc_dfid_reports_the_deadlocked_path_and_whole_initial_batch() {
    for cpu in crate::harness::active_backends(&["interp", "jit", "rustc"]) {
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(repo())
            .args([
                "tlc",
                "-tool",
                "-dfid",
                "6",
                "--cpu-backend",
                cpu,
                "-config",
                "CounterDeadlock.cfg",
                "tests/specs/tlc/Counter",
            ])
            .output()
            .unwrap();
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(11), "{cpu}: {text}");
        assert!(
            text.contains("6 states generated, 3 distinct states found."),
            "{text}"
        );
        for (step, x) in [(1, 0), (2, 1), (3, 2)] {
            assert!(
                text.contains(&format!("STARTMSG 2216:4 @!@!@\n{step}:\nx = {x}\n")),
                "{text}"
            );
        }
    }
    let (out, v) = dfid(
        &[
            "tests/specs/tlc/InitFaultOrder.tla",
            "--cpu-backend",
            "interp",
        ],
        3,
    );
    assert_eq!(out.status.code(), Some(75), "{v}");
    assert_eq!(v["stats"]["generated"], 0);
    assert_eq!(v["stats"]["distinct"], 0);
}

#[test]
fn dfid_refuses_what_it_cannot_run() {
    let usage = |args: &[&str], want: &str| {
        let out = run(&[&["check", "tests/specs/Jugs.tla"], args, &["--json"]].concat());
        assert_eq!(out.status.code(), Some(1), "{args:?}");
        let v: Value = serde_json::from_str(stdout(&out).trim()).expect("one JSON object");
        assert_eq!(v["error"]["kind"], "usage", "{args:?}: {v}");
        assert_eq!(v["mode"], "dfid", "{args:?}: {v}");
        let msg = v["error"]["message"].as_str().expect("a message");
        assert!(msg.contains(want), "{args:?}: {msg}");
    };
    usage(&["--dfid", "0"], "2 or more");
    usage(&["--dfid", "3", "--compact", "1024"], "--compact");
    let (out, v) = dfid(&["tests/specs/Jugs.tla", "--gpu"], 3);
    assert_eq!(out.status.code(), Some(1), "{v}");
    assert_eq!(v["mode"], "dfid", "{v}");
    assert_eq!(v["error"]["message"], "--dfid requires a CPU search");
    assert_eq!(v["error"]["reason"], "unsupported");
    assert!(v["stats"].is_null(), "{v}");
    usage(&["--dfid=3", "--compact", "1024"], "--compact");
    usage(&["--dfid", "3", "--slots", "2^10"], "--slots");
    usage(&["--dfid", "3", "--trace-limit", "100"], "--trace-limit");
    usage(&["--dfid", "3", "--spill-ram", "64M"], "--spill-ram");
    usage(&["--dfid", "3", "--continue"], "--continue");

    for cpu in crate::harness::active_backends(&["auto", "interp", "jit", "rustc"]) {
        let (out, result) = dfid(
            &[
                "tests/specs/Countdown.tla",
                "tests/specs/CountdownView.cfg",
                "--cpu-backend",
                cpu,
            ],
            5,
        );
        assert_eq!(out.status.code(), Some(1), "{cpu}: {result}");
        assert_eq!(result["error"]["reason"], "unsupported");
        assert!(result["stats"].is_null());
    }

    // TLC's -dfid checks no liveness either
    let live = [
        "check",
        "specs/regress/LiveCounter.tla",
        "--dfid",
        "4",
        "--json",
    ];
    let out = run(&live);
    assert_eq!(out.status.code(), Some(1));
    let v: Value = serde_json::from_str(stdout(&out).trim()).expect("one JSON object");
    assert!(
        v["error"]["hint"]
            .as_str()
            .is_some_and(|h| h.contains("--skip-liveness")),
        "{v}"
    );
    let safety = run(&[&live[..], &["--skip-liveness"]].concat());
    assert_eq!(safety.status.code(), Some(0), "{}", stdout(&safety));
}

/// TLC's depth-first worker computes Next one action at a time, so an error computing a
/// successor stops it before the later actions' successors are counted or found. When a
/// deeper level is left to run, it then computes the earlier actions again to print the call
/// stack, counting their successors a second time; an error at the last level is not
/// replayed. Counts and traces from `tlc2.TLC -dfid <depth> -workers 1`, on both CPU backends
#[test]
fn an_error_computing_a_successor_keeps_tlc_counts() {
    // (spec, depth, generated, distinct, the trace's x values)
    let cases: [(&str, u32, u64, u64, &[i64]); 13] = [
        // the Assert comes before Bad's successor, which would fail Inv
        ("AssertFirst", 2, 1, 1, &[0]),
        ("AssertFirst", 5, 1, 1, &[0]),
        // two actions' successors before the Assert, one after it: the error at Init's
        // level 2 is replayed only when the run goes deeper
        ("TwoBefore", 2, 3, 3, &[0]),
        ("TwoBefore", 3, 5, 3, &[0]),
        ("TwoBefore", 5, 5, 3, &[0]),
        // the Assert three steps down, at level 4, before Bad's successor would fail Inv
        ("DeepCrash", 4, 10, 6, &[0, 1, 2]),
        ("DeepCrash", 5, 11, 6, &[0, 1, 2]),
        // the successor before the Assert is one the CONSTRAINT prunes, still generated
        ("PrunedBefore", 2, 2, 1, &[0]),
        ("PrunedBefore", 3, 3, 1, &[0]),
        ("PrunedBefore", 5, 3, 1, &[0]),
        // the Assert is the last action
        ("NoAfter", 2, 3, 3, &[0]),
        ("NoAfter", 3, 5, 3, &[0]),
        ("NoAfter", 5, 5, 3, &[0]),
    ];
    for backend in crate::harness::active_backends(&["jit", "rustc", "interp"]) {
        for (name, depth, generated, distinct, xs) in cases {
            let spec = format!("tests/specs/DfidFault/{name}.tla");
            let cfg = format!("tests/specs/DfidFault/{name}.cfg");
            let depth_arg = depth.to_string();
            let out = run(&[
                "check",
                &spec,
                &cfg,
                "--dfid",
                &depth_arg,
                "--cpu-backend",
                backend,
                "--json",
            ]);
            let v: Value = serde_json::from_str(stdout(&out).trim()).expect("one JSON object");
            let at = format!("{name} --dfid {depth} on {backend}: {v}");
            assert_eq!(out.status.code(), Some(255), "{at}");
            assert_eq!(v["error"]["kind"], "assert", "{at}");
            assert_eq!(v["stats"]["generated"], generated, "{at}");
            assert_eq!(v["stats"]["distinct"], distinct, "{at}");
            let got: Vec<i64> = v["trace"]
                .as_array()
                .expect("a trace")
                .iter()
                .map(|s| s["vars"]["x"].as_i64().expect("x"))
                .collect();
            assert_eq!(got, xs, "{at}");
        }
    }
}

#[path = "support/pipeline.rs"]
mod pipeline;
#[path = "../src/runner.rs"]
pub mod runner;

#[test]
fn ordered_runner_deepens_until_the_ring_closes_or_an_invariant_fails() {
    use runner::{dfid, jit::JitRun};
    use warpspec_abi::search_counts::{ClosingTotals, DfidCounts};
    use warpspec_abi::wire::claim::{
        Completion, DfidExit, ExpansionFault, Request, Search, SearchExit, Visit,
    };
    use warpspec_gen::pipeline::{CompileRequest, CompileTarget, EffectGrant};

    let spec = "---- MODULE Ring ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == x < 2
====";
    for (cfg, depth, generated, distinct) in [
        ("", 2, 2, 2),
        ("", 3, 4, 3),
        ("", 4, 7, 3),
        ("INVARIANT Inv", 3, 4, 3),
        ("INVARIANT First", 3, 4, 2),
    ] {
        let batch = cfg == "INVARIANT First";
        let source = if batch {
            spec.replace("x' = (x + 1) % 3", "x' \\in 1..3")
                .replace("Inv == x < 2", "First == x < 1")
        } else {
            spec.to_owned()
        };
        let fixture =
            pipeline::Fixture::load("Ring", &source, &format!("INIT Init\nNEXT Next\n{cfg}"))
                .unwrap();
        let package = fixture
            .compile(
                CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Runtime)),
                Default::default(),
            )
            .unwrap();
        let request = Request {
            startup: package.startup_id(),
            execution: warpspec_abi::wire::claim::ExecutionId::fresh(),
            encoding: package.encoding(),
            model: "Ring".to_owned().try_into().unwrap(),
            words: package.lir().unwrap().meta.words.try_into().unwrap(),
            deadlock: true,
            liveness: false,
            seen_states: false,
            search: Search::Bfs,
        };
        assert!(dfid::request(request.clone(), 1.try_into().unwrap(), 1_000_000).is_err());
        let request = dfid::request(request, depth.try_into().unwrap(), 1_000_000).unwrap();
        let exit = JitRun::new(&package, &request)
            .unwrap()
            .search_with(&Default::default())
            .unwrap();
        let claim = exit.claim();
        assert_eq!(
            claim.unverified_totals(),
            ClosingTotals::Dfid(DfidCounts {
                generated,
                distinct
            })
        );
        match claim.outcome() {
            SearchExit::Dfid(DfidExit::Finished { completion, .. }) if cfg.is_empty() => {
                assert_eq!(
                    *completion,
                    if depth == 4 {
                        Completion::Exhausted
                    } else {
                        Completion::BoundReached
                    }
                );
            }
            SearchExit::Dfid(DfidExit::ExpansionFailure(e)) if !cfg.is_empty() => {
                assert!(matches!(e.failure, ExpansionFault::Check(_)));
                if batch {
                    assert_eq!(e.history.rows.len(), 1);
                    assert!(matches!(
                        e.history.rows[0].visit,
                        Visit::Iteration { unchecked: 2, .. }
                    ));
                    assert_eq!(e.history.rows[0].emissions[0].candidate.state, [1]);
                    continue;
                }
                let path: Vec<_> = e
                    .history
                    .rows
                    .iter()
                    .filter_map(|row| match row.visit {
                        Visit::Iteration { limit, depth, .. } if limit.get() == 3 => Some((
                            depth.get(),
                            row.parent,
                            row.emissions[0].candidate.state.clone(),
                        )),
                        _ => None,
                    })
                    .collect();
                assert_eq!(path, [(1, 0, vec![1]), (2, 1, vec![2])]);
            }
            other => panic!("{other:?}"),
        }
    }
}

#[test]
fn ordered_runner_counts_each_depth_and_keeps_the_shortest_failure_path() {
    use runner::{
        jit::JitRun,
        storage::{Storage, Table},
    };
    use warpspec_abi::{
        CapacityKind,
        search_counts::{ClosingTotals, DfidCounts},
        wire::claim::{
            Completion, DfidExit, ExpansionFault, Request, Search, SearchExit, Stop, Visit,
        },
    };
    use warpspec_gen::pipeline::{CompileRequest, CompileTarget, EffectGrant};
    use warpspec_host::SeenStates;

    for (name, depth, generated, distinct, path, deadlock) in [
        ("Countdown", 4, 7, 4, &[][..], true),
        ("Countdown", 5, 10, 4, &[3, 2, 1, 0], true),
        ("Countdown", 6, 10, 4, &[], false),
        ("Shortcut", 3, 7, 5, &[0, 3, 10], true),
    ] {
        let read = |extension: &str| {
            std::fs::read_to_string(repo().join(format!("tests/specs/{name}.{extension}"))).unwrap()
        };
        let mut cfg = read("cfg");
        if !deadlock {
            cfg.push_str("\nCHECK_DEADLOCK FALSE\n");
        }
        let package = pipeline::Fixture::load(name, &read("tla"), &cfg)
            .unwrap()
            .compile(
                CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Runtime)),
                Default::default(),
            )
            .unwrap();
        let request = Request {
            startup: package.startup_id(),
            execution: warpspec_abi::wire::claim::ExecutionId::fresh(),
            encoding: package.encoding(),
            model: name.to_owned().try_into().unwrap(),
            words: package.lir().unwrap().meta.words.try_into().unwrap(),
            deadlock,
            liveness: false,
            seen_states: true,
            search: Search::Dfid {
                bound: depth.try_into().unwrap(),
                max_set_size: 1_000_000.try_into().unwrap(),
            },
        };
        let run = JitRun::new(&package, &request).unwrap();
        let dir = tempfile::tempdir().unwrap();
        let width = if name == "Shortcut" { 2 } else { 1 };
        for table in [
            Table::Exact,
            Table::Compact(16.try_into().unwrap()),
            Table::Wide,
        ] {
            for spill in [None, Some((dir.path().to_owned(), 0))] {
                let storage = Storage {
                    table,
                    slots: matches!(table, Table::Compact(_)).then(|| width.try_into().unwrap()),
                    frontier: Some(width.try_into().unwrap()),
                    spill,
                    ..Default::default()
                };
                let (claim, _, states) = run.search_with(&storage).unwrap().into_parts();
                assert_eq!(
                    claim.unverified_totals(),
                    ClosingTotals::Dfid(DfidCounts {
                        generated,
                        distinct
                    }),
                    "{name}: {claim:?}"
                );
                match claim.outcome() {
                    SearchExit::Dfid(DfidExit::Finished { completion, .. }) if path.is_empty() => {
                        assert_eq!(
                            *completion,
                            if depth == 4 {
                                Completion::BoundReached
                            } else {
                                Completion::Exhausted
                            }
                        );
                    }
                    SearchExit::Dfid(DfidExit::ExpansionFailure(exit)) => {
                        let SeenStates::Recorded { states } = states else {
                            panic!("missing discoveries")
                        };
                        let mut steps = vec![];
                        for row in &exit.history.rows {
                            let Visit::Iteration { depth, .. } = row.visit else {
                                panic!("not a depth-first visit")
                            };
                            steps.truncate(depth.get() as usize - 1);
                            steps.push(states[row.parent as usize][0]);
                        }
                        match exit.failure {
                            ExpansionFault::Deadlock => assert_eq!(name, "Countdown"),
                            ExpansionFault::Check(_) => {
                                assert_eq!(name, "Shortcut");
                                steps.push(
                                    exit.history
                                        .rows
                                        .last()
                                        .unwrap()
                                        .emissions
                                        .last()
                                        .unwrap()
                                        .candidate
                                        .state[0],
                                );
                            }
                            ref other => panic!("{other:?}"),
                        }
                        assert_eq!(steps, path);
                    }
                    other => panic!("{other:?}"),
                }
                assert_eq!(dir.path().read_dir().unwrap().count(), 0);
            }
        }
        if width == 2 {
            let one = Some(std::num::NonZeroU64::MIN);
            for (slots, frontier, limit) in [
                (one, None, CapacityKind::TableFull),
                (None, one, CapacityKind::FrontierFull),
            ] {
                let storage = Storage {
                    table: Table::Compact(16.try_into().unwrap()),
                    slots,
                    frontier,
                    ..Default::default()
                };
                let stopped = run.search_with(&storage).unwrap();
                assert!(
                    matches!(stopped.claim().outcome(), SearchExit::Stopped(e) if e.reason == Stop::Capacity { limit })
                );
                assert_eq!(
                    stopped.claim().unverified_totals(),
                    ClosingTotals::Unavailable
                );
            }
        }
    }
}

#[test]
fn dfid_partial_successor_finishes_action_prints_and_exits_75() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Partial.tla");
    let cfg = dir.path().join("Partial.cfg");
    std::fs::write(
        &spec,
        "---- MODULE Partial ----\n\
         EXTENDS TLC\n\
         VARIABLES x, y\n\
         Init == x = 0 /\\ y = 0\n\
         Next == x' = 1 /\\ (TRUE \\/ (PrintT(\"late\") /\\ y' = 1))\n\
         ====\n",
    )
    .unwrap();
    std::fs::write(&cfg, "INIT Init\nNEXT Next\n").unwrap();

    let (out, v) = dfid(&[spec.to_str().unwrap(), cfg.to_str().unwrap()], 2);
    assert_eq!(out.status.code(), Some(75), "{v}");
    assert_eq!(v["exit_code"], 75, "{v}");
    assert_eq!(v["error"]["kind"], "incomplete_successor", "{v}");
    assert_eq!(v["stats"]["generated"], 3, "{v}");
    assert_eq!(v["stats"]["distinct"], 1, "{v}");
    let prints = v["prints"].as_array().expect("prints array");
    assert_eq!(prints.len(), 1, "{v}");
    assert_eq!(prints[0], "\"late\"", "{v}");
    let trace = v["trace"].as_array().expect("partial trace");
    assert_eq!(trace.len(), 2, "{v}");
    assert_eq!(trace[0]["vars"]["x"], 0, "{v}");
    assert_eq!(trace[0]["vars"]["y"], 0, "{v}");
    assert_eq!(trace[1]["vars"]["x"], 1, "{v}");
    assert!(trace[1]["vars"]["y"].is_null(), "{v}");
}

#[test]
fn dfid_alias_runs_only_for_initial_violations_not_successor_traces() {
    let dir = tempfile::tempdir().unwrap();

    // successor violation: DFIDWorker prints raw states without evaluating ALIAS
    let succ_spec = dir.path().join("AliasSucc.tla");
    let succ_cfg = dir.path().join("AliasSucc.cfg");
    std::fs::write(
        &succ_spec,
        "---- MODULE AliasSucc ----\n\
         EXTENDS Integers, TLC\n\
         VARIABLES x\n\
         Init == x = 0\n\
         Next == x' = 1\n\
         Inv == x = 0\n\
         A == [x |-> IF PrintT(\"alias-ran\") THEN x + 10 ELSE x]\n\
         ====\n",
    )
    .unwrap();
    std::fs::write(&succ_cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS A\n").unwrap();

    let (out, v) = dfid(
        &[succ_spec.to_str().unwrap(), succ_cfg.to_str().unwrap()],
        3,
    );
    assert_eq!(out.status.code(), Some(12), "{v}");
    assert_eq!(v["stats"]["generated"], 2, "{v}");
    assert_eq!(v["stats"]["distinct"], 2, "{v}");
    assert!(
        v["prints"].as_array().is_none_or(Vec::is_empty),
        "ALIAS must not run on DFID successor traces: {v}"
    );
    let trace = steps(&v);
    assert_eq!(trace.len(), 2, "{v}");
    assert_eq!(trace[0].1["x"], 0, "{v}");
    assert_eq!(trace[1].1["x"], 1, "{v}");

    // initial violation: DFIDModelChecker.doInit still calls tool.evalAlias
    let init_spec = dir.path().join("AliasInit.tla");
    let init_cfg = dir.path().join("AliasInit.cfg");
    std::fs::write(
        &init_spec,
        "---- MODULE AliasInit ----\n\
         EXTENDS Integers, TLC\n\
         VARIABLES x\n\
         Init == x = 0\n\
         Next == x' = 1\n\
         Inv == x = 1\n\
         A == [x |-> IF PrintT(\"alias-init-ran\") THEN x + 10 ELSE x]\n\
         ====\n",
    )
    .unwrap();
    std::fs::write(&init_cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS A\n").unwrap();

    let (out, v) = dfid(
        &[init_spec.to_str().unwrap(), init_cfg.to_str().unwrap()],
        3,
    );
    assert_eq!(out.status.code(), Some(12), "{v}");
    let prints = v["prints"].as_array().expect("alias prints");
    assert_eq!(prints.len(), 1, "{v}");
    assert_eq!(prints[0], "\"alias-init-ran\"", "{v}");
    let trace = steps(&v);
    assert_eq!(trace.len(), 1, "{v}");
    assert_eq!(trace[0].1["x"], 10, "{v}");
}

#[test]
fn dfid_action_collection_enforces_max_set_size() {
    let dir = tempfile::tempdir().unwrap();

    let four_spec = dir.path().join("VecFour.tla");
    let four_cfg = dir.path().join("VecFour.cfg");
    std::fs::write(
        &four_spec,
        "---- MODULE VecFour ----\n\
         EXTENDS Integers\n\
         VARIABLES x\n\
         Init == x = 0\n\
         Next == x >= 0 /\\ \\E a, b \\in 0..1 : x' = a + 2 * b\n\
         ====\n",
    )
    .unwrap();
    std::fs::write(&four_cfg, "INIT Init\nNEXT Next\n").unwrap();

    let (out, v) = dfid(
        &[
            four_spec.to_str().unwrap(),
            four_cfg.to_str().unwrap(),
            "--max-set-size",
            "2",
        ],
        2,
    );
    assert_eq!(out.status.code(), Some(255), "{v}");
    assert_eq!(v["stats"]["generated"], 1, "{v}");
    assert_eq!(v["stats"]["distinct"], 1, "{v}");

    // forced JIT must refuse rather than silently bypass --max-set-size
    let (out, v) = dfid(
        &[
            four_spec.to_str().unwrap(),
            four_cfg.to_str().unwrap(),
            "--cpu-backend",
            "jit",
            "--max-set-size",
            "2",
        ],
        2,
    );
    assert_eq!(out.status.code(), Some(1), "{v}");
    assert_eq!(v["result"], "stopped", "{v}");

    let two_spec = dir.path().join("VecTwo.tla");
    let two_cfg = dir.path().join("VecTwo.cfg");
    std::fs::write(
        &two_spec,
        "---- MODULE VecTwo ----\n\
         EXTENDS Integers\n\
         VARIABLES x\n\
         Init == x = 0\n\
         Next == x >= 0 /\\ \\E a \\in 0..1 : x' = a\n\
         ====\n",
    )
    .unwrap();
    std::fs::write(&two_cfg, "INIT Init\nNEXT Next\n").unwrap();

    let (out, v) = dfid(
        &[
            two_spec.to_str().unwrap(),
            two_cfg.to_str().unwrap(),
            "--max-set-size",
            "2",
        ],
        2,
    );
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(v["stats"]["generated"], 3, "{v}");
    assert_eq!(v["stats"]["distinct"], 2, "{v}");
}

#[test]
fn dfid_classifies_invariant_and_next_traps_on_each_compiler() {
    use warpspec_abi::{StopReason, TrapReason};

    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("DfidTraps.tla");
    let cfg = spec.with_extension("cfg");
    for (guard, trap, reason) in [
        (
            r"x < 5 \/ (\E f \in [s -> s] : f[1] = 1)",
            TrapReason::Unsupported,
            StopReason::Unsupported,
        ),
        (
            r"x # 5 \/ Cardinality((SUBSET s) \cup {{9}}) > 1",
            TrapReason::SetCharge,
            StopReason::Unsettled,
        ),
    ] {
        for invariant in [false, true] {
            let base = r"---- MODULE DfidTraps ----
EXTENDS Integers, FiniteSets
VARIABLES x, s
Init == x = 0 /\ s = {1}
Next == x < 6 /\ x' = x + 1 /\ s' = s \cup {x}";
            let (body, checks) = if invariant {
                (format!("{base}\nInv == {guard}"), "INVARIANT Inv")
            } else {
                (format!("{base} /\\ ({guard})"), "")
            };
            std::fs::write(&spec, format!("{body}\n====\n")).unwrap();
            std::fs::write(
                &cfg,
                format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{checks}\n"),
            )
            .unwrap();
            for backend in crate::harness::active_backends(&["jit", "rustc"]) {
                let (out, report) = dfid(
                    &[
                        spec.to_str().unwrap(),
                        cfg.to_str().unwrap(),
                        "--cpu-backend",
                        backend,
                        "--max-set-size",
                        "33",
                    ],
                    10,
                );
                assert_eq!(out.status.code(), Some(1), "{backend}: {report}");
                assert_eq!(report["result"], "stopped", "{backend}: {report}");
                assert_eq!(
                    report["error"]["reason"],
                    reason.as_wire(),
                    "{backend}: {report}"
                );
                let message = report["error"]["message"].as_str().unwrap();
                assert!(message.contains(trap.description()), "{backend}: {report}");
                assert!(
                    report["violation"].is_null() && report["trace"].is_null(),
                    "{report}"
                );
            }
        }
    }
}

#[test]
fn dfid_stops_on_an_incomplete_action_before_reporting_its_invariant() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("SameAction.tla");
    let cfg = spec.with_extension("cfg");
    std::fs::write(
        &spec,
        r#"---- MODULE SameAction ----
EXTENDS Integers, FiniteSets, TLC
VARIABLES x, s
Init == x = 0 /\ s = {1}
Grow == x < 14 /\ x' = x + 1 /\ s' = s \cup {x}
Choose == x = 14 /\
    \E k \in {1, 2} :
        IF k = 1 THEN x' = 15 /\ s' = s
        ELSE Cardinality(SUBSET s) > 1 /\ Assert(FALSE, "boom") /\ x' = 16 /\ s' = s
Next == Grow \/ Choose
Inv == x /= 15
====
"#,
    )
    .unwrap();
    std::fs::write(
        &cfg,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();

    // TLC raises the assertion while building Choose, before checking Inv on any of its states.
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let (out, report) = dfid(
            &[
                spec.to_str().unwrap(),
                cfg.to_str().unwrap(),
                "--cpu-backend",
                backend,
            ],
            16,
        );
        assert_eq!(out.status.code(), Some(1), "{backend}: {report}");
        assert_eq!(report["result"], "stopped", "{backend}: {report}");
        assert_eq!(report["cpu_backend"], backend, "{report}");
        assert_eq!(report["error"]["kind"], "runner", "{report}");
        assert!(
            report["error"]["message"]
                .as_str()
                .unwrap()
                .contains("incomplete depth-first action vector"),
            "{report}"
        );
        assert_eq!(
            report["error"]["reason"], "unsupported",
            "{backend}: {report}"
        );
        for key in ["stats", "violation", "trace"] {
            assert!(report[key].is_null(), "{backend}: {report}");
        }
    }
}

#[test]
fn skipping_an_action_property_keeps_the_rest_of_the_dfid_search() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("IgnorePruned.tla");
    std::fs::write(
        &spec,
        r"---- MODULE IgnorePruned ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == (x' = 1) \/ (x' = 2)
Keep == x # 1
Prop == [][x' # 1]_x
Inv == x # 99
====",
    )
    .unwrap();
    std::fs::write(
        spec.with_extension("cfg"),
        "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT Inv\nPROPERTY Prop\n",
    )
    .unwrap();
    let spec = spec.to_str().unwrap();
    let (out, v) = dfid(&[spec], 3);
    assert_eq!(out.status.code(), Some(13), "{v}");
    assert_eq!(v["violation"]["property"], "Prop");
    assert_eq!(v["stats"]["generated"], 2);
    assert_eq!(v["stats"]["distinct"], 1);
    assert_eq!(v["trace"][1]["pruned"], true);
    assert_eq!(v["trace"][1]["vars"]["x"], 1);

    // TLC with Prop omitted still counts the pruned state on all three expansions
    assert_eq!(passed(&[spec, "--skip-liveness"], 3), (7, 2, 2, true));
}

/// TLC splits the constant existential into two actions. A domain that reads
/// x keeps both branches in one action and the assertion then comes first
#[test]
fn dfid_checks_pruned_successors_only_after_their_action_is_complete() {
    let dir = tempfile::tempdir().unwrap();
    for (name, domain, keep, exit, generated) in [
        ("SplitPruned", "{1, 2}", "x # 1", 12, 2),
        (
            "WholePruned",
            "(IF x = 0 THEN {1, 2} ELSE {1})",
            "x # 1",
            255,
            1,
        ),
        (
            "WholeConstraint",
            "(IF x = 0 THEN {1, 2} ELSE {1})",
            r"IF x = 1 THEN 1 \div 0 = 0 ELSE TRUE",
            255,
            1,
        ),
    ] {
        let spec = dir.path().join(format!("{name}.tla"));
        std::fs::write(
            &spec,
            format!(
                r#"---- MODULE {name} ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == \E k \in {domain} :
    IF k = 1 THEN x' = 1 ELSE Assert(FALSE, "next boom") /\ x' = 2
Keep == {keep}
Inv == x # 1
===="#
            ),
        )
        .unwrap();
        std::fs::write(
            spec.with_extension("cfg"),
            "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT Inv\n",
        )
        .unwrap();
        for backend in crate::harness::active_backends(&["auto", "jit", "rustc"]) {
            let (out, v) = dfid(&[spec.to_str().unwrap(), "--cpu-backend", backend], 2);
            if exit == 255 && backend != "auto" {
                assert_eq!(out.status.code(), Some(1), "{backend}: {v}");
                assert_eq!(v["result"], "stopped", "{v}");
                assert_eq!(v["error"]["reason"], "unsupported", "{v}");
                for key in ["stats", "violation", "trace"] {
                    assert!(v[key].is_null(), "{v}");
                }
                continue;
            }
            assert_eq!(out.status.code(), Some(exit), "{backend}: {v}");
            assert_eq!(v["stats"]["generated"], generated, "{v}");
            assert_eq!(v["stats"]["distinct"], 1, "{v}");
            let xs: Vec<_> = steps(&v).into_iter().map(|(_, s)| s["x"].clone()).collect();
            if exit == 12 {
                assert_eq!(v["violation"]["property"], "Inv");
                assert_eq!(xs, [0, 1]);
            } else {
                assert_eq!(v["error"]["kind"], "assert");
                assert_eq!(xs, [0]);
            }
        }
    }
}

#[test]
fn dfid_counts_passing_pruned_copies_in_the_completed_action() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("PrunedCounts.tla");
    std::fs::write(
        &spec,
        r#"---- MODULE PrunedCounts ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
A == x' \in 1..2
B == Assert(FALSE, "later") /\ x' = 3
C == x' = 4
Next == A \/ B \/ C
Keep == x # 1 /\ x # 4
Inv == x # 2 /\ x # 4
===="#,
    )
    .unwrap();
    std::fs::write(
        spec.with_extension("cfg"),
        "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT Inv\n",
    )
    .unwrap();
    for backend in crate::harness::active_backends(&["interp", "jit", "rustc"]) {
        let (out, v) = dfid(&[spec.to_str().unwrap(), "--cpu-backend", backend], 2);
        assert_eq!(out.status.code(), Some(12), "{backend}: {v}");
        assert_eq!(v["violation"]["property"], "Inv");
        assert_eq!(v["stats"]["generated"], 3, "{v}");
        assert_eq!(v["stats"]["distinct"], 2, "{v}");
        let trace = steps(&v);
        assert_eq!(trace.len(), 2);
        assert_eq!(trace[0].1["x"], 0);
        assert_eq!(trace[1].1["x"], 2);
    }
}

#[test]
fn dfid_counts_all_copies_of_a_failing_pruned_build() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("PrunedCopies.tla");
    std::fs::write(
        &spec,
        r"---- MODULE PrunedCopies ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == (x' = 1) \/ (\E k \in (IF x = 0 THEN {1, 2} ELSE {1}) : x' = 2)
Keep == x # 2
Inv == x # 2
====",
    )
    .unwrap();
    std::fs::write(
        spec.with_extension("cfg"),
        "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT Inv\n",
    )
    .unwrap();
    for backend in crate::harness::active_backends(&["interp", "jit", "rustc"]) {
        let (out, v) = dfid(&[spec.to_str().unwrap(), "--cpu-backend", backend], 3);
        assert_eq!(out.status.code(), Some(12), "{backend}: {v}");
        assert_eq!(v["violation"]["property"], "Inv");
        assert_eq!(v["stats"]["generated"], 4);
        assert_eq!(v["stats"]["distinct"], 2);
        assert_eq!(v["trace"][1]["pruned"], true);
        assert_eq!(v["trace"][1]["vars"]["x"], 2);
    }
}

#[test]
fn dfid_recovers_the_ordered_traces_for_legacy_specs() {
    let (out, v) = dfid(&["specs/regress/TraceOverflow.tla"], 10);
    assert_eq!(out.status.code(), Some(255), "{v}");
    assert_eq!(v["error"]["kind"], "next_evaluation");
    assert_eq!(v["error"]["action"], "Div");
    assert_eq!(v["stats"]["generated"], 13);
    assert_eq!(v["stats"]["distinct"], 4);
    let xs = |v: &Value| {
        steps(v)
            .into_iter()
            .map(|(_, vars)| vars["x"].as_u64().unwrap())
            .collect::<Vec<_>>()
    };
    assert_eq!(xs(&v), [0, 1, 2]);

    let (out, v) = dfid(&["specs/regress/TracePruned.tla"], 3);
    assert_eq!(out.status.code(), Some(12), "{v}");
    assert_eq!(v["violation"]["property"], "Inv");
    assert_eq!(xs(&v), [0, 2, 4]);
    assert_eq!(v["trace"][2]["pruned"], true);
}

#[test]
fn dfid_constraint_action_constraint_and_action_property_errors_count_replay() {
    let dir = tempfile::tempdir().unwrap();

    let cf_spec = dir.path().join("ConstraintFault.tla");
    let cf_cfg = dir.path().join("ConstraintFault.cfg");
    std::fs::write(
        &cf_spec,
        "---- MODULE ConstraintFault ----\n\
         EXTENDS Integers\n\
         VARIABLES x\n\
         Init == x = 0\n\
         Next == x' \\in 1..2\n\
         C == IF x = 1 THEN 1 \\div 0 = 0 ELSE TRUE\n\
         ====\n",
    )
    .unwrap();
    std::fs::write(&cf_cfg, "INIT Init\nNEXT Next\nCONSTRAINT C\n").unwrap();

    for (bound, generated) in [(2, 3), (3, 5)] {
        let (out, v) = dfid(
            &[cf_spec.to_str().unwrap(), cf_cfg.to_str().unwrap()],
            bound,
        );
        assert_eq!(out.status.code(), Some(255), "bound {bound}: {v}");
        assert_eq!(v["stats"]["generated"], generated, "bound {bound}: {v}");
        assert_eq!(v["stats"]["distinct"], 1, "bound {bound}: {v}");
    }

    let ac_spec = dir.path().join("ActionConstraintFault.tla");
    let ac_cfg = dir.path().join("ActionConstraintFault.cfg");
    std::fs::write(
        &ac_spec,
        "---- MODULE ActionConstraintFault ----\n\
         EXTENDS Integers\n\
         VARIABLES x\n\
         Init == x = 0\n\
         Next == x' \\in 1..2\n\
         AC == IF x' = 1 THEN 1 \\div 0 = 0 ELSE TRUE\n\
         ====\n",
    )
    .unwrap();
    std::fs::write(&ac_cfg, "INIT Init\nNEXT Next\nACTION_CONSTRAINT AC\n").unwrap();

    for (bound, generated) in [(2, 3), (3, 5)] {
        let (out, v) = dfid(
            &[ac_spec.to_str().unwrap(), ac_cfg.to_str().unwrap()],
            bound,
        );
        assert_eq!(out.status.code(), Some(255), "bound {bound}: {v}");
        assert_eq!(v["stats"]["generated"], generated, "bound {bound}: {v}");
        assert_eq!(v["stats"]["distinct"], 1, "bound {bound}: {v}");
    }

    let ap_spec = dir.path().join("ActionPropFault.tla");
    let ap_cfg = dir.path().join("ActionPropFault.cfg");
    std::fs::write(
        &ap_spec,
        "---- MODULE ActionPropFault ----\n\
         EXTENDS Integers\n\
         VARIABLES x\n\
         Init == x = 0\n\
         Next == x' \\in 1..2\n\
         P == [][IF x' = 1 THEN 1 \\div 0 = 0 ELSE TRUE]_x\n\
         ====\n",
    )
    .unwrap();
    std::fs::write(&ap_cfg, "INIT Init\nNEXT Next\nPROPERTY P\n").unwrap();

    for (bound, generated) in [(2, 3), (3, 5)] {
        let (out, v) = dfid(
            &[ap_spec.to_str().unwrap(), ap_cfg.to_str().unwrap()],
            bound,
        );
        assert_eq!(out.status.code(), Some(13), "bound {bound}: {v}");
        assert_eq!(v["stats"]["generated"], generated, "bound {bound}: {v}");
        assert_eq!(v["stats"]["distinct"], 2, "bound {bound}: {v}");
    }
}

/// An invariant's error is placed by the next iteration's replay of the parent, which counts
/// the parent's successors again. A CONSTRAINT's error hides what else its action generates
/// from a compiled walk, so a forced engine stops with no answer and the default runs the
/// interpreter. TLC 2026.11.28, `-workers 1 -dfid 2` and `-dfid 3`
#[test]
fn dfid_places_a_raised_check_alike_on_every_engine() {
    let dir = tempfile::tempdir().unwrap();
    // the domain reads x, so the `\E` is one action
    let whole = "\\E i \\in 1..(IF x = 0 THEN 10 ELSE 1) : x' = i";
    for (name, next, inv, keep, answers) in [
        (
            "DfidInvariantRaises",
            "\\E i \\in 1..3 : x' = i",
            "IF x = 1 THEN 1 \\div (x - 1) = 1 ELSE x # 3",
            None,
            [(2, 76, 2, 2), (3, 12, 5, 4)],
        ),
        (
            "DfidConstraintRaisesLater",
            whole,
            "x # 1",
            Some("IF x = 2 THEN 1 \\div 0 = 1 ELSE TRUE"),
            [(2, 12, 11, 2), (3, 12, 11, 2)],
        ),
    ] {
        let spec = dir.path().join(format!("{name}.tla"));
        let cfg = dir.path().join(format!("{name}.cfg"));
        let constraint = keep.map_or("", |_| "CONSTRAINT Keep\n");
        let keep = keep.unwrap_or("TRUE");
        std::fs::write(
            &spec,
            format!(
                "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == {next}\nInv == {inv}\nKeep == {keep}\n====\n"
            ),
        )
        .unwrap();
        std::fs::write(
            &cfg,
            format!("INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n{constraint}"),
        )
        .unwrap();
        for engine in crate::harness::active_backends(&["auto", "jit", "rustc", "interp"]) {
            for (bound, exit, generated, distinct) in answers {
                let (out, v) = dfid(
                    &[
                        spec.to_str().unwrap(),
                        cfg.to_str().unwrap(),
                        "--cpu",
                        "--cpu-backend",
                        engine,
                    ],
                    bound,
                );
                let at = format!("{name} --dfid {bound} on {engine}: {v}");
                if !constraint.is_empty() && matches!(engine, "jit" | "rustc") {
                    assert_eq!(out.status.code(), Some(1), "{at}");
                    assert_eq!(v["result"], "stopped", "{at}");
                    assert_eq!(v["error"]["reason"], "unsupported", "{at}");
                    assert!(v["trace"].is_null() && v["stats"].is_null(), "{at}");
                    continue;
                }
                assert_eq!(out.status.code(), Some(exit), "{at}");
                assert_eq!(v["stats"]["generated"], generated, "{at}");
                assert_eq!(v["stats"]["distinct"], distinct, "{at}");
                let xs: Vec<_> = v["trace"]
                    .as_array()
                    .expect("a trace")
                    .iter()
                    .map(|s| s["vars"]["x"].clone())
                    .collect();
                assert_eq!(xs, [0, 1], "{at}");
            }
        }
    }
}

#[test]
fn dfid_initial_check_errors_avoid_internal_faults() {
    let dir = tempfile::tempdir().unwrap();

    // initial CONSTRAINT error replays cleanly to exit 75 with 3/1, never Fault::Internal
    let ic_spec = dir.path().join("InitConstraintErr.tla");
    let ic_cfg = dir.path().join("InitConstraintErr.cfg");
    std::fs::write(
        &ic_spec,
        "---- MODULE InitConstraintErr ----\n\
         EXTENDS Integers\n\
         VARIABLES x\n\
         Init == x \\in 0..2\n\
         Next == x' = x\n\
         C == IF x = 1 THEN 1 \\div 0 = 0 ELSE TRUE\n\
         ====\n",
    )
    .unwrap();
    std::fs::write(&ic_cfg, "INIT Init\nNEXT Next\nCONSTRAINT C\n").unwrap();

    let (out, v) = dfid(&[ic_spec.to_str().unwrap(), ic_cfg.to_str().unwrap()], 2);
    assert_eq!(out.status.code(), Some(75), "{v}");
    assert_eq!(v["stats"]["generated"], 3, "{v}");
    assert_eq!(v["stats"]["distinct"], 1, "{v}");
    assert_ne!(v["error"]["reason"], "internal", "{v}");

    // initial INVARIANT error under DFID hits a TLC pass-2 bug (exits 0); refuse cleanly
    let inv_spec = dir.path().join("InitCheckErr.tla");
    let inv_cfg = dir.path().join("InitCheckErr.cfg");
    std::fs::write(
        &inv_spec,
        "---- MODULE InitCheckErr ----\n\
         EXTENDS Integers\n\
         VARIABLES x\n\
         Init == x \\in 0..1\n\
         Next == x' = x\n\
         Inv == IF x = 1 THEN 1 \\div 0 = 0 ELSE TRUE\n\
         ====\n",
    )
    .unwrap();
    std::fs::write(&inv_cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();

    let spec = inv_spec.to_str().unwrap();
    let cfg = inv_cfg.to_str().unwrap();
    for cpu in crate::harness::active_backends(&["auto", "jit", "rustc", "interp"]) {
        let (out, v) = dfid(&[spec, cfg, "--cpu-backend", cpu], 2);
        assert_eq!(out.status.code(), Some(1), "{cpu}: {v}");
        assert_eq!(v["result"], "stopped", "{cpu}: {v}");
        assert_eq!(v["error"]["reason"], "unsupported", "{cpu}: {v}");
        assert!(v["stats"].is_null(), "{cpu}: {v}");
    }

    // initial INVARIANT or PROPERTY error on a CONSTRAINT-pruned state was never stored in the
    // fingerprint set, so TLC's second pass repeats the check and exits 75 with 1/0
    let pruned_spec = dir.path().join("PrunedInitErr.tla");
    std::fs::write(
        &pruned_spec,
        "---- MODULE PrunedInitErr ----\n\
         EXTENDS Integers\n\
         VARIABLES x\n\
         Init == x = 0\n\
         Next == x' = x\n\
         C == x < 0\n\
         Inv == 1 \\div x = 0\n\
         ====\n",
    )
    .unwrap();
    for (name, extra, want_exit) in [
        ("PrunedInv.cfg", "INVARIANT Inv\n", 75),
        ("PrunedProp.cfg", "PROPERTY Inv\n", 75),
        ("PrunedOnly.cfg", "", 0),
    ] {
        let cfg = dir.path().join(name);
        std::fs::write(&cfg, format!("INIT Init\nNEXT Next\nCONSTRAINT C\n{extra}")).unwrap();
        for cpu in ["auto", "interp"] {
            let (out, v) = dfid(
                &[
                    pruned_spec.to_str().unwrap(),
                    cfg.to_str().unwrap(),
                    "--cpu-backend",
                    cpu,
                ],
                3,
            );
            assert_eq!(out.status.code(), Some(want_exit), "{name} {cpu}: {v}");
            assert_eq!(v["stats"]["generated"], 1, "{name} {cpu}: {v}");
            assert_eq!(v["stats"]["distinct"], 0, "{name} {cpu}: {v}");
        }
    }
}

#[test]
fn dfid_identity_view_passes_while_colliding_view_refuses() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("IdView.tla");
    let cfg = dir.path().join("IdView.cfg");
    std::fs::write(
        &spec,
        "---- MODULE IdView ----\n\
         EXTENDS Integers\n\
         VARIABLES x\n\
         Init == x = 0\n\
         Next == x' = (x + 1) % 2\n\
         Inv == x < 2\n\
         V == x\n\
         ====\n",
    )
    .unwrap();
    std::fs::write(&cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\nVIEW V\n").unwrap();

    let check = |cpu: &str| {
        dfid(
            &[
                spec.to_str().unwrap(),
                cfg.to_str().unwrap(),
                "--cpu-backend",
                cpu,
            ],
            3,
        )
    };
    for cpu in crate::harness::active_backends(&["auto", "interp", "jit", "rustc"]) {
        let (out, v) = check(cpu);
        assert_eq!(out.status.code(), Some(0), "{cpu}: {v}");
        assert_eq!(v["stats"]["generated"], 4, "{cpu}: {v}");
        assert_eq!(v["stats"]["distinct"], 2, "{cpu}: {v}");
    }

    let identity = std::fs::read_to_string(&spec).unwrap();
    let constant = identity.replace("V == x\n", "V == 0\n");
    // 0 and 2 share a view class, and only the third state meets it again
    let parity = identity
        .replace("% 2", "% 3")
        .replace("x < 2", "x < 3")
        .replace("V == x\n", "V == x % 2\n");
    for text in [constant, parity] {
        std::fs::write(&spec, &text).unwrap();
        for cpu in crate::harness::active_backends(&["auto", "interp", "jit", "rustc"]) {
            let (out, v) = check(cpu);
            assert_eq!(out.status.code(), Some(1), "{cpu}: {v}");
            assert_eq!(v["result"], "stopped", "{cpu}: {v}");
            assert_eq!(v["error"]["reason"], "unsupported", "{cpu}: {v}");
            assert!(v["stats"].is_null() && v["trace"].is_null(), "{cpu}: {v}");
        }
    }
}
