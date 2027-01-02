//! `warpspec conform` end to end: logs of full and partial states checked against real specs
//! (EWD998, KeyValueStore) and small regression specs, with the verdict's exit code, its
//! diagnostics and the JSON report

#[path = "support/harness.rs"]
mod harness;

use std::path::{Path, PathBuf};
use std::process::Output;

use harness::{json, stdout, warpspec};
use serde_json::Value;

const EWD998: [&str; 2] = [
    "specs/ewd998/EWD998.tla",
    "specs/ewd998/EWD998_N3_safety.cfg",
];
const KVS: [&str; 2] = ["specs/kvs/MCKVS.tla", "specs/kvs/MCKVSSafetySmall.cfg"];
const COUNTDOWN: [&str; 2] = ["tests/specs/Countdown.tla", "tests/specs/Countdown.cfg"];
const JUGS: [&str; 2] = ["tests/specs/Jugs.tla", "tests/specs/Jugs.cfg"];
const ACT_FIRST: [&str; 2] = ["tests/specs/ActFirst.tla", "tests/specs/ActFirst.cfg"];
const MERGE: [&str; 2] = [
    "tests/specs/ConformChecks.tla",
    "tests/specs/ConformMerge.cfg",
];
const TEMPORAL: [&str; 2] = [
    "tests/specs/ConformChecks.tla",
    "tests/specs/ConformTemporal.cfg",
];

const INIT_ERROR: [&str; 2] = [
    "tests/specs/ConformChecks.tla",
    "tests/specs/ConformInitError.cfg",
];
const HIDDEN: [&str; 2] = [
    "tests/specs/ConformHidden.tla",
    "tests/specs/ConformHidden.cfg",
];
const RUNTIME_LEVEL: [&str; 2] = [
    "specs/regress/RuntimeLevel.tla",
    "specs/regress/RuntimeLevel.cfg",
];
const RUNTIME_REGISTERS: [&str; 2] = [
    "specs/regress/RuntimeRegisters.tla",
    "specs/regress/RuntimeRegisters.cfg",
];
const VIEW_INIT: [&str; 2] = [
    "specs/regress/ViewInitCollapse.tla",
    "specs/regress/ViewInitCollapse.cfg",
];

/// `lines` written as a log in `dir`
fn log(dir: &Path, name: &str, lines: &[&str]) -> PathBuf {
    let path = dir.join(name);
    std::fs::write(&path, lines.join("\n") + "\n").expect("write the log");
    path
}

fn conform(spec: [&str; 2], log: &Path, extra: &[&str]) -> Output {
    let log = log.to_str().expect("a UTF-8 path");
    let mut args = vec!["conform", spec[0], spec[1], log];
    args.extend_from_slice(extra);
    warpspec(&args).output().expect("run warpspec conform")
}

fn conform_json(spec: [&str; 2], log: &Path, extra: &[&str]) -> (Option<i32>, Value) {
    let out = conform(spec, log, &[extra, &["--json"]].concat());
    (out.status.code(), json(&out))
}

/// A run of EWD998 on three nodes: node 0 sends node 1 a message, which wakes it, and the
/// token goes around once and comes back black
const EWD998_RUN: &[&str] = &[
    r#"{"active": {"0": true, "1": false, "2": false}, "color": {"0": "white", "1": "white", "2": "white"}, "counter": {"0": 0, "1": 0, "2": 0}, "pending": {"0": 0, "1": 0, "2": 0}, "token": {"pos": 0, "q": 0, "color": "black"}}"#,
    r#"{"state": {"active": {"0": true, "1": false, "2": false}, "color": {"0": "white", "1": "white", "2": "white"}, "counter": {"0": 1, "1": 0, "2": 0}, "pending": {"0": 0, "1": 1, "2": 0}, "token": {"pos": 0, "q": 0, "color": "black"}}, "action": "SendMsg"}"#,
    r#"{"state": {"active": {"0": true, "1": true, "2": false}, "color": {"0": "white", "1": "black", "2": "white"}, "counter": {"0": 1, "1": -1, "2": 0}, "pending": {"0": 0, "1": 0, "2": 0}, "token": {"pos": 0, "q": 0, "color": "black"}}, "action": "RecvMsg"}"#,
    r#"{"state": {"active": {"0": true, "1": true, "2": false}, "color": {"0": "white", "1": "black", "2": "white"}, "counter": {"0": 1, "1": -1, "2": 0}, "pending": {"0": 0, "1": 0, "2": 0}, "token": {"pos": 2, "q": 0, "color": "white"}}, "action": "InitiateProbe"}"#,
    r#"{"state": {"active": {"0": false, "1": true, "2": false}, "color": {"0": "white", "1": "black", "2": "white"}, "counter": {"0": 1, "1": -1, "2": 0}, "pending": {"0": 0, "1": 0, "2": 0}, "token": {"pos": 2, "q": 0, "color": "white"}}, "action": "Deactivate"}"#,
    r#"{"state": {"active": {"0": false, "1": false, "2": false}, "color": {"0": "white", "1": "black", "2": "white"}, "counter": {"0": 1, "1": -1, "2": 0}, "pending": {"0": 0, "1": 0, "2": 0}, "token": {"pos": 2, "q": 0, "color": "white"}}, "action": "Deactivate"}"#,
    r#"{"state": {"active": {"0": false, "1": false, "2": false}, "color": {"0": "white", "1": "black", "2": "white"}, "counter": {"0": 1, "1": -1, "2": 0}, "pending": {"0": 0, "1": 0, "2": 0}, "token": {"pos": 1, "q": 0, "color": "white"}}, "action": "PassToken"}"#,
    r#"{"state": {"active": {"0": false, "1": false, "2": false}, "color": {"0": "white", "1": "white", "2": "white"}, "counter": {"0": 1, "1": -1, "2": 0}, "pending": {"0": 0, "1": 0, "2": 0}, "token": {"pos": 0, "q": -1, "color": "black"}}, "action": "PassToken"}"#,
];

#[test]
fn ewd998_full_trace_conforms_in_human_and_json_output() {
    let dir = tempfile::tempdir().expect("temp dir");
    let full = log(dir.path(), "ewd998.jsonl", EWD998_RUN);
    let human = conform(EWD998, &full, &[]);
    assert_eq!(human.status.code(), Some(0), "{}", stdout(&human));
    assert!(
        stdout(&human).contains("The log conforms to the spec: 8 observations matched"),
        "{}",
        stdout(&human)
    );

    let (code, v) = conform_json(EWD998, &full, &["--no-stutter"]);
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(v["verdict"], "conforms");
    assert_eq!(v["exit_code"], 0);
    assert_eq!(v["observations"], 8);
    assert_eq!(v["matched"], 8);
    assert_eq!(v["stutter"], false);
    // a full state matches exactly one spec state
    assert_eq!(v["frontier_max"], 1);
    assert_eq!(v["frontier"], 1);
    let invariants: Vec<&str> = v["checked"]["invariants"]
        .as_array()
        .expect("the invariants checked")
        .iter()
        .filter_map(Value::as_str)
        .collect();
    assert_eq!(invariants, ["TerminationDetection", "Inv", "TypeOK"]);
    assert!(v["cpu_backend"].is_string(), "{v}");
}

#[test]
fn ewd998_partial_trace_matches_any_value_of_unobserved_variables() {
    let dir = tempfile::tempdir().expect("temp dir");
    // only the token is observed: Init's 64 states with the token at node 0 all match
    let partial = log(
        dir.path(),
        "token.jsonl",
        &[
            r#"{"token": {"pos": 0, "q": 0, "color": "black"}}"#,
            r#"{"token": {"pos": 2, "q": 0, "color": "white"}, "action": "InitiateProbe"}"#,
            r#"{"token": {"pos": 1, "q": 0, "color": "white"}, "action": "PassToken"}"#,
        ],
    );
    let (code, v) = conform_json(EWD998, &partial, &[]);
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(v["frontier_max"], 64, "{v}");

    // node 2 holds the token while active, so PassToken cannot move it with node 2 active
    let active = log(
        dir.path(),
        "active.jsonl",
        &[
            r#"{"active": {"0": true, "1": true, "2": true}, "token": {"pos": 0, "q": 0, "color": "black"}}"#,
            r#"{"token": {"pos": 2, "q": 0, "color": "white"}}"#,
            r#"{"token": {"pos": 1, "q": 0, "color": "white"}}"#,
        ],
    );
    let (code, v) = conform_json(EWD998, &active, &[]);
    assert_eq!(code, Some(21), "{v}");
    assert_eq!(v["mismatch"]["line"], 3);
    // Deactivate(2) would allow it in one more step, which --hidden 1 permits
    let (code, v) = conform_json(EWD998, &active, &["--hidden", "1"]);
    assert_eq!(code, Some(0), "{v}");
}

#[test]
fn kvs_hidden_steps_explain_a_log_of_commits() {
    let dir = tempfile::tempdir().expect("temp dir");
    // the store is all that is logged; opening the transaction and its write go unobserved
    let commits = log(
        dir.path(),
        "commits.jsonl",
        &[
            r#"{"store": {"k1": "NoVal", "k2": "NoVal"}, "tx": []}"#,
            r#"{"store": {"k1": "v1", "k2": "NoVal"}, "action": "Next"}"#,
            r##"{"store": {"k1": "v1", "k2": "v2"}, "tx": {"#set": []}}"##,
        ],
    );
    let (code, v) = conform_json(KVS, &commits, &[]);
    assert_eq!(code, Some(21), "{v}");
    assert_eq!(v["verdict"], "transition_mismatch");
    assert_eq!(v["mismatch"]["line"], 2);
    // TLC splits Next no further than an \E over a set known only at run time, so CloseTx,
    // under \E t \in tx, is part of the action named Next
    assert_eq!(v["mismatch"]["expected"]["action"], "Next");

    // OpenTx and Add hide before each CloseTx
    let (code, v) = conform_json(KVS, &commits, &["--hidden", "2"]);
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(v["hidden"], 2);
    assert_eq!(v["matched"], 3);
    // one hidden step is too few
    let (code, v) = conform_json(KVS, &commits, &["--hidden", "1"]);
    assert_eq!(code, Some(21), "{v}");
}

#[test]
fn kvs_action_names_restrict_the_matching_steps() {
    let dir = tempfile::tempdir().expect("temp dir");
    let opened = |action: &str| {
        log(
            dir.path(),
            &format!("{}.jsonl", action.replace(['(', ')'], "_")),
            &[
                r#"{"tx": []}"#,
                &format!(r#"{{"tx": ["t1"], "action": "{action}"}}"#),
            ],
        )
    };
    for ok in ["OpenTx", "OpenTx(t1)"] {
        let (code, v) = conform_json(KVS, &opened(ok), &[]);
        assert_eq!(code, Some(0), "{ok}: {v}");
    }

    // the state is right but the action is not, and the nearest candidate says so
    let (code, v) = conform_json(KVS, &opened("Next"), &[]);
    assert_eq!(code, Some(21), "{v}");
    let nearest = &v["mismatch"]["nearest"][0];
    assert_eq!(nearest["action"], "OpenTx", "{v}");
    assert_eq!(nearest["action_matches"], false);
    assert_eq!(nearest["diff"], serde_json::json!([]));
    assert_eq!(nearest["distance"], 1);

    let (code, v) = conform_json(KVS, &opened("OpenTx(t2)"), &[]);
    assert_eq!(code, Some(21), "{v}");
    assert_eq!(v["mismatch"]["nearest"][0]["call"], "OpenTx(t2)", "{v}");
    assert_eq!(v["mismatch"]["nearest"][0]["diff"][0]["var"], "tx");

    // an action the spec does not have stops with the line that names it: CloseTx is under
    // an \E over the state's open transactions, so TLC's actions name it Next
    let (code, v) = conform_json(KVS, &opened("CloseTx"), &[]);
    assert_eq!(code, Some(1), "{v}");
    assert_eq!(v["error"]["kind"], "usage");
    assert_eq!(
        v["error"]["message"],
        "log line 2: unknown action CloseTx; the spec's actions are OpenTx, Next"
    );
}

#[test]
fn init_mismatch_exits_20_with_the_nearest_initial_state() {
    let dir = tempfile::tempdir().expect("temp dir");
    let bad = log(dir.path(), "init.jsonl", &[r#"{"x": 5}"#, r#"{"x": 4}"#]);
    let (code, v) = conform_json(COUNTDOWN, &bad, &[]);
    assert_eq!(code, Some(20), "{v}");
    assert_eq!(v["verdict"], "init_mismatch");
    assert_eq!(v["exit_code"], 20);
    let m = &v["mismatch"];
    assert_eq!(m["line"], 1);
    assert_eq!(m["init_states"], 1);
    assert_eq!(m["nearest"][0]["diff"][0]["var"], "x");
    assert_eq!(m["nearest"][0]["diff"][0]["expected"], 5);
    assert_eq!(m["nearest"][0]["diff"][0]["actual"], 3);

    let human = conform(COUNTDOWN, &bad, &[]);
    assert_eq!(human.status.code(), Some(20));
    let text = stdout(&human);
    assert!(
        text.contains("Error: log line 1 matches none of the spec's 1 initial state."),
        "{text}"
    );
    assert!(text.contains("x: log has 5, spec has 3"), "{text}");
}

#[test]
fn transition_mismatch_exits_21_with_the_nearest_successor_diff() {
    let dir = tempfile::tempdir().expect("temp dir");
    // blank lines keep their numbers, so the mismatch names line 5 of the file
    let skip = log(
        dir.path(),
        "skip.jsonl",
        &[r#"{"x": 3}"#, "", r#"{"x": 2}"#, "", r#"{"x": 0}"#],
    );
    let (code, v) = conform_json(COUNTDOWN, &skip, &["--nearest", "2"]);
    assert_eq!(code, Some(21), "{v}");
    let m = &v["mismatch"];
    assert_eq!(m["line"], 5);
    assert_eq!(m["last_matched"]["line"], 3);
    assert_eq!(m["last_matched"]["total"], 1);
    assert_eq!(m["last_matched"]["states"][0]["vars"]["x"], 2);
    // the step of Next ranks before stuttering, which is as far from the log
    let nearest = m["nearest"].as_array().expect("nearest candidates");
    assert_eq!(nearest.len(), 2);
    assert_eq!(nearest[0]["action"], "Next");
    assert_eq!(nearest[0]["from_line"], 3);
    assert_eq!(nearest[0]["diff"][0]["actual"], 1);
    assert_eq!(nearest[1]["action"], "Stuttering");
    // the behavior up to the state the nearest successor leaves from
    let trace = m["trace"].as_array().expect("a trace");
    assert_eq!(trace.len(), 2);
    assert_eq!(trace[0]["line"], 1);
    assert_eq!(trace[1]["line"], 3);
    assert_eq!(trace[1]["vars"]["x"], 2);

    let human = conform(COUNTDOWN, &skip, &[]);
    assert_eq!(human.status.code(), Some(21));
    let text = stdout(&human);
    assert!(
        text.contains("Error: log line 5 matches no state the spec reaches from line 3"),
        "{text}"
    );
    assert!(text.contains("1. <Next>: 1 variable differs"), "{text}");
    assert!(text.contains("x: log has 0, spec has 1"), "{text}");

    // --hidden 1 lets x pass through 1 unobserved; --no-stutter refuses a repeated state
    let (code, _) = conform_json(COUNTDOWN, &skip, &["--hidden", "1"]);
    assert_eq!(code, Some(0));
    let repeat = log(dir.path(), "repeat.jsonl", &[r#"{"x": 3}"#, r#"{"x": 3}"#]);
    assert_eq!(conform_json(COUNTDOWN, &repeat, &[]).0, Some(0));
    assert_eq!(
        conform_json(COUNTDOWN, &repeat, &["--no-stutter"]).0,
        Some(21)
    );
}

/// The Jugs puzzle solved: the big jug ends up holding 4, which NotSolved forbids
const JUGS_SOLVED: &[&str] = &[
    r#"{"small": 0, "big": 0}"#,
    r#"{"small": 0, "big": 5, "action": "FillBig"}"#,
    r#"{"small": 3, "big": 2, "action": "BigToSmall"}"#,
    r#"{"small": 0, "big": 2, "action": "EmptySmall"}"#,
    r#"{"small": 2, "big": 0, "action": "BigToSmall"}"#,
    r#"{"small": 2, "big": 5, "action": "FillBig"}"#,
    r#"{"small": 3, "big": 4, "action": "BigToSmall"}"#,
];

#[test]
fn invariant_violation_along_the_log_exits_22_with_its_trace() {
    let dir = tempfile::tempdir().expect("temp dir");
    let solved = log(dir.path(), "jugs.jsonl", JUGS_SOLVED);
    let (code, v) = conform_json(JUGS, &solved, &[]);
    assert_eq!(code, Some(22), "{v}");
    assert_eq!(v["verdict"], "violation");
    let viol = &v["violation"];
    assert_eq!(viol["kind"], "invariant");
    assert_eq!(viol["name"], "NotSolved");
    assert_eq!(viol["line"], 7);
    assert_eq!(viol["hidden"], false);
    let trace = viol["trace"].as_array().expect("a trace");
    assert_eq!(trace.len(), 7);
    assert_eq!(trace[6]["action"], "BigToSmall");
    assert_eq!(trace[6]["vars"]["big"], 4);

    let human = conform(JUGS, &solved, &[]);
    assert_eq!(human.status.code(), Some(22));
    assert!(
        stdout(&human).contains("Error: Invariant NotSolved is violated at log line 7."),
        "{}",
        stdout(&human)
    );
    // the log conforms once the invariants are not checked
    assert_eq!(conform_json(JUGS, &solved, &["--no-invariants"]).0, Some(0));

    // a state reached in a hidden step fails before the line it leads to
    let hidden = log(
        dir.path(),
        "hidden.jsonl",
        &[JUGS_SOLVED[0], JUGS_SOLVED[5], r#"{"small": 0, "big": 4}"#],
    );
    let (code, v) = conform_json(JUGS, &hidden, &["--hidden", "4"]);
    assert_eq!(code, Some(22), "{v}");
    assert_eq!(v["violation"]["hidden"], true, "{v}");
    assert_eq!(v["violation"]["line"], 3);
    // four hidden steps to line 2, and BigToSmall to big = 4 on the way to line 3
    let trace = v["violation"]["trace"].as_array().expect("a trace");
    assert_eq!(trace.len(), 7);
    assert_eq!(trace[6]["line"], Value::Null);
    assert_eq!(trace[6]["vars"]["big"], 4);
}

#[test]
fn action_property_violation_exits_22() {
    let dir = tempfile::tempdir().expect("temp dir");
    // NoStep forbids x' = 1
    let ones = log(dir.path(), "ones.jsonl", &[r#"{"x": 0}"#, r#"{"x": 1}"#]);
    let (code, v) = conform_json(ACT_FIRST, &ones, &[]);
    assert_eq!(code, Some(22), "{v}");
    assert_eq!(v["violation"]["kind"], "action property");
    assert_eq!(v["violation"]["name"], "NoStep");
    assert_eq!(v["violation"]["line"], 2);
    assert_eq!(v["checked"]["properties"], serde_json::json!(["NoStep"]));
    let twos = log(dir.path(), "twos.jsonl", &[r#"{"x": 0}"#, r#"{"x": 2}"#]);
    assert_eq!(conform_json(ACT_FIRST, &twos, &[]).0, Some(0));
}

#[test]
fn ambiguous_action_property_conforms_with_undecidable_note_until_all_paths_violate() {
    let dir = tempfile::tempdir().expect("temp dir");
    // both initial states step to x = 2: 0 -> 2 satisfies NotFromOne while 1 -> 2 violates it
    let either = log(dir.path(), "either.jsonl", &[r#"{}"#, r#"{"x": 2}"#]);
    let from_one = log(dir.path(), "one.jsonl", &[r#"{"x": 1}"#, r#"{"x": 2}"#]);
    let from_zero = log(dir.path(), "zero.jsonl", &[r#"{"x": 0}"#, r#"{"x": 2}"#]);

    for backend in ["auto", "interp"] {
        // partial observation allows clean path 0 -> 2, so conform reports no false violation
        let (code, v) = conform_json(MERGE, &either, &["--behavior", "--cpu-backend", backend]);
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert_eq!(v["verdict"], "conforms", "{backend}: {v}");
        assert!(
            v["notes"]
                .as_array()
                .is_some_and(|notes| notes.iter().any(|n| {
                    n.as_str().is_some_and(|s| {
                        s.contains("undecidable check") && s.contains("NotFromOne")
                    })
                })),
            "{backend}: {v}"
        );
        let behavior: Vec<&Value> = v["behavior"]
            .as_array()
            .expect("matching behavior")
            .iter()
            .map(|s| &s["vars"]["x"])
            .collect();
        assert_eq!(behavior, [0, 2], "{backend}: {v}");

        // pinning x = 1 leaves only violating path 1 -> 2, so violation exits 22
        let (code, v) = conform_json(MERGE, &from_one, &["--cpu-backend", backend]);
        assert_eq!(code, Some(22), "{backend}: {v}");
        assert_eq!(v["violation"]["name"], "NotFromOne", "{backend}: {v}");
        assert_eq!(v["violation"]["line"], 2, "{backend}: {v}");
        let path: Vec<&Value> = v["violation"]["trace"]
            .as_array()
            .expect("a trace")
            .iter()
            .map(|s| &s["vars"]["x"])
            .collect();
        assert_eq!(path, [1, 2], "{backend}: {v}");

        // pinning x = 0 leaves only clean path 0 -> 2, with no undecidable note
        let (code, v) = conform_json(MERGE, &from_zero, &["--cpu-backend", backend]);
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert!(
            v["notes"].as_array().is_some_and(|notes| notes
                .iter()
                .all(|n| { !n.as_str().is_some_and(|s| s.contains("undecidable check")) })),
            "{backend}: {v}"
        );
    }
}

#[test]
fn an_error_in_a_temporal_property_stops_the_run_before_initial_properties() {
    let dir = tempfile::tempdir().expect("temp dir");
    // Small holds on Init's states, and Eventually's temporal atom then fails to evaluate
    let either = log(dir.path(), "either.jsonl", &[r#"{}"#, r#"{"x": 2}"#]);
    for backend in CPU_SELECTIONS {
        let (code, v) = conform_json(TEMPORAL, &either, &["--cpu-backend", backend]);
        assert_eq!(code, Some(22), "{backend}: {v}");
        assert_eq!(
            v["violation"]["kind"], "property evaluation error",
            "{backend}: {v}"
        );
        assert!(
            v["violation"]["name"]
                .as_str()
                .is_some_and(|n| n.contains("temporal property")),
            "{backend}: {v}"
        );
        assert_eq!(v["violation"]["line"], 1, "{backend}: {v}");
        assert_eq!(
            v["unchecked_properties"],
            serde_json::json!(["Eventually"]),
            "{backend}: {v}"
        );
        // TLC evaluates Eventually's temporal atom as it adds x = 0, before MustBeOne, which is
        // false there: TLC 2.19 reports the atom's error first and exits 255
        let zero = log(dir.path(), "zero.jsonl", &[r#"{"x": 0}"#]);
        let (code, v) = conform_json(INIT_ERROR, &zero, &["--cpu-backend", backend]);
        assert_eq!(code, Some(22), "{backend}: {v}");
        assert_eq!(
            v["violation"]["kind"], "property evaluation error",
            "{backend}: {v}"
        );
        assert!(
            v["violation"]["name"]
                .as_str()
                .is_some_and(|n| n.contains("temporal property")),
            "{backend}: {v}"
        );
        assert_eq!(v["violation"]["line"], 1, "{backend}: {v}");
        // on x = 1, MustBeOne holds, and Eventually's temporal atom error stops the run
        let one = log(dir.path(), "one.jsonl", &[r#"{"x": 1}"#]);
        let (code, v) = conform_json(INIT_ERROR, &one, &["--cpu-backend", backend]);
        assert_eq!(code, Some(22), "{backend}: {v}");
        assert_eq!(
            v["violation"]["kind"], "property evaluation error",
            "{backend}: {v}"
        );
        assert!(
            v["violation"]["name"]
                .as_str()
                .is_some_and(|n| n.contains("temporal property")),
            "{backend}: {v}"
        );
        // --no-invariants checks no property, so neither error nor MustBeOne stops it
        let (code, v) = conform_json(
            INIT_ERROR,
            &zero,
            &["--no-invariants", "--cpu-backend", backend],
        );
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert_eq!(
            v["checked"]["properties"],
            serde_json::json!([]),
            "{backend}: {v}"
        );
    }

    // a temporal-only cfg with no initial-state property still stops on its state atom error
    let temp_only_cfg = dir.path().join("TempOnly.cfg");
    std::fs::write(&temp_only_cfg, "SPECIFICATION Spec\nPROPERTY Eventually\n").expect("write cfg");
    let temp_only = [TEMPORAL[0], temp_only_cfg.to_str().expect("UTF-8 cfg path")];
    let zero = log(dir.path(), "temp_only.jsonl", &[r#"{"x": 0}"#]);
    for backend in CPU_SELECTIONS {
        let (code, v) = conform_json(temp_only, &zero, &["--cpu-backend", backend]);
        assert_eq!(code, Some(22), "{backend}: {v}");
        assert_eq!(
            v["violation"]["kind"], "property evaluation error",
            "{backend}: {v}"
        );
        assert!(
            v["violation"]["name"]
                .as_str()
                .is_some_and(|n| n.contains("temporal property")),
            "{backend}: {v}"
        );
        let (code, v) = conform_json(
            temp_only,
            &zero,
            &["--no-invariants", "--cpu-backend", backend],
        );
        assert_eq!(code, Some(0), "{backend}: {v}");
    }

    // initial-state properties follow cfg order on one state: P false before Q errors vs Q before P
    let order_tla = dir.path().join("ConformInitOrder.tla");
    std::fs::write(
        &order_tla,
        "---- MODULE ConformInitOrder ----\n\
         EXTENDS Naturals, TLC\n\
         VARIABLE x\n\
         Init == x \\in 0..1\n\
         Next == UNCHANGED x\n\
         P == x # 0\n\
         Q == IF x = 0 THEN Assert(FALSE, \"later property\") ELSE TRUE\n\
         ====\n",
    )
    .expect("write tla");
    let pq_cfg = dir.path().join("PQ.cfg");
    std::fs::write(&pq_cfg, "INIT Init\nNEXT Next\nPROPERTIES P Q\n").expect("write pq cfg");
    let qp_cfg = dir.path().join("QP.cfg");
    std::fs::write(&qp_cfg, "INIT Init\nNEXT Next\nPROPERTIES Q P\n").expect("write qp cfg");
    let tla_s = order_tla.to_str().expect("UTF-8 tla path");
    let pq = [tla_s, pq_cfg.to_str().expect("UTF-8 pq path")];
    let qp = [tla_s, qp_cfg.to_str().expect("UTF-8 qp path")];
    for backend in CPU_SELECTIONS {
        let (code, v) = conform_json(pq, &zero, &["--cpu-backend", backend]);
        assert_eq!(code, Some(22), "PQ {backend}: {v}");
        assert_eq!(
            v["violation"]["kind"], "initial-state property",
            "PQ {backend}: {v}"
        );
        assert_eq!(v["violation"]["name"], "P", "PQ {backend}: {v}");

        let (code, v) = conform_json(qp, &zero, &["--cpu-backend", backend]);
        assert_eq!(code, Some(22), "QP {backend}: {v}");
        assert_eq!(
            v["violation"]["kind"], "property evaluation error",
            "QP {backend}: {v}"
        );
        assert_eq!(v["violation"]["name"], "Q", "QP {backend}: {v}");
    }

    // TLC checks an initial state's invariants before its initial predicates: on x = 0, Inv
    // and Q both fail, and TLC 2.19 reports Inv (exit 12)
    let inv_cfg = dir.path().join("InvQ.cfg");
    std::fs::write(
        &inv_cfg,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Q\n",
    )
    .expect("write cfg");
    let inv_tla = dir.path().join("ConformInitInv.tla");
    std::fs::write(
        &inv_tla,
        "---- MODULE ConformInitInv ----\n\
         EXTENDS Naturals\n\
         VARIABLE x\n\
         Init == x \\in 0..1\n\
         Next == UNCHANGED x\n\
         Inv == x # 0\n\
         Q == x # 0\n\
         ====\n",
    )
    .expect("write tla");
    let inv_q = [
        inv_tla.to_str().expect("UTF-8 tla path"),
        inv_cfg.to_str().expect("UTF-8 cfg path"),
    ];
    for backend in CPU_SELECTIONS {
        let (code, v) = conform_json(inv_q, &zero, &["--cpu-backend", backend]);
        assert_eq!(code, Some(22), "InvQ {backend}: {v}");
        assert_eq!(v["violation"]["kind"], "invariant", "InvQ {backend}: {v}");
        assert_eq!(v["violation"]["name"], "Inv", "InvQ {backend}: {v}");
    }
}

/// `P`'s initial predicate `x = 1` is false on `x = 0`, and its temporal atom divides by
/// zero there. TLC (2026.12.01, `-workers 1`) reports P violated by the initial state `x = 0`
/// (exit 13), so conform names the false initial predicate, not the later error
#[test]
fn a_false_initial_property_stops_the_run_before_a_temporal_error() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = dir.path().join("Conflict.tla");
    let cfg = dir.path().join("Conflict.cfg");
    std::fs::write(
        &tla,
        "---- MODULE Conflict ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
P == (x = 1) /\\ []<>(1 \\div x = 1)
====
",
    )
    .expect("write the spec");
    std::fs::write(
        &cfg,
        "INIT Init\nNEXT Next\nPROPERTY P\nCHECK_DEADLOCK FALSE\n",
    )
    .expect("write the config");
    let spec = [
        tla.to_str().expect("a UTF-8 path"),
        cfg.to_str().expect("a UTF-8 path"),
    ];
    let zero = log(dir.path(), "zero.jsonl", &[r#"{"x": 0}"#]);
    for backend in ["auto", "interp"] {
        let (code, v) = conform_json(spec, &zero, &["--cpu-backend", backend]);
        assert_eq!(code, Some(22), "{backend}: {v}");
        assert_eq!(
            v["violation"]["kind"], "initial-state property",
            "{backend}: {v}"
        );
        // TLC names the conjunct it checks on the initial states by where it is written
        assert_eq!(
            v["violation"]["name"], "line 6, col 7 to line 6, col 11 of module Conflict",
            "{backend}: {v}"
        );
        assert_eq!(v["violation"]["line"], 1, "{backend}: {v}");
    }
}

#[test]
fn ambiguous_hidden_paths_conform_with_undecidable_note_while_forced_violation_exits_22() {
    let dir = tempfile::tempdir().expect("temp dir");
    // 0 -> 1 -> 3 -> 4 satisfies Inv while 0 -> 2 -> 3 -> 4 breaks Inv at 2
    let jump = log(dir.path(), "jump.jsonl", &[r#"{"x": 0}"#, r#"{"x": 4}"#]);
    let through_one = log(
        dir.path(),
        "one.jsonl",
        &[r#"{"x": 0}"#, r#"{"x": 1}"#, r#"{"x": 4}"#],
    );
    let through_two = log(
        dir.path(),
        "two.jsonl",
        &[r#"{"x": 0}"#, r#"{"x": 2}"#, r#"{"x": 4}"#],
    );

    // spec where every hidden path from 0 to 4 passes through 2 (violating Inv)
    let forced_tla = dir.path().join("ForcedHidden.tla");
    let forced_cfg = dir.path().join("ForcedHidden.cfg");
    std::fs::write(
        &forced_tla,
        "---- MODULE ForcedHidden ----\n\
         EXTENDS Naturals\n\
         VARIABLE x\n\
         Init == x = 0\n\
         Next == (x = 0 /\\ x' = 2) \\/ (x = 2 /\\ x' = 3) \\/ (x = 3 /\\ x' = 4)\n\
         Inv == x # 2\n\
         ====\n",
    )
    .expect("write spec");
    std::fs::write(&forced_cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\n").expect("write cfg");
    let forced = [
        forced_tla.to_str().expect("UTF-8"),
        forced_cfg.to_str().expect("UTF-8"),
    ];

    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        // ambiguous hidden paths: clean 0 -> 1 -> 3 -> 4 exists, so conform with undecidable note
        let (code, v) = conform_json(
            HIDDEN,
            &jump,
            &["--hidden", "2", "--behavior", "--cpu-backend", backend],
        );
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert!(
            v["notes"]
                .as_array()
                .is_some_and(|notes| notes.iter().any(|n| {
                    n.as_str()
                        .is_some_and(|s| s.contains("undecidable check") && s.contains("Inv"))
                })),
            "{backend}: {v}"
        );
        let behavior: Vec<&Value> = v["behavior"]
            .as_array()
            .expect("matching behavior")
            .iter()
            .map(|s| &s["vars"]["x"])
            .collect();
        assert_eq!(behavior, [0, 1, 3, 4], "{backend}: {v}");

        // pinning the path through 1 leaves no violating path: no undecidable note
        let (code, v) = conform_json(
            HIDDEN,
            &through_one,
            &["--hidden", "1", "--cpu-backend", backend],
        );
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert!(
            v["notes"].as_array().is_some_and(|notes| notes
                .iter()
                .all(|n| { !n.as_str().is_some_and(|s| s.contains("undecidable check")) })),
            "{backend}: {v}"
        );

        // pinning the path through 2 exits 22 at line 2
        let (code, v) = conform_json(
            HIDDEN,
            &through_two,
            &["--hidden", "1", "--cpu-backend", backend],
        );
        assert_eq!(code, Some(22), "{backend}: {v}");
        assert_eq!(v["violation"]["kind"], "invariant", "{backend}: {v}");
        assert_eq!(v["violation"]["name"], "Inv", "{backend}: {v}");
        assert_eq!(v["violation"]["hidden"], false, "{backend}: {v}");
        assert_eq!(v["violation"]["line"], 2, "{backend}: {v}");

        // when EVERY hidden path violates Inv, hidden violation still exits 22
        let (code, v) = conform_json(forced, &jump, &["--hidden", "2", "--cpu-backend", backend]);
        assert_eq!(code, Some(22), "{backend}: {v}");
        assert_eq!(v["violation"]["kind"], "invariant", "{backend}: {v}");
        assert_eq!(v["violation"]["name"], "Inv", "{backend}: {v}");
        assert_eq!(v["violation"]["hidden"], true, "{backend}: {v}");
        assert_eq!(v["violation"]["line"], 2, "{backend}: {v}");
        let path: Vec<&Value> = v["violation"]["trace"]
            .as_array()
            .expect("a trace")
            .iter()
            .map(|s| &s["vars"]["x"])
            .collect();
        assert_eq!(path, [0, 2], "{backend}: {v}");
    }
}

#[test]
fn runtime_level_follows_the_behavior_and_bounds_it_by_the_constraint() {
    let dir = tempfile::tempdir().expect("temp dir");
    // Con keeps the states below level 4: x = 0, 1 and 2
    let three = log(
        dir.path(),
        "three.jsonl",
        &[r#"{"x": 0}"#, r#"{"x": 1}"#, r#"{"x": 2}"#],
    );
    let (code, v) = conform_json(RUNTIME_LEVEL, &three, &[]);
    assert_eq!(code, Some(0), "{v}");
    let four = log(
        dir.path(),
        "four.jsonl",
        &[r#"{"x": 0}"#, r#"{"x": 1}"#, r#"{"x": 2}"#, r#"{"x": 3}"#],
    );
    let (code, v) = conform_json(RUNTIME_LEVEL, &four, &[]);
    assert_eq!(code, Some(21), "{v}");
    assert_eq!(v["mismatch"]["line"], 4);
    // hidden steps count toward the level, so x = 3 is still out of reach
    let skip = log(dir.path(), "skip.jsonl", &[r#"{"x": 0}"#, r#"{"x": 3}"#]);
    assert_eq!(
        conform_json(RUNTIME_LEVEL, &skip, &["--hidden", "2"]).0,
        Some(21)
    );
    let near = log(dir.path(), "near.jsonl", &[r#"{"x": 0}"#, r#"{"x": 2}"#]);
    assert_eq!(
        conform_json(RUNTIME_LEVEL, &near, &["--hidden", "1"]).0,
        Some(0)
    );
}

#[test]
fn init_register_writes_happen_before_the_log_is_checked() {
    let dir = tempfile::tempdir().expect("temp dir");
    // Init sets register 1 to 10, which Inv reads
    let run = log(
        dir.path(),
        "run.jsonl",
        &[r#"{"x": 0}"#, r#"{"x": 1}"#, r#"{"x": 2}"#, r#"{"x": 3}"#],
    );
    let out = conform(RUNTIME_REGISTERS, &run, &[]);
    assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
    // Init's and Next's prints are muted, so the report is all conform prints
    assert!(!stdout(&out).contains("<<"), "{}", stdout(&out));
}

#[test]
fn a_view_keeps_no_initial_state_from_the_log() {
    let dir = tempfile::tempdir().expect("temp dir");
    // VIEW View is x alone, so a check keeps only tag = "a" of Init's states; conform keeps
    // them all
    let b = log(
        dir.path(),
        "b.jsonl",
        &[r#"{"x": 0, "tag": "b"}"#, r#"{"x": 1, "tag": "b"}"#],
    );
    let c = log(dir.path(), "c.jsonl", &[r#"{"x": 0, "tag": "c"}"#]);
    // every CPU backend checks a VIEW, and conform keeps the log's states whatever it is
    for extra in harness::active_rows(
        [
            &[][..],
            &["--cpu-backend", "jit"],
            &["--cpu-backend", "rustc"],
        ],
        |flags| harness::selected(flags),
    ) {
        let (code, v) = conform_json(VIEW_INIT, &b, extra);
        assert_eq!(code, Some(0), "{extra:?}: {v}");
        let (code, v) = conform_json(VIEW_INIT, &c, extra);
        assert_eq!(code, Some(22), "{extra:?}: {v}");
        assert_eq!(v["violation"]["name"], "Inv", "{extra:?}");
    }
}

#[test]
fn no_cache_keeps_the_build_until_the_runner_exits() {
    let dir = tempfile::tempdir().expect("temp dir");
    let twos = log(dir.path(), "twos.jsonl", &[r#"{"x": 0}"#, r#"{"x": 2}"#]);
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let (code, v) = conform_json(
            ACT_FIRST,
            &twos,
            &["--no-cache", "--skip-liveness", "--cpu-backend", backend],
        );
        assert_eq!(code, Some(0), "{backend}: {v}");
    }
    // check shares the build step, so its scratch space must outlive the run as well
    let out = warpspec(&[
        "check",
        COUNTDOWN[0],
        COUNTDOWN[1],
        "--cpu",
        "--no-cache",
        "--json",
    ])
    .output()
    .expect("run warpspec check");
    assert_eq!(out.status.code(), Some(11), "{}", stdout(&out));
    assert_eq!(json(&out)["result"], "deadlock");
}

#[test]
fn log_errors_exit_1_naming_their_line() {
    let dir = tempfile::tempdir().expect("temp dir");
    // malformed JSON stops before the model is generated
    let malformed = log(dir.path(), "bad.jsonl", &[r#"{"x": 3}"#, r#"{"x": "#]);
    let (code, v) = conform_json(COUNTDOWN, &malformed, &[]);
    assert_eq!(code, Some(1), "{v}");
    assert_eq!(v["verdict"], "error");
    assert_eq!(v["error"]["kind"], "usage");
    assert!(
        v["error"]["message"]
            .as_str()
            .is_some_and(|m| m.starts_with("log line 2: malformed JSON")),
        "{v}"
    );
    assert!(v["cache"].is_null(), "{v}");

    // a name the spec lacks stops once the model names its variables
    let unknown = log(dir.path(), "unknown.jsonl", &[r#"{"x": 3}"#, r#"{"y": 2}"#]);
    let out = conform(COUNTDOWN, &unknown, &[]);
    assert_eq!(out.status.code(), Some(1));
    assert!(
        stdout(&out).contains("Error: log line 2: unknown variable y; the spec's variables are x"),
        "{}",
        stdout(&out)
    );
}

#[test]
fn every_cpu_backend_reports_the_same_verdict() {
    let dir = tempfile::tempdir().expect("temp dir");
    let solved = log(dir.path(), "jugs.jsonl", JUGS_SOLVED);
    let wrong = log(
        dir.path(),
        "wrong.jsonl",
        &[r#"{"small": 0, "big": 0}"#, r#"{"small": 0, "big": 3}"#],
    );
    for (log, code, key) in [(&solved, 22, "violation"), (&wrong, 21, "mismatch")] {
        let mut seen: Option<Value> = None;
        for backend in crate::harness::active_backends(&["jit", "rustc"]) {
            let (got, v) = conform_json(JUGS, log, &["--cpu-backend", backend]);
            assert_eq!(got, Some(code), "--cpu-backend {backend}: {v}");
            assert_eq!(v["cpu_backend"], backend);
            match &seen {
                Some(first) => assert_eq!(&v[key], first, "--cpu-backend {backend}"),
                None => seen = Some(v[key].clone()),
            }
        }
    }
}

#[test]
fn json_array_logs_and_envelope_metadata_work_end_to_end() {
    let dir = tempfile::tempdir().expect("temp dir");

    // compact single-line JSON array conforms
    let compact = dir.path().join("compact.json");
    std::fs::write(&compact, r#"[{"x": 3}, {"x": 2}, {"x": 1}]"#).expect("write array");
    let (code, v) = conform_json(COUNTDOWN, &compact, &["--no-stutter"]);
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(v["observations"], 3);
    assert_eq!(v["matched"], 3);

    // pretty-printed JSON array with envelope metadata keys (timestamps, trace IDs, null action)
    let envelopes = dir.path().join("envelopes.json");
    std::fs::write(
        &envelopes,
        r#"[
  {
    "timestamp": "2026-01-01T00:00:00Z",
    "trace_id": "trace-1",
    "step": 0,
    "action": null,
    "state": {"x": 3}
  },
  {
    "timestamp": "2026-01-01T00:00:01Z",
    "trace_id": "trace-1",
    "step": 1,
    "state": {"x": 2}
  }
]"#,
    )
    .expect("write envelopes");
    let (code, v) = conform_json(COUNTDOWN, &envelopes, &["--no-stutter"]);
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(v["observations"], 2);

    // misplaced spec variable or mistyped `Action` on an envelope is rejected
    let misplaced = log(
        dir.path(),
        "misplaced.jsonl",
        &[r#"{"state": {"x": 3}, "x": 999}"#],
    );
    let (code, v) = conform_json(COUNTDOWN, &misplaced, &[]);
    assert_eq!(code, Some(1), "{v}");
    assert!(
        v["error"]["message"]
            .as_str()
            .is_some_and(|m| m.contains("outside \"state\"")),
        "{v}"
    );
    let bad_action_case = log(
        dir.path(),
        "bad_action_case.jsonl",
        &[r#"{"state": {"x": 3}, "Action": "Next"}"#],
    );
    let (code, v) = conform_json(COUNTDOWN, &bad_action_case, &[]);
    assert_eq!(code, Some(1), "{v}");
    assert!(
        v["error"]["message"]
            .as_str()
            .is_some_and(|m| m.contains("use \"action\"")),
        "{v}"
    );

    // JSON array mismatch names 1-based element index and previous element index
    let bad_step = dir.path().join("bad_step.json");
    std::fs::write(&bad_step, r#"[{"x": 3}, {"x": 2}, {"x": 0}]"#).expect("write bad array");
    let (code, v) = conform_json(COUNTDOWN, &bad_step, &[]);
    assert_eq!(code, Some(21), "{v}");
    assert_eq!(v["mismatch"]["line"], 3, "{v}");
    assert_eq!(v["mismatch"]["last_matched"]["line"], 2, "{v}");

    // JSON array violation reports 1-based element index
    let jugs_array = dir.path().join("jugs.json");
    std::fs::write(&jugs_array, format!("[{}]", JUGS_SOLVED.join(", "))).expect("write jugs");
    let (code, v) = conform_json(JUGS, &jugs_array, &[]);
    assert_eq!(code, Some(22), "{v}");
    assert_eq!(v["violation"]["name"], "NotSolved", "{v}");
    assert_eq!(v["violation"]["line"], 7, "{v}");

    // empty JSON array and non-object element fail with usage error before building
    let empty_arr = dir.path().join("empty.json");
    std::fs::write(&empty_arr, "[]\n").expect("write empty");
    let (code, v) = conform_json(COUNTDOWN, &empty_arr, &[]);
    assert_eq!(code, Some(1), "{v}");
    assert_eq!(v["error"]["kind"], "usage");
    assert!(v["cache"].is_null(), "{v}");

    let non_obj = dir.path().join("non_obj.json");
    std::fs::write(&non_obj, r#"[{"x": 3}, 123]"#).expect("write non-obj");
    let (code, v) = conform_json(COUNTDOWN, &non_obj, &[]);
    assert_eq!(code, Some(1), "{v}");
    assert!(
        v["error"]["message"]
            .as_str()
            .is_some_and(|m| m.contains("log line 2: expected a JSON object, found a number")),
        "{v}"
    );

    // flat observations reject extra non-spec keys (catches typos); envelope validates keys inside `state`
    let flat_meta = log(
        dir.path(),
        "flat_meta.jsonl",
        &[r#"{"x": 3, "timestamp": 1}"#],
    );
    let (code, v) = conform_json(COUNTDOWN, &flat_meta, &[]);
    assert_eq!(code, Some(1), "{v}");
    assert!(
        v["error"]["message"]
            .as_str()
            .is_some_and(|m| m.contains("unknown variable timestamp")),
        "{v}"
    );

    let env_bad_var = log(
        dir.path(),
        "env_bad.jsonl",
        &[r#"{"state": {"y": 3}, "timestamp": 1}"#],
    );
    let (code, v) = conform_json(COUNTDOWN, &env_bad_var, &[]);
    assert_eq!(code, Some(1), "{v}");
    assert!(
        v["error"]["message"]
            .as_str()
            .is_some_and(|m| m.contains("unknown variable y")),
        "{v}"
    );
}

#[test]
fn behavior_flag_outputs_complete_matching_behavior_in_text_and_json() {
    let dir = tempfile::tempdir().expect("temp dir");
    let commits = log(
        dir.path(),
        "commits.jsonl",
        &[
            r#"{"store": {"k1": "NoVal", "k2": "NoVal"}, "tx": []}"#,
            r#"{"store": {"k1": "v1", "k2": "NoVal"}}"#,
        ],
    );

    // without --behavior, JSON omits `behavior` and text omits `Matching behavior:`
    let (code, plain_json) = conform_json(KVS, &commits, &["--hidden", "2"]);
    assert_eq!(code, Some(0), "{plain_json}");
    assert!(plain_json.get("behavior").is_none(), "{plain_json}");
    let plain_text = conform(KVS, &commits, &["--hidden", "2"]);
    assert_eq!(plain_text.status.code(), Some(0));
    assert!(!stdout(&plain_text).contains("Matching behavior:"));

    // --behavior includes hidden steps even when the model needs the interpreter
    let mut first_behavior: Option<Value> = None;
    for backend in ["auto", "interp"] {
        let (code, v) = conform_json(
            KVS,
            &commits,
            &["--hidden", "2", "--behavior", "--cpu-backend", backend],
        );
        assert_eq!(code, Some(0), "{backend}: {v}");
        let steps = v["behavior"].as_array().expect("behavior array");
        // Init + OpenTx (hidden) + Add (hidden) + CloseTx (line 2) = 4 states
        assert_eq!(steps.len(), 4, "{backend}: {v}");
        assert_eq!(steps[0]["state"], 1);
        assert_eq!(steps[0]["line"], 1);
        assert_eq!(steps[0]["action"], "Initial predicate");
        // all spec variables (including unobserved ones like snapshotStore/written/missed) are present
        assert!(steps[0]["vars"]["store"].is_object());
        assert!(steps[0]["vars"]["tx"].is_array());
        assert!(steps[0]["vars"]["written"].is_object());
        assert_eq!(steps[1]["line"], Value::Null);
        assert_eq!(steps[2]["line"], Value::Null);
        assert_eq!(steps[3]["line"], 2);
        assert_eq!(steps[3]["vars"]["store"]["k1"], "v1");
        match &first_behavior {
            Some(prev) => assert_eq!(&v["behavior"], prev, "{backend}"),
            None => first_behavior = Some(v["behavior"].clone()),
        }
    }

    // human text output prints the matching behavior with observed and hidden labels
    let human = conform(KVS, &commits, &["--hidden", "2", "--behavior"]);
    assert_eq!(human.status.code(), Some(0), "{}", stdout(&human));
    let text = stdout(&human);
    assert!(text.contains("Matching behavior:"), "{text}");
    assert!(
        text.contains("State 1 (log line 1): <Initial predicate>"),
        "{text}"
    );
    assert!(text.contains("State 2 (hidden):"), "{text}");
    assert!(text.contains("State 4 (log line 2):"), "{text}");

    // on a mismatch or violation, --behavior does not emit a conforming `behavior`
    let bad = log(dir.path(), "bad.jsonl", &[r#"{"x": 5}"#]);
    let (code, v) = conform_json(COUNTDOWN, &bad, &["--behavior"]);
    assert_eq!(code, Some(20), "{v}");
    assert!(v.get("behavior").is_none(), "{v}");
}

#[test]
fn partial_observation_sound_violation_and_delayed_disambiguation() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = dir.path().join("PartialInv.tla");
    let inv_cfg = dir.path().join("PartialInv.cfg");
    let prop_cfg = dir.path().join("PartialInitProp.cfg");
    std::fs::write(
        &tla,
        "---- MODULE PartialInv ----\n\
         EXTENDS Naturals\n\
         VARIABLES x, y\n\
         Init == x = 0 /\\ y \\in {0, 1}\n\
         Next == x < 2 /\\ x' = x + 1 /\\ y' = y\n\
         Inv == y = 0\n\
         InitOk == y = 0\n\
         ====\n",
    )
    .expect("write spec");
    std::fs::write(&inv_cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\n").expect("write inv cfg");
    std::fs::write(&prop_cfg, "INIT Init\nNEXT Next\nPROPERTY InitOk\n").expect("write prop cfg");

    let inv_spec = [
        tla.to_str().expect("UTF-8"),
        inv_cfg.to_str().expect("UTF-8"),
    ];
    let prop_spec = [
        tla.to_str().expect("UTF-8"),
        prop_cfg.to_str().expect("UTF-8"),
    ];

    let ambiguous = log(dir.path(), "ambig.jsonl", &[r#"{"x": 0}"#]);
    let forced_bad = log(
        dir.path(),
        "forced_bad.jsonl",
        &[r#"{"x": 0}"#, r#"{"x": 1, "y": 1}"#],
    );
    let forced_good = log(
        dir.path(),
        "forced_good.jsonl",
        &[r#"{"x": 0}"#, r#"{"x": 1, "y": 0}"#],
    );
    let immediate_bad = log(dir.path(), "imm_bad.jsonl", &[r#"{"x": 0, "y": 1}"#]);

    for backend in crate::harness::active_backends(&["interp", "jit", "rustc"]) {
        // omitted y at Init: y = 0 satisfies Inv while y = 1 violates it -> conforms with undecidable note
        let (code, v) = conform_json(
            inv_spec,
            &ambiguous,
            &["--behavior", "--cpu-backend", backend],
        );
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert!(
            v["notes"]
                .as_array()
                .is_some_and(|notes| notes.iter().any(|n| {
                    n.as_str()
                        .is_some_and(|s| s.contains("undecidable check") && s.contains("Inv"))
                })),
            "{backend}: {v}"
        );
        // --behavior picks the clean candidate (y = 0)
        assert_eq!(v["behavior"][0]["vars"]["y"], 0, "{backend}: {v}");

        // delayed disambiguation: observation 2 reveals y = 1, proving Inv was violated at line 1
        let (code, v) = conform_json(inv_spec, &forced_bad, &["--cpu-backend", backend]);
        assert_eq!(code, Some(22), "{backend}: {v}");
        assert_eq!(v["matched"], 2, "{backend}: {v}");
        assert_eq!(v["violation"]["kind"], "invariant", "{backend}: {v}");
        assert_eq!(v["violation"]["name"], "Inv", "{backend}: {v}");
        assert_eq!(v["violation"]["line"], 1, "{backend}: {v}");
        assert_eq!(v["violation"]["hidden"], false, "{backend}: {v}");
        assert_eq!(v["violation"]["trace"][0]["vars"]["y"], 1, "{backend}: {v}");

        // delayed disambiguation: observation 2 reveals y = 0, eliminating violating candidates and the note
        let (code, v) = conform_json(inv_spec, &forced_good, &["--cpu-backend", backend]);
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert!(
            v["notes"].as_array().is_some_and(|notes| notes
                .iter()
                .all(|n| { !n.as_str().is_some_and(|s| s.contains("undecidable check")) })),
            "{backend}: {v}"
        );

        // immediate unambiguous violation still exits 22 at line 1
        let (code, v) = conform_json(inv_spec, &immediate_bad, &["--cpu-backend", backend]);
        assert_eq!(code, Some(22), "{backend}: {v}");
        assert_eq!(v["violation"]["name"], "Inv", "{backend}: {v}");
        assert_eq!(v["violation"]["line"], 1, "{backend}: {v}");
    }
    for backend in ["auto", "interp"] {
        // initial-state property follows the same sound semantics
        let (code, v) = conform_json(prop_spec, &ambiguous, &["--cpu-backend", backend]);
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert!(
            v["notes"]
                .as_array()
                .is_some_and(|notes| notes.iter().any(|n| {
                    n.as_str().is_some_and(|s| {
                        s.contains("undecidable check")
                            && s.contains("initial-state property")
                            && s.contains("InitOk")
                    })
                })),
            "{backend}: {v}"
        );
        let (code, v) = conform_json(prop_spec, &immediate_bad, &["--cpu-backend", backend]);
        assert_eq!(code, Some(22), "{backend}: {v}");
        assert_eq!(
            v["violation"]["kind"], "initial-state property",
            "{backend}: {v}"
        );
        assert_eq!(v["violation"]["name"], "InitOk", "{backend}: {v}");
    }

    // human output prints the undecidable-check note on ambiguous conformance
    let human = conform(inv_spec, &ambiguous, &[]);
    assert_eq!(human.status.code(), Some(0), "{}", stdout(&human));
    assert!(
        stdout(&human).contains("Note: undecidable check: invariant Inv"),
        "{}",
        stdout(&human)
    );
}

#[test]
fn dead_end_hidden_invariants_do_not_run_and_mixed_violations_distinguish_witness() {
    let dir = tempfile::tempdir().expect("temp dir");

    // dead-end hidden state `x = 2` sets register 1 to 1 in its invariant; only `0 -> 1 -> 3`
    // matches the log, and the invariant on `x = 3` requires register 1 to remain 0
    let rt_tla = dir.path().join("HiddenNoSpeculate.tla");
    let rt_cfg = dir.path().join("HiddenNoSpeculate.cfg");
    std::fs::write(
        &rt_tla,
        "---- MODULE HiddenNoSpeculate ----\n\
         EXTENDS Naturals, TLC\n\
         VARIABLE x\n\
         Init == x = 0 /\\ TLCSet(1, 0)\n\
         Next == (x = 0 /\\ x' \\in {1, 2}) \\/ (x = 1 /\\ x' = 3)\n\
         Inv == IF x = 2 THEN TLCSet(1, 1) ELSE IF x = 3 THEN TLCGet(1) = 0 ELSE TRUE\n\
         ====\n",
    )
    .expect("write spec");
    std::fs::write(&rt_cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\n").expect("write cfg");
    let rt_spec = [
        rt_tla.to_str().expect("UTF-8"),
        rt_cfg.to_str().expect("UTF-8"),
    ];
    let jump = log(dir.path(), "jump.jsonl", &[r#"{"x": 0}"#, r#"{"x": 3}"#]);
    for backend in ["auto", "interp"] {
        let (code, v) = conform_json(
            rt_spec,
            &jump,
            &["--hidden", "1", "--behavior", "--cpu-backend", backend],
        );
        assert_eq!(code, Some(0), "{backend}: {v}");
        let xs: Vec<&Value> = v["behavior"]
            .as_array()
            .expect("behavior")
            .iter()
            .map(|s| &s["vars"]["x"])
            .collect();
        assert_eq!(xs, [0, 1, 3], "{backend}: {v}");
    }

    // mixed-cause violation: every consistent behavior fails some invariant, but `x = 0` fails B
    // while `x = 1` fails A
    let mix_tla = dir.path().join("MixedFail.tla");
    let mix_cfg = dir.path().join("MixedFail.cfg");
    std::fs::write(
        &mix_tla,
        "---- MODULE MixedFail ----\n\
         EXTENDS Naturals\n\
         VARIABLE x\n\
         Init == x \\in {0, 1}\n\
         Next == UNCHANGED x\n\
         A == x = 0\n\
         B == x = 1\n\
         C == x < 2\n\
         ====\n",
    )
    .expect("write spec");
    std::fs::write(&mix_cfg, "INIT Init\nNEXT Next\nINVARIANTS A B\n").expect("write cfg");
    let mix_spec = [
        mix_tla.to_str().expect("UTF-8"),
        mix_cfg.to_str().expect("UTF-8"),
    ];
    let empty_obs = log(dir.path(), "empty_obs.jsonl", &[r#"{}"#]);
    let zero_obs = log(dir.path(), "zero_obs.jsonl", &[r#"{"x": 0}"#]);

    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let (code, v) = conform_json(mix_spec, &empty_obs, &["--cpu-backend", backend]);
        assert_eq!(code, Some(22), "{backend}: {v}");
        assert!(
            v["notes"]
                .as_array()
                .is_some_and(|notes| notes.iter().any(|n| {
                    n.as_str().is_some_and(|s| {
                        s.contains("different consistent behaviors have different first failures")
                            && s.contains("invariant A")
                            && s.contains("invariant B")
                            && s.contains("one witness")
                    })
                })),
            "{backend}: {v}"
        );

        // when only x = 0 matches, only B fails so no mixed-cause note is emitted
        let (code, v) = conform_json(mix_spec, &zero_obs, &["--cpu-backend", backend]);
        assert_eq!(code, Some(22), "{backend}: {v}");
        assert_eq!(v["violation"]["name"], "B", "{backend}: {v}");
        assert!(
            v["notes"]
                .as_array()
                .is_some_and(|notes| notes.iter().all(|n| {
                    !n.as_str().is_some_and(|s| {
                        s.contains("different consistent behaviors have different first failures")
                    })
                })),
            "{backend}: {v}"
        );
    }

    // transition that both matches an observation and is a useful hidden step is checked once:
    // at `x = 1`, Inv sets register 1 on first evaluation and fails if called a second time
    let once_tla = dir.path().join("HiddenCheckedOnce.tla");
    let once_cfg = dir.path().join("HiddenCheckedOnce.cfg");
    std::fs::write(
        &once_tla,
        "---- MODULE HiddenCheckedOnce ----\n\
         EXTENDS Naturals, TLC\n\
         VARIABLE x\n\
         Init == x = 0 /\\ TLCSet(1, 0)\n\
         Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ x' = 2)\n\
         Inv == IF x = 1 THEN IF TLCGet(1) = 0 THEN TLCSet(1, 1) ELSE FALSE ELSE x # 2\n\
         ====\n",
    )
    .expect("write spec");
    std::fs::write(&once_cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\n").expect("write cfg");
    let once_spec = [
        once_tla.to_str().expect("UTF-8"),
        once_cfg.to_str().expect("UTF-8"),
    ];
    let obs_once = log(dir.path(), "once.jsonl", &[r#"{"x": 0}"#, r#"{}"#]);
    for backend in ["auto", "interp"] {
        let (code, v) = conform_json(
            once_spec,
            &obs_once,
            &[
                "--hidden",
                "1",
                "--no-stutter",
                "--behavior",
                "--cpu-backend",
                backend,
            ],
        );
        assert_eq!(code, Some(0), "{backend}: {v}");
        let xs: Vec<&Value> = v["behavior"]
            .as_array()
            .expect("behavior")
            .iter()
            .map(|s| &s["vars"]["x"])
            .collect();
        assert_eq!(xs, [0, 1], "{backend}: {v}");
        assert!(
            v["notes"]
                .as_array()
                .is_some_and(|notes| notes.iter().any(|n| {
                    n.as_str()
                        .is_some_and(|s| s.contains("undecidable check") && s.contains("Inv"))
                })),
            "{backend}: {v}"
        );
    }

    // multiple checked invariants with one undecidable check explicitly notes first-failure scope
    let multi_cfg = dir.path().join("MultiCheck.cfg");
    std::fs::write(&multi_cfg, "INIT Init\nNEXT Next\nINVARIANTS A C\n").expect("write cfg");
    let multi_spec = [
        mix_tla.to_str().expect("UTF-8"),
        multi_cfg.to_str().expect("UTF-8"),
    ];
    let (code, v) = conform_json(multi_spec, &empty_obs, &[]);
    assert_eq!(code, Some(0), "{v}");
    assert!(
        v["notes"]
            .as_array()
            .is_some_and(|notes| notes.iter().any(|n| {
                n.as_str().is_some_and(|s| {
                    s.contains("undecidable check: invariant A")
                        && s.contains("stops at its first failure")
                })
            })),
        "{v}"
    );
}

#[test]
fn issue_200_let_tuple_matches_the_observed_transition() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("TupleLet.tla");
    let cfg = spec.with_extension("cfg");
    std::fs::write(
        &spec,
        r#"---- MODULE TupleLet ----
VARIABLE y
Init == y = 0
Next == LET a == <<0>> IN IF y = 0 /\ a[1] = 0 THEN y' = 1 ELSE y' = a[1]
TypeOK == y \in {0, 1}
===="#,
    )
    .unwrap();
    std::fs::write(&cfg, "INIT Init\nNEXT Next\nINVARIANT TypeOK\n").unwrap();
    let model = [spec.to_str().unwrap(), cfg.to_str().unwrap()];
    let advance = log(dir.path(), "advance.jsonl", &[r#"{"y":0}"#, r#"{"y":1}"#]);
    let repeat = log(dir.path(), "repeat.jsonl", &[r#"{"y":0}"#, r#"{"y":0}"#]);
    let wrong = log(dir.path(), "wrong.jsonl", &[r#"{"y":0}"#, r#"{"y":2}"#]);
    for backend in crate::harness::active_backends(&[harness::AUTO_COLD, "interp", "jit", "rustc"])
    {
        let run = |path: &Path, flags: &[&str]| {
            let (code, v) = conform_json(
                model,
                path,
                &[&["--cpu-backend", backend][..], flags].concat(),
            );
            assert_eq!(
                code,
                v["exit_code"].as_i64().map(|n| i32::try_from(n).unwrap()),
                "{backend}: {v}"
            );
            if backend != harness::AUTO_COLD {
                assert_eq!(v["cpu_backend"], backend, "{v}");
            }
            v
        };
        for skip in [false, true] {
            let mut flags = vec!["--behavior", "--no-stutter"];
            if skip {
                flags.push("--no-invariants");
            }
            let v = run(&advance, &flags);
            assert_eq!(v["exit_code"], 0, "{backend}: {v}");
            assert_eq!(v["verdict"], "conforms");
            assert_eq!(v["matched"], 2);
            assert_eq!(v["frontier"], 1);
            assert_eq!(
                v["checked"]["invariants"],
                if skip {
                    serde_json::json!([])
                } else {
                    serde_json::json!(["TypeOK"])
                }
            );
            assert_eq!(v["behavior"][0]["vars"]["y"], 0);
            assert_eq!(v["behavior"][1]["vars"]["y"], 1);
        }
        let v = run(&repeat, &["--behavior"]);
        assert_eq!(v["exit_code"], 0, "{v}");
        assert_eq!(v["behavior"][1]["action"], "Stuttering");
        // stuttering and a complete cycle reach the same state
        let v = run(&repeat, &["--hidden", "1", "--max-frontier", "1"]);
        assert_eq!(v["exit_code"], 0, "{v}");
        assert_eq!(v["frontier"], 1);
        for (path, expected) in [(&repeat, 0), (&wrong, 2)] {
            let v = run(path, &["--no-stutter", "--nearest", "1"]);
            assert_eq!(v["exit_code"], 21, "{v}");
            assert_eq!(v["matched"], 1);
            assert_eq!(v["mismatch"]["line"], 2);
            let candidate = &v["mismatch"]["nearest"][0];
            assert_eq!(candidate["distance"], 1);
            assert_eq!(candidate["diff"][0]["expected"], expected);
            assert_eq!(candidate["diff"][0]["actual"], 1);
            assert_eq!(v["mismatch"]["trace"][0]["vars"]["y"], 0);
        }
    }
}

#[test]
fn frontier_limit_stops_without_a_partial_answer() {
    let dir = tempfile::tempdir().unwrap();
    let partial = log(dir.path(), "partial.jsonl", &["{}"]);
    for backend in crate::harness::active_backends(&["interp", "jit", "rustc"]) {
        let (code, v) = conform_json(
            VIEW_INIT,
            &partial,
            &["--cpu-backend", backend, "--max-frontier", "1"],
        );
        assert_eq!(code, Some(1), "{backend}: {v}");
        assert_eq!(v["verdict"], "error");
        assert_eq!(v["exit_code"], 1);
        assert_eq!(v["error"]["kind"], "capacity", "{v}");
        assert!(
            v["error"]["message"]
                .as_str()
                .unwrap()
                .contains("--max-frontier"),
            "{v}"
        );
        assert!(v["matched"].is_null() && v["behavior"].is_null());
    }
}

#[test]
fn compiled_matching_checks_action_properties_and_nested_states() {
    let dir = tempfile::tempdir().unwrap();
    let partial = log(dir.path(), "partial.jsonl", &["{}"]);
    for (model, frontier) in [(MERGE, 2), (KVS, 1)] {
        for backend in crate::harness::active_backends(&["jit", "rustc"]) {
            let (code, v) = conform_json(model, &partial, &["--cpu-backend", backend]);
            assert_eq!(code, Some(0), "{backend}: {v}");
            assert_eq!(v["exit_code"], 0);
            assert_eq!(v["cpu_backend"], backend);
            assert_eq!(v["verdict"], "conforms");
            assert_eq!(v["matched"], 1);
            assert_eq!(v["frontier"], frontier);
        }
    }
}

#[test]
fn explicit_compilers_stop_on_unsupported_effects() {
    let dir = tempfile::tempdir().unwrap();
    let partial = log(dir.path(), "partial.jsonl", &["{}"]);
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let (code, v) = conform_json(RUNTIME_REGISTERS, &partial, &["--cpu-backend", backend]);
        assert_eq!(code, Some(1), "{backend}: {v}");
        assert_eq!(v["verdict"], "error");
        assert_eq!(v["exit_code"], 1);
        assert_eq!(v["error"]["kind"], "generation");
        assert!(v["matched"].is_null() && v["behavior"].is_null());
    }
}

#[test]
fn invalid_frontier_and_missing_spec_report_json_errors() {
    let dir = tempfile::tempdir().unwrap();
    let partial = log(dir.path(), "partial.jsonl", &["{}"]);
    for (model, flags, kind) in [
        (COUNTDOWN, &["--max-frontier", "0"][..], "usage"),
        (["Missing.tla", COUNTDOWN[1]], &[][..], "spec"),
        ([COUNTDOWN[0], "Missing.cfg"], &[][..], "config"),
    ] {
        let (code, v) = conform_json(model, &partial, flags);
        assert_eq!(code, Some(1), "{v}");
        assert_eq!(v["exit_code"], 1);
        assert_eq!(v["verdict"], "error");
        assert_eq!(v["error"]["kind"], kind, "{v}");
        assert!(v["matched"].is_null());
    }
}

#[test]
fn a_false_assumption_stops_before_matching_or_selecting_an_engine() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Assumption.tla");
    let cfg = spec.with_extension("cfg");
    std::fs::write(
        &spec,
        "---- MODULE Assumption ----\nVARIABLE x\nASSUME FALSE\nInit == x = 0\nNext == UNCHANGED x\n====",
    )
    .unwrap();
    std::fs::write(&cfg, "INIT Init\nNEXT Next\n").unwrap();
    let model = [spec.to_str().unwrap(), cfg.to_str().unwrap()];
    let initial = log(dir.path(), "initial.jsonl", &[r#"{"x":0}"#]);
    for backend in crate::harness::active_backends(&[harness::AUTO_COLD, "interp", "jit", "rustc"])
    {
        let (code, v) = conform_json(model, &initial, &["--cpu-backend", backend]);
        assert_eq!(code, Some(1), "{backend}: {v}");
        assert_eq!(v["verdict"], "error");
        assert_eq!(v["error"]["kind"], "spec", "{v}");
        assert!(v["cpu_backend"].is_null() && v["matched"].is_null());
    }
}

const CPU_SELECTIONS: crate::harness::BackendList = crate::harness::BackendList {
    all: &[harness::AUTO_COLD, "interp", "jit", "rustc"],
    fast: &[harness::AUTO_COLD, "interp", "jit"],
};

fn case(
    dir: &Path,
    body: &str,
    config: &str,
    lines: &[&str],
    flags: &[&str],
    backend: &str,
) -> (i32, Value) {
    let spec = dir.join("Observation.tla");
    let cfg = spec.with_extension("cfg");
    std::fs::write(
        &spec,
        format!("---- MODULE Observation ----\n{body}\n====\n"),
    )
    .unwrap();
    std::fs::write(&cfg, format!("INIT Init\nNEXT Next\n{config}\n")).unwrap();
    let (code, report) = conform_json(
        [spec.to_str().unwrap(), cfg.to_str().unwrap()],
        &log(dir, "observed.jsonl", lines),
        &[&["--cpu-backend", backend][..], flags].concat(),
    );
    let code = code.unwrap();
    assert_eq!(report["exit_code"], code, "{backend}: {report}");
    (code, report)
}

fn assert_stop(code: i32, report: &Value, kind: &str) {
    assert_eq!(code, 1, "{report}");
    assert_eq!(report["verdict"], "error", "{report}");
    assert_eq!(report["error"]["kind"], kind, "{report}");
    for key in [
        "matched",
        "frontier",
        "explored",
        "mismatch",
        "violation",
        "behavior",
    ] {
        assert!(report.get(key).is_none(), "{key}: {report}");
    }
}

#[test]
fn compiled_matching_checks_dynamic_singletons() {
    let dir = tempfile::tempdir().unwrap();
    for (body, config, frontier) in [
        (
            "VARIABLE x\nInit == x = 0\nNext == x' = 1\nInv == {x} /= {}",
            "INVARIANT Inv",
            1,
        ),
        (
            r"VARIABLE x
Init == x = 0
Next == {x} /= {} /\ x' = 1",
            "",
            1,
        ),
        (
            r"VARIABLES x, y
Init == x = 0 /\ y = 0
Next == (x' = 1 /\ y' = 1) \/ ({x} /= {} /\ x' = 1 /\ y' = 0)
Inv == y = 0",
            "INVARIANT Inv",
            2,
        ),
    ] {
        for backend in CPU_SELECTIONS {
            let (code, v) = case(
                dir.path(),
                body,
                config,
                &[r#"{"x":0}"#, r#"{"x":1}"#],
                &["--behavior"],
                backend,
            );
            let engine = if backend == harness::AUTO_COLD {
                "jit"
            } else {
                backend
            };
            assert_eq!(code, 0, "{backend}: {v}");
            assert_eq!(v["cpu_backend"], engine);
            assert_eq!(v["verdict"], "conforms");
            assert_eq!(v["matched"], 2);
            assert_eq!(v["frontier"], frontier);
            assert_eq!(v["behavior"][1]["vars"]["x"], 1);
            if frontier == 2 {
                assert_eq!(v["behavior"][1]["vars"]["y"], 0);
            }
        }
    }
}

#[test]
fn auto_cold_falls_back_to_interp() {
    let dir = tempfile::tempdir().unwrap();
    for backend in CPU_SELECTIONS {
        let (code, v) = case(
            dir.path(),
            "EXTENDS TLC\nVARIABLE x\nInit == x = 0\nNext == x' = 1\nInv == ToString(x) # \"\"",
            "INVARIANT Inv",
            &[r#"{"x":0}"#, r#"{"x":1}"#],
            &["--behavior"],
            backend,
        );
        if matches!(backend, "jit" | "rustc") {
            assert_stop(code, &v, "generation");
            assert!(v["cpu_backend"].is_null(), "{v}");
            assert_eq!(
                v["error"]["message"],
                "unsupported feature: the operator ToString"
            );
        } else {
            assert_eq!(code, 0, "{backend}: {v}");
            assert_eq!(v["cpu_backend"], "interp");
            assert_eq!(v["verdict"], "conforms");
            assert_eq!(v["matched"], 2);
            assert_eq!(v["frontier"], 1);
            assert_eq!(v["behavior"][1]["vars"]["x"], 1);
        }
    }
}

const SET_ORDER_GUARD: &str = r"v = 0 \/
(LET f == [i \in SUBSET {1}, j \in {1} |-> 0]
 IN (\E n \in {f, m, <<1>>} : TRUE) /\ f[<<{}, 1, 2>>] = 0)";

#[test]
fn kept_initial_invariant_trap_reports_its_reason() {
    let dir = tempfile::tempdir().unwrap();
    let body = format!(
        r"EXTENDS Integers, Sequences
CONSTANT m
VARIABLE v
Init == v \in {{0, 1}}
Next == v' = 1 - v
Inv == {SET_ORDER_GUARD}"
    );
    let config = "CONSTANT m = m\nINVARIANT Inv";
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let (code, report) = case(dir.path(), &body, config, &[r#"{"v":1}"#], &[], backend);
        assert_stop(code, &report, "generation");
        assert_eq!(report["cpu_backend"], backend, "{report}");
        assert_eq!(
            report["error"]["message"],
            format!(
                "invariant Inv stopped: {}",
                warpspec_abi::TrapReason::SetOrder.description()
            ),
            "{report}"
        );

        let (code, report) = case(
            dir.path(),
            &body,
            config,
            &[r#"{"v":0}"#],
            &["--behavior"],
            backend,
        );
        assert_eq!(code, 0, "{report}");
        assert_eq!(report["cpu_backend"], backend, "{report}");
        assert_eq!(report["verdict"], "conforms", "{report}");
        assert_eq!(report["matched"], 1, "{report}");
        assert_eq!(report["behavior"][0]["vars"]["v"], 0, "{report}");
    }
}

#[test]
fn compiled_property_traps_report_their_reason() {
    let dir = tempfile::tempdir().unwrap();
    let body = format!(
        r"EXTENDS Integers, Sequences
CONSTANT m
VARIABLE v
Init == v \in {{0, 1}}
Next == v' = 1 - v
Guard == {SET_ORDER_GUARD}
Safe == [][Guard]_v
OnlyZero == v = 0
NoReturn == v' /= 0"
    );
    let lines = [r#"{"v":1}"#, r#"{"v":0}"#];
    for (property, lines) in [("Guard", &lines[..1]), ("Safe", &lines[..])] {
        let config = format!("CONSTANT m = m\nPROPERTY {property}");
        for backend in crate::harness::active_backends(&["jit", "rustc"]) {
            let (code, report) = case(dir.path(), &body, &config, lines, &[], backend);
            assert_stop(code, &report, "generation");
            assert_eq!(report["cpu_backend"], backend, "{report}");
            assert_eq!(
                report["error"]["message"],
                format!(
                    "{property} stopped: {}",
                    warpspec_abi::TrapReason::SetOrder.description()
                ),
                "{report}"
            );
        }
    }
    // on a state or step the constraint prunes, which the log cannot pass, no check runs
    for (property, constraint, lines, exit) in [
        ("Guard", "CONSTRAINT OnlyZero", &lines[1..], 0),
        ("Safe", "ACTION_CONSTRAINT NoReturn", &lines[..], 21),
    ] {
        let config = format!("CONSTANT m = m\nPROPERTY {property}\n{constraint}");
        for backend in ["interp", "jit", "auto"] {
            let (code, report) = case(dir.path(), &body, &config, lines, &[], backend);
            assert_eq!(code, exit, "{property} {backend}: {report}");
            assert_eq!(report["matched"], 1, "{property} {backend}: {report}");
        }
    }
}

#[test]
fn compiled_invariant_and_next_traps_report_their_reason() {
    use warpspec_abi::TrapReason;

    let dir = tempfile::tempdir().unwrap();
    let counter = r"EXTENDS Integers, FiniteSets
VARIABLES x, s
Init == x = 0 /\ s = {1}
Next == x < 14 /\ x' = x + 1 /\ s' = s \cup {x}";
    let toggles = r"EXTENDS Integers, Sequences
CONSTANT m
VARIABLE v
Init == v = 0
Next == v' = 1 - v";
    let lines: Vec<_> = (0..=14).map(|x| format!(r#"{{"x":{x}}}"#)).collect();
    let counter_log: Vec<_> = lines.iter().map(String::as_str).collect();
    let toggle_log = [r#"{"v":0}"#, r#"{"v":1}"#, r#"{"v":0}"#];
    for (base, guard, config, lines, reason) in [
        (
            counter,
            r"x < 5 \/ (\E f \in [s -> s] : f[1] = 1)",
            "",
            &counter_log[..],
            TrapReason::Unsupported.description(),
        ),
        (
            toggles,
            SET_ORDER_GUARD,
            "CONSTANT m = m",
            &toggle_log[..],
            TrapReason::SetOrder.description(),
        ),
        (
            counter,
            r"x < 13 \/ Cardinality(SUBSET s) > 1",
            "",
            &counter_log[..],
            "encoding overflow",
        ),
    ] {
        for invariant in [false, true] {
            let (body, config) = if invariant {
                (
                    format!("{base}\nInv == {guard}"),
                    format!("{config}\nINVARIANT Inv"),
                )
            } else {
                (format!("{base} /\\ ({guard})"), config.to_owned())
            };
            for backend in crate::harness::active_backends(&["jit", "rustc"]) {
                let (code, report) = case(dir.path(), &body, &config, lines, &[], backend);
                assert_stop(code, &report, "generation");
                assert_eq!(report["cpu_backend"], backend, "{report}");
                let message = report["error"]["message"].as_str().unwrap();
                assert!(message.contains(reason), "{report}");
            }
        }
    }
}

#[test]
fn an_unassigned_successor_is_not_an_encoding_overflow() {
    let dir = tempfile::tempdir().unwrap();
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let (code, report) = case(
            dir.path(),
            r"VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x' = 1",
            "",
            &[r#"{"x":0}"#, r#"{"x":1}"#],
            &[],
            backend,
        );
        assert_stop(code, &report, "generation");
        assert_eq!(report["cpu_backend"], backend, "{report}");
        assert_eq!(
            report["error"]["message"], "could not evaluate every successor of Next",
            "{backend}: {report}"
        );
    }
}

#[test]
fn a_failed_successor_is_not_a_transition_mismatch() {
    let dir = tempfile::tempdir().unwrap();
    for backend in CPU_SELECTIONS {
        let (code, v) = case(
            dir.path(),
            r"EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 \div x",
            "",
            &[r#"{"x":0}"#, r#"{"x":1}"#],
            &[],
            backend,
        );
        assert_stop(code, &v, "generation");
        assert_eq!(
            v["cpu_backend"],
            if backend == harness::AUTO_COLD {
                "interp"
            } else {
                backend
            }
        );
    }
}

#[test]
fn distinct_initial_states_and_parameterized_calls_match_on_every_backend() {
    let dir = tempfile::tempdir().unwrap();
    let model = r"VARIABLE x
Init == x = 0 \/ x = 0
Step(p) == x' = p
Next == \E p \in {1, 2}: Step(p)";
    for backend in CPU_SELECTIONS {
        let run = |lines: &[&str]| {
            case(
                dir.path(),
                model,
                "",
                lines,
                &["--max-frontier", "1", "--behavior"],
                backend,
            )
        };
        let (code, v) = run(&[r#"{"x":0}"#, r#"{"x":1,"action":"Step(1)"}"#]);
        assert_eq!(code, 0, "{backend}: {v}");
        assert_eq!(
            v["cpu_backend"],
            if backend == harness::AUTO_COLD {
                "jit"
            } else {
                backend
            }
        );
        assert_eq!(v["verdict"], "conforms");
        assert_eq!(v["matched"], 2);
        assert_eq!(v["frontier_max"], 1);
        assert_eq!(v["behavior"][1]["action"], "Step");
        assert_eq!(v["behavior"][1]["call"], "Step(1)");
        let (code, v) = run(&[r#"{"x":1}"#]);
        assert_eq!(code, 20, "{backend}: {v}");
        assert_eq!(v["verdict"], "init_mismatch");
        assert_eq!(v["mismatch"]["init_states"], 1);
        assert_eq!(v["mismatch"]["nearest"][0]["state"]["vars"]["x"], 0);
        let (code, v) = run(&[r#"{"x":0}"#, r#"{"x":2,"action":"Step(1)"}"#]);
        assert_eq!(code, 21, "{backend}: {v}");
        assert_eq!(v["mismatch"]["nearest"][0]["call"], "Step(1)");
    }
}

#[test]
fn fingerprint_errors_stop_even_when_a_log_could_match() {
    let dir = tempfile::tempdir().unwrap();
    for (init, line) in [
        (r"x \in {0, Nat}", r#"{"x":0}"#),
        ("x = Nat", r#"{"x":[]}"#),
        ("x = Nat", "{}"),
        (r"x = [n \in Nat |-> n]", r#"{"x":{}}"#),
        (r"x = 0 \/ x = Nat", r#"{"x":0}"#),
        ("x = {<<1>>, {1}}", r##"{"x":{"#set":[[1],[1]]}}"##),
    ] {
        let model = format!("EXTENDS Naturals\nVARIABLE x\nInit == {init}\nNext == x' = x");
        for backend in CPU_SELECTIONS {
            let (code, v) = case(dir.path(), &model, "", &[line], &[], backend);
            assert_stop(code, &v, "generation");
        }
    }
}

#[test]
fn finite_functions_and_constant_views_use_tlc_fingerprinting() {
    let dir = tempfile::tempdir().unwrap();
    for (init, config, line) in [
        (r"x = [n \in 1..2 |-> n]", "", r#"{"x":[1,2]}"#),
        ("x = Nat", "VIEW V", "{}"),
    ] {
        let model =
            format!("EXTENDS Naturals\nVARIABLE x\nInit == {init}\nNext == UNCHANGED x\nV == 0");
        for backend in [harness::AUTO_COLD, "interp"] {
            let (code, v) = case(dir.path(), &model, config, &[line], &[], backend);
            assert_eq!(code, 0, "{backend}: {v}");
            assert_eq!(v["verdict"], "conforms");
            assert_eq!(v["matched"], 1);
            assert_eq!(v["frontier"], 1);
        }
    }
}

#[test]
fn an_explicit_compiler_budget_stops_automatic_selection() {
    let dir = tempfile::tempdir().unwrap();
    for backend in CPU_SELECTIONS {
        let (code, v) = case(
            dir.path(),
            "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1",
            "",
            &[r#"{"x":0}"#],
            &["--max-temps", "1"],
            backend,
        );
        if backend == "interp" {
            assert_eq!(code, 0, "{v}");
            assert_eq!(v["matched"], 1);
        } else {
            assert_stop(code, &v, "capacity");
        }
    }
}

/// Every CPU backend ranks the same candidates, names their steps alike and, when a matched
/// state has no successor, gives the behavior to it
#[test]
fn every_cpu_backend_reports_the_same_mismatch() {
    let dir = tempfile::tempdir().unwrap();
    let run = |body: &str, lines: &[&str], flags: &[&str], backend: &str| {
        let (code, v) = case(dir.path(), body, "", lines, flags, backend);
        assert_eq!(code, 21, "{backend}: {v}");
        assert_eq!(v["cpu_backend"], backend, "{v}");
        assert_eq!(v["verdict"], "transition_mismatch");
        v["mismatch"].clone()
    };

    // 2 and 3 are each reached twice, and 0 both by stuttering and in two steps; each shows
    // once, at its best rank, with the calls that reach it
    let ring = r"EXTENDS Naturals
VARIABLE x
Init == x = 0
Step(p) == x' = (x + p) % 4
Next == \E p \in {1, 2}: Step(p)";
    let ring_lines = [r#"{"x":0}"#, r#"{"x":9}"#];
    let ring_flags = ["--hidden", "1", "--nearest", "10"];
    // a deadlocked state has no candidate, so the trace is the behavior to it
    let stuck = "VARIABLE x\nInit == x = 0\nNext == x = 0 /\\ x' = 1";
    let stuck_lines = [r#"{"x":0}"#, r#"{"x":1}"#, r#"{"x":2}"#];
    let stuck_flags = ["--no-stutter"];

    let mut reports = Vec::new();
    for backend in crate::harness::active_backends(&["interp", "jit", "rustc"]) {
        let ring = run(ring, &ring_lines, &ring_flags, backend);
        let xs: Vec<&Value> = ring["nearest"]
            .as_array()
            .expect("candidates")
            .iter()
            .map(|c| &c["state"]["vars"]["x"])
            .collect();
        assert_eq!(xs, [1, 2, 3, 0], "{backend}: {ring}");
        let steps: Vec<&Value> = ring["nearest"]
            .as_array()
            .expect("candidates")
            .iter()
            .map(|c| &c["steps"])
            .collect();
        assert_eq!(
            steps,
            [
                &serde_json::json!(["Step(1)"]),
                &serde_json::json!(["Step(2)"]),
                &serde_json::json!(["Step(1)", "Step(2)"]),
                &serde_json::json!(["Step(2)", "Step(2)"]),
            ],
            "{backend}: {ring}"
        );
        assert_eq!(ring["nearest"][3]["action"], "Step", "{backend}: {ring}");
        assert_eq!(ring["nearest"][3]["call"], "Step(2)", "{backend}: {ring}");

        let stuck = run(stuck, &stuck_lines, &stuck_flags, backend);
        assert_eq!(stuck["line"], 3, "{backend}: {stuck}");
        assert_eq!(
            stuck["nearest"],
            serde_json::json!([]),
            "{backend}: {stuck}"
        );
        let trace: Vec<(&Value, &Value)> = stuck["trace"]
            .as_array()
            .expect("a trace to the deadlocked state")
            .iter()
            .map(|s| (&s["vars"]["x"], &s["line"]))
            .collect();
        assert_eq!(
            trace,
            [(&0.into(), &1.into()), (&1.into(), &2.into())],
            "{backend}: {stuck}"
        );
        reports.push((backend, ring, stuck));
    }
    let (_, ring, stuck) = &reports[0];
    for (backend, other_ring, other_stuck) in &reports[1..] {
        assert_eq!(other_ring, ring, "{backend}");
        assert_eq!(other_stuck, stuck, "{backend}");
    }
}

/// The interpreter holds a function on strings as a record whatever its keys, and a compiled
/// engine holds one whose keys are not names as a function: every spelling of such a value
/// matches it alike on every engine, and a pair given twice matches it on none
#[test]
fn string_keyed_functions_match_every_spelling_on_every_backend() {
    let dir = tempfile::tempdir().unwrap();
    for key in ["a-b", "#set", "", "1"] {
        let key_tla = serde_json::to_string(key).unwrap();
        let model =
            format!("VARIABLE x\nInit == x = [k \\in {{{key_tla}}} |-> 1]\nNext == UNCHANGED x");
        let spellings = [
            serde_json::json!({ "x": [[key, 1]] }),
            serde_json::json!({ "x": { key: 1 } }),
            serde_json::json!({ "x": { "#map": [[key, 1]] } }),
        ];
        let twice = serde_json::json!({ "x": [[key, 1], [key, 1]] }).to_string();
        for backend in CPU_SELECTIONS {
            for line in &spellings {
                let line = line.to_string();
                let (code, v) = case(dir.path(), &model, "", &[&line], &[], backend);
                assert_eq!(code, 0, "{backend} {line}: {v}");
                assert_eq!(v["verdict"], "conforms", "{backend} {line}");
                assert_eq!(v["matched"], 1, "{backend} {line}");
            }
            let (code, v) = case(dir.path(), &model, "", &[&twice], &[], backend);
            assert_eq!(code, 20, "{backend} {twice}: {v}");
            assert_eq!(v["verdict"], "init_mismatch", "{backend} {twice}");
            assert_eq!(v["mismatch"]["line"], 1, "{backend} {twice}");
            assert_eq!(
                v["mismatch"]["nearest"][0]["distance"], 1,
                "{backend} {twice}"
            );
        }
    }
}

/// The first observation is matched against Init, so an action it names neither counts
/// against the nearest initial state nor ranks it, on any engine
#[test]
fn an_action_on_the_first_line_is_not_held_against_init() {
    let dir = tempfile::tempdir().unwrap();
    let model = "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1";
    let mut reports = Vec::new();
    for backend in crate::harness::active_backends(&["interp", "jit", "rustc"]) {
        let (code, v) = case(
            dir.path(),
            model,
            "",
            &[r#"{"x":5,"action":"Next"}"#],
            &[],
            backend,
        );
        assert_eq!(code, 20, "{backend}: {v}");
        assert_eq!(v["cpu_backend"], backend, "{v}");
        assert_eq!(v["verdict"], "init_mismatch", "{backend}");
        let nearest = &v["mismatch"]["nearest"][0];
        assert_eq!(nearest["action_matches"], true, "{backend}: {v}");
        assert_eq!(nearest["distance"], 1, "{backend}: {v}");
        assert_eq!(nearest["diff"][0]["var"], "x", "{backend}: {v}");
        assert_eq!(
            v["notes"].as_array().map(Vec::len),
            Some(1),
            "{backend}: {v}"
        );
        reports.push((backend, v["mismatch"].clone(), v["notes"].clone()));
    }
    let (_, mismatch, notes) = &reports[0];
    for (backend, other_mismatch, other_notes) in &reports[1..] {
        assert_eq!(other_mismatch, mismatch, "{backend}");
        assert_eq!(other_notes, notes, "{backend}");
    }
}

/// Matching keeps no seen-state set and checks no `_POSSIBLE` witness, so a model that needs
/// either is refused before any line is matched, on every engine
#[test]
fn pick_successor_and_possible_are_refused_on_every_backend() {
    let dir = tempfile::tempdir().unwrap();
    let base = "EXTENDS Naturals, TLCExt\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1";
    for (body, config) in [
        (
            format!("{base}\nKeep == PickSuccessor(TRUE)"),
            "ACTION_CONSTRAINT Keep",
        ),
        (format!("{base}\nSeen == x = 1"), "_POSSIBLE Seen"),
    ] {
        for backend in CPU_SELECTIONS {
            let (code, v) = case(dir.path(), &body, config, &[r#"{"x":0}"#], &[], backend);
            assert_stop(code, &v, "generation");
            // refused before an engine is chosen
            assert!(v["cpu_backend"].is_null(), "{backend}: {v}");
        }
    }
}

/// A rustc runner conform builds is kept as a cached runner and reused, and under a cache
/// limit of 0 nothing is left in the cache directory
#[test]
fn rustc_runners_follow_the_cache_policy() {
    let dir = tempfile::tempdir().unwrap();
    let twos = log(dir.path(), "twos.jsonl", &[r#"{"x": 0}"#, r#"{"x": 2}"#]);
    let kept = dir.path().join("kept");
    let kept_arg = kept.to_str().unwrap();
    let runners = || -> Vec<PathBuf> {
        std::fs::read_dir(kept.join("v1/models"))
            .map(|entries| {
                entries
                    .map(|e| {
                        e.unwrap()
                            .path()
                            .join(format!("runner{}", std::env::consts::EXE_SUFFIX))
                    })
                    .filter(|p| p.is_file())
                    .collect()
            })
            .unwrap_or_default()
    };
    let flags = ["--skip-liveness", "--cpu-backend", "rustc", "--cache-dir"];
    for _ in 0..2 {
        let (code, v) = conform_json(ACT_FIRST, &twos, &[&flags[..], &[kept_arg]].concat());
        assert_eq!(code, Some(0), "{v}");
        assert_eq!(v["verdict"], "conforms");
        assert_eq!(runners().len(), 1, "{:?}", runners());
    }

    let empty = dir.path().join("empty");
    let empty_arg = empty.to_str().unwrap();
    let (code, v) = conform_json(
        ACT_FIRST,
        &twos,
        &[&flags[..], &[empty_arg, "--cache-max", "0"]].concat(),
    );
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(v["verdict"], "conforms");
    for area in ["v1/targets", "v1/models"] {
        assert!(!empty.join(area).exists(), "{area} left behind");
    }
}

/// A check counts where a behavior of the log passes, and nowhere else: a state the CONSTRAINT
/// prunes is none of the model's, and one the log does not match is not checked. There a check
/// that raises an error fails as one that is FALSE does, and a log some other behavior explains
/// without it conforms
#[test]
fn checks_count_only_on_the_states_a_log_can_pass() {
    let dir = tempfile::tempdir().unwrap();
    // state BAD, which Init or Next gives beside another, fails or raises in the check
    let init = "EXTENDS Naturals\nVARIABLE x\nInit == x \\in 0..1\nNext == UNCHANGED x";
    let step = "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x = 0 /\\ x' \\in 1..2";
    // the exits for the good state, the bad one, one the spec never gives and any state
    let answers = |pruned, mismatch| match pruned {
        true => [(0, 1), (mismatch, 0), (mismatch, 0), (0, 1)],
        false => [(0, 1), (22, 0), (mismatch, 0), (0, 2)],
    };
    for (base, bad, good, line, mismatch) in [(init, 0, 1, 1, 20), (step, 2, 1, 2, 21)] {
        for (check, config, kinds) in [
            (
                format!("Inv == x # {bad}"),
                "INVARIANT Inv",
                ["invariant"; 2],
            ),
            (
                format!("Inv == IF x = {bad} THEN 1 \\div (x - x) = 0 ELSE TRUE"),
                "INVARIANT Inv",
                ["invariant evaluation error"; 2],
            ),
            (
                format!("Inv == IF x = {bad} THEN 5 ELSE TRUE"),
                "INVARIANT Inv",
                ["invariant evaluation error"; 2],
            ),
            (
                format!("Inv == IF x = {bad} THEN \"no\" ELSE x # 77"),
                "INVARIANT Inv",
                ["invariant evaluation error"; 2],
            ),
            (
                if line == 1 {
                    format!("Inv == x # {bad}")
                } else {
                    format!("Inv == [][x' # {bad}]_x")
                },
                "PROPERTY Inv",
                ["initial-state property", "action property"],
            ),
            (
                if line == 1 {
                    format!("Inv == IF x = {bad} THEN 1 \\div (x - x) = 0 ELSE TRUE")
                } else {
                    format!("Inv == [][IF x' = {bad} THEN 1 \\div x = 0 ELSE TRUE]_x")
                },
                "PROPERTY Inv",
                ["property evaluation error"; 2],
            ),
        ] {
            let body = format!("{base}\nKeep == x # {bad}\n{check}");
            let kind = kinds[usize::from(line == 2)];
            for pruned in [false, true] {
                let keep = if pruned { "CONSTRAINT Keep\n" } else { "" };
                let config = format!("{keep}{config}");
                let logged = [good, bad, 9].map(|x| format!(r#"{{"x":{x}}}"#));
                let logged = [&logged[0], &logged[1], &logged[2], "{}"];
                for (seen, (exit, frontier)) in logged.iter().zip(answers(pruned, mismatch)) {
                    let lines = match line {
                        1 => vec![*seen],
                        _ => vec![r#"{"x":0}"#, *seen],
                    };
                    let flags = ["--no-stutter"];
                    for backend in ["auto", "interp", "jit"] {
                        let what = format!("{check} pruned {pruned} {seen} {backend}");
                        let (code, v) = case(dir.path(), &body, &config, &lines, &flags, backend);
                        assert_eq!(code, exit, "{what}: {v}");
                        assert_eq!(v["frontier"], frontier, "{what}: {v}");
                        let undecided = v["notes"].as_array().unwrap().iter();
                        let undecided = undecided
                            .filter(|n| n.as_str().unwrap().contains("undecidable check"))
                            .count();
                        assert_eq!(undecided, usize::from(frontier == 2), "{what}: {v}");
                        if exit == 22 {
                            let violation = &v["violation"];
                            assert_eq!(violation["kind"], kind, "{what}: {v}");
                            assert_eq!(violation["name"], "Inv", "{what}: {v}");
                            assert_eq!(violation["line"], line, "{what}: {v}");
                            let trace = violation["trace"].as_array().unwrap();
                            assert_eq!(trace.len() as u64, line, "{what}: {v}");
                            assert_eq!(trace.last().unwrap()["vars"]["x"], bad, "{what}: {v}");
                        }
                    }
                }
            }
        }
    }
}

/// An invariant that is a Boolean on no state fails only where the log meets a state, never on
/// one a CONSTRAINT prunes or no line matches, though Init gives both
#[test]
fn an_invariant_that_is_never_a_boolean_fails_only_on_a_matched_state() {
    let dir = tempfile::tempdir().unwrap();
    let body = "EXTENDS Naturals\nVARIABLE x\nInit == x \\in 0..1\nNext == UNCHANGED x\nKeep == x # 0\nInv == x + 1";
    for (config, line, exit) in [
        ("INVARIANT Inv", r#"{"x":0}"#, 22),
        ("CONSTRAINT Keep\nINVARIANT Inv", r#"{"x":1}"#, 22),
        ("CONSTRAINT Keep\nINVARIANT Inv", r#"{"x":0}"#, 20),
        ("INVARIANT Inv", r#"{"x":9}"#, 20),
    ] {
        for backend in ["auto", "interp", "jit"] {
            let what = format!("{config} {line} {backend}");
            let (code, v) = case(
                dir.path(),
                body,
                config,
                &[line],
                &["--no-stutter"],
                backend,
            );
            assert_eq!(code, exit, "{what}: {v}");
            assert_eq!(v["frontier"], 0, "{what}: {v}");
            if exit == 22 {
                let violation = &v["violation"];
                assert_eq!(
                    violation["kind"], "invariant evaluation error",
                    "{what}: {v}"
                );
                assert_eq!(violation["line"], 1, "{what}: {v}");
            }
        }
    }
}

/// An error in Init or Next leaves out states TLC never gives, so it takes nothing from a log
/// the others explain. A mismatch or a violation might only be a missing step, so it is no answer
#[test]
fn a_log_conforms_past_an_error_in_init_or_next() {
    let dir = tempfile::tempdir().unwrap();
    let raises = r"EXTENDS Naturals
VARIABLE x
Init == x = 0
A == x' = 2 \div x
B == x' = 1
Next == A \/ B
Never == x # 1
Keep == IF x = 2 THEN 1 \div (x - x) = 0 ELSE TRUE";
    let zero = r#"{"x":0}"#;
    let constrained = raises.replace(r"2 \div x", "2");
    let init = "EXTENDS Naturals\nVARIABLE x\nInit == x = 1 \\/ x = 1 \\div 0\nNext == UNCHANGED x";
    for (body, config, lines, conforms, explored) in [
        (raises, "", vec![zero, r#"{"x":1}"#], true, 1),
        (raises, "", vec![zero, r#"{"x":9}"#], false, 0),
        (
            raises,
            "INVARIANT Never",
            vec![zero, r#"{"x":1}"#],
            false,
            0,
        ),
        (
            &constrained,
            "CONSTRAINT Keep",
            vec![zero, r#"{"x":1}"#],
            true,
            2,
        ),
        (
            &constrained,
            "CONSTRAINT Keep",
            vec![zero, r#"{"x":9}"#],
            false,
            0,
        ),
        (init, "", vec![r#"{"x":1}"#], true, 0),
        (init, "", vec![r#"{"x":9}"#], false, 0),
    ] {
        for backend in ["auto", "interp", "jit"] {
            let (code, v) = case(dir.path(), body, config, &lines, &["--no-stutter"], backend);
            if !conforms {
                assert_stop(code, &v, "generation");
                continue;
            }
            assert_eq!(code, 0, "{backend}: {v}");
            assert_eq!(v["matched"], lines.len(), "{backend}: {v}");
            assert_eq!(v["frontier"], 1, "{backend}: {v}");
            assert_eq!(v["explored"], explored, "{backend}: {v}");
            let mut notes = v["notes"].as_array().unwrap().iter();
            assert!(
                notes.any(|n| n.as_str().unwrap().contains("the log conforms without")),
                "{backend}: {v}"
            );
        }
    }
}
