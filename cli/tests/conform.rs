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
const COUNTDOWN: [&str; 2] = [
    "cli/tests/specs/Countdown.tla",
    "cli/tests/specs/Countdown.cfg",
];
const JUGS: [&str; 2] = ["cli/tests/specs/Jugs.tla", "cli/tests/specs/Jugs.cfg"];
const ACT_FIRST: [&str; 2] = [
    "cli/tests/specs/ActFirst.tla",
    "cli/tests/specs/ActFirst.cfg",
];
const MERGE: [&str; 2] = [
    "cli/tests/specs/ConformChecks.tla",
    "cli/tests/specs/ConformMerge.cfg",
];
const TEMPORAL: [&str; 2] = [
    "cli/tests/specs/ConformChecks.tla",
    "cli/tests/specs/ConformTemporal.cfg",
];

const INIT_ERROR: [&str; 2] = [
    "cli/tests/specs/ConformChecks.tla",
    "cli/tests/specs/ConformInitError.cfg",
];
const HIDDEN: [&str; 2] = [
    "cli/tests/specs/ConformHidden.tla",
    "cli/tests/specs/ConformHidden.cfg",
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
fn action_property_holds_on_every_step_into_a_matched_state() {
    let dir = tempfile::tempdir().expect("temp dir");
    // both initial states step to x = 2, and the step from x = 1, found second, breaks
    // NotFromOne
    let either = log(dir.path(), "either.jsonl", &[r#"{}"#, r#"{"x": 2}"#]);
    let (code, v) = conform_json(MERGE, &either, &[]);
    assert_eq!(code, Some(22), "{v}");
    assert_eq!(v["violation"]["name"], "NotFromOne");
    assert_eq!(v["violation"]["line"], 2);
    let path: Vec<&Value> = v["violation"]["trace"]
        .as_array()
        .expect("a trace")
        .iter()
        .map(|s| &s["vars"]["x"])
        .collect();
    assert_eq!(path, [1, 2]);
    let from_zero = log(dir.path(), "zero.jsonl", &[r#"{"x": 0}"#, r#"{"x": 2}"#]);
    assert_eq!(conform_json(MERGE, &from_zero, &[]).0, Some(0));
}

#[test]
fn an_error_in_a_temporal_property_stops_the_run_before_initial_properties() {
    let dir = tempfile::tempdir().expect("temp dir");
    // Small holds on Init's states, and Eventually's temporal atom then fails to evaluate
    let either = log(dir.path(), "either.jsonl", &[r#"{}"#, r#"{"x": 2}"#]);
    for backend in ["jit", "rustc"] {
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
    for backend in ["jit", "rustc"] {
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
    for backend in ["jit", "rustc"] {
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
    for backend in ["jit", "rustc"] {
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
    for backend in ["jit", "rustc"] {
        let (code, v) = conform_json(spec, &zero, &["--cpu-backend", backend]);
        assert_eq!(code, Some(22), "{backend}: {v}");
        assert_eq!(
            v["violation"]["kind"], "initial-state property",
            "{backend}: {v}"
        );
        assert_eq!(v["violation"]["name"], "P", "{backend}: {v}");
        assert_eq!(v["violation"]["line"], 1, "{backend}: {v}");
    }
}

#[test]
fn invariants_hold_on_every_hidden_path_to_a_match() {
    let dir = tempfile::tempdir().expect("temp dir");
    // 0 -> 1 -> 3 -> 4 and 0 -> 2 -> 3 -> 4 meet at 3, and the second breaks Inv at 2
    let jump = log(dir.path(), "jump.jsonl", &[r#"{"x": 0}"#, r#"{"x": 4}"#]);
    let (code, v) = conform_json(HIDDEN, &jump, &["--hidden", "2"]);
    assert_eq!(code, Some(22), "{v}");
    assert_eq!(v["violation"]["kind"], "invariant");
    assert_eq!(v["violation"]["name"], "Inv");
    assert_eq!(v["violation"]["hidden"], true);
    assert_eq!(v["violation"]["line"], 2);
    let path: Vec<&Value> = v["violation"]["trace"]
        .as_array()
        .expect("a trace")
        .iter()
        .map(|s| &s["vars"]["x"])
        .collect();
    assert_eq!(path, [0, 2]);
    // a log that pins the path through 1 conforms
    let through_one = log(
        dir.path(),
        "one.jsonl",
        &[r#"{"x": 0}"#, r#"{"x": 1}"#, r#"{"x": 4}"#],
    );
    assert_eq!(
        conform_json(HIDDEN, &through_one, &["--hidden", "1"]).0,
        Some(0)
    );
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
    for extra in [
        &[][..],
        &["--cpu-backend", "jit"],
        &["--cpu-backend", "rustc"],
    ] {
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
    for backend in ["jit", "rustc"] {
        let (code, v) = conform_json(ACT_FIRST, &twos, &["--no-cache", "--cpu-backend", backend]);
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
        for backend in ["jit", "rustc"] {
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
