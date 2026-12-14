//! The cfg's POSTCONDITIONs against TLC: each cfg of `cli/tests/specs/PostCond.tla`, checked
//! and simulated, compared with TLC's single-worker logs in
//! `results/tlc/regress/postcond_*-w1.log`

#[path = "support/harness.rs"]
mod harness;

use std::process::Output;

use harness::{json, repo, run, stdout};

const SPEC: &str = "cli/tests/specs/PostCond.tla";

fn check(cfg: &str, extra: &[&str]) -> Output {
    let cfg = format!("cli/tests/specs/PostCond{cfg}.cfg");
    run(&[&["check", SPEC, cfg.as_str(), "--cpu"][..], extra].concat())
}

fn simulate(cfg: &str, extra: &[&str]) -> Output {
    let args = [
        &["--simulate=num=5", "--depth", "10", "--seed", "7"][..],
        extra,
    ]
    .concat();
    check(cfg, &args)
}

fn tlc_log(log: &str) -> String {
    let path = repo().join("results/tlc/regress").join(log);
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path:?}: {e}"))
}

/// What a POSTCONDITION printed or failed with: TLC's lines from the first that names a
/// postcondition through the end of its message
fn postcondition_lines(text: &str) -> Vec<&str> {
    let lines: Vec<&str> = text.lines().collect();
    let Some(start) = lines
        .iter()
        .position(|l| l.contains("ostcondition ") && l.starts_with("Error: "))
    else {
        return Vec::new();
    };
    lines[start..]
        .iter()
        .take_while(|l| {
            !l.contains("states generated")
                && !l.starts_with("Progress")
                && !l.starts_with("Simulation seed")
        })
        .copied()
        .collect()
}

fn exit(out: &Output, code: i32) {
    assert_eq!(
        out.status.code(),
        Some(code),
        "{}\n{}",
        stdout(out),
        String::from_utf8_lossy(&out.stderr)
    );
}

/// Results by name from the JSON report
fn results(v: &serde_json::Value) -> Vec<(String, String)> {
    v["postconditions"]["results"]
        .as_array()
        .expect("postcondition results")
        .iter()
        .map(|r| {
            (
                r["name"].as_str().unwrap_or_default().to_string(),
                r["result"].as_str().unwrap_or_default().to_string(),
            )
        })
        .collect()
}

/// `TLCGet("distinct")`, `"generated"`, `"diameter"`, `"level"` and `"stats"` give the
/// search's counts, and a run with no violation has the empty `CounterExample`
#[test]
fn postconditions_read_the_search_as_tlc() {
    assert!(postcondition_lines(&tlc_log("postcond_pass-w1.log")).is_empty());
    let out = check("", &["--json"]);
    exit(&out, 0);
    let v = json(&out);
    let names = ["Counted", "Deep", "Stats", "NoCounterExample"];
    assert_eq!(
        results(&v),
        names.map(|n| (n.to_string(), "true".to_string())).to_vec(),
        "{v}"
    );
}

/// A false POSTCONDITION after a clean run exits 10 with TLC's line, and stops the rest
#[test]
fn false_postcondition_exits_10() {
    let tlc = tlc_log("postcond_false-w1.log");
    let out = check("False", &[]);
    exit(&out, 10);
    let text = stdout(&out);
    assert_eq!(
        postcondition_lines(&text),
        postcondition_lines(&tlc),
        "{text}"
    );
    assert!(!text.contains("No error has been found"), "{text}");

    let v = json(&check("False", &["--json"]));
    assert_eq!(v["violation"]["kind"], "postcondition", "{v}");
    assert_eq!(v["violation"]["property"], "Miscounted", "{v}");
    assert_eq!(v["stats"]["distinct"], 4, "{v}");
    assert_eq!(
        results(&v),
        vec![
            ("Counted".to_string(), "true".to_string()),
            ("Miscounted".to_string(), "false".to_string())
        ]
    );
}

/// `CounterExample` is TLC's for a safety trace, a stuttering lasso and a lasso that steps
/// back: each cfg's POSTCONDITION compares it with the value TLC gives, which holds in TLC's
/// logs, and `ToTrace` prints as TLC prints it
#[test]
fn counterexample_is_tlcs() {
    for (cfg, log, code, name) in [
        ("Trace", "postcond_trace-w1.log", 12, "Traced"),
        ("Lasso", "postcond_lasso-w1.log", 13, "Stuttered"),
        ("Cycle", "postcond_cycle-w1.log", 13, "Cycled"),
    ] {
        let tlc = tlc_log(log);
        assert!(postcondition_lines(&tlc).is_empty(), "{log}");
        let out = check(cfg, &["--json"]);
        exit(&out, code);
        let v = json(&out);
        assert!(
            results(&v).contains(&(name.to_string(), "true".to_string())),
            "{cfg}: {v}"
        );
    }
    let shown = "<<[x |-> 0], [x |-> 1], [x |-> 2], [x |-> 3]>>";
    assert!(tlc_log("postcond_trace-w1.log").lines().any(|l| l == shown));
    let text = stdout(&check("Trace", &[]));
    assert!(text.lines().any(|l| l == shown), "{text}");
}

/// After `--simulate`, `TLCGet("diameter")` is 0 and the search's counts are undefined, with
/// TLC's message, exit 10
#[test]
fn simulate_postconditions_follow_tlcs_simulator() {
    assert!(postcondition_lines(&tlc_log("postcond_sim-w1.log")).is_empty());
    let out = simulate("Sim", &["--json"]);
    exit(&out, 0);
    let v = json(&out);
    assert_eq!(
        results(&v),
        vec![
            ("Shallow".to_string(), "true".to_string()),
            ("NoCounterExample".to_string(), "true".to_string())
        ],
        "{v}"
    );

    let tlc = tlc_log("postcond_sim_generated-w1.log");
    let out = simulate("SimGenerated", &[]);
    exit(&out, 10);
    let text = stdout(&out);
    let ours = postcondition_lines(&text);
    assert_eq!(ours, postcondition_lines(&tlc), "{text}");
    assert_eq!(ours.last(), Some(&"TLCGet(generated) was undefined."));
}

/// A POSTCONDITION the spec does not define, or a constant one, is refused as TLC refuses it
#[test]
fn postcondition_names_are_checked_as_in_tlc() {
    for (cfg, log, want) in [
        (
            "Missing",
            "postcond_missing-w1.log",
            "The post condition Absent specified in the configuration file",
        ),
        (
            "Constant",
            "postcond_constant-w1.log",
            "The post condition Constant cannot be a constant.",
        ),
    ] {
        assert!(tlc_log(log).contains(want), "{log}");
        let out = check(cfg, &["--json"]);
        exit(&out, 1);
        let v = json(&out);
        let message = v["error"]["message"].as_str().expect("message");
        assert!(message.contains(want), "{cfg}: {v}");
    }
}

/// A POSTCONDITION warpspec cannot evaluate, which TLC evaluates and fails here (a state
/// variable read after the run, the simulator's `stats`), stops the run without a verdict
/// rather than passing it
#[test]
fn unevaluable_postconditions_stop_without_a_verdict() {
    let runs: [(&str, &str, &str, Output); 2] = [
        (
            "ReadsState",
            "postcond_state-w1.log",
            "Error: Evaluating postcondition ReadsState",
            check("State", &["--json"]),
        ),
        (
            "SimStats",
            "postcond_sim_stats-w1.log",
            "Error: Postcondition SimStats",
            simulate("SimStats", &["--json"]),
        ),
    ];
    for (name, log, tlc_error, out) in runs {
        let tlc = tlc_log(log);
        assert!(
            postcondition_lines(&tlc)
                .first()
                .is_some_and(|l| l.starts_with(tlc_error)),
            "{log}"
        );
        exit(&out, 1);
        let v = json(&out);
        assert_eq!(v["error"]["kind"], "generation", "{name}: {v}");
        let message = v["error"]["message"].as_str().expect("message");
        assert!(
            message.starts_with(&format!("POSTCONDITION {name} not checked")),
            "{name}: {v}"
        );
        assert_eq!(
            results(&v),
            vec![(name.to_string(), "unchecked".to_string())],
            "{v}"
        );
    }
}
