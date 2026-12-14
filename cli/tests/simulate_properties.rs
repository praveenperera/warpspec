//! `--simulate` checking the cfg's action, initial-state and temporal PROPERTIES on each
//! behavior it walks, against TLC's `-simulate num=50 -depth 20 -seed 1` single-worker logs
//! in `results/tlc/regress/sim_live_counter*-w1.log`
//!
//! TLC's simulator and warpspec's draw different behaviors from a seed, so the comparisons
//! hold where every behavior fails the same way, and the exit codes, the property TLC names
//! and the counterexample's kind hold everywhere

#[path = "support/harness.rs"]
mod harness;

use std::process::Output;

use harness::{json, repo, run, stdout};

const SPEC: &str = "specs/regress/LiveCounter.tla";

fn cfg(name: &str) -> String {
    format!("specs/regress/LiveCounter{name}.cfg")
}

fn simulate(name: &str, extra: &[&str]) -> Output {
    let cfg = cfg(name);
    let args = [
        &[
            "check",
            SPEC,
            cfg.as_str(),
            "--simulate=num=50",
            "--depth",
            "20",
            "--seed",
            "1",
        ][..],
        extra,
    ]
    .concat();
    run(&args)
}

fn tlc_log(log: &str) -> String {
    let path = repo().join("results/tlc/regress").join(log);
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path:?}: {e}"))
}

/// The first line TLC or warpspec reports an error with
fn first_error(text: &str) -> Option<&str> {
    text.lines().find(|l| l.starts_with("Error: "))
}

/// Each state's variables, in the counterexample's order, then how the behavior ends: a
/// `Back to state` line without TLC's location suffix, or `Stuttering`
fn behavior(text: &str) -> (Vec<&str>, Option<String>) {
    let states = text.lines().filter(|l| l.starts_with("x = ")).collect();
    let end = text.lines().find_map(|l| {
        if l.starts_with("Back to state ") {
            Some(match l.find(" line ") {
                Some(i) => format!("{}>", &l[..i]),
                None => l.to_string(),
            })
        } else {
            l.ends_with(": Stuttering")
                .then(|| "Stuttering".to_string())
        }
    });
    (states, end)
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

/// `[][A]_v` fails on the first step out of the counter's top, in every behavior long enough
/// to reach it, so TLC's and warpspec's first failing behaviors are the same steps
#[test]
fn action_property_fails_as_in_tlc() {
    let tlc = tlc_log("sim_live_counter_action-w1.log");
    let out = simulate("Action", &["--cpu"]);
    // TLC exits as for a temporal property (EC.java's VIOLATION_LIVENESS)
    exit(&out, 13);
    let text = stdout(&out);
    assert_eq!(first_error(&text), first_error(&tlc), "{text}");
    assert_eq!(behavior(&text), behavior(&tlc), "{text}");

    let v = json(&simulate("Action", &["--cpu", "--json"]));
    assert_eq!(v["violation"]["kind"], "action", "{v}");
    assert_eq!(v["violation"]["property"], "OnlyInc", "{v}");
    assert_eq!(v["trace"].as_array().map(Vec::len), Some(5), "{v}");
}

/// An initial-state PROPERTY is checked on every initial state before any walk, which TLC's
/// simulator skips (`sim_live_counter_init-w1.log` passes) and its search reports
/// (`live_counter_init-w1.log`)
#[test]
fn initial_state_property_fails_before_any_walk() {
    assert_eq!(first_error(&tlc_log("sim_live_counter_init-w1.log")), None);
    let bfs = tlc_log("live_counter_init-w1.log");
    assert!(
        first_error(&bfs).is_some_and(|l| l.ends_with("is violated by the initial state:")),
        "{bfs}"
    );

    let out = simulate("Init", &["--cpu"]);
    exit(&out, 13);
    let text = stdout(&out);
    assert_eq!(
        first_error(&text),
        Some("Error: Property StartsHigh is violated by the initial state:"),
        "{text}"
    );
    let v = json(&simulate("Init", &["--cpu", "--json"]));
    assert_eq!(v["violation"]["kind"], "initial", "{v}");
    assert_eq!(v["trace"][0]["vars"]["x"], 0, "{v}");
}

/// A temporal PROPERTY is checked on each behavior's own graph, each state stuttering too
#[test]
fn liveness_fails_per_behavior_as_in_tlc() {
    // every fair behavior climbs to 3 and resets, so the lasso is TLC's
    let tlc = tlc_log("sim_live_counter_stays_low-w1.log");
    let out = simulate("StaysLow", &["--cpu"]);
    exit(&out, 13);
    let text = stdout(&out);
    assert_eq!(first_error(&text), first_error(&tlc), "{text}");
    assert_eq!(behavior(&text), behavior(&tlc), "{text}");

    // without fairness a behavior may stutter wherever it is, so only the ending agrees
    let tlc = tlc_log("sim_live_counter_unfair-w1.log");
    let out = simulate("Unfair", &["--cpu"]);
    exit(&out, 13);
    let text = stdout(&out);
    assert_eq!(first_error(&text), first_error(&tlc), "{text}");
    assert_eq!(behavior(&text).1, behavior(&tlc).1, "{text}");

    // the same seed walks the same behaviors to the same lasso
    let a = json(&simulate("Unfair", &["--cpu", "--json"]));
    let b = json(&simulate("Unfair", &["--cpu", "--json"]));
    assert_eq!(a["violation"]["kind"], "temporal", "{a}");
    assert!(a["lasso_trace"]["cycle"].is_array(), "{a}");
    assert_eq!(a["lasso_trace"], b["lasso_trace"]);

    // --skip-liveness walks the invariants and deadlock alone
    exit(&simulate("Unfair", &["--cpu", "--skip-liveness"]), 0);
}

/// A spec whose every fair behavior satisfies its properties passes, as in TLC
#[test]
fn passing_liveness_spec_passes() {
    assert_eq!(first_error(&tlc_log("sim_live_counter-w1.log")), None);
    let out = simulate("", &["--cpu", "--json"]);
    exit(&out, 0);
    let v = json(&out);
    assert_eq!(v["result"], "ok", "{v}");
    assert_eq!(v["simulation"]["traces"], 50, "{v}");
}

/// The default backend walks a spec with properties on the CPU, and `--traces` is
/// `--num-traces`
#[test]
fn properties_fall_back_to_the_cpu() {
    let cfg = cfg("Action");
    let out = run(&[
        "check",
        SPEC,
        &cfg,
        "--simulate",
        "--traces",
        "50",
        "--seed",
        "1",
        "--json",
    ]);
    exit(&out, 13);
    let v = json(&out);
    assert_eq!(v["backend"], "cpu", "{v}");
    assert_eq!(v["simulation"]["traces"], 50, "{v}");
}

/// `--gpu` refuses a spec with properties, naming the flag that walks it on the GPU
#[test]
#[cfg(all(target_os = "macos", feature = "metal"))]
fn gpu_refuses_properties_with_a_hint() {
    let out = simulate("", &["--gpu", "--json"]);
    exit(&out, 1);
    let v = json(&out);
    assert_eq!(v["error"]["kind"], "usage", "{v}");
    let message = v["error"]["message"].as_str().expect("message");
    assert!(message.contains("only on the CPU"), "{v}");
    let hint = v["error"]["hint"].as_str().expect("hint");
    assert!(hint.contains("--skip-liveness"), "{v}");
    assert!(hint.contains("--cpu"), "{v}");
}

/// A temporal atom that fails to evaluate on an initial state waits for the behavior's walk,
/// so the invariant its first step violates is reported first, as in TLC
#[test]
fn invariant_fails_before_a_failing_temporal_atom() {
    let tlc = tlc_log("sim_atom_error-w1.log");
    let out = run(&[
        "check",
        "cli/tests/specs/SimAtomError.tla",
        "cli/tests/specs/SimAtomError.cfg",
        "--simulate=num=5",
        "--depth",
        "10",
        "--seed",
        "7",
        "--cpu",
    ]);
    exit(&out, 12);
    let text = stdout(&out);
    assert_eq!(first_error(&text), first_error(&tlc), "{text}");
    assert_eq!(behavior(&text), behavior(&tlc), "{text}");
}
