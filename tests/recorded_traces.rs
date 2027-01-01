//! Each counterexample `warpspec check` prints for the trace and liveness fixtures in
//! `specs/regress`, compared with the one TLC's single worker printed
//! (`results/tlc/regress/*-w1.log`): what was violated, every state's action and values, and
//! where a lasso goes back to

#[path = "support/harness.rs"]
mod harness;

use std::collections::BTreeMap;

use harness::{repo, run, stdout};

/// A counterexample as either checker prints it
#[derive(Debug, PartialEq, Eq)]
struct Behavior {
    /// `Invariant Inv is violated` and the like
    failure: String,
    /// Each state's heading, without the place of its action, and its variables
    states: Vec<(String, BTreeMap<String, String>)>,
    /// Where a lasso closes
    back: Option<String>,
}

/// `<Step(p1) line 7, col 9 to line 7, col 39 of module M>` as `<Step>`, which is how this
/// checker names a split action
fn heading(line: &str) -> String {
    let end = (line.ends_with('>'))
        .then(|| {
            let args = line.find('(');
            args.or_else(|| line.find(" line "))
        })
        .flatten();
    match end {
        Some(at) => format!("{}>", &line[..at]),
        None => line.to_owned(),
    }
}

fn behavior(text: &str) -> Behavior {
    let mut lines = text
        .lines()
        .skip_while(|l| !l.starts_with("Error: "))
        .take_while(|l| !l.contains("states generated") && !l.starts_with("Finished"))
        .filter(|l| !l.trim().is_empty());
    let first = lines.next().expect("an error");
    let failure = first.trim_end_matches([':', '.']).to_owned();
    let mut states: Vec<(String, BTreeMap<String, String>)> = Vec::new();
    if failure.ends_with("by the initial state") {
        states.push((String::new(), BTreeMap::new()));
    }
    let mut back = None;
    let mut last = String::new();
    for line in lines {
        let variable = line.trim_start_matches("/\\ ");
        if line.starts_with("State ") {
            states.push((heading(line), BTreeMap::new()));
        } else if line.starts_with("Back to state ") {
            back = Some(heading(line));
        } else if let Some((_, vars)) = states.last_mut() {
            match variable.split_once(" = ") {
                // a value TLC breaks over lines goes on in indented ones
                Some((name, value)) if !line.starts_with(' ') => {
                    last = name.to_owned();
                    vars.insert(last.clone(), value.to_owned());
                }
                _ => {
                    let value = vars.get_mut(&last).expect("a value to go on with");
                    value.push_str(line.trim());
                }
            }
        }
    }
    for (_, vars) in &mut states {
        for value in vars.values_mut() {
            value.retain(|c| !c.is_whitespace());
        }
    }
    Behavior {
        failure,
        states,
        back,
    }
}

fn tlc(log: &str) -> Behavior {
    let path = repo().join(format!("results/tlc/regress/{log}-w1.log"));
    behavior(&std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path:?}: {e}")))
}

fn ours(module: &str, cfg: &str, code: i32, flags: &[&str]) -> Behavior {
    let (spec, cfg) = (
        format!("specs/regress/{module}.tla"),
        format!("specs/regress/{cfg}.cfg"),
    );
    let out = run(&[&["check", &spec, &cfg, "--cpu"][..], flags].concat());
    assert_eq!(
        out.status.code(),
        Some(code),
        "{cfg} {flags:?}: {}",
        stdout(&out)
    );
    behavior(&stdout(&out))
}

/// The in-process compiler on one worker and on four, and the interpreter
const ENGINES: [&[&str]; 3] = [
    &["--cpu-backend", "jit", "--threads", "1"],
    &["--cpu-backend", "jit", "--threads", "4"],
    &["--cpu-backend", "interp"],
];

#[test]
fn safety_counterexamples_are_tlcs() {
    for (module, log, code, failure, length) in [
        (
            "TraceDeadlock",
            "trace_deadlock",
            11,
            "Error: Deadlock reached",
            3,
        ),
        ("TraceRich", "trace_rich", 12, "Error: Invariant", 6),
        ("TraceValues", "trace_values", 12, "Error: Invariant", 2),
        (
            "TraceWideSeq",
            "trace_wideseq",
            12,
            "Error: Invariant Bad is violated",
            2,
        ),
        ("TracePruned", "trace_pruned", 12, "Error: Invariant", 3),
        (
            "PrunedInit",
            "trace_pruned_init",
            12,
            "Error: Invariant Low is violated by the initial state",
            1,
        ),
        (
            "TraceTwoInv",
            "trace_twoinv",
            12,
            "Error: Invariant B is violated",
            2,
        ),
        (
            "TraceInvDepths",
            "trace_inv_depths",
            12,
            "Error: Invariant Inv2 is violated",
            2,
        ),
    ] {
        let want = tlc(log);
        assert!(want.failure.starts_with(failure), "{log}: {want:?}");
        assert_eq!(want.states.len(), length, "{log}: {want:?}");
        for flags in ENGINES {
            assert_eq!(
                ours(module, module, code, flags),
                want,
                "{module} {flags:?}"
            );
        }
    }
}

#[test]
fn lassos_are_tlcs() {
    let spill = harness::target().join("recorded-traces-spill");
    let spill = spill.to_str().expect("utf-8 path");
    let files = ["--cpu-backend", "jit", "--spill", spill, "--spill-ram", "0"];
    for (module, cfg, log, property, length, back) in [
        (
            "LiveCounter",
            "LiveCounterStaysLow",
            "live_stayslow",
            "StaysLow",
            4,
            Some("Back to state 1: <Reset>"),
        ),
        (
            "LiveCounter",
            "LiveCounterUnfair",
            "live_unfair",
            "ReachesN",
            4,
            None,
        ),
        (
            "LiveLoop",
            "LiveLoop",
            "live_loop",
            "BackHome",
            3,
            Some("Back to state 2: <Step>"),
        ),
        (
            "LiveReview",
            "LiveReviewAngleStutter",
            "live_anglestutter",
            "RepeatedAngle",
            2,
            None,
        ),
        ("LiveIdle", "LiveIdle", "live_idle", "ReachesTwo", 2, None),
        (
            "LiveStrong",
            "LiveWeak",
            "live_weak",
            "EventuallyHit",
            2,
            Some("Back to state 1"),
        ),
        (
            "LiveTerm",
            "LiveTermEachDone",
            "live_eachdone",
            "EachDone",
            4,
            None,
        ),
    ] {
        let want = tlc(log);
        assert_eq!(
            want.failure,
            format!("Error: Temporal property {property} was violated")
        );
        assert_eq!(want.states.len(), length, "{log}: {want:?}");
        assert!(
            want.back
                .as_deref()
                .unwrap_or("")
                .starts_with(back.unwrap_or("")),
            "{log}: {want:?}"
        );
        for flags in ENGINES.into_iter().chain([&files[..]]) {
            let got = ours(module, cfg, 13, flags);
            // which two of its three processes LiveTerm lets step is a free choice
            if module == "LiveTerm" {
                let headings = |b: &Behavior| -> Vec<String> {
                    b.states.iter().map(|(h, _)| h.clone()).collect()
                };
                assert_eq!(
                    (headings(&got), &got.back),
                    (headings(&want), &want.back),
                    "{cfg} {flags:?}"
                );
            } else {
                assert_eq!(got, want, "{cfg} {flags:?}");
            }
        }
    }
}
