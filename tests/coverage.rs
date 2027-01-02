//! What `--coverage` counts and `--dump-states` lists against TLC's `-coverage 1 -dump`, in
//! every engine: each candidate Init rejects, and each state TLC generates again outside its
//! search, stepping its liveness graph, rebuilding a counterexample and replaying an error
//!
//! `results/tlc/coverage/answers.jsonl` holds TLC's answers from `-workers 1`, each the same
//! under `-fp 0` and `-fp 9`. A counterexample counts as the lasso it shows, so a check where
//! TLC's choice of one differs between runs has no single answer and is left out

#[path = "support/harness.rs"]
mod harness;

use std::collections::BTreeMap;
use std::path::Path;

use harness::{counts, json, repo, run};
use serde_json::Value;

/// A plain list of states, each as its sorted `variable=value`s
fn states(text: &str) -> String {
    let mut states: Vec<Vec<String>> = Vec::new();
    for line in text.lines() {
        if line.starts_with("State ") {
            states.push(Vec::new());
        } else if !line.is_empty() {
            // a lone variable has no conjunction
            let variable = line.strip_prefix("/\\ ").unwrap_or(line);
            let variable = variable.split_whitespace().collect();
            states.last_mut().expect("a state's head").push(variable);
        }
    }
    let shown = states.into_iter().map(|mut state| {
        state.sort();
        state.join(";")
    });
    shown.collect::<Vec<_>>().join(" | ")
}

/// The edges of a DOT graph in the order it has them, each with its action and the variables of
/// its two states
fn edges(text: &str) -> String {
    let (mut names, mut edges) = (BTreeMap::new(), Vec::new());
    for line in text.lines() {
        let Some((ids, label)) = line.split_once(" [label=\"") else {
            continue;
        };
        let label = label.split_once('"').expect("a closed label").0;
        match ids.split_once(" -> ") {
            Some((from, to)) => edges.push((from, label, to)),
            None => {
                let label = label.replace("/\\\\ ", "");
                let parts = label.split("\\n").map(|v| v.split_whitespace().collect());
                let mut state: Vec<String> = parts.collect();
                state.sort();
                names.insert(ids, state.join(";"));
            }
        }
    }
    let shown =
        (edges.iter()).map(|(from, by, to)| format!("{} -{by}> {}", names[from], names[to]));
    shown.collect::<Vec<_>>().join(" | ")
}

fn rows(report: &Value) -> BTreeMap<String, String> {
    let rows = report["coverage"].as_array().expect("coverage rows").iter();
    rows.map(|row| {
        let count = |field: &str| row[field].as_u64().expect("a count");
        let counts = format!("{}:{}", count("distinct"), count("generated"));
        (row["action"].as_str().expect("a name").to_owned(), counts)
    })
    .collect()
}

/// The checks a forced JIT stops before an answer on, without `--coverage` too, with the reason
/// it gives: a successor that leaves a variable unassigned or has no fingerprint, and a
/// register read. The automatic choice answers them on the interpreter
const JIT_REFUSES: [(&str, &str); 9] = [
    ("loose", "unsupported"),
    ("looselive", "unsupported"),
    ("regInv", "unsupported"),
    ("regStep", "unsupported"),
    ("regView", "unsupported"),
    ("regNext", "unsupported"),
    ("endless", "unsupported"),
    ("mixed", "unsettled"),
    ("mixedLive", "unsettled"),
];

/// What `engine` gets wrong of TLC's answer `want`
fn differences(dir: &Path, want: &Value, engine: &[&str]) -> Option<String> {
    let text = |field: &str| want[field].as_str().expect("a text").to_owned();
    let lines = want["cfg"].as_array().expect("cfg lines").iter();
    let cfg: Vec<&str> = lines.map(|line| line.as_str().expect("a line")).collect();
    let (path, list) = (dir.join("check.cfg"), dir.join("states.dump"));
    std::fs::write(&path, cfg.join("\n")).expect("write the cfg");
    let _ = std::fs::remove_file(&list);
    let spec = text("spec");
    let mut args = vec!["check", &spec, path.to_str().unwrap(), "--json"];
    args.extend(["--coverage", "--dump-states", list.to_str().unwrap()]);
    args.extend(engine);
    let out = run(&args);
    let refused = JIT_REFUSES.iter().find(|(name, _)| *name == text("name"));
    if engine.contains(&"jit")
        && let Some((_, reason)) = refused
    {
        let report = json(&out);
        let stopped = report["result"] == "stopped" && report["error"]["reason"] == *reason;
        return (!stopped || out.status.code() != Some(1))
            .then(|| format!("an answer a forced JIT used to refuse: {report}"));
    }
    let exit = want["exit"].as_i64().map(|exit| exit as i32);
    if out.status.code() != exit {
        return Some(format!("exit {:?}, not {exit:?}: {out:?}", out.status));
    }
    let report = json(&out);
    let total = |field: &str| want[field].as_u64().expect("a total");
    let got = (
        counts(&report),
        rows(&report),
        states(&std::fs::read_to_string(&list).expect("the list of states")),
    );
    let drawn = want["graph"].as_str();
    let tlc: BTreeMap<String, String> =
        serde_json::from_value(want["coverage"].clone()).expect("TLC's rows");
    let want = (
        (total("distinct"), total("generated"), total("depth")),
        tlc,
        text("states"),
    );
    if got != want {
        return Some(format!("\n   TLC {want:?}\n  here {got:?}"));
    }
    let drawn = drawn?;
    let graph = dir.join("states.dot");
    let mut args = vec!["check", &spec, path.to_str().unwrap()];
    args.extend(["--dump-dot", graph.to_str().unwrap()]);
    args.extend(engine);
    let out = run(&args);
    if out.status.code() != exit {
        return Some(format!("exit {:?}, not {exit:?}: {out:?}", out.status));
    }
    let got = edges(&std::fs::read_to_string(&graph).expect("the graph"));
    (got != drawn).then(|| format!("\n   TLC draws {drawn}\n  here {got}"))
}

fn agree(spec: &str) {
    let path = repo().join("results/tlc/coverage/answers.jsonl");
    let text = std::fs::read_to_string(path).expect("TLC's answers");
    let dir = tempfile::tempdir().expect("a directory");
    let engines: [&[&str]; 3] = [
        &["--cpu-backend", "interp"],
        &["--cpu-backend", "jit"],
        &["--cpu"],
    ];
    let (mut checked, mut wrong) = (0, Vec::new());
    for line in text.lines() {
        let want: Value = serde_json::from_str(line).expect("an answer");
        if !want["spec"].as_str().expect("a spec").ends_with(spec) {
            continue;
        }
        checked += 1;
        for engine in engines {
            if let Some(why) = differences(dir.path(), &want, engine) {
                wrong.push(format!("{} {engine:?}: {why}", want["name"]));
            }
        }
    }
    assert!(checked > 0, "no answer for {spec}");
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// The two counters with and without fairness, for every kind of temporal PROPERTY
#[test]
fn a_liveness_check_counts_what_tlc_generates_again() {
    agree("LiveCounter.tla");
}

/// Traces, errors, pruned successors and safety properties, with and without a tableau
#[test]
fn a_failure_counts_what_tlc_generates_again() {
    agree("CoverAgain.tla");
}

/// A VIEW, a constraint or an invariant that raises on a successor Next gave
#[test]
fn a_raising_check_counts_the_successor_it_raised_on() {
    agree("CoverRaise.tla");
}

/// An error after which TLC steps the state it stopped at again, to successors the search never
/// reached, and where its liveness step raised, whose replay meets no error
#[test]
fn an_error_replay_counts_lists_and_draws_its_steps() {
    agree("CoverReplay.tla");
}

/// A failure whose Init, Next or VIEW reads a register, or whose successor has no fingerprint,
/// keeps its answer where its recovery is counted
#[test]
fn a_count_keeps_the_answer_of_what_it_walks_again() {
    agree("CoverRecount.tla");
}

/// TLC builds the successor a VIEW raised on again after the path, to print it, so its action
/// prints once more, and once in the error's replay (TLC 2026.11.28, `-workers 1`)
#[test]
fn a_rebuilt_successor_prints_again() {
    let path = [r#"<<"A", 0>>"#, r#"<<"A", 1>>"#, r#"<<"A", 2>>"#];
    let prints = [&path[..], &path[..], &path[2..]].concat();
    for coverage in [&[][..], &["--coverage"]] {
        for engine in [&["--cpu-backend", "interp"][..], &["--cpu"]] {
            let spec = "tests/specs/CoverPrints.tla";
            let args = [&["check", spec, "--json"], engine, coverage].concat();
            let out = run(&args);
            let report = json(&out);
            assert_eq!(out.status.code(), Some(255), "{args:?}: {report}");
            assert_eq!(report["prints"], serde_json::json!(prints), "{args:?}");
            assert_eq!(counts(&report), (3, 4, 3), "{args:?}");
            if !coverage.is_empty() {
                let tlc = [("Init", "2:2"), ("A", "2:7"), ("B", "0:0")];
                let tlc = tlc.map(|(name, row)| (name.to_owned(), row.to_owned()));
                assert_eq!(rows(&report), BTreeMap::from(tlc), "{args:?}");
            }
        }
    }
}

/// TLC steps its graph over the states a SYMMETRY or a VIEW keeps
#[test]
fn merged_states_count_as_tlc_steps_them() {
    agree("CoverKeyed.tla");
}

/// Init counts each state it gives, repeats, pruned and merged ones too, and then those with
/// the candidates a later conjunct rejects
#[test]
fn init_counts_what_it_rejects() {
    agree("CoverInit.tla");
}
