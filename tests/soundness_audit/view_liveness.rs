//! Liveness under a VIEW on the graph of views: TLC evaluates a PROPERTY's state predicates
//! only on the states it explores and tests its tableaux on each successor Next generates, and
//! a tableau node first reached at a view TLC has explored it expands from the successor that
//! reached it. Merged states must agree on temporal predicates. An error checking an alias
//! stops the run without a verdict rather than raising a specification error. Under
//! a VIEW it selects the first fair accepting component Tarjan's search completes, matching
//! TLC's component order when one minimal component dominates the rest. The selected
//! stem and cycle must admit concrete replay. A different fair
//! component is not evidence against the selected counterexample. The JIT
//! and the rustc runner share the check, and tier 0 checks the same graph of views on its own,
//! so each case holds on the interpreter, both compiled backends and a cold default check

use std::path::{Path, PathBuf};

use serde_json::Value;

use crate::harness::{AUTO_COLD, ProbeOutrun, counts, json, probe_answered, repo, run};
use crate::support::{arg, write_spec};

/// Every CPU backend that checks liveness under a VIEW, tier 0 alone and through a cold default
/// check among them
const BACKENDS: crate::harness::BackendList = crate::harness::BackendList {
    all: &["interp", "jit", "rustc", AUTO_COLD],
    fast: &["interp", "jit", AUTO_COLD],
};

/// The exit code and report of checking specs/regress/`spec` with `cfg` on `backend`, with
/// `extra` arguments
fn check(spec: &str, cfg: &str, backend: &str, extra: &[&str]) -> (Option<i32>, Value) {
    let tla = repo().join(format!("specs/regress/{spec}.tla"));
    let conf = repo().join(format!("specs/regress/{cfg}.cfg"));
    let mut args = vec![
        "check",
        arg(&tla),
        arg(&conf),
        "--cpu",
        "--threads",
        "1",
        "--cpu-backend",
        backend,
        "--json",
    ];
    args.extend_from_slice(extra);
    let out = run(&args);
    (out.status.code(), json(&out))
}

/// Asserts which engine answered a check tier 0 can answer: the interpreter on `interp`, and
/// on a cold default check in the exact mode tier 0's probe, or `outrun` where the compiled
/// model was ready first
fn assert_tier0(backend: &str, mode: &[&str], v: &Value, outrun: ProbeOutrun, at: &str) {
    if backend == "interp" {
        assert_eq!(v["cpu_backend"], "interp", "{at}: {v}");
        assert_eq!(v["tier0"]["outcome"], "checked", "{at}: {v}");
    } else if backend == AUTO_COLD && mode.is_empty() {
        probe_answered(v, outrun, at);
    }
}

/// Each check's modes on `backend`: exact, a spilled liveness graph, and the labeled search
/// `--coverage --dump-dot` runs, which the interpreter refuses outright, so `interp` runs the
/// exact mode alone
fn modes(dir: &std::path::Path, backend: &str) -> Vec<Vec<String>> {
    let s = |xs: &[&str]| xs.iter().map(|x| x.to_string()).collect::<Vec<_>>();
    let spill = dir
        .join("spill")
        .to_str()
        .expect("a UTF-8 path")
        .to_string();
    let dot = dir
        .join("graph.dot")
        .to_str()
        .expect("a UTF-8 path")
        .to_string();
    match backend {
        "interp" => vec![s(&[])],
        _ => vec![
            s(&[]),
            s(&["--spill", &spill, "--spill-ram", "256"]),
            s(&["--coverage", "--dump-dot", &dot]),
        ],
    }
}

/// [`modes`] on `backend`, then each flag of `extra` alone
fn modes_with(dir: &std::path::Path, backend: &str, extra: &[&str]) -> Vec<Vec<String>> {
    let mut all = modes(dir, backend);
    all.extend(extra.iter().map(|x| vec![x.to_string()]));
    all
}

/// TLC: 2 states generated, 1 distinct, depth 1, for both properties and RecurringSafe
/// alone (results/tlc/regress/view_mixed_atoms-w1.log)
#[test]
fn a_successor_its_view_stands_for_raises_no_other_atoms_error() {
    let dir = tempfile::tempdir().expect("a temp dir");
    for cfg in ["ViewMixedAtoms", "ViewMixedAtomsRecurring"] {
        for backend in BACKENDS {
            for mode in modes(dir.path(), backend) {
                let mode: Vec<&str> = mode.iter().map(String::as_str).collect();
                let (code, v) = check("ViewMixedAtoms", cfg, backend, &mode);
                let at = format!("{cfg} {backend} {mode:?}");
                assert_eq!(code, Some(1), "{at}: {v}");
                assert_eq!(v["result"], "stopped", "{at}: {v}");
                assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
                for field in ["stats", "violation", "lasso_trace", "trace"] {
                    assert!(v[field].is_null(), "{at}: {v}");
                }
            }
        }
    }
}

/// TLC: Response holds, 2 states generated, 1 distinct, depth 1
/// (results/tlc/regress/view_late_pair-w1.log); the check reports no violation, and refuses
/// the node it cannot expand as TLC does
#[test]
fn a_tableau_node_reached_late_at_another_state_of_its_view_is_refused() {
    let dir = tempfile::tempdir().expect("a temp dir");
    for backend in BACKENDS {
        for mode in modes(dir.path(), backend) {
            let mode: Vec<&str> = mode.iter().map(String::as_str).collect();
            let (code, v) = check("ViewLatePair", "ViewLatePair", backend, &mode);
            let at = format!("{backend} {mode:?}");
            assert_eq!(code, Some(1), "{at}: {v}");
            assert_eq!(v["result"], "stopped", "{at}: {v}");
            assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
            let message = v["error"]["message"].as_str().unwrap_or_default();
            assert!(message.contains("VIEW"), "{at}: {v}");
            for field in [
                "stats",
                "compiled_bfs",
                "stopped_bfs",
                "violation",
                "trace",
                "lasso_trace",
            ] {
                assert!(v[field].is_null(), "{at}: {v}");
            }
        }
    }
}

/// On ViewEdgeOrder / ViewEdgeOrderFirst (and ViewEdge), TLC with 1 worker flips its verdict
/// between `-fp 0` and `-fp 34` because two edges from one state reach the same (view,
/// tableau) node with different action atoms, so whichever edge TLC's fingerprint order keeps
/// decides fairness. Refused across exact, spilled, and labeled searches on every CPU backend
#[test]
fn same_view_edges_with_differing_action_atoms_are_refused() {
    let dir = tempfile::tempdir().expect("a temp dir");
    for (spec, cfg, prop) in [
        ("ViewEdgeOrder", "ViewEdgeOrder", "Live"),
        ("ViewEdgeOrder", "ViewEdgeOrderFirst", "Live"),
        ("ViewEdge", "ViewEdge", "ReachesTwo"),
    ] {
        for backend in BACKENDS {
            for mode in modes(dir.path(), backend) {
                let mode: Vec<&str> = mode.iter().map(String::as_str).collect();
                let (code, v) = check(spec, cfg, backend, &mode);
                let at = format!("{cfg} {backend} {mode:?}");
                assert_eq!(code, Some(1), "{at}: {v}");
                assert_ne!(v["result"], "violation", "{at}: {v}");
                let message = v["error"]["message"].as_str().unwrap_or_default();
                assert!(message.contains("VIEW"), "{at}: {v}");
                assert!(message.contains("different action atoms"), "{at}: {v}");
                assert!(message.contains(prop), "{at}: {v}");
            }
        }
    }
}

/// Under VIEW, TLC replays a lasso concretely from each printed state to the first successor
/// in the next node's view and stops with exit 1 ("Failed to recover the next state from its
/// fingerprint") when that concrete state cannot continue. ViewReplayTrap fails replay under
/// every `-fp` seed (results/tlc/regress/view_replay_trap-w1.log), and ViewLasso flips between
/// exit 13 and exit 1 across `-fp` seeds. Neither may substitute an alternate stem or report
/// exit 13 without a matching replay; both are refused across exact, `--no-trace`, spilled,
/// and labeled runs on every CPU backend
#[test]
fn a_view_lasso_with_unreplayable_step_is_refused() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let all_modes = |backend| modes_with(dir.path(), backend, &["--no-trace"]);
    for spec in ["ViewReplayTrap", "ViewLasso"] {
        for backend in BACKENDS {
            for mode in &all_modes(backend) {
                let mode: Vec<&str> = mode.iter().map(String::as_str).collect();
                let (code, v) = check(spec, spec, backend, &mode);
                let at = format!("{spec} {backend} {mode:?}");
                assert_eq!(code, Some(1), "{at}: {v}");
                assert_ne!(v["result"], "violation", "{at}: {v}");
                let message = v["error"]["message"].as_str().unwrap_or_default();
                assert!(message.contains("VIEW"), "{at}: {v}");
                assert!(message.contains("replay"), "{at}: {v}");
            }
        }
    }
}

/// Under VIEW, TLC replays a stem it finds by a breadth-first search whose successor order
/// follows its fingerprints. On ViewStemReplay, `x = 3` and `x = 4` share a view and both
/// `x = 1` and `x = 2` step into it: under `-fp 0` TLC replays `0 -> 1 -> 3 -> 5` and reports
/// P violated (results/tlc/regress/view_stem_replay-w1.log), while under `-fp 6` and `-fp 8`
/// it takes `0 -> 2 -> 4`, where `x = 4` has no step to `x = 5`, and stops with "Failed to
/// recover the next state from its fingerprint" (view_stem_replay_fp6-w1.log,
/// view_stem_replay_fp8-w1.log). Only the selected stem needs to replay.
#[test]
fn a_view_stem_with_an_unreplayable_alternate_is_refused() {
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for mode in [&[][..], &["--no-trace"]] {
            let (code, v) = check("ViewStemReplay", "ViewStemReplay", backend, mode);
            assert_eq!(code, Some(13), "{v}");
            assert_eq!(counts(&v), (5, 7, 4), "{v}");
            assert_eq!(v["violation"]["property"], "P", "{v}");
            if mode.is_empty() {
                let trace = &v["lasso_trace"];
                let stem: Vec<_> = trace["stem"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|s| s["vars"]["x"].as_u64().unwrap())
                    .collect();
                assert_eq!(stem, [0, 1, 3]);
                assert_eq!(trace["cycle"][0]["vars"]["x"], 5);
                assert_eq!(
                    trace["back_to"],
                    serde_json::json!({"state":4,"action":"Stuttering"})
                );
            }
        }
    }
}

/// Under VIEW, TLC checks strongly connected components in Tarjan completion (sink-first)
/// order: on ViewSinkScc both `{1}` (sink) and `{0, 5, 3}` (upstream) are fair accepting
/// components, and TLC always prints `0 -> 1` stuttering (10 states generated, 4 distinct,
/// depth 3 under `-fp 0` and `-fp 34`, results/tlc/regress/view_sink_scc-w1.log)
#[test]
fn view_liveness_selects_tlcs_sink_component() {
    let dir = tempfile::tempdir().expect("a temp dir");
    for backend in BACKENDS {
        for mode in modes(dir.path(), backend) {
            let mode: Vec<&str> = mode.iter().map(String::as_str).collect();
            let (code, v) = check("ViewSinkScc", "ViewSinkScc", backend, &mode);
            let at = format!("{backend} {mode:?}");
            assert_eq!(code, Some(13), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "P", "{at}: {v}");
            assert_eq!(counts(&v), (4, 10, 3), "{at}: {v}");
            assert_tier0(backend, &mode, &v, ProbeOutrun::Compiled, &at);
            let lasso = &v["lasso_trace"];
            let states: Vec<(Value, Value)> = ["stem", "cycle"]
                .iter()
                .flat_map(|k| {
                    lasso[k]
                        .as_array()
                        .unwrap_or_else(|| panic!("a lasso trace: {at}: {v}"))
                        .clone()
                })
                .map(|s| (s["action"].clone(), s["vars"]["x"].clone()))
                .collect();
            assert_eq!(
                states,
                [
                    (Value::from("Initial predicate"), Value::from(0)),
                    (Value::from("Edge0to1"), Value::from(1)),
                ],
                "{at}: {v}"
            );
            assert_eq!(lasso["stem"].as_array().map(Vec::len), Some(1), "{at}: {v}");
            assert_eq!(lasso["back_to"]["action"], "Stuttering", "{at}: {v}");
        }
    }
}

/// Each model has two accepting components. The concrete sink is a valid witness
/// even if replay in the other component would fail or pick another sink
#[test]
fn a_sibling_component_with_a_replay_trap_is_refused() {
    for (spec, expected) in [
        ("ViewBranch", (3, 5, 2)),
        ("ViewSiblingsReverse", (3, 5, 2)),
        ("ViewSiblingReplay8", (5, 9, 2)),
    ] {
        for backend in BACKENDS {
            for mode in [&[][..], &["--tlc-ints"], &["--no-trace"]] {
                let (code, v) = check(spec, spec, backend, mode);
                assert_eq!(code, Some(13), "{spec}: {v}");
                assert_eq!(counts(&v), expected, "{spec}: {v}");
                assert_eq!(v["violation"]["property"], "P", "{spec}: {v}");
                if !mode.contains(&"--no-trace") {
                    let trace = &v["lasso_trace"];
                    assert_eq!(trace["stem"][0]["vars"]["x"], 0);
                    assert_eq!(trace["cycle"].as_array().unwrap().len(), 1);
                    let sink = trace["cycle"][0]["vars"]["x"].as_u64().unwrap();
                    assert!(
                        sink == 1 || (spec != "ViewSiblingReplay8" && sink == 2),
                        "{v}"
                    );
                    assert_eq!(
                        trace["back_to"],
                        serde_json::json!({"state":2,"action":"Stuttering"})
                    );
                }
            }
        }
    }
}

/// ViewBranch and ViewSiblingsReverse each have two incomparable sibling sinks (`x = 1` and
/// `x = 2`) with no replay trap, where TLC flips its counterexample between `0 -> 2` and
/// `0 -> 1` across `-fp` seeds (results/tlc/regress/view_branch-w1.log, view_branch_fp3-w1.log,
/// view_siblings_reverse-w1.log, view_siblings_reverse_fp34-w1.log): which one TLC prints is an
/// arbitrary choice between valid counterexamples, so either sink answers, with TLC's counts
/// (3 distinct, 5 generated, depth 2). A backend or storage mode that does not
/// check the property refuses with no answer
#[test]
fn incomparable_sibling_sinks_report_either_counterexample() {
    let dir = tempfile::tempdir().expect("a temp dir");
    for spec in ["ViewBranch", "ViewSiblingsReverse"] {
        for backend in BACKENDS {
            for mode in modes(dir.path(), backend) {
                let mode: Vec<&str> = mode.iter().map(String::as_str).collect();
                let at = format!("{spec} {backend} {mode:?}");
                let (code, v) = check(spec, spec, backend, &mode);
                // tier 0 answers on interp and a cold default check in the exact mode
                let answers = backend == "interp" || (backend == AUTO_COLD && mode.is_empty());
                if !answers && code == Some(1) {
                    assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
                    assert!(v["stats"].is_null(), "{at}: {v}");
                    continue;
                }
                assert_eq!(code, Some(13), "{at}: {v}");
                assert_eq!(v["violation"]["property"], "P", "{at}: {v}");
                assert_eq!(counts(&v), (3, 5, 2), "{at}: {v}");
                let xs = |part: &str| -> Vec<Value> {
                    v["lasso_trace"][part]
                        .as_array()
                        .unwrap_or_else(|| panic!("a {part}: {at}: {v}"))
                        .iter()
                        .map(|s| s["vars"]["x"].clone())
                        .collect()
                };
                assert_eq!(xs("stem"), [Value::from(0)], "{at}: {v}");
                let cycle = xs("cycle");
                assert!(
                    cycle == [Value::from(1)] || cycle == [Value::from(2)],
                    "{at}: {v}"
                );
            }
        }
    }
}

/// Under VIEW, a cycle inside an accepting component can follow two or more consecutive
/// aliased steps before failing concrete replay on a later step or closing step.
/// DeepCycleReplay (2 aliased steps: `0 -> 2 -> 5 -> 6`, where `x = 6` cannot step back to
/// view 0) and Deep3CycleReplay (3 aliased steps: `0 -> 2 -> 6 -> 7 -> 8`, where `x = 8`
/// cannot step back to view 0) both exit 13 under TLC `-fp 0` and exit 1 under `-fp 3,4,6,8`.
/// The selected short cycle closes concretely. A different, unreplayable cycle does not invalidate it.
/// Conversely, OneViewComponent has a single replayable component under identity VIEW `V == x`
/// and matches TLC's exit 13, counts `(3, 5, 2)`, and `-fp 0` cycle `0 -> 1 -> 0`
#[test]
fn deep_aliased_views_replay_the_selected_concrete_cycle() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let all_modes = |backend| modes_with(dir.path(), backend, &["--no-trace"]);
    for (spec, want) in [
        ("DeepCycleReplay", (5, 8, 3)),
        ("Deep3CycleReplay", (6, 9, 4)),
    ] {
        for backend in BACKENDS {
            for mode in &all_modes(backend) {
                let mode: Vec<&str> = mode.iter().map(String::as_str).collect();
                let at = format!("{spec} {backend} {mode:?}");
                let (code, v) = check(spec, spec, backend, &mode);
                assert_eq!(code, Some(13), "{at}: {v}");
                assert_eq!(counts(&v), want, "{at}: {v}");
                assert_eq!(v["violation"]["property"], "P", "{at}: {v}");
                let lasso = &v["lasso_trace"];
                if mode.contains(&"--no-trace") {
                    assert!(lasso.is_null(), "{at}: {v}");
                } else {
                    assert_eq!(lasso["stem"], serde_json::json!([]), "{at}: {v}");
                    let cycle: Vec<_> = lasso["cycle"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .map(|s| {
                            (
                                s["vars"]["x"].as_u64().unwrap(),
                                s["action"].as_str().unwrap(),
                            )
                        })
                        .collect();
                    assert_eq!(
                        cycle,
                        [(0, "Initial predicate"), (1, "FairStep")],
                        "{at}: {v}"
                    );
                    assert_eq!(
                        lasso["back_to"],
                        serde_json::json!({"state":1,"action":"FinishShort"}),
                        "{at}: {v}"
                    );
                }
            }
        }
    }
    for backend in BACKENDS {
        for mode in modes(dir.path(), backend) {
            let mode: Vec<&str> = mode.iter().map(String::as_str).collect();
            let at = format!("OneViewComponent {backend} {mode:?}");
            let (code, v) = check("OneViewComponent", "OneViewComponent", backend, &mode);
            assert_eq!(code, Some(13), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "P", "{at}: {v}");
            assert_eq!(counts(&v), (3, 5, 2), "{at}: {v}");
            assert_tier0(backend, &mode, &v, ProbeOutrun::Compiled, &at);
            let lasso = &v["lasso_trace"];
            let xs: Vec<Value> = lasso["cycle"]
                .as_array()
                .unwrap_or_else(|| panic!("a cycle: {at}: {v}"))
                .iter()
                .map(|s| s["vars"]["x"].clone())
                .collect();
            assert_eq!(xs, [Value::from(0), Value::from(1)], "{at}: {v}");
            assert_eq!(lasso["back_to"]["action"], "Return", "{at}: {v}");
        }
    }
}

/// The report of checking `tla` with `cfg` on `backend`, with tier 0 given time to finish
fn check_untimed(tla: &Path, cfg: &Path, backend: &str, extra: &[&str]) -> (Option<i32>, Value) {
    // the unoptimized test binary takes longer than tier 0's default time limit to search
    let out = crate::harness::warpspec(&[
        "check",
        arg(tla),
        arg(cfg),
        "--cpu",
        "--threads",
        "1",
        "--cpu-backend",
        backend,
        "--json",
    ])
    .args(extra)
    .env("WARPSPEC_TIER0_MAX_MS", "600000")
    .output()
    .expect("run warpspec");
    (out.status.code(), json(&out))
}

/// MCDistributedReplicatedLog's VIEW drops the logs' common prefix, so its counterexample to
/// InSync never returns to a state: every trip leaves the logs longer. TLC `-workers 1` exits
/// 13 with InSync violated, 271 states generated, 37 distinct, depth 4, under `-fp 0`, `1`,
/// `34` and `104`, whose lassos differ. Nothing in the model reads how long the prefix is, so
/// the trip repeats for ever and the violation is real. The witness is checked as such: each
/// step is one of Next's, no two logs are level all along the cycle, and the last step leads to
/// the state the cycle starts at, with the same entries put behind every log's prefix
#[test]
fn logs_that_grow_behind_a_view_violate_as_tlc_reports() {
    let dir = repo().join("corpus/examples/specifications/FiniteMonotonic");
    let tla = dir.join("MCDistributedReplicatedLog.tla");
    let cfg = dir.join("MCDistributedReplicatedLog.cfg");
    for (backend, extra) in [
        ("interp", &[][..]),
        (AUTO_COLD, &[]),
        ("interp", &["--no-trace"]),
    ] {
        let (code, v) = check_untimed(&tla, &cfg, backend, extra);
        let at = format!("MCDistributedReplicatedLog {backend} {extra:?}");
        assert_eq!(code, Some(13), "{at}: {v}");
        assert_eq!(v["violation"]["property"], "InSync", "{at}: {v}");
        assert_eq!(counts(&v), (37, 271, 4), "{at}: {v}");
        let lasso = &v["lasso_trace"];
        if extra.contains(&"--no-trace") {
            assert!(lasso.is_null(), "{at}: {v}");
            continue;
        }
        let states = |part: &str| -> Vec<[usize; 3]> {
            let logs = |s: &Value| {
                ["n1", "n2", "n3"].map(|n| {
                    let log = &s["vars"]["cLogs"][n];
                    log.as_array().expect("a log").len()
                })
            };
            let part = lasso[part].as_array().expect("states");
            part.iter().map(logs).collect()
        };
        let (stem, cycle) = (states("stem"), states("cycle"));
        assert_eq!(stem, [[0, 0, 0]], "{at}: {v}");
        assert_eq!(lasso["back_to"]["state"], 2, "{at}: {v}");
        // Extend lengthens a longest log to at most Lag past the shortest. Copy gives a
        // shorter log all of its lag to another, or all but one
        let steps = |s: [usize; 3], t: [usize; 3]| {
            let moved: Vec<usize> = (0..3).filter(|&i| s[i] != t[i]).collect();
            let &[i] = moved.as_slice() else {
                return false;
            };
            let extend = s[i] == *s.iter().max().unwrap() && t[i] > s[i];
            let copy = s.iter().any(|&j| j > s[i] && (j - 1..=j).contains(&t[i]));
            (extend && t[i] <= s.iter().min().unwrap() + 3) || copy
        };
        let walk: Vec<_> = stem.iter().chain(&cycle).copied().collect();
        for pair in walk.windows(2) {
            assert!(steps(pair[0], pair[1]), "{at}: {pair:?}: {v}");
        }
        let (first, last) = (cycle[0], cycle[cycle.len() - 1]);
        let closes = |by: usize| by > 0 && steps(last, first.map(|n| n + by));
        assert!((1..=3).any(closes), "{at}: {v}");
        let apart = [(0, 1), (0, 2), (1, 2)]
            .iter()
            .any(|&(i, j)| cycle.iter().all(|s| s[i] != s[j]));
        assert!(apart, "{at}: {v}");
    }
}

/// A follower copies a leader's log and the VIEW drops what both hold, so each trip, one
/// append and one copy, returns to the first view with longer logs. TLC `-workers 1` exits 13
/// on each of these models with 3 states generated, 2 distinct, depth 2, and prints the loop
/// from two empty logs to one entry and back.
///
/// Where nothing reads how long the logs are, the trip repeats for ever and TLC is right. It
/// is wrong where the leader stops at 200 entries: the follower catches up for good. TLC
/// itself passes that model without the VIEW, here with 5 entries: exit 0, 11 generated, 11
/// distinct, depth 11. It is wrong too where the property asks for more than 200 entries. A
/// CONSTRAINT on the length proves nothing either. `CountedLogs` counts the entries beside the
/// logs, and its property compares the count with a length, which grows alike
#[test]
fn a_growing_log_repeats_only_where_nothing_reads_its_length() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let level = "<>[](logs[1] = logs[2])";
    let spec = |name: &str, guard: &str, n: &str, settles: &str, cfg: &str| {
        let module = format!(
            r"---- MODULE {name} ----
EXTENDS Integers, Sequences
VARIABLES logs, n
vars == <<logs, n>>
Init == logs = [i \in {{1, 2}} |-> <<>>] /\ n = 0
Extend == /\ logs[1] = logs[2]
          /\ {guard}
          /\ logs' = [logs EXCEPT ![1] = Append(@, TRUE)]
          /\ n' = {n}
Follow == /\ Len(logs[2]) < Len(logs[1])
          /\ logs' = [logs EXCEPT ![2] = @ \o SubSeq(logs[1], Len(@) + 1, Len(logs[1]))]
          /\ UNCHANGED n
Next == Extend \/ Follow
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Ahead == [i \in {{1, 2}} |-> SubSeq(logs[i], Len(logs[2]) + 1, Len(logs[i]))]
Short == Len(logs[1]) < 200
Settles == {settles}
====
"
        );
        let cfg = format!("SPECIFICATION Spec\nPROPERTY Settles\nCHECK_DEADLOCK FALSE\n{cfg}");
        write_spec(dir.path(), name, &module, &cfg)
    };
    let view = "VIEW Ahead\n";
    let growing = spec("GrowingLogs", "TRUE", "n", level, view);
    let even = "<>[](logs[1] = logs[2] /\\ n = Len(logs[2]))";
    let counted = spec("CountedLogs", "TRUE", "(n + 1)", even, view);
    let spill = dir.path().join("spill");
    let spill = ["--spill", arg(&spill)];
    let runs = [
        ("interp", &[][..]),
        ("interp", &["--no-trace"]),
        ("jit", &[]),
        ("jit", &["--no-trace"]),
        ("jit", &spill),
        (AUTO_COLD, &[]),
    ];
    let asks = [(&growing, "0"), (&counted, "1")];
    for (((tla, cfg), second), (backend, extra)) in
        asks.into_iter().flat_map(|ask| runs.map(|run| (ask, run)))
    {
        let at = format!("{} {backend} {extra:?}", tla.display());
        let (code, v) = check_untimed(tla, cfg, backend, extra);
        assert_eq!(code, Some(13), "{at}: {v}");
        assert_eq!(v["violation"]["property"], "Settles", "{at}: {v}");
        assert_eq!(counts(&v), (2, 3, 2), "{at}: {v}");
        let lasso = &v["lasso_trace"];
        if extra.contains(&"--no-trace") {
            assert!(lasso.is_null(), "{at}: {v}");
            continue;
        }
        assert_eq!(lasso["stem"], serde_json::json!([]), "{at}: {v}");
        let cycle: Vec<_> = lasso["cycle"]
            .as_array()
            .expect("a cycle")
            .iter()
            .map(|s| ["logs", "n"].map(|var| s["tla"][var].as_str().expect("a value")))
            .collect();
        let states = [["<<<<>>, <<>>>>", "0"], ["<<<<TRUE>>, <<>>>>", second]];
        assert_eq!(cycle, states, "{at}: {v}");
        let back = serde_json::json!({"state": 1, "action": "Follow"});
        assert_eq!(lasso["back_to"], back, "{at}: {v}");
    }

    let few = spec("FewLogs", "Len(logs[1]) < 5", "n", level, "");
    let capped = spec("CappedLogs", "Len(logs[1]) < 200", "n", level, view);
    let long = "<>[](Len(logs[1]) > 200)";
    let asked = spec("AskedLogs", "TRUE", "n", long, view);
    let pruned = format!("{view}CONSTRAINT Short\n");
    let pruned = spec("PrunedLogs", "TRUE", "n", level, &pruned);
    for backend in ["interp", "jit", AUTO_COLD] {
        let (code, v) = check_untimed(&few.0, &few.1, backend, &[]);
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert_eq!(counts(&v), (11, 11, 11), "{backend}: {v}");
        for (tla, cfg) in [&capped, &pruned, &asked] {
            let (code, v) = check_untimed(tla, cfg, backend, &[]);
            let at = format!("{} {backend}", tla.display());
            assert_eq!(code, Some(1), "{at}: {v}");
            assert_eq!(v["result"], "stopped", "{at}: {v}");
            assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
            for field in ["stats", "violation", "trace", "lasso_trace"] {
                assert!(v[field].is_null(), "{at}: {v}");
            }
        }
    }
}

/// A follower reads the next entry by its position, `a[Len(b) + 1]`. TLC `-workers 1` exits 13
/// on each of these models with 3 states generated, 2 distinct, depth 2, and prints the loop
/// from two empty logs to one entry and back. Past the prefix both logs hold, every trip reads
/// the same entry, in a guard and in the property, so the trip repeats for ever and TLC is
/// right.
///
/// It is wrong on `ReadBehind`, which reads at a count that starts behind the log's end: trip
/// 90 meets another entry and `x` stays 0. With that entry fifth of six and no VIEW TLC itself
/// passes: exit 0, 9 states generated, 9 distinct, depth 9. A position that may lie in the
/// prefix has no answer
#[test]
fn an_entry_past_the_shared_prefix_is_the_same_on_every_trip() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let spec = |name: &str, init: &str, read: &str, follow: &str, settles: &str, cfg: &str| {
        let module = format!(
            r"---- MODULE {name} ----
EXTENDS Integers, Sequences
VARIABLES x, a, b
vars == <<x, a, b>>
Init == x = 0 /\ {init}
Lead == x = 0 /\ {read} /\ x' = 1 /\ a' = Append(a, 7) /\ UNCHANGED b
Follow == x = 1 /\ x' = 0 /\ b' = {follow} /\ UNCHANGED a
Next == Lead \/ Follow
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
V == x
Settles == <>[](x = 0{settles})
====
"
        );
        let cfg = format!("SPECIFICATION Spec\nPROPERTY Settles\nCHECK_DEADLOCK FALSE\n{cfg}");
        write_spec(dir.path(), name, &module, &cfg)
    };
    let view = "VIEW V\n";
    let empty = "a = <<>> /\\ b = <<>>";
    let next = "Append(b, a[Len(b) + 1])";
    let same = "(IF a[Len(b) + 1] = 7 THEN a ELSE b)";
    let asks = " /\\ (Len(b) < Len(a) => a[Len(b) + 1] = 7)";
    let spill = dir.path().join("spill");
    let spill = ["--spill", arg(&spill)];
    let runs = [
        ("interp", &[][..]),
        ("jit", &[]),
        ("jit", &spill),
        (AUTO_COLD, &[]),
    ];
    for (name, follow, settles) in [
        ("ReadNext", next, ""),
        ("ReadTest", same, ""),
        ("ReadAsked", next, asks),
    ] {
        let (tla, cfg) = spec(name, empty, "TRUE", follow, settles, view);
        for (backend, extra) in runs {
            let (code, v) = check_untimed(&tla, &cfg, backend, extra);
            let at = format!("{name} {backend} {extra:?}");
            assert_eq!(code, Some(13), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "Settles", "{at}: {v}");
            assert_eq!(counts(&v), (2, 3, 2), "{at}: {v}");
            let lasso = &v["lasso_trace"];
            assert_eq!(lasso["stem"], serde_json::json!([]), "{at}: {v}");
            let held =
                |s: &Value| ["x", "a", "b"].map(|var| s["tla"][var].as_str().map(str::to_owned));
            let cycle = lasso["cycle"].as_array().expect("a cycle");
            let cycle: Vec<_> = cycle.iter().map(held).collect();
            let states = [["0", "<<>>", "<<>>"], ["1", "<<7>>", "<<>>"]];
            assert_eq!(
                cycle,
                states.map(|s| s.map(|x| Some(x.to_owned()))),
                "{at}: {v}"
            );
            let back = serde_json::json!({"state": 1, "action": "Follow"});
            assert_eq!(lasso["back_to"], back, "{at}: {v}");
        }
    }

    let behind = |entries: usize, at: usize| {
        format!("a = [i \\in 1..{entries} |-> IF i = {at} THEN 9 ELSE 7] /\\ b = 0")
    };
    let read = "a[b + 1] = 7";
    let few = spec("ReadFew", &behind(6, 5), read, "b + 1", "", "");
    let long = spec("ReadBehind", &behind(100, 90), read, "b + 1", "", view);
    for (backend, extra) in runs {
        let (code, v) = check_untimed(&few.0, &few.1, backend, extra);
        let at = format!("{backend} {extra:?}");
        assert_eq!(code, Some(0), "{at}: {v}");
        assert_eq!(counts(&v), (9, 9, 9), "{at}: {v}");
        let (code, v) = check_untimed(&long.0, &long.1, backend, extra);
        assert_eq!(code, Some(1), "{at}: {v}");
        assert_eq!(v["result"], "stopped", "{at}: {v}");
        assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
        for field in ["stats", "violation", "trace", "lasso_trace"] {
            assert!(v[field].is_null(), "{at}: {v}");
        }
    }
}

/// Hidden counts in a function or a record, and the last entry of a growing log. TLC `-workers 1`
/// exits 13 on each of these models with 2 distinct states, depth 2, and prints the loop from
/// `x = 0` to `x = 1` and back.
///
/// It is right where no guard can tell how far a count is: one process counts at a time, a second
/// function follows the first key by key, a function constructor moves each key by its own
/// amount, or a record counts in one field. The last entry of a log is the same on every trip
/// but the first, which starts without one, so the cycle shown is the second trip, as `n = 1` in
/// its first state shows.
///
/// It is wrong on the others. A guard caps a count or a length, compares the counts at two keys
/// that move by different amounts, or reads the count at a key another variable names, and some
/// later trip cannot be taken. With a cap at 5 trips and no VIEW TLC itself passes `FewKeys`:
/// exit 0, 51 states generated, 41 distinct, depth 11
#[test]
fn hidden_counts_at_a_key_repeat_only_where_nothing_reads_their_size() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let spec = |name: &str, init: &str, up: &str, down: &str, cfg: &str| {
        let module = format!(
            r"---- MODULE {name} ----
EXTENDS Integers, Sequences
VARIABLES x, n, c, d
vars == <<x, n, c, d>>
P == {{1, 2}}
Zero == [p \in P |-> 0]
Inc(f, p) == [f EXCEPT ![p] = f[p] + 1]
Init == x = 0 /\ n = 0 /\ {init}
Up == x = 0 /\ x' = 1 /\ n' = n + 1 /\ {up}
Down == x = 1 /\ x' = 0 /\ n' = n /\ {down}
Next == Up \/ Down
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
V == x
Settles == <>[](x = 0)
====
"
        );
        let cfg = format!("SPECIFICATION Spec\nPROPERTY Settles\nCHECK_DEADLOCK FALSE\n{cfg}");
        write_spec(dir.path(), name, &module, &cfg)
    };
    let view = "VIEW V\n";
    let spill = dir.path().join("spill");
    let spill = ["--spill", arg(&spill)];
    let runs = [
        ("interp", &[][..]),
        ("jit", &[]),
        ("jit", &spill),
        (AUTO_COLD, &[]),
    ];
    let zero = r"c = Zero /\ d = Zero";
    let logs = r"c = <<>> /\ d = <<>>";
    let record = r#"c = [sent |-> 0, kind |-> "a"] /\ d = 0"#;
    let stay = "UNCHANGED <<c, d>>";
    let at =
        |guard: &str| format!(r"\E p \in P : {guard} /\ c' = [c EXCEPT ![p] = @ + 1] /\ d' = d");
    let follow = r"\E p \in P : d[p] < c[p] /\ d' = [d EXCEPT ![p] = c[p]] /\ c' = c";
    let apart = r"c' = [p \in P |-> IF p = 1 THEN c[p] + 2 ELSE c[p] - 1] /\ d' = d";
    let sent = r"c' = [c EXCEPT !.sent = @ + 1] /\ d' = d";
    let kind = r#"c.kind = "a" /\ c.sent = n /\ UNCHANGED <<c, d>>"#;
    let put = r"c' = Append(c, 7) /\ d' = d";
    let next = r"Len(d) + 1 \in DOMAIN c /\ d' = Append(d, c[Len(d) + 1]) /\ c' = c";
    let last = r"(IF Len(c) = 0 THEN FALSE ELSE c[Len(c)] = 7) /\ d' = c /\ c' = c";
    for (name, init, up, down, generated, first) in [
        ("CountKey", zero, &*at("TRUE"), stay, 4, 0),
        (
            "CountCall",
            zero,
            r"(\E p \in P : c' = Inc(c, p)) /\ d' = d",
            stay,
            4,
            0,
        ),
        ("CountFollow", zero, &*at("c[p] = d[p]"), follow, 4, 0),
        ("CountEach", zero, apart, stay, 3, 0),
        ("CountField", record, sent, kind, 3, 0),
        ("ReadDomain", logs, put, next, 3, 0),
        ("ReadLast", logs, put, last, 3, 1),
        (
            "ReadEnd",
            logs,
            put,
            r"c[Len(c)] = 7 /\ UNCHANGED <<c, d>>",
            3,
            1,
        ),
    ] {
        let (tla, cfg) = spec(name, init, up, down, view);
        for (backend, extra) in runs {
            let (code, v) = check_untimed(&tla, &cfg, backend, extra);
            let at = format!("{name} {backend} {extra:?}");
            assert_eq!(code, Some(13), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "Settles", "{at}: {v}");
            assert_eq!(counts(&v), (2, generated, 2), "{at}: {v}");
            let lasso = &v["lasso_trace"];
            let held = |s: &Value| ["x", "n"].map(|var| s["vars"][var].as_i64());
            let cycle = lasso["cycle"].as_array().expect("a cycle");
            let cycle: Vec<_> = cycle.iter().map(held).collect();
            let trip = [[0, first], [1, first + 1]].map(|s| s.map(Some));
            assert_eq!(cycle, trip, "{at}: {v}");
            assert_eq!(lasso["back_to"]["action"], "Down", "{at}: {v}");
        }
    }

    let (tla, cfg) = spec("FewKeys", zero, &at("n < 5"), stay, "");
    for (backend, extra) in runs {
        let (code, v) = check_untimed(&tla, &cfg, backend, extra);
        assert_eq!(code, Some(0), "{backend} {extra:?}: {v}");
        assert_eq!(counts(&v), (41, 51, 11), "{backend} {extra:?}: {v}");
    }
    let crossed = r"c[1] < c[2] + 200 /\ c' = [c EXCEPT ![1] = @ + 1] /\ d' = d";
    let named = r"c[d] + 200 > c[3 - d] /\ c' = [c EXCEPT ![3 - d] = @ + 1] /\ d' = d";
    let length = r"Len(c) < 200 /\ UNCHANGED <<c, d>>";
    for (name, init, up, down) in [
        ("CappedKey", zero, &*at("c[p] < 200"), stay),
        ("CrossedKeys", zero, crossed, stay),
        ("NamedKey", r"c = Zero /\ d = 1", named, stay),
        ("CappedLast", logs, put, length),
    ] {
        let (tla, cfg) = spec(name, init, up, down, view);
        for (backend, extra) in runs {
            let (code, v) = check_untimed(&tla, &cfg, backend, extra);
            let at = format!("{name} {backend} {extra:?}");
            assert_eq!(code, Some(1), "{at}: {v}");
            assert_eq!(v["result"], "stopped", "{at}: {v}");
            assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
            for field in ["stats", "violation", "trace", "lasso_trace"] {
                assert!(v[field].is_null(), "{at}: {v}");
            }
        }
    }
}

/// Numbers that count behind a VIEW never return to a value. TLC `-workers 1` exits 13 on each of
/// these models with 3 states generated, 2 distinct, depth 2, and prints the loop from `x = 0`
/// to `x = 1` and back.
///
/// Where no guard and no property can tell how large they are, the trip repeats for ever and TLC
/// is right. Numbers that move alike keep how they compare, `n` with `m` or `2 * n` with an `m`
/// that moves twice as fast. Where one is compared with a fixed number, or with one that moves
/// by another step, a later trip can go another way, and the first 64 of these do not show it.
/// TLC is wrong on all of these: `x` stays 0 for good once a guard fails, and the property that
/// asks for more than 200 holds from the 201st trip. With the limits at 5 trips and no VIEW TLC
/// itself passes, here on the first: exit 0, 11 generated, 11 distinct, depth 11
#[test]
fn a_hidden_count_repeats_only_where_nothing_reads_its_size() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let spec = |name: &str, guard: &str, n: &str, m: &str, settles: &str, cfg: &str| {
        let module = format!(
            r"---- MODULE {name} ----
EXTENDS Integers
VARIABLES x, n, m
vars == <<x, n, m>>
Init == x = 0 /\ n = 0 /\ m = 0
Up == x = 0 /\ {guard} /\ x' = 1 /\ n' = {n} /\ m' = {m}
Down == x = 1 /\ x' = 0 /\ UNCHANGED <<n, m>>
Next == Up \/ Down
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
V == x
Settles == {settles}
====
"
        );
        let cfg = format!("SPECIFICATION Spec\nPROPERTY Settles\nCHECK_DEADLOCK FALSE\n{cfg}");
        write_spec(dir.path(), name, &module, &cfg)
    };
    let (view, rest) = ("VIEW V\n", "<>[](x = 0)");
    let (one, two) = ("n + 1", "m + 2");
    let spill = dir.path().join("spill");
    let spill = ["--spill", arg(&spill)];
    let runs = [
        ("interp", &[][..]),
        ("jit", &[]),
        ("jit", &spill),
        (AUTO_COLD, &[]),
    ];
    for (name, guard, n, m, settles, moved) in [
        ("Count", "TRUE", one, "m", rest, [1, 0]),
        ("CountBack", "TRUE", "n - 3", "m", rest, [-3, 0]),
        ("CountApart", "TRUE", one, two, rest, [1, 2]),
        (
            "CountAlike",
            "n - m < 200",
            one,
            "m + 1",
            "<>[](x = 0 /\\ n = m)",
            [1, 1],
        ),
        (
            "CountTwice",
            "m <= 2 * n",
            one,
            two,
            "<>[](x = 0 /\\ m - n - n = 0)",
            [1, 2],
        ),
        (
            "CountAgainst",
            "-n = m",
            one,
            "m - 1",
            "<>[](x = 0 /\\ n + m = 0)",
            [1, -1],
        ),
    ] {
        let (tla, cfg) = spec(name, guard, n, m, settles, view);
        for (backend, extra) in runs {
            let (code, v) = check_untimed(&tla, &cfg, backend, extra);
            let at = format!("{name} {backend} {extra:?}");
            assert_eq!(code, Some(13), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "Settles", "{at}: {v}");
            assert_eq!(counts(&v), (2, 3, 2), "{at}: {v}");
            let lasso = &v["lasso_trace"];
            assert_eq!(lasso["stem"], serde_json::json!([]), "{at}: {v}");
            let held = |s: &Value| ["x", "n", "m"].map(|var| s["vars"][var].as_i64());
            let cycle = lasso["cycle"].as_array().expect("a cycle");
            let cycle: Vec<_> = cycle.iter().map(held).collect();
            let [n, m] = moved;
            assert_eq!(
                cycle,
                [[0, 0, 0], [1, n, m]].map(|s| s.map(Some)),
                "{at}: {v}"
            );
            assert_eq!(lasso["back_to"]["state"], 1, "{at}: {v}");
            assert_eq!(lasso["back_to"]["action"], "Down", "{at}: {v}");
        }
    }

    let (tla, cfg) = spec("FewCounts", "n < 5", one, "m", rest, "");
    for backend in ["interp", "jit", AUTO_COLD] {
        let (code, v) = check_untimed(&tla, &cfg, backend, &[]);
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert_eq!(counts(&v), (11, 11, 11), "{backend}: {v}");
    }
    for (name, guard, m, settles) in [
        ("CappedCount", "n < 200", "m", rest),
        ("SkippedCount", "n # 200", "m", rest),
        ("CappedSum", "n - m < 200", "m - 1", rest),
        ("CrossedGuard", "m < n + 200", two, rest),
        ("AskedCount", "TRUE", "m", "<>[](n > 200)"),
        ("RoundCount", "TRUE", "m", "[]<>(n % 200 = 199)"),
        ("CrossedCounts", "TRUE", two, "<>[](m > n + 200)"),
    ] {
        let (tla, cfg) = spec(name, guard, one, m, settles, view);
        for (backend, extra) in runs {
            let (code, v) = check_untimed(&tla, &cfg, backend, extra);
            let at = format!("{name} {backend} {extra:?}");
            assert_eq!(code, Some(1), "{at}: {v}");
            assert_eq!(v["result"], "stopped", "{at}: {v}");
            assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
            for field in ["stats", "violation", "trace", "lasso_trace"] {
                assert!(v[field].is_null(), "{at}: {v}");
            }
        }
    }
}

/// TLC stops its search at a violated safety part of a temporal PROPERTY, `~<>P` beside
/// `<>[]Q` here, and follows the tableau from a successor to the state kept in its view. `y`
/// takes `x`'s value, so no behavior has `x = 2` and later `y = 1`: without the VIEW TLC
/// `-workers 1 -lncheck off` passes, 7 states generated, 5 distinct. Under `VIEW n` the step to
/// `x = 2` goes on from the kept `x = 1`, and TLC exits 12 with a trace through `x = 1` that
/// violates nothing, 5 generated, 3 distinct. The recovered behavior must violate the property.
/// The neighbor asks for `n = 2`, which every behavior reaches, and is TLC's violation
#[test]
fn a_path_of_views_that_violates_nothing_is_no_counterexample() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let spec = |name: &str, never: &str| {
        let module = format!(
            r"---- MODULE {name} ----
EXTENDS Naturals
VARIABLES x, y, n
vars == <<x, y, n>>
Init == x = 0 /\ y = 0 /\ n = 0
Next == \/ n = 0 /\ n' = 1 /\ \E v \in 1..2 : x' = v /\ y' = 0
        \/ n = 1 /\ n' = 2 /\ y' = x /\ x' = 0
        \/ n = 2 /\ UNCHANGED vars
Spec == Init /\ [][Next]_vars
V == n
Prop == (~<>({never})) /\ <>[](n = 2)
====
"
        );
        let cfg = "SPECIFICATION Spec\nVIEW V\nPROPERTY Prop\n";
        write_spec(dir.path(), name, &module, cfg)
    };
    let crossed = spec("CrossedPath", r"x = 2 /\ <>(y = 1)");
    let real = spec("RealPath", "n = 2");
    for backend in ["interp", "jit", AUTO_COLD] {
        let (code, v) = check_untimed(&crossed.0, &crossed.1, backend, &[]);
        assert_eq!(code, Some(1), "{backend}: {v}");
        assert_eq!(v["result"], "stopped", "{backend}: {v}");
        assert_eq!(v["error"]["reason"], "unsupported", "{backend}: {v}");
        for field in ["stats", "violation", "trace", "lasso_trace"] {
            assert!(v[field].is_null(), "{backend}: {v}");
        }
        // the compiled search refuses every such property under a VIEW
        if backend == "jit" {
            continue;
        }
        let (code, v) = check_untimed(&real.0, &real.1, backend, &[]);
        assert_eq!(code, Some(12), "{backend}: {v}");
        assert_eq!(v["violation"]["property"], "Prop", "{backend}: {v}");
        assert_eq!(counts(&v), (3, 5, 3), "{backend}: {v}");
        let shown: Vec<_> = xy_states_of(&v["trace"], backend);
        assert_eq!(shown, [(0, 0), (1, 0), (0, 1)], "{backend}: {v}");
    }
}

/// The `x` and `y` of a finite trace's states
fn xy_states_of(trace: &Value, at: &str) -> Vec<(u64, u64)> {
    let states = trace.as_array().unwrap_or_else(|| panic!("a trace: {at}"));
    let var = |s: &Value, name: &str| s["vars"][name].as_u64().expect("a number");
    states.iter().map(|s| (var(s, "x"), var(s, "y"))).collect()
}

/// Appends to length 200, so `<>[](Len(log) = 200)` holds: TLC `-workers 1` without the VIEW
/// exits 0 with 202 states generated, 201 distinct, depth 201. `VIEW Len(log) % 2` leaves two
/// views, and TLC then exits 13 with a false lasso, `<<>>`, `<<TRUE>>` and back, 3 generated,
/// 2 distinct, depth 2, though no step shortens the log. A walk that still grows after 64
/// trips is no cycle, so the check must refuse it.
///
/// A log that empties after length 127 returns to its first state on the 64th trip, so there
/// the property fails and tier 0's lasso holds all 128 states: TLC exits 13 without the VIEW
/// too, 129 generated, 128 distinct, depth 128. Every backend reports the walk it made, not the
/// two states kept for its views
#[test]
fn a_walk_that_outgrows_the_replay_is_no_lasso() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let module = |name: &str, last: u32, then: &str| {
        format!(
            r"---- MODULE {name} ----
EXTENDS Naturals, Sequences
VARIABLE log
Init == log = <<>>
Next == log' = IF Len(log) < {last} THEN Append(log, TRUE) ELSE {then}
Spec == Init /\ [][Next]_log /\ WF_log(Next)
V == Len(log) % 2
P == <>[](Len(log) = 200)
====
"
        )
    };
    let viewed = "SPECIFICATION Spec\nVIEW V\nPROPERTY P\n";
    let spec =
        |name: &str, last, then, cfg| write_spec(dir.path(), name, &module(name, last, then), cfg);
    let capped = spec("Capped", 200, "log", viewed);
    let plain = spec(
        "CappedPlain",
        200,
        "log",
        "SPECIFICATION Spec\nPROPERTY P\n",
    );
    let ring = spec("Ring", 127, "<<>>", viewed);
    let check = |(tla, cfg): &(PathBuf, PathBuf), backend: &str, extra: &[&str]| {
        let mut args = vec!["check", arg(tla), arg(cfg), "--cpu", "--threads", "1"];
        args.extend(["--cpu-backend", backend, "--json"]);
        args.extend_from_slice(extra);
        let out = run(&args);
        (out.status.code(), json(&out))
    };
    for backend in BACKENDS {
        let (code, v) = check(&plain, backend, &[]);
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert_eq!(v["result"], "ok", "{backend}: {v}");
        assert_eq!(counts(&v), (201, 202, 201), "{backend}: {v}");

        for mode in modes_with(dir.path(), backend, &["--no-trace"]) {
            let mode: Vec<&str> = mode.iter().map(String::as_str).collect();
            let at = format!("{backend} {mode:?}");
            let (code, v) = check(&capped, backend, &mode);
            assert_eq!(code, Some(1), "{at}: {v}");
            assert_eq!(v["result"], "stopped", "{at}: {v}");
            assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
            let message = v["error"]["message"].as_str().unwrap_or_default();
            assert!(message.contains("64 trips"), "{at}: {v}");
            for field in ["stats", "stopped_bfs", "violation", "trace", "lasso_trace"] {
                assert!(v[field].is_null(), "{at}: {v}");
            }
        }
    }
    let spill = dir.path().join("spill");
    for (backend, mode) in crate::harness::active_rows(
        [
            ("interp", &[][..]),
            ("interp", &["--no-trace"]),
            ("jit", &[]),
            ("jit", &["--no-trace"]),
            ("jit", &["--spill", arg(&spill)]),
            ("rustc", &[]),
            (AUTO_COLD, &[]),
        ],
        |(backend, _)| backend,
    ) {
        let at = format!("{backend} {mode:?}");
        let (code, v) = check(&ring, backend, mode);
        assert_eq!(code, Some(13), "{at}: {v}");
        assert_tier0(backend, mode, &v, ProbeOutrun::Fallback, &at);
        assert_eq!(v["violation"]["property"], "P", "{at}: {v}");
        assert_eq!(
            v["violation"]["lasso"],
            serde_json::json!({"stem": 0, "cycle": 128}),
            "{at}: {v}"
        );
        if mode.contains(&"--no-trace") {
            assert!(v["lasso_trace"].is_null(), "{at}: {v}");
            continue;
        }
        let lengths = v["lasso_trace"]["cycle"]
            .as_array()
            .unwrap_or_else(|| panic!("a cycle: {at}: {v}"))
            .iter()
            .map(|s| s["vars"]["log"].as_array().expect("a sequence").len());
        assert!(lengths.eq(0..128), "{at}: {v}");
        assert_eq!(v["lasso_trace"]["back_to"]["state"], 1, "{at}: {v}");
    }
}

/// The lasso's states as (action, x, y)
fn xy_states(v: &Value, at: &str) -> Vec<(Value, Value, Value)> {
    let lasso = &v["lasso_trace"];
    ["stem", "cycle"]
        .iter()
        .flat_map(|k| {
            lasso[k]
                .as_array()
                .unwrap_or_else(|| panic!("a lasso trace: {at}: {v}"))
                .clone()
        })
        .map(|s| {
            (
                s["action"].clone(),
                s["vars"]["x"].clone(),
                s["vars"]["y"].clone(),
            )
        })
        .collect()
}

/// TLC's replay of a lasso under a VIEW walks Init and Next with no CONSTRAINT or
/// ACTION_CONSTRAINT, so it starts from and steps to the first state in each view, pruned or
/// not. TLC `-workers 1`, under `-fp 0` and `-fp 34`, prints Live violated through the pruned
/// `<<1, 1>>`, 5 states generated, 2 distinct, depth 2 for ViewPrunedSucc
/// (results/tlc/regress/view_pruned_succ-w1.log, view_pruned_succ_act-w1.log), and from the
/// pruned initial `<<0, 0>>`, 4 generated, 2 distinct, depth 2 for ViewPrunedInit
/// (view_pruned_init-w1.log), whose ACTION_CONSTRAINT prunes nothing
/// (view_pruned_init_act-w1.log). The compiled pipeline's model generates the kept states
/// alone, and once its search pruned one it refuses the counterexample rather than print a
/// trace through the kept states, as it once did; tier 0 replays the pruned states as TLC does.
/// Where nothing was pruned each engine follows the walk through the states it reaches, not
/// the ones kept for their views, until the cycle returns to one
#[test]
fn a_view_lasso_replays_through_states_the_constraints_prune() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let i = |n: i64| Value::from(n);
    let s = |a: &str| Value::from(a);
    let cases = [
        ("ViewPrunedSucc", "ViewPrunedSucc", (2, 5, 2), true),
        ("ViewPrunedSucc", "ViewPrunedSuccAct", (2, 5, 2), true),
        ("ViewPrunedInit", "ViewPrunedInit", (2, 4, 2), true),
        ("ViewPrunedInit", "ViewPrunedInitAct", (2, 4, 2), false),
    ];
    for (spec, cfg, want, pruned) in cases {
        let mut expected = vec![(s("Initial predicate"), i(0), i(0)), (s("A"), i(1), i(1))];
        if spec == "ViewPrunedInit" {
            expected.extend([(s("C"), i(0), i(3)), (s("A"), i(1), i(4))]);
        }
        for backend in BACKENDS {
            for mode in modes(dir.path(), backend) {
                let mode: Vec<&str> = mode.iter().map(String::as_str).collect();
                let (code, v) = check(spec, cfg, backend, &mode);
                let at = format!("{cfg} {backend} {mode:?}");
                let compiled = matches!(backend, "jit" | "rustc");
                if compiled && pruned {
                    assert_eq!(code, Some(1), "{at}: {v}");
                    assert_eq!(v["result"], "stopped", "{at}: {v}");
                    assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
                    assert!(
                        v["violation"].is_null() && v["lasso_trace"].is_null(),
                        "{at}: {v}"
                    );
                    let message = v["error"]["message"].as_str().unwrap_or_default();
                    assert!(
                        message.contains("VIEW") && message.contains("CONSTRAINT"),
                        "{at}: {v}"
                    );
                    continue;
                }
                assert_eq!(code, Some(13), "{at}: {v}");
                assert_eq!(v["violation"]["property"], "Live", "{at}: {v}");
                assert_eq!(counts(&v), want, "{at}: {v}");
                assert_tier0(backend, &mode, &v, ProbeOutrun::Fallback, &at);
                assert_eq!(xy_states(&v, &at), expected, "{at}: {v}");
                assert_eq!(
                    v["lasso_trace"]["back_to"]["state"],
                    expected.len() - 1,
                    "{at}: {v}"
                );
                assert_eq!(v["lasso_trace"]["back_to"]["action"], "C", "{at}: {v}");
            }
        }
    }
}

/// ViewPrunedTrap's replay steps to the pruned `<<1, 1>>`, from which no successor is in the
/// initial view: TLC `-workers 1` prints Live violated, then fails to recover the next state
/// and exits 1 under `-fp 0` and `-fp 34` (results/tlc/regress/view_pruned_trap-w1.log,
/// view_pruned_trap_act-w1.log). ViewPrunedCycle's replay through `<<1, 1>>` replays back to
/// the initial view, but one that takes the step to the third view, which only the kept
/// `<<1, 2>>` has, fails (TLC exits 13 there, view_pruned_cycle-w1.log, with a cycle its
/// fingerprint order picks). Only the interpreter can replay the pruned step
#[test]
fn a_view_lasso_must_replay_every_selected_step_even_when_pruned() {
    let dir = tempfile::tempdir().expect("a temp dir");
    for (spec, cfg) in [
        ("ViewPrunedTrap", "ViewPrunedTrap"),
        ("ViewPrunedTrap", "ViewPrunedTrapAct"),
        ("ViewPrunedCycle", "ViewPrunedCycle"),
        ("ViewPrunedCycle", "ViewPrunedCycleAct"),
    ] {
        for backend in BACKENDS {
            for mode in modes_with(dir.path(), backend, &["--no-trace"]) {
                let mode: Vec<&str> = mode.iter().map(String::as_str).collect();
                let (code, v) = check(spec, cfg, backend, &mode);
                let at = format!("{cfg} {backend} {mode:?}");
                if spec == "ViewPrunedCycle" && !matches!(backend, "jit" | "rustc") {
                    assert_eq!(code, Some(13), "{at}: {v}");
                    assert_eq!(v["violation"]["property"], "Live", "{at}: {v}");
                    assert_eq!(counts(&v), (3, 6, 3), "{at}: {v}");
                    if mode.contains(&"--no-trace") {
                        assert!(v["lasso_trace"].is_null(), "{at}: {v}");
                    } else {
                        assert_eq!(
                            xy_states(&v, &at),
                            [
                                (Value::from("Initial predicate"), 0.into(), 0.into()),
                                ("A".into(), 1.into(), 1.into())
                            ],
                            "{at}: {v}"
                        );
                        assert_eq!(
                            v["lasso_trace"]["back_to"],
                            serde_json::json!({"state":1,"action":"C"}),
                            "{at}: {v}"
                        );
                    }
                    continue;
                }
                assert_eq!(code, Some(1), "{at}: {v}");
                assert_eq!(v["result"], "stopped", "{at}: {v}");
                assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
                let message = v["error"]["message"].as_str().unwrap_or_default();
                assert!(
                    message.contains("VIEW") && message.contains("replay"),
                    "{at}: {v}"
                );
            }
        }
    }
}

/// EWD998ChanID checks EWD998ChanSpec and EWD998Live under a VIEW that drops the message
/// ids, with a CONSTRAINT: TLC `-workers 1` exits 0 with 15 states generated, 14 distinct,
/// depth 14. The generator declines AntiFunction, so the cold default gives tier 0's answer
/// whether the probe ends before the decline or after it
#[test]
fn liveness_under_a_view_with_a_constraint_checks_on_tier_0() {
    let dir = repo().join("corpus/examples/specifications/ewd998");
    let tla = dir.join("EWD998ChanID.tla");
    let cfg = dir.join("EWD998ChanID.cfg");
    for backend in ["interp", AUTO_COLD] {
        let out = run(&[
            "check",
            arg(&tla),
            arg(&cfg),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        let at = format!("EWD998ChanID {backend}");
        assert_eq!(out.status.code(), Some(0), "{at}: {v}");
        assert_eq!(counts(&v), (14, 15, 14), "{at}: {v}");
        assert_eq!(v["cpu_backend"], "interp", "{at}: {v}");
        let compiled = match (backend, v["tier0"]["outcome"].as_str()) {
            ("interp", Some("checked")) => "routed",
            (AUTO_COLD, Some("checked")) => "not_attempted",
            (AUTO_COLD, Some("fallback")) => "declined",
            _ => panic!("{at}: {v}"),
        };
        assert_eq!(v["compile"]["outcome"], compiled, "{at}: {v}");
        assert!(
            v["violation"].is_null() && v["lasso_trace"].is_null(),
            "{at}: {v}"
        );
    }
}

/// `x` counts round 0, 1, 2 while `who` is any member of `P`, and the VIEW leaves out `noise`
const REDUCED: &str = r"---- MODULE Reduced ----
EXTENDS Naturals, TLC
CONSTANTS P
VARIABLES x, who, noise
vars == <<x, who, noise>>
Init == x = 0 /\ who \in P /\ noise = 0
Next == x' = (x + 1) % 3 /\ who' \in P /\ noise' \in 0..1
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Perms == Permutations(P)
Identity == {[p \in P |-> p]}
Fixed == CHOOSE p \in P : TRUE
Identities == Permutations({Fixed}) \cup Identity
View == <<x, who>>
Back == []<>(x = 0)
Stuck == <>[](x = 0)
====
";

/// What reduces the states of [`REDUCED`]: its cfg lines, and TLC's counts, or none where its
/// temporal answer is about cycles of orbits seen through the VIEW, which no backend gives
struct Reduced {
    name: &'static str,
    cfg: &'static str,
    counts: Option<(u64, u64, u64)>,
}

/// TLC (2026.11.28, `-workers 1 -fp 0`) passes Back and violates Stuck under all six. A SYMMETRY
/// that moves nothing leaves the graph of views as it is, so a check under it answers
const REDUCTIONS: [Reduced; 6] = [
    Reduced {
        name: "VIEW alone",
        cfg: "CONSTANTS P = {a, b} a = a b = b\nVIEW View",
        counts: Some((6, 26, 3)),
    },
    Reduced {
        name: "SYMMETRY alone",
        cfg: "CONSTANTS P = {a, b} a = a b = b\nSYMMETRY Perms",
        counts: Some((6, 26, 4)),
    },
    Reduced {
        name: "VIEW and SYMMETRY",
        cfg: "CONSTANTS P = {a, b} a = a b = b\nVIEW View\nSYMMETRY Perms",
        counts: None,
    },
    Reduced {
        name: "VIEW and a SYMMETRY that moves nothing",
        cfg: "CONSTANTS P = {a} a = a\nVIEW View\nSYMMETRY Perms",
        counts: Some((3, 7, 3)),
    },
    Reduced {
        name: "VIEW and the identity of two values",
        cfg: "CONSTANTS P = {a, b} a = a b = b\nVIEW View\nSYMMETRY Identity",
        counts: Some((6, 26, 3)),
    },
    Reduced {
        name: "VIEW and two identities",
        cfg: "CONSTANTS P = {a, b} a = a b = b\nVIEW View\nSYMMETRY Identities",
        counts: Some((6, 26, 3)),
    },
];

#[test]
fn only_a_symmetry_that_moves_something_stops_temporal_checks_under_a_view() {
    for reduced in REDUCTIONS {
        for (property, code) in [("Back", 0), ("Stuck", 13)] {
            let dir = tempfile::tempdir().expect("a temp dir");
            let cfg = format!(
                "SPECIFICATION Spec\n{}\nPROPERTY {property}\nCHECK_DEADLOCK FALSE\n",
                reduced.cfg
            );
            let (spec, conf) = write_spec(dir.path(), "Reduced", REDUCED, &cfg);
            for backend in BACKENDS {
                let args = ["check", arg(&spec), arg(&conf), "--cpu", "--json"];
                let out = run(&[&args[..], &["--cpu-backend", backend]].concat());
                let v = json(&out);
                let at = format!("{} {property} {backend}", reduced.name);
                let Some(want) = reduced.counts else {
                    assert_eq!(out.status.code(), Some(1), "{at}: {v}");
                    assert_eq!(v["result"], "stopped", "{at}: {v}");
                    assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
                    for field in ["stats", "violation", "lasso_trace", "trace"] {
                        assert!(v[field].is_null(), "{at}: {v}");
                    }
                    continue;
                };
                assert_eq!(out.status.code(), Some(code), "{at}: {v}");
                assert_eq!(counts(&v), want, "{at}: {v}");
                if code == 0 {
                    assert_eq!(v["result"], "ok", "{at}: {v}");
                    continue;
                }
                assert_eq!(v["violation"]["property"], "Stuck", "{at}: {v}");
                let lasso = &v["lasso_trace"];
                let walked: Vec<u64> = ["stem", "cycle"]
                    .iter()
                    .flat_map(|part| lasso[part].as_array().cloned().unwrap_or_default())
                    .map(|state| state["vars"]["x"].as_u64().expect("x"))
                    .collect();
                assert_eq!(walked, [0, 1, 2], "{at}: {v}");
                assert_eq!(lasso["back_to"]["state"], 1, "{at}: {v}");
            }
        }
    }
}
