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

use std::path::PathBuf;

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

/// MCDistributedReplicatedLog's VIEW drops the logs' common prefix, so each view stands for
/// states whose unbounded logs differ, and TLC replays its InSync counterexample through them:
/// TLC `-workers 1` exits 13 with InSync violated, 271 states generated, 37 distinct, depth 4,
/// under `-fp 0`, `1`, `34` and `104`, whose lassos differ
/// Copy and Extend only grow the logs. Returning to the same view with a longer
/// common prefix cannot certify a concrete loop, even without trace output
#[test]
fn unbounded_sequences_under_a_view_require_concrete_closure() {
    let dir = repo().join("corpus/examples/specifications/FiniteMonotonic");
    let tla = dir.join("MCDistributedReplicatedLog.tla");
    let cfg = dir.join("MCDistributedReplicatedLog.cfg");
    for (backend, extra) in [
        ("interp", &[][..]),
        (AUTO_COLD, &[]),
        ("interp", &["--no-trace"]),
    ] {
        // the unoptimized test binary takes longer than tier 0's default time limit to search
        let out = crate::harness::warpspec(&[
            "check",
            arg(&tla),
            arg(&cfg),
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
        let v = json(&out);
        let at = format!("MCDistributedReplicatedLog {backend} {extra:?}");
        assert_eq!(out.status.code(), Some(1), "{at}: {v}");
        assert_eq!(v["result"], "stopped", "{at}: {v}");
        assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
        assert!(
            v["error"]["message"]
                .as_str()
                .unwrap()
                .contains("no concrete cycle"),
            "{at}: {v}"
        );
        for field in ["stats", "violation", "trace", "lasso_trace"] {
            assert!(v[field].is_null(), "{at}: {v}");
        }
    }
}

/// Appends to length 200, so `<>[](Len(log) = 200)` holds: TLC `-workers 1` without the VIEW
/// exits 0 with 202 states generated, 201 distinct, depth 201. `VIEW Len(log) % 2` leaves two
/// views, and TLC then exits 13 with a false lasso, `<<>>`, `<<TRUE>>` and back, 3 generated,
/// 2 distinct, depth 2, though no step shortens the log. A walk that still grows after 64
/// trips is no cycle, so the check must refuse it.
///
/// A log that empties after length 127 returns to its first state on the 64th trip, so there
/// the property fails and tier 0's lasso holds all 128 states: TLC exits 13 without the VIEW
/// too, 129 generated, 128 distinct, depth 128. The compiled backends report no lasso through
/// a state other than the one its view stands for, so they do not answer that spec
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
    for (backend, mode) in [
        ("interp", &[][..]),
        ("interp", &["--no-trace"]),
        (AUTO_COLD, &[]),
    ] {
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
/// trace through the kept states, as it once did; tier 0 replays the pruned states as TLC does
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
                let compiled = matches!(backend, "jit" | "rustc") || mode.contains(&"--spill");
                if compiled {
                    // even with no pruned state a compiled loop must return to its
                    // concrete representative, not merely to a state with the same view
                    assert_eq!(code, Some(1), "{at}: {v}");
                    assert_eq!(v["result"], "stopped", "{at}: {v}");
                    assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
                    assert!(
                        v["violation"].is_null() && v["lasso_trace"].is_null(),
                        "{at}: {v}"
                    );
                    let message = v["error"]["message"].as_str().unwrap_or_default();
                    assert!(
                        message.contains("VIEW")
                            && message.contains(if pruned { "CONSTRAINT" } else { "replay" }),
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
                if spec == "ViewPrunedCycle"
                    && !matches!(backend, "jit" | "rustc")
                    && !mode.contains(&"--spill")
                {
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
