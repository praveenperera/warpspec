//! Liveness under a VIEW on the graph of views: TLC evaluates a PROPERTY's state predicates
//! only on the states it explores and tests its tableaux on each successor Next generates, and
//! a tableau node first reached at a view TLC has explored it expands from the successor that
//! reached it. The check once evaluated every atom on each successor, raising an error TLC
//! never raises, and expanded such a node from the view's state, reporting a violation TLC
//! does not; it now evaluates the tableau's atoms alone there and refuses the late node. Under
//! a VIEW it selects the first fair accepting component Tarjan's search completes, matching
//! TLC's component order when one minimal component dominates the rest, and stops with an error
//! whenever concrete first-of-view replay fails, any fair accepting component has a
//! view-colliding step whose concrete target cannot continue replay, or multiple incomparable
//! fair accepting components make TLC's counterexample depend on its fingerprint order, or
//! some shortest stem into the selected component, which TLC may replay in place of the
//! check's own, cannot be replayed concretely; it never substitutes an alternate stem. Only the rustc runner checks liveness under a VIEW; the JIT refuses it

use serde_json::Value;

use crate::harness::{AUTO_COLD, counts, json, repo, run};
use crate::support::{BACKENDS, arg};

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

/// Each check's modes: exact, a spilled liveness graph, and the labeled search
/// `--coverage --dump-dot` runs
fn modes(dir: &std::path::Path) -> Vec<Vec<String>> {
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
    vec![
        s(&[]),
        s(&["--spill", &spill, "--spill-ram", "256"]),
        s(&["--coverage", "--dump-dot", &dot]),
    ]
}

/// TLC: 2 states generated, 1 distinct, depth 1, for both properties and RecurringSafe
/// alone (results/tlc/regress/view_mixed_atoms-w1.log)
#[test]
fn a_successor_its_view_stands_for_raises_no_other_atoms_error() {
    let dir = tempfile::tempdir().expect("a temp dir");
    for cfg in ["ViewMixedAtoms", "ViewMixedAtomsRecurring"] {
        for backend in BACKENDS {
            for mode in modes(dir.path()) {
                let mode: Vec<&str> = mode.iter().map(String::as_str).collect();
                let (code, v) = check("ViewMixedAtoms", cfg, backend, &mode);
                let at = format!("{cfg} {backend} {mode:?}");
                // tier 0 checks no PROPERTY beyond safety, and the default backend's JIT
                // refuses the liveness pass under the VIEW, as the JIT does
                if backend == "jit" || backend == AUTO_COLD {
                    assert_eq!(code, Some(1), "{at}: {v}");
                    assert!(
                        v["error"]["message"]
                            .as_str()
                            .is_some_and(|m| m.contains("VIEW")),
                        "{at}: {v}"
                    );
                    continue;
                }
                assert_eq!(code, Some(0), "{at}: {v}");
                assert_eq!(counts(&v), (1, 2, 1), "{at}: {v}");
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
        for mode in modes(dir.path()) {
            let mode: Vec<&str> = mode.iter().map(String::as_str).collect();
            let (code, v) = check("ViewLatePair", "ViewLatePair", backend, &mode);
            let at = format!("{backend} {mode:?}");
            assert_eq!(code, Some(1), "{at}: {v}");
            assert_ne!(v["result"], "violation", "{at}: {v}");
            let message = v["error"]["message"].as_str().unwrap_or_default();
            assert!(message.contains("VIEW"), "{at}: {v}");
            if backend == "rustc" {
                assert!(message.contains("Response's tableau"), "{at}: {v}");
            }
        }
    }
}

/// On ViewEdgeOrder / ViewEdgeOrderFirst (and ViewEdge), TLC with 1 worker flips its verdict
/// between `-fp 0` and `-fp 34` because two edges from one state reach the same (view,
/// tableau) node with different action atoms, so whichever edge TLC's fingerprint order keeps
/// decides fairness. Refused across exact, spilled, and labeled searches on both CPU backends
#[test]
fn same_view_edges_with_differing_action_atoms_are_refused() {
    let dir = tempfile::tempdir().expect("a temp dir");
    for (spec, cfg, prop) in [
        ("ViewEdgeOrder", "ViewEdgeOrder", "Live"),
        ("ViewEdgeOrder", "ViewEdgeOrderFirst", "Live"),
        ("ViewEdge", "ViewEdge", "ReachesTwo"),
    ] {
        for backend in BACKENDS {
            for mode in modes(dir.path()) {
                let mode: Vec<&str> = mode.iter().map(String::as_str).collect();
                let (code, v) = check(spec, cfg, backend, &mode);
                let at = format!("{cfg} {backend} {mode:?}");
                assert_eq!(code, Some(1), "{at}: {v}");
                assert_ne!(v["result"], "violation", "{at}: {v}");
                let message = v["error"]["message"].as_str().unwrap_or_default();
                assert!(message.contains("VIEW"), "{at}: {v}");
                if backend == "rustc" {
                    assert!(message.contains("different action atoms"), "{at}: {v}");
                    assert!(message.contains(prop), "{at}: {v}");
                }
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
/// and labeled runs on both CPU backends
#[test]
fn a_view_lasso_with_unreplayable_step_is_refused() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let mut all_modes = modes(dir.path());
    all_modes.push(vec!["--no-trace".to_string()]);
    for spec in ["ViewReplayTrap", "ViewLasso"] {
        for backend in BACKENDS {
            for mode in &all_modes {
                let mode: Vec<&str> = mode.iter().map(String::as_str).collect();
                let (code, v) = check(spec, spec, backend, &mode);
                let at = format!("{spec} {backend} {mode:?}");
                assert_eq!(code, Some(1), "{at}: {v}");
                assert_ne!(v["result"], "violation", "{at}: {v}");
                let message = v["error"]["message"].as_str().unwrap_or_default();
                assert!(message.contains("VIEW"), "{at}: {v}");
                if backend == "rustc" {
                    assert!(message.contains("replay"), "{at}: {v}");
                }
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
/// view_stem_replay_fp8-w1.log). The check replayed only its own stem and reported P
/// violated; every shortest stem into the component is now replayed, and the run refused
/// across exact, spilled, labeled and `--no-trace` runs
#[test]
fn a_view_stem_with_an_unreplayable_alternate_is_refused() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let mut all_modes = modes(dir.path());
    all_modes.push(vec!["--no-trace".to_string()]);
    for backend in BACKENDS {
        for mode in &all_modes {
            let mode: Vec<&str> = mode.iter().map(String::as_str).collect();
            let at = format!("ViewStemReplay {backend} {mode:?}");
            let (code, v) = check("ViewStemReplay", "ViewStemReplay", backend, &mode);
            assert_eq!(code, Some(1), "{at}: {v}");
            assert_ne!(v["result"], "violation", "{at}: {v}");
            let message = v["error"]["message"].as_str().unwrap_or_default();
            assert!(message.contains("VIEW"), "{at}: {v}");
            if backend == "rustc" {
                assert!(
                    message.contains("replay") && message.contains("stem"),
                    "{at}: {v}"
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
    for mode in modes(dir.path()) {
        let mode: Vec<&str> = mode.iter().map(String::as_str).collect();
        let (code, v) = check("ViewSinkScc", "ViewSinkScc", "rustc", &mode);
        let at = format!("{mode:?}");
        assert_eq!(code, Some(13), "{at}: {v}");
        assert_eq!(v["violation"]["property"], "P", "{at}: {v}");
        assert_eq!(counts(&v), (4, 10, 3), "{at}: {v}");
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
    let (code, v) = check("ViewSinkScc", "ViewSinkScc", "jit", &[]);
    assert_eq!(code, Some(1), "{v}");
    assert!(
        v["error"]["message"]
            .as_str()
            .is_some_and(|m| m.contains("VIEW")),
        "{v}"
    );
}

/// Under VIEW, which fair accepting component TLC's search completes first depends on its
/// fingerprint order. ViewSiblingReplay8 has two: the sink `x = 1`, and the views of
/// `x = 2, 3, 4`, whose every step goes to a concrete alias that can only hold. TLC completes
/// the second and stops with "Failed to recover the next state from its fingerprint" under
/// `-fp 0` and `-fp 34` (results/tlc/regress/view_sibling_replay8-w1.log,
/// view_sibling_replay8_fp34-w1.log), where the check selected the sink and reported P
/// violated; every fair accepting component is now checked for such a trap. ViewBranch and
/// ViewSiblingsReverse each have two incomparable sibling sinks (`x = 1` and `x = 2`) with no
/// replay trap, where TLC flips its counterexample between `0 -> 2` and `0 -> 1` across `-fp`
/// seeds (results/tlc/regress/view_branch-w1.log, view_branch_fp3-w1.log,
/// view_siblings_reverse-w1.log, view_siblings_reverse_fp34-w1.log); both are refused under
/// VIEW rather than reporting a trace that disagrees with TLC
#[test]
fn a_sibling_component_with_a_replay_trap_is_refused() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let mut all_modes = modes(dir.path());
    all_modes.push(vec!["--no-trace".to_string()]);
    all_modes.push(vec!["--tlc-ints".to_string()]);
    for mode in &all_modes {
        let mode: Vec<&str> = mode.iter().map(String::as_str).collect();
        let at = format!("ViewSiblingReplay8 {mode:?}");
        let (code, v) = check("ViewSiblingReplay8", "ViewSiblingReplay8", "rustc", &mode);
        assert_eq!(code, Some(1), "{at}: {v}");
        assert_ne!(v["result"], "violation", "{at}: {v}");
        let message = v["error"]["message"].as_str().unwrap_or_default();
        assert!(
            message.contains("VIEW") && message.contains("replay"),
            "{at}: {v}"
        );

        for spec in ["ViewBranch", "ViewSiblingsReverse"] {
            let at = format!("{spec} {mode:?}");
            let (code, v) = check(spec, spec, "rustc", &mode);
            assert_eq!(code, Some(1), "{at}: {v}");
            assert_ne!(v["result"], "violation", "{at}: {v}");
            let message = v["error"]["message"].as_str().unwrap_or_default();
            assert!(
                message.contains("VIEW") && message.contains("multiple fair accepting components"),
                "{at}: {v}"
            );
        }
    }
    for spec in ["ViewBranch", "ViewSiblingsReverse"] {
        let (code, v) = check(spec, spec, "jit", &[]);
        assert_eq!(code, Some(1), "{spec} jit: {v}");
        assert!(
            v["error"]["message"]
                .as_str()
                .is_some_and(|m| m.contains("VIEW")),
            "{spec} jit: {v}"
        );
    }
}

/// Under VIEW, a cycle inside an accepting component can follow two or more consecutive
/// aliased steps before failing concrete replay on a later step or closing step.
/// DeepCycleReplay (2 aliased steps: `0 -> 2 -> 5 -> 6`, where `x = 6` cannot step back to
/// view 0) and Deep3CycleReplay (3 aliased steps: `0 -> 2 -> 6 -> 7 -> 8`, where `x = 8`
/// cannot step back to view 0) both exit 13 under TLC `-fp 0` and exit 1 under `-fp 3,4,6,8`.
/// Both are refused across exact, spilled, labeled, and `--no-trace` modes on both backends.
/// Conversely, OneViewComponent has a single replayable component under identity VIEW `V == x`
/// and matches TLC's exit 13, counts `(3, 5, 2)`, and `-fp 0` cycle `0 -> 1 -> 0`
#[test]
fn deep_aliased_view_cycles_are_refused_and_replayable_single_component_matches_tlc() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let mut all_modes = modes(dir.path());
    all_modes.push(vec!["--no-trace".to_string()]);
    for spec in ["DeepCycleReplay", "Deep3CycleReplay"] {
        for backend in BACKENDS {
            for mode in &all_modes {
                let mode: Vec<&str> = mode.iter().map(String::as_str).collect();
                let at = format!("{spec} {backend} {mode:?}");
                let (code, v) = check(spec, spec, backend, &mode);
                assert_eq!(code, Some(1), "{at}: {v}");
                assert_ne!(v["result"], "violation", "{at}: {v}");
                let message = v["error"]["message"].as_str().unwrap_or_default();
                assert!(message.contains("VIEW"), "{at}: {v}");
                if backend == "rustc" {
                    assert!(message.contains("replay"), "{at}: {v}");
                }
            }
        }
    }
    for mode in modes(dir.path()) {
        let mode: Vec<&str> = mode.iter().map(String::as_str).collect();
        let at = format!("OneViewComponent rustc {mode:?}");
        let (code, v) = check("OneViewComponent", "OneViewComponent", "rustc", &mode);
        assert_eq!(code, Some(13), "{at}: {v}");
        assert_eq!(v["violation"]["property"], "P", "{at}: {v}");
        assert_eq!(counts(&v), (3, 5, 2), "{at}: {v}");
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
    let (code, v) = check("OneViewComponent", "OneViewComponent", "jit", &[]);
    assert_eq!(code, Some(1), "OneViewComponent jit: {v}");
    assert!(
        v["error"]["message"]
            .as_str()
            .is_some_and(|m| m.contains("VIEW")),
        "{v}"
    );
}
