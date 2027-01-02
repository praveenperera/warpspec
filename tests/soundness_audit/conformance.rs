//! A log verdict requires complete states, complete expansions and evaluated predicates

use crate::harness::{AUTO_COLD, json, run};
use serde_json::{Value, json};
use std::fs;

#[derive(Clone, Copy)]
enum Compilation {
    Complete,
    Unsupported,
    Incomplete,
    /// Matching refuses the model before any engine is chosen, on every backend
    Refused,
    /// Startup failed before matching could check engine support
    Config(&'static str),
}

fn check(
    model: &str,
    config: &str,
    log: Value,
    compilation: Compilation,
    exit: i32,
    verify: impl Fn(&Value),
) {
    check_with(
        Setup::default(),
        model,
        config,
        log,
        compilation,
        exit,
        verify,
    );
}

/// What a case adds to `check`'s module and command line
#[derive(Clone, Copy, Default)]
struct Setup<'a> {
    /// Standard modules the spec extends beside Naturals
    modules: &'a [&'a str],
    /// More matching flags
    flags: &'a [&'a str],
}

fn check_with(
    Setup { modules, flags }: Setup<'_>,
    model: &str,
    config: &str,
    log: Value,
    compilation: Compilation,
    exit: i32,
    verify: impl Fn(&Value),
) {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Log.tla");
    let cfg = spec.with_extension("cfg");
    let input = spec.with_extension("json");
    fs::write(
        &spec,
        format!(
            "---- MODULE Log ----\nEXTENDS {}\n{model}\n====\n",
            ["Naturals"]
                .iter()
                .chain(modules)
                .copied()
                .collect::<Vec<_>>()
                .join(", ")
        ),
    )
    .unwrap();
    fs::write(&cfg, format!("INIT Init\nNEXT Next\n{config}\n")).unwrap();
    fs::write(&input, log.to_string()).unwrap();
    let mut refusals = Vec::new();
    for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
        let output = run(&[
            "conform",
            spec.to_str().unwrap(),
            cfg.to_str().unwrap(),
            input.to_str().unwrap(),
            "--json",
            "--behavior",
            "--no-stutter",
            "--cpu-backend",
            backend,
        ]
        .into_iter()
        .chain(flags.iter().copied())
        .collect::<Vec<_>>());
        let report = json(&output);
        let (engine, code) = match (backend, compilation) {
            (_, Compilation::Refused | Compilation::Config(_)) => (None, 1),
            ("interp", _) => (Some("interp"), exit),
            (AUTO_COLD, Compilation::Complete) => (Some("jit"), exit),
            (AUTO_COLD, _) => (Some("interp"), exit),
            (_, Compilation::Complete) => (Some(backend), exit),
            (_, Compilation::Unsupported) => (None, 1),
            (_, Compilation::Incomplete) => (Some(backend), 1),
        };
        assert_eq!(
            output.status.code(),
            Some(code),
            "{backend} {model} {log}: {report}"
        );
        assert_eq!(report["exit_code"], code);
        assert_eq!(
            report.get("cpu_backend"),
            Some(&json!(engine)),
            "{backend} {model}: {report}"
        );
        if code == 1 {
            assert_eq!(report["verdict"], "error", "{report}");
            if let Compilation::Config(message) = compilation {
                assert_eq!(report["error"]["kind"], "config", "{report}");
                assert_eq!(report["error"]["message"], message, "{report}");
            } else {
                assert_eq!(report["error"]["kind"], "generation", "{report}");
            }
            for key in [
                "matched",
                "observations",
                "explored",
                "frontier",
                "frontier_max",
                "mismatch",
                "violation",
                "trace",
                "behavior",
                "checked",
                "unchecked_properties",
            ] {
                assert!(report.get(key).is_none(), "{key} survived a stop: {report}");
            }
            refusals.push((report["error"].clone(), report["notes"].clone()));
            continue;
        }
        assert_eq!(report["observations"], log.as_array().unwrap().len());
        verify(&report);
    }
    if matches!(compilation, Compilation::Refused) {
        assert!(
            refusals.windows(2).all(|w| w[0] == w[1]),
            "{model}: {refusals:?}"
        );
    }
}

fn path(steps: &Value) -> Vec<Value> {
    steps
        .as_array()
        .unwrap()
        .iter()
        .map(|s| s["vars"]["x"].clone())
        .collect()
}

#[test]
fn sets_need_distinct_occurrences_at_init_and_on_a_step() {
    for (decl, set, config, compilation, bad, good, witness) in [
        (
            "CONSTANT a",
            r#"{"a", a, "b"}"#,
            "CONSTANT a = a",
            Compilation::Complete,
            json!(["a", "b", "b"]),
            json!(["b", "a", "a"]),
            json!(["a", "a", "b"]),
        ),
        (
            "",
            r"{<<<<5,2>>>>, [i \in {5} |-> 2], [i \in {3} |-> 4]}",
            "",
            Compilation::Unsupported,
            json!([[[5, 2]], [[3, 4]], [[3, 4]]]),
            json!([[[3, 4]], [[5, 2]], [[5, 2]]]),
            json!([[[5,2]],{"3":4},{"5":2}]),
        ),
    ] {
        let body = format!("{decl}\nVARIABLE x\nInit == x = {set}\nNext == UNCHANGED x");
        for tagged in [false, true] {
            let obs = |items: &Value| {
                if tagged {
                    json!({"x":{"#set":items}})
                } else {
                    json!({"x":items})
                }
            };
            for second in [false, true] {
                let log = if second {
                    json!([{}, obs(&bad)])
                } else {
                    json!([obs(&bad)])
                };
                check(
                    &body,
                    config,
                    log,
                    compilation,
                    if second { 21 } else { 20 },
                    |v| {
                        assert_eq!(
                            v["verdict"],
                            if second {
                                "transition_mismatch"
                            } else {
                                "init_mismatch"
                            }
                        );
                        assert_eq!(v["matched"], u64::from(second));
                        assert_eq!(v["explored"], u64::from(second));
                        assert_eq!(v["frontier"], 0);
                        let mismatch = &v["mismatch"];
                        assert_eq!(mismatch["line"], 1 + u64::from(second));
                        let state = &mismatch["nearest"][0]["state"]["vars"]["x"];
                        assert_eq!(state, &witness);
                        assert_eq!(mismatch["nearest"][0]["diff"][0]["actual"], *state);
                        if second {
                            assert_eq!(path(&mismatch["trace"]), std::slice::from_ref(state));
                            assert_eq!(mismatch["last_matched"]["total"], 1);
                        } else {
                            assert_eq!(mismatch["init_states"], 1);
                        }
                    },
                );
            }
            check(&body, config, json!([obs(&good)]), compilation, 0, |v| {
                assert_eq!(v["verdict"], "conforms");
                assert_eq!(v["matched"], 1);
                assert_eq!(v["explored"], 0);
                assert_eq!(v["frontier"], 1);
                assert_eq!(path(&v["behavior"]), std::slice::from_ref(&witness));
            });
        }
    }
}

#[test]
fn surplus_nested_entries_may_repeat_a_member_in_another_order() {
    let model = "VARIABLE x\nInit == x = {{1,2}}\nNext == UNCHANGED x";
    check(
        model,
        "",
        json!([{"x":[[1,2],[2,1]]},{"x":{"#set":[[2,1],[1,2]]}}]),
        Compilation::Complete,
        0,
        |v| {
            assert_eq!(v["verdict"], "conforms");
            assert_eq!(v["matched"], 2);
            assert_eq!(v["explored"], 1);
            assert_eq!(v["frontier"], 1);
            assert_eq!(path(&v["behavior"]), [json!([[1, 2]]), json!([[1, 2]])]);
        },
    );
}

#[test]
fn fingerprinting_precedes_any_observation_filter() {
    // TLC exits 75 for Nat and 255 for incomparable members of a set
    for (init, observed) in [
        (r"x \in {0, Nat}", json!({"x":0})),
        ("x = Nat", json!({})),
        ("x = Nat", json!({"x":[]})),
        (r"x = [n \in Nat |-> n]", json!({"x":{}})),
        (r"x = 0 \/ x = Nat", json!({"x":0})),
        ("x = {<<1>>, {1}}", json!({"x":[[1],[1]]})),
    ] {
        let body = format!("VARIABLE x\nInit == {init}\nNext == UNCHANGED x");
        check(
            &body,
            "",
            json!([observed]),
            Compilation::Unsupported,
            1,
            |_| unreachable!(),
        );
    }
    check(
        "VARIABLE x\nInit == x = 0\nNext == x' \\in {Nat, {1}}",
        "",
        json!([{},{"x":[1]}]),
        Compilation::Unsupported,
        1,
        |_| unreachable!(),
    );
}

#[test]
fn finite_functions_and_constant_views_preserve_full_states() {
    for (init, cfg, log, compilation, witness) in [
        (
            r"[i \in 1..2 |-> i]",
            "",
            json!([{"x":[1,2]}]),
            Compilation::Complete,
            json!([1, 2]),
        ),
        (
            "Nat",
            "VIEW V",
            json!([{}]),
            Compilation::Unsupported,
            json!("Nat"),
        ),
    ] {
        let body = format!("VARIABLE x\nInit == x = {init}\nNext == UNCHANGED x\nV == 0");
        check(&body, cfg, log, compilation, 0, |v| {
            assert_eq!(v["verdict"], "conforms");
            assert_eq!(v["matched"], 1);
            assert_eq!(v["explored"], 0);
            assert_eq!(v["frontier"], 1);
            assert_eq!(path(&v["behavior"]), std::slice::from_ref(&witness));
        });
    }
}

#[test]
fn dynamic_singletons_match_both_states() {
    let body = "VARIABLE x\nInit == x = 0\nNext == x' = 1\nInv == {x} /= {}";
    check(
        body,
        "INVARIANT Inv",
        json!([{}, {}]),
        Compilation::Complete,
        0,
        |v| {
            assert_eq!(v["verdict"], "conforms");
            assert_eq!(v["matched"], 2);
            assert_eq!(v["explored"], 1);
            assert_eq!(v["frontier"], 1);
            assert_eq!(path(&v["behavior"]), [0, 1]);
        },
    );
}

/// A violation at the log's last line, which `kind` and `name` describe
fn violation(v: &Value, name: &str, kind: &str, states: &[u64]) {
    let line = states.len() as u64;
    assert_eq!(v["verdict"], "violation", "{v}");
    assert_eq!(v["matched"], line, "{v}");
    assert_eq!(v["explored"], line - 1, "{v}");
    assert_eq!(v["violation"]["line"], line, "{v}");
    assert_eq!(v["violation"]["name"], name, "{v}");
    assert_eq!(v["violation"]["kind"], kind, "{v}");
    assert_eq!(path(&v["violation"]["trace"]), states, "{v}");
}

#[test]
fn a_failed_invariant_on_a_matched_state_is_a_violation() {
    // TLC exits 75 on Init and 76 on the invariant after Next
    for (initial, next, log, states) in [
        (0, 1, json!([{}]), &[0][..]),
        (1, 0, json!([{}, {}]), &[1, 0]),
    ] {
        let body =
            format!("VARIABLE x\nInit == x = {initial}\nNext == x' = {next}\nInv == 1 \\div x = 1");
        check(
            &body,
            "INVARIANT Inv",
            log,
            Compilation::Complete,
            22,
            |v| violation(v, "Inv", "invariant evaluation error", states),
        );
    }
    // where Next raises, the step it did not finish could be the log's
    check(
        "VARIABLE x\nInit == x = 0\nNext == x' = 1 \\div x",
        "",
        json!([{}, {}]),
        Compilation::Incomplete,
        1,
        |_| unreachable!(),
    );
    check(
        "VARIABLE x\nInit == x = 0\nNext == x' = 1\nInv == x = 0",
        "INVARIANT Inv",
        json!([{}, {}]),
        Compilation::Complete,
        22,
        |v| violation(v, "Inv", "invariant", &[0, 1]),
    );
}

#[test]
fn an_error_in_a_property_on_a_matched_state_is_a_violation() {
    for (prop, name, log, states) in [
        (r"1 \div x = 1", "Prop", json!([{}]), &[0][..]),
        (
            r"<>(1 \div x = 1)",
            "temporal property Prop",
            json!([{}]),
            &[0],
        ),
        (r"[][1 \div x = 1]_x", "Prop", json!([{}, {}]), &[0, 1]),
    ] {
        let body = format!("VARIABLE x\nInit == x = 0\nNext == x' = 1\nProp == {prop}");
        check(
            &body,
            "PROPERTY Prop",
            log,
            Compilation::Complete,
            22,
            |v| violation(v, name, "property evaluation error", states),
        );
    }
}

#[test]
fn pruned_states_do_not_materialize_unobserved_values() {
    for value in ["Nat", r"[n \in Nat |-> n]"] {
        check(
            &format!(
                r"VARIABLES x, y
Init == (x = 0 /\ y = 0) \/ (x = {value} /\ y = 1)
Next == UNCHANGED <<x, y>>
Keep == y = 0
Inv == y \in 0..1"
            ),
            "CONSTRAINT Keep\nINVARIANT Inv\nCHECK_DEADLOCK FALSE",
            json!([{"x": 0}]),
            Compilation::Unsupported,
            0,
            |v| {
                assert_eq!(v["verdict"], "conforms");
                assert_eq!(v["matched"], 1);
                assert_eq!(v["behavior"][0]["vars"], json!({"x": 0, "y": 0}));
            },
        );
    }
}

#[test]
fn checks_on_pruned_states_do_not_count() {
    let config = "CONSTRAINT Keep\nINVARIANT Inv";
    // the log cannot pass x = 0, which the CONSTRAINT prunes, so an error there says nothing of it
    for (init, log, exit) in [(r"\in 0..1", json!([{}]), 0), ("= 1", json!([{}, {}]), 21)] {
        let body = format!(
            "VARIABLE x\nInit == x {init}\nNext == x' = 0\nKeep == x = 1\nInv == 1 \\div x = 1"
        );
        check(&body, config, log, Compilation::Complete, exit, |v| {
            assert_eq!(v["matched"], 1, "{v}");
            if exit == 0 {
                assert_eq!(v["verdict"], "conforms", "{v}");
                assert_eq!(path(&v["behavior"]), [1], "{v}");
            } else {
                assert_eq!(v["verdict"], "transition_mismatch", "{v}");
                assert_eq!(path(&v["mismatch"]["trace"]), [1], "{v}");
            }
        });
    }
    let body = "VARIABLE x\nInit == x \\in 0..1\nNext == x' \\in 0..1\nKeep == x = 1\nInv == x = 1";
    for (x, exit) in [(1, 0), (0, 21)] {
        check(
            body,
            config,
            json!([{},{"x":x}]),
            Compilation::Complete,
            exit,
            |v| {
                assert_eq!(v["explored"], 2, "{v}");
                assert_eq!(v["frontier_max"], 1);
                if exit == 0 {
                    assert_eq!(v["verdict"], "conforms");
                    assert_eq!(v["matched"], 2);
                    assert_eq!(v["frontier"], 1);
                    assert_eq!(path(&v["behavior"]), [1, 1]);
                } else {
                    assert_eq!(v["verdict"], "transition_mismatch");
                    assert_eq!(v["matched"], 1);
                    assert_eq!(v["mismatch"]["nearest"][0]["state"]["vars"]["x"], 1);
                    assert_eq!(path(&v["mismatch"]["trace"]), [1]);
                }
            },
        );
    }
}

#[test]
fn a_spec_reading_its_trace_stops_rather_than_seeing_one_state() {
    // TLC exits 12 as Len(Trace) = 2 at x = 1, and its Next takes no step from x = 1, so x = 2
    // is unreachable; matching keeps no prefix, so it must not report either log as conforming
    for (body, config, log) in [
        (
            "VARIABLE x\nInit == x = 0\nNext == x' = x + 1\nInv == Len(Trace) <= 1",
            "INVARIANT Inv",
            json!([{"x":0},{"x":1}]),
        ),
        (
            "VARIABLE x\nInit == x = 0\nNext == Len(Trace) = 1 /\\ x' = x + 1",
            "",
            json!([{"x":0},{"x":1},{"x":2}]),
        ),
    ] {
        check_with(
            Setup {
                modules: &["Sequences", "TLCExt"],
                flags: &[],
            },
            body,
            config,
            log,
            Compilation::Refused,
            1,
            |_| unreachable!(),
        );
    }
}

#[test]
fn constructs_matching_cannot_answer_are_refused_even_where_unreached() {
    // a compiled engine that never evaluates the construct must still refuse what the
    // interpreter refuses, rather than answer the log
    for (body, config, log, expected) in [
        (
            "VARIABLE x\nInit == x = 0\nNext == FALSE /\\ x' = 0\nSeen == x = 1",
            "_POSSIBLE Seen",
            json!([{"x":0}]),
            Compilation::Refused,
        ),
        (
            "VARIABLE x\nInit == x = 0\nNext == x' = x + 1\nBound == FALSE\nSeen == x = 1",
            "CONSTRAINT Bound\n_POSSIBLE Seen",
            json!([{"x":0}]),
            Compilation::Config("The constraint of Bound is equal to FALSE"),
        ),
        (
            "VARIABLE x\nInit == x = 0\nNext == x' = x + 1\nKeep == IF FALSE THEN PickSuccessor(TRUE) ELSE TRUE",
            "ACTION_CONSTRAINT Keep",
            json!([{"x":0},{"x":1}]),
            Compilation::Refused,
        ),
        (
            "VARIABLE x\nInit == x = 0\nNext == x' = x + 1\nInv == IF FALSE THEN Len(Trace) <= 1 ELSE TRUE",
            "INVARIANT Inv",
            json!([{"x":0},{"x":1}]),
            Compilation::Refused,
        ),
    ] {
        check_with(
            Setup {
                modules: &["Sequences", "TLCExt"],
                flags: &[],
            },
            body,
            config,
            log,
            expected,
            1,
            |_| unreachable!(),
        );
    }
}

#[test]
fn a_hidden_state_leading_to_no_match_is_not_checked() {
    // x = 2 is a dead end the log never reaches; only 0 -> 1 -> 3 explains it, so neither an
    // error nor a value past the encoding (the set's 41 members) in Inv at x = 2 may stop it
    for fault in [
        r"1 \div (x - 2) = 1",
        r"Cardinality({x * 500 + i : i \in 0..40}) > 0",
    ] {
        let body = format!(
            "VARIABLE x\nInit == x = 0\nNext == (x = 0 /\\ x' \\in {{1, 2}}) \\/ (x = 1 /\\ x' = 3)\nInv == IF x = 2 THEN {fault} ELSE TRUE"
        );
        check_with(
            Setup {
                modules: &["FiniteSets"],
                flags: &["--hidden", "1"],
            },
            &body,
            "INVARIANT Inv",
            json!([{"x":0},{"x":3}]),
            Compilation::Complete,
            0,
            |v| {
                assert_eq!(v["verdict"], "conforms", "{v}");
                assert_eq!(v["matched"], 2);
                assert_eq!(v["explored"], 3);
                assert_eq!(v["frontier"], 1);
                assert_eq!(path(&v["behavior"]), [0, 1, 3]);
                assert_eq!(v["behavior"][1]["line"], Value::Null);
            },
        );
    }
}
