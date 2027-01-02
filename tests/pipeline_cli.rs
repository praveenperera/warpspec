//! Compiler pipeline CLI parity checks pinned against TLC with one worker: verdict/first-failure,
//! ordered folds, finite-domain scalar traces, community-module builtins, initial-state cases,
//! bitmask folding, and dependent initial bindings.

#[path = "support/harness.rs"]
mod harness;

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use harness::{active_backends, cache_dir, json, tier0, warpspec};
use serde_json::{Value, json};
use warpspec_gen::pipeline::core_ir::{
    Action, Block, CoreExpr, Def, End as CoreEnd, SetOp, SetSource, Stmt,
};
use warpspec_gen::pipeline::passes::{analyze, specialize};
use warpspec_gen::pipeline::schema::infer_schema;
use warpspec_gen::pipeline::{
    CompileOptions, CompileRequest, CompileTarget, CoreVal, EffectGrant, VarRepr, compile,
};
use warpspec_interp::{Limits, Options, RunConfig, StartupOutcome, StartupSnapshot, startup};

fn cut(extra: &str) -> String {
    format!(
        "---- MODULE Cut ----\nEXTENDS Naturals, TLC, TLCExt\n{extra}\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 3\nP == [](x < 2)\nKeep == x < 2\nStep == x' < 2\nInv == x < 2\nLive == <> (x = 2)\nShow == [count |-> x]\nPost == PrintT(TLCGet(\"distinct\"))\n====\n"
    )
}

fn run_cut(extra: &str, cfg: &str, backend: &str, exit: i32) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Cut.tla");
    fs::write(&spec, cut(extra)).unwrap();
    fs::write(
        spec.with_extension("cfg"),
        format!("INIT Init\nNEXT Next\n{cfg}\n"),
    )
    .unwrap();
    let spec_s = spec.to_str().unwrap();
    let mut cmd = if backend == "gpu" {
        tier0(&["check", spec_s, "--json", "--gpu"])
    } else {
        tier0(&["check", spec_s, "--json", "--cpu", "--cpu-backend", backend])
    };
    cmd.env("WARPSPEC_CACHE_DIR", cache_dir());
    let out = cmd.output().unwrap();
    assert_eq!(out.status.code(), Some(exit), "{backend} {cfg}: {out:?}");
    json(&out)
}

/// A cold automatic check races tier 0 against the JIT, so either may answer it. A named
/// backend must answer itself
fn assert_answered_by(report: &Value, backend: &str) {
    let engine = report["cpu_backend"].as_str().unwrap_or_default();
    let valid = match backend {
        "auto" => matches!(engine, "interp" | "jit"),
        named => engine == named,
    };
    assert!(valid, "{backend}: {report}");
}

#[test]
fn packed_verdict_and_first_failure() {
    for backend in active_backends(&["auto", "jit", "rustc"]) {
        let pass = run_cut("", "", backend, 0);
        assert_answered_by(&pass, backend);
        assert_counts(&pass, 4, 3, 3);
        for (cfg, name, distinct) in [
            ("PROPERTY P", "P", 3),
            ("CONSTRAINT Keep\nINVARIANT Inv", "Inv", 2),
            ("ACTION_CONSTRAINT Step\nINVARIANT Inv", "Inv", 2),
        ] {
            let r = run_cut("", cfg, backend, 12);
            assert_answered_by(&r, backend);
            assert_eq!(r["violation"]["property"], name);
            assert_eq!(search_counts(&r)["generated"], 3);
            assert_eq!(search_counts(&r)["distinct"], distinct);
            let rows = r["trace"].as_array().unwrap();
            assert_eq!(
                rows.iter().map(|s| &s["vars"]["x"]).collect::<Vec<_>>(),
                vec![&json!(0), &json!(1), &json!(2)]
            );
            assert_eq!(rows[2]["pruned"] == true, distinct == 2);
        }
    }
}

#[test]
fn compiled_assignments_count_lazy_repeats_but_not_normalized_duplicates() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Assignments.tla");
    fs::write(
        spec.with_extension("cfg"),
        "INIT Init NEXT Next CHECK_DEADLOCK FALSE",
    )
    .unwrap();
    for (body, generated, distinct) in [
        (
            r#"S(k) == {<<k,k>>} \cup ((k..k) \X (k..k))
Init == x = <<0,0>>
Next == x = <<0,0>> /\ x' \in S(1)"#,
            3,
            2,
        ),
        (
            r#"Z == UNION {{0, 1}, {1, 2}}
Init == x = 0
Next == x' \in Z \cup {1}"#,
            10,
            3,
        ),
    ] {
        fs::write(
            &spec,
            format!("---- MODULE Assignments ----\nEXTENDS Integers\nVARIABLE x\n{body}\n===="),
        )
        .unwrap();
        for backend in active_backends(&["jit", "rustc", "auto", "interp"]) {
            let out = warpspec(&[
                "check",
                "--json",
                "--cpu",
                "--cpu-backend",
                backend,
                spec.to_str().unwrap(),
            ])
            .env("WARPSPEC_CACHE_DIR", cache_dir())
            .output()
            .unwrap();
            let result = json(&out);
            assert_eq!(out.status.code(), Some(0), "{backend}: {result}");
            assert_eq!(
                result["cpu_backend"],
                if backend == "auto" { "jit" } else { backend }
            );
            assert_counts(&result, generated, distinct, 2);
        }
    }
}

/// The compiler cannot tell what TLC does here, so no compiled search answers. Where an initial
/// state already meets it, the interpreter's error there is TLC's answer on every backend
#[test]
fn an_empty_interval_function_cannot_prove_record_nonmembership() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Interval.tla");
    fs::write(
        spec.with_extension("cfg"),
        "INIT Init NEXT Next INVARIANT Inv",
    )
    .unwrap();
    let untold = "identity-sensitive: testing an empty function whose domain may be an interval \
                  against a record set";
    for (first, exit, states) in [(r"x \in 0..1 /\", 75, 1_u64), (r"x = 0 \/", 76, 2)] {
        let tla = format!(
            r#"---- MODULE Interval ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = IF x = 0 THEN 1 ELSE x
Inv == {first} ([i \in 2..1 |-> x] \notin [a: {{0}}])
===="#
        );
        fs::write(&spec, tla).unwrap();
        for backend in active_backends(&["jit", "rustc", "auto"]) {
            let out = tier0(&[
                "check",
                "--json",
                "--cpu",
                "--cpu-backend",
                backend,
                spec.to_str().unwrap(),
            ])
            .env("WARPSPEC_CACHE_DIR", cache_dir())
            .output()
            .unwrap();
            let result = json(&out);
            let at = format!("{first} {backend}: {result}");
            assert_eq!(result["prints"], json!([]), "{at}");
            assert!(result["violation"].is_null() && result["lasso_trace"].is_null());
            if backend != "auto" && states == 2 {
                assert_eq!(out.status.code(), Some(1), "{at}");
                assert_eq!(result["result"], "stopped", "{at}");
                assert!(result["trace"].is_null(), "{at}");
                assert_eq!(result.get("stats"), Some(&Value::Null), "{at}");
                continue;
            }
            assert_eq!(out.status.code(), Some(exit), "{at}");
            assert_eq!(result["result"], "error", "{at}");
            assert_eq!(result["error"]["kind"], "evaluation", "{at}");
            assert_eq!(result["error"]["invariant"], "Inv", "{at}");
            // the interpreter's own counts, whichever engine was asked for
            for count in ["generated", "distinct", "depth"] {
                assert_eq!(result["stopped_bfs"][count], states, "{at}");
            }
            let trace = result["trace"].as_array().unwrap();
            assert_eq!(trace.len(), states as usize, "{at}");
            for (x, state) in trace.iter().enumerate() {
                assert_eq!(state["vars"], json!({"x": x}), "{at}");
            }
            assert_eq!(result["stopped_bfs"]["queue"], 2 - states, "{at}");
            if backend != "auto" {
                let declined = json!(format!(
                    "The interpreter checked the initial states alone: {untold}"
                ));
                let notes = result["notes"].as_array().unwrap();
                assert!(notes.contains(&declined), "{at}");
            }
        }
    }
}

#[test]
fn startup_print_is_not_repeated_on_decline() {
    for backend in active_backends(&["auto", "jit", "rustc", "gpu"]) {
        let exit = if backend == "auto" { 13 } else { 1 };
        // no compiled search fixes the order of a read of TLC's statistics
        let extra = "ASSUME PrintT(\"once\")\nLevel == TLCGet(\"level\") < 9";
        let r = run_cut(extra, "INVARIANT Level\nPROPERTY Live", backend, exit);
        assert_eq!(r["prints"], json!(["\"once\""]));
        if backend == "auto" {
            assert_eq!(r["cpu_backend"], "interp");
            assert_eq!(r["stats"]["generated"], 4);
            assert_eq!(r["stats"]["distinct"], 3);
            assert_eq!(r["backend"], "cpu");
            assert!(r.get("decline").is_none());
        } else {
            assert_eq!(r["error"]["reason"], "unsupported");
            assert_eq!(r.get("stats"), Some(&Value::Null));
        }
    }
}

#[test]
fn failure_replay_finishes_alias_and_postcondition_once() {
    for backend in active_backends(&["jit", "rustc"]) {
        let pass = run_cut("", "POSTCONDITION Post", backend, 0);
        assert_eq!(pass["cpu_backend"], backend);
        assert_eq!(pass["prints"], json!(["3"]));
        let r = run_cut(
            "",
            "PROPERTY P\nALIAS Show\nPOSTCONDITION Post",
            backend,
            12,
        );
        assert_eq!(r["cpu_backend"], backend);
        assert_eq!(r["prints"], json!(["3"]));
        let rows = r["trace"].as_array().unwrap();
        assert_eq!(
            rows.iter()
                .map(|row| row["vars"].clone())
                .collect::<Vec<_>>(),
            [json!({"count":0}), json!({"count":1}), json!({"count":2})]
        );
    }
}

#[test]
fn postcondition_cannot_replace_the_first_failure() {
    let post = r#"Bad == TLCGet("distinct") = 99"#;
    let failed = run_cut(post, "POSTCONDITION Bad", "jit", 10);
    assert_eq!(failed["result"], "violation");
    assert_eq!(failed["violation"]["kind"], "postcondition");
    let earlier = run_cut(post, "INVARIANT Inv\nPOSTCONDITION Bad", "jit", 12);
    assert_eq!(earlier["violation"]["property"], "Inv");
    let missing = run_cut("", "POSTCONDITION Missing", "jit", 255);
    assert_eq!(missing["result"], "error");
}

#[test]
fn stopped_without_snapshot_preserves_startup_output() {
    for backend in active_backends(&["jit", "rustc", "gpu"]) {
        let r = run_cut(
            "ASSUME PrintT(42)\nF(k) == TLCCache(k + 1, k)\nASSUME F(1) = 2",
            "",
            backend,
            1,
        );
        assert_eq!(r["prints"], json!(["42"]));
        assert_eq!(r["result"], "stopped");
    }
}

#[test]
fn liveness_counterexample_shows_alias() {
    let r = run_cut("", "PROPERTY Live\nALIAS Show", "auto", 13);
    let lasso = &r["lasso_trace"];
    let stem = lasso["stem"].as_array().unwrap();
    let cycle = lasso["cycle"].as_array().unwrap();
    assert_eq!(cycle.len(), 1);
    assert_eq!(lasso["back_to"]["action"], "Stuttering");
    assert_eq!(lasso["back_to"]["state"], stem.len() + 1);
    assert!(stem.len() <= 1);
    for (x, state) in stem.iter().chain(cycle).enumerate() {
        assert_eq!(state["vars"], json!({"count": x}));
    }
}

#[test]
fn resource_limit_falls_back_in_auto_and_stops_when_forced() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("BigPowerSet.tla");
    fs::write(
        &spec,
        "---- MODULE BigPowerSet ----\nEXTENDS Naturals, FiniteSets\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 3\nInvBig == \\E s \\in SUBSET (1..17) : Cardinality(s) = x + 1\n====\n",
    )
    .unwrap();
    fs::write(
        spec.with_extension("cfg"),
        "INIT Init\nNEXT Next\nINVARIANT InvBig\n",
    )
    .unwrap();
    let run_backend = |backend: &str, exit: i32| -> Value {
        let out = tier0(&[
            "check",
            "--json",
            "--cpu",
            "--cpu-backend",
            backend,
            spec.to_str().unwrap(),
        ])
        .env("WARPSPEC_CACHE_DIR", cache_dir())
        .output()
        .unwrap();
        assert_eq!(out.status.code(), Some(exit), "{backend}: {out:?}");
        json(&out)
    };

    let auto = run_backend("auto", 0);
    assert_eq!(auto["cpu_backend"], "interp");
    assert_counts(&auto, 4, 3, 3);
    assert_eq!(auto["backend"], "cpu");
    assert!(auto.get("decline").is_none());

    for backend in active_backends(&["jit", "rustc"]) {
        let forced = run_backend(backend, 1);
        assert_eq!(forced["result"], "stopped");
        assert_eq!(forced["error"]["kind"], "capacity");
        let msg = forced["error"]["message"].as_str().unwrap();
        assert!(msg.contains("is too large"), "{backend}: {msg}");
        assert!(!msg.contains("TooLarge {"), "{backend}: {msg}");
    }
}

#[test]
fn initial_invariant_violation_omits_closing_totals() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("InitInv.tla");
    fs::write(
        &spec,
        "---- MODULE InitInv ----\nEXTENDS Naturals\nVARIABLE x\nInit == x \\in 0..4\nNext == UNCHANGED x\nInv == x # 3\n====\n",
    )
    .unwrap();
    fs::write(
        spec.with_extension("cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();
    for backend in active_backends(&["auto", "jit", "rustc", "interp"]) {
        let out = tier0(&[
            "check",
            "--json",
            "--cpu",
            "--cpu-backend",
            backend,
            spec.to_str().unwrap(),
        ])
        .env("WARPSPEC_CACHE_DIR", cache_dir())
        .output()
        .unwrap();
        assert_eq!(out.status.code(), Some(12), "{backend}: {out:?}");
        let r = json(&out);
        assert_eq!(r["violation"]["property"], "Inv");
        assert_eq!(r.get("stats"), Some(&Value::Null), "{backend}: {r}");
    }
    let out = tier0(&["check", spec.to_str().unwrap()])
        .env("WARPSPEC_CACHE_DIR", cache_dir())
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(12), "{out:?}");
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(!text.contains("states generated"), "{text}");
}

#[test]
fn non_scalar_seen_states_and_violations_work_across_all_cpu_backends() {
    let dir = tempfile::tempdir().unwrap();

    // Non-scalar spec whose POSTCONDITION demands compiled SeenStates (PickSuccessor)
    let seen_spec = dir.path().join("NonScalarSeen.tla");
    fs::write(
        &seen_spec,
        "---- MODULE NonScalarSeen ----\n\
         EXTENDS TLCExt\n\
         VARIABLE s\n\
         Init == s \\in {\"a\", \"b\"}\n\
         Next == s' = s\n\
         Post == IF FALSE THEN PickSuccessor(TRUE) ELSE TRUE\n\
         ====\n",
    )
    .unwrap();
    fs::write(
        seen_spec.with_extension("cfg"),
        "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
    )
    .unwrap();
    for backend in active_backends(&["auto", "jit", "rustc", "interp"]) {
        let out = tier0(&[
            "check",
            "--json",
            "--cpu",
            "--cpu-backend",
            backend,
            seen_spec.to_str().unwrap(),
        ])
        .env("WARPSPEC_CACHE_DIR", cache_dir())
        .output()
        .unwrap();
        assert_eq!(out.status.code(), Some(0), "{backend}: {out:?}");
        let r = json(&out);
        assert_eq!(r["result"], "ok", "{backend}: {r}");
        assert_answered_by(&r, backend);
        assert_eq!(r["stats"]["distinct"], 2, "{backend}: {r}");
        assert_eq!(r["stats"]["generated"], 4, "{backend}: {r}");
    }

    // Non-scalar invariant violation decodes through compiled trace replay
    let inv_spec = dir.path().join("NonScalarInv.tla");
    fs::write(
        &inv_spec,
        "---- MODULE NonScalarInv ----\n\
         VARIABLES s, rec, flags\n\
         Init == s = \"start\" /\\ rec = [count |-> 0, label |-> \"red\"] /\\ flags = {1, 3}\n\
         Next == s' = \"bad\" /\\ rec' = [count |-> 1, label |-> \"blue\"] /\\ flags' = {2}\n\
         Inv == s # \"bad\"\n\
         ====\n",
    )
    .unwrap();
    fs::write(
        inv_spec.with_extension("cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();
    let mut interp_trace: Option<Value> = None;
    for backend in active_backends(&["interp", "auto", "jit", "rustc"]) {
        let out = tier0(&[
            "check",
            "--json",
            "--cpu",
            "--cpu-backend",
            backend,
            inv_spec.to_str().unwrap(),
        ])
        .env("WARPSPEC_CACHE_DIR", cache_dir())
        .output()
        .unwrap();
        assert_eq!(out.status.code(), Some(12), "{backend}: {out:?}");
        let r = json(&out);
        assert_answered_by(&r, backend);
        assert_eq!(r["violation"]["property"], "Inv", "{backend}: {r}");
        assert_eq!(search_counts(&r)["distinct"], 2, "{backend}: {r}");
        let trace = r["trace"].clone();
        assert_eq!(
            trace.as_array().map(Vec::len),
            Some(2),
            "{backend}: expected 2-state trace, got {r}"
        );
        if let Some(expected) = &interp_trace {
            assert_eq!(&trace, expected, "{backend}: trace diverged from interp");
        } else {
            interp_trace = Some(trace);
        }
    }

    // Non-scalar pruned invariant violation decodes through compiled pruned replay on all engines
    let pruned_spec = dir.path().join("NonScalarPruned.tla");
    fs::write(
        &pruned_spec,
        "---- MODULE NonScalarPruned ----\n\
         VARIABLES s, rec, flags\n\
         Init == s = \"start\" /\\ rec = [count |-> 0, label |-> \"red\"] /\\ flags = {1, 3}\n\
         Next == s' = \"bad\" /\\ rec' = [count |-> 1, label |-> \"blue\"] /\\ flags' = {2}\n\
         C == s # \"bad\"\n\
         Inv == s # \"bad\"\n\
         ====\n",
    )
    .unwrap();
    fs::write(
        pruned_spec.with_extension("cfg"),
        "INIT Init\nNEXT Next\nCONSTRAINT C\nINVARIANT Inv\n",
    )
    .unwrap();
    let mut pruned_interp_trace: Option<Value> = None;
    for backend in active_backends(&["interp", "auto", "jit", "rustc"]) {
        let out = tier0(&[
            "check",
            "--json",
            "--cpu",
            "--cpu-backend",
            backend,
            pruned_spec.to_str().unwrap(),
        ])
        .env("WARPSPEC_CACHE_DIR", cache_dir())
        .output()
        .unwrap();
        assert_eq!(out.status.code(), Some(12), "{backend}: {out:?}");
        let r = json(&out);
        assert_answered_by(&r, backend);
        assert_eq!(r["violation"]["property"], "Inv", "{backend}: {r}");
        assert_eq!(search_counts(&r)["distinct"], 1, "{backend}: {r}");
        let trace = r["trace"].clone();
        assert_eq!(
            trace.as_array().map(Vec::len),
            Some(2),
            "{backend}: expected 2-state pruned trace, got {r}"
        );
        if let Some(expected) = &pruned_interp_trace {
            assert_eq!(
                &trace, expected,
                "{backend}: pruned trace diverged from interp"
            );
        } else {
            pruned_interp_trace = Some(trace);
        }
    }
}

#[test]
fn invariant_encoding_overflow_falls_back_under_auto_and_stops_when_compiled_required() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("InvOverflow.tla");
    // no form bounds the fold by the 32 elements a register may hold: 14 copies of q fit
    // where it has 2 elements, and 15 overflow on the pruned successor where it has 3
    fs::write(
        &spec,
        "---- MODULE InvOverflow ----\n\
         EXTENDS Sequences, Integers, FiniteSetsExt\n\
         VARIABLES x, q\n\
         Init == x \\in 1..257 /\\ q = <<1, 2>>\n\
         Next == x' = x /\\ q' = IF x = 99 THEN Append(q, x * 1000000)\n\
         ELSE IF (Len(q) * x * 501) % 1000 < 2 THEN Append(q, x) ELSE q\n\
         Constraint == q[Len(q)] <= 2\n\
         Inv == Len(FoldSet(LAMBDA i, acc : acc \\o q, <<>>, 1..(12 + Len(q)))) >= 28\n\
         ====\n",
    )
    .unwrap();
    fs::write(
        spec.with_extension("cfg"),
        "INIT Init\nNEXT Next\nCONSTRAINT Constraint\nINVARIANT Inv\n",
    )
    .unwrap();

    for backend in ["interp", "auto"] {
        let out = tier0(&[
            "check",
            "--json",
            "--cpu",
            "--cpu-backend",
            backend,
            spec.to_str().unwrap(),
        ])
        .env("WARPSPEC_CACHE_DIR", cache_dir())
        .output()
        .unwrap();
        assert_eq!(out.status.code(), Some(0), "{backend}: {out:?}");
        let r = json(&out);
        assert_eq!(r["result"], "ok", "{backend}: {r}");
        assert_eq!(r["cpu_backend"], "interp", "{backend}: {r}");
        assert_eq!(r["stats"]["distinct"], 257, "{backend}: {r}");
        assert_eq!(r["stats"]["generated"], 514, "{backend}: {r}");
    }

    for backend in active_backends(&["jit", "rustc"]) {
        let out = tier0(&[
            "check",
            "--json",
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
            spec.to_str().unwrap(),
        ])
        .env("WARPSPEC_CACHE_DIR", cache_dir())
        .output()
        .unwrap();
        assert_eq!(out.status.code(), Some(1), "{backend}: {out:?}");
        let r = json(&out);
        assert_eq!(r["result"], "stopped", "{backend}: {r}");
        assert_eq!(r["error"]["kind"], "encoding_overflow", "{backend}: {r}");
        assert_eq!(r["error"]["invariant"], "Inv", "{backend}: {r}");
        assert_eq!(r["trace"][0]["vars"]["q"], json!([1, 2]), "{backend}: {r}");
        assert_eq!(
            r["trace"][1]["vars"]["q"],
            json!([1, 2, 99_000_000]),
            "{backend}: {r}"
        );
        assert_eq!(r["trace"][1]["pruned"], json!(true), "{backend}: {r}");
        assert_eq!(r["compiled_bfs"]["distinct"], 257, "{backend}: {r}");
        assert_eq!(r["compiled_bfs"]["init"], 257, "{backend}: {r}");
        assert_eq!(r["stats"], Value::Null, "{backend}: {r}");
    }
}

/// The counts of the search a report describes. A search that failed has no totals: its counts
/// stand under the engine that ran it
fn search_counts(report: &Value) -> &Value {
    if report["exit_code"] == 0 {
        return &report["stats"];
    }
    assert_eq!(report["stats"], Value::Null, "{report}");
    match report["cpu_backend"].as_str() {
        Some("interp") => &report["stopped_bfs"],
        _ => &report["compiled_bfs"],
    }
}

fn assert_counts(report: &Value, generated: u64, distinct: u64, depth: u64) {
    let stats = search_counts(report);
    assert_eq!(stats["generated"], generated);
    assert_eq!(stats["distinct"], distinct);
    assert_eq!(stats["depth"], depth);
}

fn fold_report(spec: &str, cfg: &str, backend: &str, exit: i32) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let module = spec.split_whitespace().nth(2).unwrap();
    let path = dir.path().join(format!("{module}.tla"));
    fs::write(&path, spec).unwrap();
    fs::write(
        path.with_extension("cfg"),
        format!("INIT Init\nNEXT Next\n{cfg}\n"),
    )
    .unwrap();
    let mut command = tier0(&[
        "check",
        path.to_str().unwrap(),
        "--json",
        "--cpu",
        "--tlc-ints",
        "--cpu-backend",
        backend,
    ]);
    if backend == "auto" {
        command.arg("--cache-dir").arg(dir.path().join("cache"));
    } else {
        command.env("WARPSPEC_CACHE_DIR", cache_dir());
    }
    let out = command.output().unwrap();
    let r = json(&out);
    assert_eq!(out.status.code(), Some(exit), "{backend}: {r}");
    if exit != 1 && backend != "auto" {
        assert_eq!(r["cpu_backend"], backend, "{r}");
    }
    r
}

#[test]
fn ordered_folds_match_java_argument_order_and_captures() {
    let spec = r"---- MODULE Both ----
EXTENDS Integers, TLC, Sequences, SequencesExt, Functions, FiniteSetsExt, BagsExt
VARIABLE x
Init == x = 1
Next == x' = 3 - x
Op(e,a) == a * 10 + e
Apply(Op2(_,_), s) == FoldRight(Op2,s,0)
Add(s, acc) == acc \cup s
Never(i,j) == 1 \div (x - x)
Inv == /\ FoldSet(Op, 0, {2, 1, x}) = 12
       /\ FoldFunction(Op, 0, <<3,x>>) = 30 + x
       /\ FoldFunctionOnSet(Op, 0, <<x,2,3>>, {3,1}) = x*10 + 3
       /\ FoldSeq(Op, 0, <<x,2>>) = x*10 + 2
       /\ FoldLeft(LAMBDA a,b : 10*a+b, 0, <<3,x>>) = 30 + x
       /\ Apply(Op,<<3,x>>) = x*10 + 3
       /\ FoldLeftDomain(LAMBDA a,b : 10*a+b, 0, <<x,5,6>>) = 123
       /\ FoldRightDomain(Op, <<x,5,6>>, 0) = 321
       /\ FoldBag(LAMBDA a,b : 10*a+b, 0, <<x,2>>) = (IF x = 1 THEN 122 ELSE 1122)
       /\ FoldSet(+, 0, {1, x, 3}) = (IF x = 1 THEN 4 ELSE 6)
       /\ FoldSet(Add, {}, {{1}, {x}, {3}}) = {1, x, 3}
       /\ LET Cat(a,b) == Append(a,b+x) IN FoldLeft(Cat, <<>>, <<x, 2>>) = (IF x = 1 THEN <<2,3>> ELSE <<4,4>>)
       /\ FoldFunction(+, 0, [z |-> 1, a |-> x]) = 1+x
       /\ FoldBag(+, 10, (1 :> 2) @@ (2 :> 1)) = 14
       /\ FoldRight(Never, <<>>, x) = x
       /\ FoldFunction(Never, x, <<>>) = x
       /\ FoldSet(Never, x, {}) = x
       /\ FoldBag(Never, x, <<>>) = x
       /\ FoldFunctionOnSet(Never, x, <<1>>, {}) = x
====";
    for backend in active_backends(&["auto", "interp", "jit", "rustc"]) {
        let r = fold_report(spec, "INVARIANT Inv", backend, 0);
        assert_counts(&r, 3, 2, 2);
    }
}

#[test]
fn ordered_folds_grow_packed_and_interned_sequences() {
    let packed = r"---- MODULE W ----
EXTENDS Integers, Sequences, SequencesExt, TLC
VARIABLE q
Init == q = << >>
Next == Len(q) < 3 /\ q' = Append(q, Len(q)+1)
Inv == /\ FoldLeft(LAMBDA a,e: Append(a,e), <<>>, q) = q
       /\ FoldRight(LAMBDA e,a: <<e>> \o a, q, <<>>) = q
       /\ FoldRightDomain(LAMBDA e,a: <<e>> \o a, q, <<>>) = q
       /\ FoldSeq(LAMBDA e,a: Append(a,e), <<>>, q) = q
       /\ FoldLeftDomain(LAMBDA a,e: Append(a,e), <<>>, q) = q
====";
    let interned = r"---- MODULE I ----
EXTENDS Naturals, Sequences, SequencesExt, TLC
CONSTANT P
VARIABLE q
Init == q = << >>
Next == Len(q) < 2 /\ \E p \in P: q' = Append(q, <<p>>)
Perms == Permutations(P)
TypeOK == FoldLeft(LAMBDA acc,e: Append(acc,e), <<>>, q) = q
====";
    for backend in active_backends(&["auto", "interp", "jit", "rustc"]) {
        let r = fold_report(packed, "INVARIANT Inv\nCHECK_DEADLOCK FALSE", backend, 0);
        assert_counts(&r, 4, 4, 4);
        let r = fold_report(
            interned,
            "CONSTANT P = {p1, p2}\nINVARIANT TypeOK\nSYMMETRY Perms\nCHECK_DEADLOCK FALSE",
            backend,
            0,
        );
        assert_counts(&r, 5, 4, 3);
    }
}

#[test]
fn ordered_folds_walk_sparse_sets_masks_and_function_domains() {
    let sparse = r"---- MODULE Spread ----
EXTENDS Naturals, FiniteSetsExt
VARIABLE s
Init == \E i \in 1..65 : s = {i, 100}
Next == UNCHANGED s
Keep(e,a) == a \cup {e}
Inv == FoldSet(Keep, {}, s) = s
====";
    let function = r"---- MODULE FoldGraphs ----
EXTENDS Naturals, Functions, SequencesExt, TLC
VARIABLE f
Init == f \in [{5,2} -> {1,2}]
Next == UNCHANGED f
Op(e,a) == a*10+e
Inv == /\ FoldFunction(Op, 0, f) = f[2]*10+f[5]
       /\ FoldSeq(Op, 0, f) = f[2]*10+f[5]
       /\ FoldFunctionOnSet(Op, 0, f, {5}) = f[5]
====";
    let fields = r"---- MODULE Fields ----
EXTENDS Naturals, TLC, Functions, FiniteSetsExt
VARIABLE x
Init == x = 1
Next == x' = 3-x
Op(e,a) == a*10+e
Inv == /\ FoldFunction(Op, 0, [z |-> 1, a |-> x]) = 10*x+1
       /\ FoldSet(LAMBDA e,a: 10*a+(IF e THEN x ELSE 3), 0, BOOLEAN) = 30+x
====";
    for backend in active_backends(&["auto", "interp", "jit", "rustc"]) {
        for (spec, generated, distinct, depth) in
            [(sparse, 130, 65, 1), (function, 8, 4, 1), (fields, 3, 2, 2)]
        {
            let r = fold_report(spec, "INVARIANT Inv", backend, 0);
            assert_counts(&r, generated, distinct, depth);
        }
    }
}

#[test]
fn ordered_folds_stop_on_the_first_failing_key_or_copy() {
    for (expr, exit, kind) in [
        (
            "FoldFunctionOnSet(LAMBDA e,a: e+a, 0, <<1,2>>, {x+1,3})",
            75,
            "next_evaluation",
        ),
        ("FoldBag(+, 0, <<2,x>>)", 255, "next_evaluation"),
        ("FoldBag(+, 0, <<TRUE>>)", 255, "next_evaluation"),
        ("FoldFunctionOnSet(+, 0, <<2>>, x)", 255, "next_evaluation"),
        ("FoldSeq(+, 0, x)", 255, "next_evaluation"),
        ("FoldRight(+, x, 0)", 255, "next_evaluation"),
        ("FoldLeft(+, 2147483646, <<1,1,x>>)", 255, "int_overflow"),
    ] {
        let spec = format!(
            "---- MODULE Fault ----\nEXTENDS Integers, Sequences, SequencesExt, Functions, TLC, BagsExt\nVARIABLE x\nInit == x = 0\nNext == x' = {expr}\n===="
        );
        for backend in active_backends(&["auto", "interp", "jit", "rustc"]) {
            let r = fold_report(&spec, "", backend, exit);
            assert_eq!(r["error"]["kind"], kind, "{r}");
            assert_eq!(r["error"]["action"], "Next");
            assert_counts(&r, 1, 1, 1);
            let steps = r["trace"].as_array().unwrap();
            assert_eq!(steps.len(), 1);
            assert_eq!(steps[0]["vars"], json!({"x":0}));
        }
    }
}

#[test]
fn ordered_folds_decline_ambiguous_bag_order_and_intermediate_overflow() {
    for expr in [
        "FoldBag(LAMBDA a,k: 10*a+k, 0, (2 :> 1) @@ (1 :> 2))",
        "FoldBag(+, 2147483647, ((-1) :> 1) @@ (1 :> 1))",
    ] {
        let spec = format!(
            "---- MODULE Ambiguous ----\nEXTENDS Integers, TLC, BagsExt\nVARIABLE x\nInit == x = 0\nNext == x' = {expr}\n===="
        );
        for backend in active_backends(&["auto", "interp", "jit", "rustc"]) {
            let r = fold_report(&spec, "", backend, 1);
            assert_eq!(r["result"], "stopped");
            assert_eq!(r["error"]["reason"], "unsupported");
            assert!(r["stats"].is_null() && r["trace"].is_null());
        }
    }
}

const FINITE_CONFIG: &str = "CONSTANT a = a\nINIT Init\nNEXT Next\nINVARIANT Inv";
const SYMBOL_STEP: &str = r#"IF x = a THEN "a" ELSE a"#;
const INTEGER_STEP: &str = "IF x = a THEN 0 ELSE IF x = 0 THEN 1 ELSE a";
const RECORD: &str = "[a |-> 0, b |-> 0]";
const UPDATE: &str = "[x EXCEPT ![a] = 1]";

fn finite_body(init: &str, next: &str, flag: &str, invariant: &str) -> String {
    format!(
        r"EXTENDS Naturals, Sequences
CONSTANT a
VARIABLES x, y
Init == x = {init} /\ y = FALSE
Next == x' = ({next}) /\ y' = ({flag})
Inv == {invariant}"
    )
}

#[test]
fn cpu_modes_keep_the_exit_code_and_the_exact_trace() {
    let cases = [
        (
            finite_body("a", INTEGER_STEP, "y", "<<x>> = <<a>>"),
            12,
            vec!["a", "0"],
        ),
        (
            finite_body("a", SYMBOL_STEP, "y", r"x = a \/ x.k = 1"),
            76,
            vec!["a", r#""a""#],
        ),
        (finite_body(RECORD, UPDATE, "y", "TRUE"), 75, vec![RECORD]),
        (
            finite_body("a", SYMBOL_STEP, r"x \in {1} \X {2}", "TRUE"),
            75,
            vec!["a", r#""a""#],
        ),
    ];
    let mut modes: Vec<(&str, &[&str])> = active_backends(&["auto", "jit", "rustc"])
        .into_iter()
        .map(|b| (b, &[][..]))
        .collect();
    modes.push(("jit", &["--compact", "1024"]));
    modes.push(("jit", &["--spill", "spill", "--spill-ram", "256M"]));
    for (source, exit, states) in cases {
        let dir = tempfile::tempdir().unwrap();
        fs::write(
            dir.path().join("Step.tla"),
            format!("---- MODULE Step ----\n{source}\n====\n"),
        )
        .unwrap();
        fs::write(dir.path().join("Step.cfg"), FINITE_CONFIG).unwrap();
        fs::create_dir(dir.path().join("spill")).unwrap();
        for &(backend, storage) in &modes {
            let output = tier0(&[
                "check",
                "Step.tla",
                "--cpu",
                "--threads",
                "1",
                "--cpu-backend",
                backend,
                "--json",
            ])
            .current_dir(dir.path())
            .args(storage)
            .env("WARPSPEC_NO_GPU", "1")
            .env("WARPSPEC_CACHE_DIR", cache_dir())
            .output()
            .unwrap();
            let report = json(&output);
            assert_eq!(
                output.status.code(),
                Some(exit),
                "{backend} {storage:?} {report}"
            );
            assert_eq!(report["exit_code"], exit);
            let trace = report["trace"].as_array().expect("counterexample");
            assert_eq!(trace.len(), states.len());
            for (i, (state, x)) in trace.iter().zip(&states).enumerate() {
                assert_eq!(state["state"], i + 1);
                assert_eq!(
                    state["action"],
                    if i == 0 { "Initial predicate" } else { "Next" }
                );
                // the TLA rendering distinguishes the model value from the string
                assert_eq!(state["tla"], json!({"x": x, "y": "FALSE"}));
            }
        }
    }
}

#[derive(Clone, Copy)]
enum BuiltinCompiled {
    Exact,
    MayDecline,
}

fn builtin_matrix(name: &str, body: &str, exit: i32, counts: [u64; 3]) {
    check_builtin_matrix(name, body, exit, counts, 0, BuiltinCompiled::Exact);
}

fn check_builtin_matrix(
    name: &str,
    body: &str,
    exit: i32,
    counts: [u64; 3],
    witness: u64,
    compiled: BuiltinCompiled,
) {
    let dir = tempfile::tempdir().unwrap();
    let tla = format!("{name}.tla");
    fs::write(
        dir.path().join(&tla),
        format!("---- MODULE {name} ----\n{body}\n====\n"),
    )
    .unwrap();
    fs::write(
        dir.path().join(format!("{name}.cfg")),
        "INIT Init\nNEXT Next\n",
    )
    .unwrap();
    for backend in active_backends(&["jit", "rustc", "auto", "interp"]) {
        for storage in ["exact", "compact", "spill"] {
            if backend == "interp" && storage != "exact" {
                continue;
            }
            let mut cmd = tier0(&[
                "check",
                &tla,
                "--cpu",
                "--threads",
                "1",
                "--json",
                "--cpu-backend",
                backend,
            ]);
            cmd.current_dir(dir.path())
                .env("WARPSPEC_CACHE_DIR", cache_dir());
            if backend == "auto" && storage == "exact" {
                cmd.env("WARPSPEC_CODE_CACHE_MAX", "0");
            }
            if storage != "exact" {
                cmd.args(["--compact", "64"]);
            }
            if storage == "spill" {
                cmd.args(["--spill", &format!("spill-{backend}"), "--spill-ram", "0"]);
            }
            let out = cmd.output().unwrap();
            let report = json(&out);
            let context = format!("{name} {backend} {storage} {report}");
            if report["result"] == "stopped"
                && matches!(compiled, BuiltinCompiled::MayDecline)
                && (matches!(backend, "jit" | "rustc") || storage != "exact")
            {
                assert_eq!(out.status.code(), Some(1), "{context}");
                assert_eq!(report["exit_code"], 1, "{context}");
                assert_eq!(report["error"]["reason"], "unsupported", "{context}");
                for field in ["stats", "trace", "violation"] {
                    assert!(report[field].is_null(), "{context}");
                }
                continue;
            }
            assert_eq!(out.status.code(), Some(exit), "{context}");
            assert_eq!(report["exit_code"], exit, "{context}");
            assert_eq!(
                report["result"],
                match exit {
                    0 => "ok",
                    11 => "deadlock",
                    _ => "error",
                },
                "{context}"
            );
            if backend != "auto" {
                assert_eq!(report["cpu_backend"], backend, "{context}");
            }
            if exit == 11 {
                let trace = report["trace"].as_array().unwrap();
                let states: Vec<_> = trace.iter().map(|state| &state["vars"]).collect();
                assert_eq!(
                    states,
                    [&json!({"x": 0}), &json!({"x": witness})],
                    "{context}"
                );
            }
            if !matches!(exit, 0 | 11) {
                assert_eq!(report["error"]["kind"], "next_evaluation", "{context}");
                assert_eq!(
                    report["trace"][0]["vars"],
                    json!({"x": witness}),
                    "{context}"
                );
            }
            let stats = if exit == 0 {
                &report["stats"]
            } else if report["compiled_bfs"].is_null() {
                &report["stopped_bfs"]
            } else {
                &report["compiled_bfs"]
            };
            assert_eq!(
                json!([stats["generated"], stats["distinct"], stats["depth"]]),
                json!(counts),
                "{context}"
            );
        }
    }
}

#[test]
fn predicates_on_every_cpu_backend_and_storage() {
    builtin_matrix(
        "Predicates",
        r#"EXTENDS Naturals, Functions, SequencesExt, Sequences, Graphs
VARIABLE x
G == [node |-> 0..3, edge |-> {<<0,1>>, <<1,2>>, <<2,1>>, <<3,3>>}]
Init == x \in 0..3
Next == /\ IsPrefix(<<>>, <<x>>)
        /\ IsPrefix(<<x>>, <<x,1>>)
        /\ ~IsPrefix(<<x,1>>, <<x>>)
        /\ ~IsPrefix(<<x,1>>, <<x,2>>)
        /\ IsPrefix("ab", "abc")
        /\ IsPrefix(IF x = 1 THEN "ab" ELSE "", "abc")
        /\ ~IsPrefix("ab", IF x = 0 THEN "ac" ELSE "a")
        /\ ~IsPrefix(<<x,TRUE>>, <<4,2>>)
        /\ IsPrefix(IF x = 1 THEN <<x>> ELSE <<>>, <<x,2>>)
        /\ IsInjective(<<>>)
        /\ IsInjective([i \in {} |-> x])
        /\ IsInjective(<<x,4>>)
        /\ ~IsInjective(<<x,4,x>>)
        /\ ~IsInjective([a : {x}, b : {x}])
        /\ IsInjective([a : {x}, b : {4}])
        /\ (IsInjective(IF x = 0 THEN <<>> ELSE <<0,x,2>>) = (x # 2))
        /\ IsInjective([i \in {2,5} |-> x+i])
        /\ ~IsInjective([a |-> x, b |-> x])
        /\ (CHOOSE f \in [1..2 -> {x,4}] : IsInjective(f)) = <<x,4>>
        /\ (AreConnectedIn(x,2,G) = (x # 3))
        /\ (AreConnectedIn(x,0,G) = (x = 0))
        /\ AreConnectedIn(x,x,G)
        /\ ~AreConnectedIn(4,4,G)
        /\ ~AreConnectedIn(x,x,[node |-> {}, edge |-> {}])
        /\ ~AreConnectedIn(x,4,[node |-> {x,4}, edge |-> {<<x,5>>,<<5,4>>}])
        /\ ~AreConnectedIn(x,4,[node |-> {x,4}, edge |-> {}])
        /\ ~AreConnectedIn(x,4,[node |-> {x,4}, edge |-> {1,2}])
        /\ x' = x"#,
        0,
        [8, 4, 1],
    );
    builtin_matrix(
        "Undirected",
        r#"EXTENDS Naturals, UndirectedGraphs
VARIABLE x
G == [node |-> 0..3, edge |-> {{0},{0,1},{1,2}}]
ASSUME AreConnectedIn(2,0,[node |-> 0..2, edge |-> {{0,1},{1,2}}])
Init == /\ x \in 0..3
        /\ AreConnectedIn(0,2,G)
Next == /\ (AreConnectedIn(2,x,G) = (x # 3))
        /\ AreConnectedIn(x,x,G)
        /\ x' = x"#,
        0,
        [8, 4, 1],
    );
    builtin_matrix(
        "Permuted",
        r#"EXTENDS Naturals, Sequences, FiniteSets
VARIABLE x
Perm(S) == LET p[s \in SUBSET S] ==
                 IF s = {} THEN {<<>>}
                 ELSE LET f == [i \in s |-> {Append(q,i) : q \in p[s \ {i}]}]
                      IN UNION {f[i] : i \in s}
           IN p[S]
Init == x \in SUBSET {1,2,3}
Next == /\ Cardinality(Perm(x)) = (IF Cardinality(x) = 3 THEN 6 ELSE IF Cardinality(x) = 2 THEN 2 ELSE 1)
        /\ x' = x"#,
        0,
        [16, 8, 1],
    );
    for (name, expression, exit) in [
        ("BadPrefix", "IsPrefix(x, <<>>)", 255),
        ("BadSequence", "IsPrefix(<<>>, x)", 255),
        ("BadDomain", r"IsPrefix(<<x>>, [i \in {2} |-> i])", 255),
        ("BadImage", r"IsPrefix(<<x>>, [i \in {2} |-> x])", 255),
        ("MixedSequences", r#"IsPrefix("a", <<x>>)"#, 255),
        ("BadFunction", "IsInjective(x)", 255),
        ("MixedPrefix", r#"IsPrefix(<<x>>, <<"x">>)"#, 75),
    ] {
        builtin_matrix(
            name,
            &format!(
                r#"EXTENDS SequencesExt, Functions
VARIABLE x
Init == x = 0
Next == /\ {expression}
        /\ x' = x"#
            ),
            exit,
            [1, 1, 1],
        );
    }

    for (name, expression, exit, compiled) in [
        (
            "NonRecordSet",
            "IsInjective({x})",
            255,
            BuiltinCompiled::Exact,
        ),
        (
            "MixedFunction",
            r#"IsInjective(<<x,"x">>)"#,
            75,
            BuiltinCompiled::Exact,
        ),
        (
            "MixedConstructor",
            r#"~IsInjective([i \in {1,2,3} |-> IF i=3 THEN "a" ELSE 1])"#,
            75,
            BuiltinCompiled::MayDecline,
        ),
        (
            "MixedTupleMerge",
            r#"~IsInjective(1:>1 @@ 2:>1 @@ 3:>"a")"#,
            75,
            BuiltinCompiled::MayDecline,
        ),
        (
            "MixedIntMerge",
            r#"~IsInjective(5:>"x" @@ 2:>x @@ 3:>x)"#,
            75,
            BuiltinCompiled::MayDecline,
        ),
        (
            "MixedStringMerge",
            r#"~IsInjective("b":>x @@ "c":>x @@ "a":>"x")"#,
            0,
            BuiltinCompiled::MayDecline,
        ),
        (
            "RecordSetLet",
            "LET R == [a : {x}, b : {4}] IN IsInjective(R)",
            0,
            BuiltinCompiled::Exact,
        ),
    ] {
        check_builtin_matrix(
            name,
            &format!(
                "EXTENDS Functions, TLC\nVARIABLE x\nInit == x = 0\nNext == ({expression}) /\\ x' = x"
            ),
            exit,
            [if exit == 0 { 2 } else { 1 }, 1, 1],
            0,
            compiled,
        );
    }
    check_builtin_matrix(
        "RecordSetIf",
        "EXTENDS Functions\nVARIABLE x\nInit == x = 0\n\
         Next == IsInjective(IF x=0 THEN [a : {x}, b : {4}] ELSE [a : {x}, b : {x}]) /\\ x' = 1",
        11,
        [2, 2, 2],
        1,
        BuiltinCompiled::Exact,
    );

    for (name, expression, exit, counts, witness, compiled) in [
        (
            "DynamicPrefix",
            r#"IsPrefix(IF x=0 THEN "a" ELSE <<1>>, IF x=0 THEN "ab" ELSE <<1,2>>)"#,
            0,
            [4, 2, 1],
            0,
            BuiltinCompiled::MayDecline,
        ),
        (
            "EmptyPrefix",
            r#"IsPrefix(<<>>, IF x=0 THEN <<1>> ELSE "a")"#,
            255,
            [3, 2, 1],
            1,
            BuiltinCompiled::MayDecline,
        ),
        (
            "EmptyPrefixOnSequences",
            r#"IsPrefix(<<>>, IF x=0 THEN <<1>> ELSE <<TRUE,"a">>)"#,
            0,
            [4, 2, 1],
            0,
            BuiltinCompiled::MayDecline,
        ),
        (
            "IntegerPrefix",
            "IsPrefix(0, <<1,2>>)",
            255,
            [2, 2, 1],
            0,
            BuiltinCompiled::Exact,
        ),
    ] {
        check_builtin_matrix(
            name,
            &format!(
                "EXTENDS SequencesExt\nVARIABLE x\nInit == x \\in {{0,1}}\nNext == {expression} /\\ x' = x"
            ),
            exit,
            counts,
            witness,
            compiled,
        );
    }

    for (module, edge) in [("Graphs", r#"<<2,"a">>"#), ("UndirectedGraphs", r#"{"a"}"#)] {
        for (index, graph) in [
            "[node |-> {0}]",
            "0",
            r"[i \in {2,3} |-> {x}]",
            r"[i \in {1,2} |-> {x}]",
            "[node |-> 2, edge |-> {}]",
            "[node |-> {0}, edge |-> 2]",
        ]
        .into_iter()
        .enumerate()
        {
            builtin_matrix(
                &format!("Malformed{module}{index}"),
                &format!(
                    "EXTENDS {module}\nVARIABLE x\nInit == x = 0\nNext == AreConnectedIn(x,x,{graph}) /\\ x' = x"
                ),
                255,
                [1, 1, 1],
            );
        }
        let graph = format!("[node |-> {{0,1,2}}, edge |-> {{{edge}}}]");
        check_builtin_matrix(
            &format!("Unreachable{module}"),
            &format!(
                "EXTENDS {module}\nVARIABLE x\nInit == x = 0\nNext == ~AreConnectedIn(0,1,{graph}) /\\ x' = x"
            ),
            75,
            [1, 1, 1],
            0,
            BuiltinCompiled::MayDecline,
        );
        builtin_matrix(
            &format!("Self{module}"),
            &format!(
                "EXTENDS {module}\nVARIABLE x\nInit == x = 0\nNext == AreConnectedIn(0,0,{graph}) /\\ x' = x"
            ),
            0,
            [2, 1, 1],
        );
    }
}

struct InitCase<'a> {
    name: &'static str,
    body: &'a str,
    cfg: &'static str,
}

const NO_VARIABLES: InitCase = InitCase {
    name: "NoVariables",
    body: "Init == TRUE\nNext == TRUE\nSpec == Init /\\ [][Next]_<<>>",
    cfg: "SPECIFICATION Spec",
};

const EMPTY_INIT: InitCase = InitCase {
    name: "EmptyInit",
    body: "VARIABLE x\nInit == x \\in {}\nNext == x' = x",
    cfg: "INIT Init\nNEXT Next",
};

const REPEATED: InitCase = InitCase {
    name: "Repeated",
    body: "VARIABLE x\nInit == (x = 0) \\/ (x = 0)\nNext == x' = (x + 1) % 2",
    cfg: "INIT Init\nNEXT Next",
};

const LATE_FAULT: InitCase = InitCase {
    name: "LateFault",
    body: "VARIABLE x\nInit == \\/ x = 1\n        \\/ x = 2\n        \\/ x = 1 \\div 0\nNext == x' = x",
    cfg: "INIT Init\nNEXT Next",
};

const FIRST_FAULT: InitCase = InitCase {
    name: "FirstFault",
    body: "VARIABLE x\nInit == x \\in {0, 1} /\\ 10 \\div x > 0\nNext == x' = x",
    cfg: "INIT Init\nNEXT Next",
};

const CONSTRAINT_FAULT: InitCase = InitCase {
    name: "ConstraintFault",
    body: "VARIABLE x\nInit == x \\in 0..2\nNext == x' = x\nKeep == 10 \\div (2 - x) > 0",
    cfg: "INIT Init\nNEXT Next\nCONSTRAINT Keep",
};

const PRUNED_FAILS: InitCase = InitCase {
    name: "PrunedFails",
    body: "VARIABLE x\nInit == x \\in 0..4\nNext == x' = x\nKeep == x \\in {1, 3}\nInv == x # 2",
    cfg: "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT Inv",
};

const PRUNED_PASSES: InitCase = InitCase {
    name: "PrunedPasses",
    body: "VARIABLE x\nInit == x \\in 0..4\nNext == x' = x\nKeep == x \\in {1, 3}\nInv == x < 5",
    cfg: "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT Inv",
};

fn write_init_case(c: &InitCase, dir: &Path) -> PathBuf {
    let spec = dir.join(format!("{}.tla", c.name));
    fs::write(
        &spec,
        format!(
            "---- MODULE {} ----\nEXTENDS Naturals, TLC\n{}\n====\n",
            c.name, c.body
        ),
    )
    .unwrap();
    fs::write(spec.with_extension("cfg"), format!("{}\n", c.cfg)).unwrap();
    spec
}

fn frozen_init(c: &InitCase) -> Arc<StartupSnapshot> {
    let dir = tempfile::tempdir().unwrap();
    let spec = write_init_case(c, dir.path());
    startup(
        &spec,
        &spec.with_extension("cfg"),
        RunConfig::recorded(Options::default(), Limits::default()),
        |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!("{}: expected a search", c.name)
            };
            Ok(Arc::clone(ready.snapshot().unwrap()))
        },
    )
    .unwrap()
}

fn collect_set_sources_in_block(block: &Block, out: &mut Vec<SetSource>) {
    for stmt in &block.stmts {
        collect_set_sources_in_stmt(stmt, out);
    }
}

fn collect_set_sources_in_stmt(stmt: &Stmt, out: &mut Vec<SetSource>) {
    match stmt {
        Stmt::Let {
            def: Def::Expr(CoreExpr::Set(set)),
            ..
        } => {
            out.push(set.source.clone());
            if let SetSource::Comprehension { body, .. } = &set.source {
                collect_set_sources_in_block(body, out);
            }
        }
        Stmt::If { then, els, .. } => {
            collect_set_sources_in_block(then, out);
            collect_set_sources_in_block(els, out);
        }
        Stmt::Fold { body, .. } => collect_set_sources_in_block(body, out),
        _ => {}
    }
}

fn collect_set_sources_in_action(action: &Action, out: &mut Vec<SetSource>) {
    match action {
        Action::Do(stmts, rest) => {
            for stmt in stmts {
                collect_set_sources_in_stmt(stmt, out);
            }
            collect_set_sources_in_action(rest, out);
        }
        Action::Choose(branches) => {
            for branch in branches {
                collect_set_sources_in_action(branch, out);
            }
        }
        Action::If { then, els, .. } => {
            collect_set_sources_in_action(then, out);
            collect_set_sources_in_action(els, out);
        }
        Action::ForEach { body, .. } => collect_set_sources_in_action(body, out),
        Action::Disabled | Action::Raise(_) | Action::Generate { .. } | Action::Found => {}
    }
}

#[test]
fn the_cli_gives_tlcs_answer_on_every_init_case() {
    // TLC's exit code and (generated, distinct), from `cargo xtask tlc probe`
    for (c, exit, counts) in [
        (&NO_VARIABLES, 0, Some((0, 0))),
        (&EMPTY_INIT, 0, Some((0, 0))),
        (&REPEATED, 0, Some((4, 2))),
        (&LATE_FAULT, 75, Some((2, 2))),
        (&FIRST_FAULT, 75, Some((0, 0))),
        (&CONSTRAINT_FAULT, 75, Some((3, 2))),
        (&PRUNED_FAILS, 12, None),
        (&PRUNED_PASSES, 0, Some((7, 2))),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let spec = write_init_case(c, dir.path());
        let out = tier0(&["check", "--json", spec.to_str().unwrap()])
            .env("WARPSPEC_CACHE_DIR", cache_dir())
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(exit), "{}: {out:?}", c.name);
        let r = json(&out);
        match counts {
            Some((generated, distinct)) => {
                // a search that failed has no totals, only the counts it reached
                let bfs = match (exit, r["cpu_backend"].as_str()) {
                    (0, _) => &r["stats"],
                    (_, Some("interp")) => &r["stopped_bfs"],
                    _ => &r["compiled_bfs"],
                };
                assert_eq!(bfs["generated"], generated, "{}: {r}", c.name);
                assert_eq!(bfs["distinct"], distinct, "{}: {r}", c.name);
            }
            None => {
                assert_eq!(r["violation"]["property"], "Inv", "{}: {r}", c.name);
                let rows = r["trace"].as_array().unwrap();
                assert_eq!(rows.len(), 1, "{}: {r}", c.name);
                assert_eq!(rows[0]["vars"]["x"], 2, "{}: {r}", c.name);
            }
        }
    }
}

#[test]
fn bitmask_filter_and_subset_folding_preserve_semantics_and_faults() {
    // 2-word record bitmask set (70 elements) with constant filter and SUBSET check
    let folded = InitCase {
        name: "MaskFold",
        body: r"VARIABLE s
M == [id: 0..69]
Init == s = {[id |-> 0], [id |-> 65]}
Next == \E x \in {m \in s : m.id >= 64} :
            \/ s' = s \cup {[id |-> x.id - 64]}
            \/ s' = s \cup {[id |-> 66]}
Inv == s \in SUBSET M",
        cfg: "INIT Init\nNEXT Next\nINVARIANT Inv",
    };
    let req = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
    // assert directly on the specialized CoreProgram that both folds fired
    {
        let snap = frozen_init(&folded);
        let input = snap.compiler_input(req).unwrap();
        let solved = analyze(&input, CompileOptions::default()).unwrap();
        let layout = infer_schema(solved).unwrap();
        assert!(
            matches!(
                &layout.plan().schema.vars[0].repr,
                VarRepr::BitSet { universe, .. } if universe.len() > 64
            ),
            "expected multi-word BitSet for s, got {:?}",
            layout.plan().schema.vars[0].repr
        );
        let spec = specialize(layout).unwrap();
        let mut sources = Vec::new();
        for slot in &spec.program().next {
            collect_set_sources_in_action(&slot.body, &mut sources);
        }
        assert!(
            sources.iter().any(|src| matches!(
                src,
                SetSource::Combine(SetOp::Intersect, _, CoreVal::Static(_))
            )),
            "expected constant Intersect mask in Next, got {sources:?}"
        );
        assert!(
            !sources
                .iter()
                .any(|src| matches!(src, SetSource::Comprehension { .. })),
            "filter comprehension should have folded away: {sources:?}"
        );
        let inv = &spec.program().invariants[0].body;
        assert!(
            matches!(&inv.end, CoreEnd::Yield(CoreVal::Static(_)))
                && !inv
                    .stmts
                    .iter()
                    .any(|s| matches!(s, Stmt::Fold { .. } | Stmt::Check { .. })),
            "s \\in SUBSET M should fold to a static Boolean with no loop or check, got {inv:?}"
        );
    }
    // mixed BitSet + SparseSet integer variables: SparseSet filter must NOT fold to a static
    // Intersect mask because lower/rep/collect.rs does not give Sort::Int a bitmask universe here
    let mixed_sparse = InitCase {
        name: "MaskMixedSparse",
        body: r"VARIABLES b, sparse
Init == b = {0, 1} /\ sparse = {10, 15000}
Next == /\ b' = b \cup {2}
        /\ \E x \in {m \in sparse : m < 100} :
               sparse' = IF x < 12 THEN sparse \cup {x + 1} ELSE sparse",
        cfg: "INIT Init\nNEXT Next",
    };
    {
        let snap = frozen_init(&mixed_sparse);
        let input = snap.compiler_input(req).unwrap();
        let solved = analyze(&input, CompileOptions::default()).unwrap();
        let layout = infer_schema(solved).unwrap();
        assert!(
            matches!(layout.plan().schema.vars[0].repr, VarRepr::BitSet { .. }),
            "expected BitSet for b, got {:?}",
            layout.plan().schema.vars[0].repr
        );
        assert!(
            matches!(layout.plan().schema.vars[1].repr, VarRepr::SparseSet { .. }),
            "expected SparseSet for sparse, got {:?}",
            layout.plan().schema.vars[1].repr
        );
        let spec = specialize(layout).unwrap();
        let mut sources = Vec::new();
        for slot in &spec.program().next {
            collect_set_sources_in_action(&slot.body, &mut sources);
        }
        assert!(
            !sources.iter().any(|src| matches!(
                src,
                SetSource::Combine(SetOp::Intersect, _, CoreVal::Static(_))
            )),
            "SparseSet integer filter must not fold to a static Intersect mask: {sources:?}"
        );
    }
    // filter over a small 2-element set drawn from a 0..20 bitset universe: preserving the
    // tighter base cardinality (2 instead of 20) keeps the 3-tuple set map within MAX_UNROLL
    let tight_card = InitCase {
        name: "MaskTightCard",
        body: r"VARIABLES x, y, b, out
U == 0..20
F == {m \in {x, y} : m > 0}
Init == x \in {0, 1, 20} /\ y \in {0, 2, 20} /\ b = {0, 20} /\ out = FALSE
Next == /\ x' = x /\ y' = y /\ b' = b
        /\ out' = (<<1, 1, 1>> \in {<<a, p, c>> : a \in F, p \in F, c \in F})",
        cfg: "INIT Init\nNEXT Next",
    };
    {
        let snap = frozen_init(&tight_card);
        let input = snap.compiler_input(req).unwrap();
        let pkg = compile(&input, CompileOptions::default()).unwrap();
        assert!(pkg.lir().is_some());
    }
    // fault-raising filter predicate: member 0 faults at runtime and must NOT be folded away
    let fault_hit = InitCase {
        name: "MaskFaultHit",
        body: r"VARIABLE s
Init == s = {0, 2}
Next == s' = {m \in s : 10 \div m > 0}",
        cfg: "INIT Init\nNEXT Next",
    };
    // fault-possible universe (0 in {0, 1, 2}) where runtime set avoids 0: must fall back cleanly
    let fault_avoided = InitCase {
        name: "MaskFaultAvoided",
        body: r"VARIABLE s
Init == s = {1, 2} \/ s = {1}
Next == s' = {m \in s : 10 \div m > 0}",
        cfg: "INIT Init\nNEXT Next",
    };
    for (case, expected_exit) in [
        (&folded, 0),
        (&mixed_sparse, 0),
        (&tight_card, 0),
        (&fault_hit, 255),
        (&fault_avoided, 0),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let spec = write_init_case(case, dir.path());
        let mut results = Vec::new();
        for backend in ["jit", "interp"] {
            let out = warpspec(&[
                "check",
                "--json",
                "--cpu-backend",
                backend,
                spec.to_str().unwrap(),
            ])
            .env("WARPSPEC_CACHE_DIR", cache_dir())
            .output()
            .unwrap();
            assert_eq!(
                out.status.code(),
                Some(expected_exit),
                "{} ({backend}): {out:?}",
                case.name
            );
            let r = json(&out);
            results.push(r);
        }
        if expected_exit == 0 {
            assert_eq!(
                results[0]["stats"]["distinct"], results[1]["stats"]["distinct"],
                "{}",
                case.name
            );
            assert_eq!(
                results[0]["stats"]["generated"], results[1]["stats"]["generated"],
                "{}",
                case.name
            );
            assert_eq!(results[0]["result"], "ok", "{}", case.name);
        }
    }
}

#[test]
fn dependent_initial_bindings_leave_room_for_independent_loops() {
    let dir = tempfile::tempdir().unwrap();
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE";
    // TLC counts every initial candidate, including those dropped by Limit
    for (name, body, cfg, initial, distinct) in [
        (
            "InitSpeculativeBurn",
            r"VARIABLES a, b, c
Init == a \in 1..2 /\ b \in 1..200 /\ c \in 1..200 /\ a = 1
Next == UNCHANGED <<a, b, c>>",
            cfg,
            40_000,
            40_000,
        ),
        (
            "InitShareRetryBurn",
            r"VARIABLES a, b, c, d, e, f, g
Init == a \in 1..2 /\ b \in 1..8 /\ c \in 1..8 /\ d \in 1..8
                   /\ e \in 1..8 /\ f \in 1..8 /\ g \in 1..8 /\ a = 1
Next == UNCHANGED <<a, b, c, d, e, f, g>>",
            cfg,
            262_144,
            262_144,
        ),
        (
            "InitConstraintBurn",
            r"VARIABLES a, b, c
Init == a \in 1..2 /\ b \in 1..200 /\ c \in 1..200
Limit == a = 1
Next == UNCHANGED <<a, b, c>>",
            "INIT Init\nNEXT Next\nCONSTRAINT Limit\nCHECK_DEADLOCK FALSE",
            80_000,
            40_000,
        ),
        // the first trial spends its allowance on an unreachable branch.
        // with static members, the fallback never visits that branch
        (
            "FalseBranch",
            r"VARIABLES a, b, c
Init == a \in 1..257 /\ IF a % 300 = 0 THEN b \in 1..250 /\ c \in 1..250 /\ a = 1 ELSE b = 0 /\ c = 0
Next == UNCHANGED <<a, b, c>>",
            cfg,
            257,
            257,
        ),
    ] {
        let spec = write_init_case(&InitCase { name, body, cfg }, dir.path());
        let out = warpspec(&[
            "check",
            "--cpu",
            "--cpu-backend",
            "jit",
            "--threads",
            "1",
            "--json",
            "--cache-dir",
            dir.path().to_str().unwrap(),
            spec.to_str().unwrap(),
        ])
        .output()
        .unwrap();
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{name}: {v}");
        assert_eq!(v["result"], "ok", "{name}: {v}");
        assert_eq!(v["cpu_backend"], "jit", "{name}: {v}");
        let stats = &v["stats"];
        assert_eq!(stats["init_generated"], initial, "{name}: {v}");
        assert_eq!(stats["generated"], initial + distinct, "{name}: {v}");
        assert_eq!(stats["distinct"], distinct, "{name}: {v}");
        assert_eq!(stats["depth"], 1, "{name}: {v}");
    }
}
