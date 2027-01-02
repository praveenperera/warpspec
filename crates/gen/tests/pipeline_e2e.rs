//! CLI answers pinned against TLC with one worker
use serde_json::{Value, json};
use std::{path::PathBuf, process::Command, sync::OnceLock};

fn binary() -> &'static PathBuf {
    static BIN: OnceLock<PathBuf> = OnceLock::new();
    BIN.get_or_init(|| {
        let build = Command::new(env!("CARGO"))
            .args([
                "build",
                "--locked",
                "--bin",
                "warpspec",
                "--message-format=json",
            ])
            .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
            .output()
            .unwrap();
        assert!(
            build.status.success(),
            "{}",
            String::from_utf8_lossy(&build.stderr)
        );
        String::from_utf8(build.stdout)
            .unwrap()
            .lines()
            .filter_map(|s| serde_json::from_str::<Value>(s).ok())
            .find_map(|v| v["executable"].as_str().map(PathBuf::from))
            .unwrap()
    })
}

fn cut(extra: &str) -> String {
    format!(
        "---- MODULE Cut ----\nEXTENDS Naturals, TLC, TLCExt\n{extra}\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 3\nP == [](x < 2)\nKeep == x < 2\nStep == x' < 2\nInv == x < 2\nLive == <> (x = 2)\nShow == [count |-> x]\nPost == PrintT(TLCGet(\"distinct\"))\n====\n"
    )
}

fn run(extra: &str, cfg: &str, backend: &str, exit: i32) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Cut.tla");
    std::fs::write(&spec, cut(extra)).unwrap();
    std::fs::write(
        spec.with_extension("cfg"),
        format!("INIT Init\nNEXT Next\n{cfg}\n"),
    )
    .unwrap();
    let mut cmd = Command::new(binary());
    cmd.arg("check").arg(spec).arg("--json");
    if backend == "gpu" {
        cmd.arg("--gpu");
    } else {
        cmd.args(["--cpu", "--cpu-backend", backend]);
    }
    let out = cmd.output().unwrap();
    assert_eq!(out.status.code(), Some(exit), "{backend} {cfg}: {out:?}");
    serde_json::from_slice(&out.stdout).unwrap()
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
    for backend in ["auto", "jit", "rustc"] {
        let pass = run("", "", backend, 0);
        assert_answered_by(&pass, backend);
        assert_counts(&pass, 4, 3, 3);
        for (cfg, name, distinct) in [
            ("PROPERTY P", "P", 3),
            ("CONSTRAINT Keep\nINVARIANT Inv", "Inv", 2),
            ("ACTION_CONSTRAINT Step\nINVARIANT Inv", "Inv", 2),
        ] {
            let r = run("", cfg, backend, 12);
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
    std::fs::write(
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
        std::fs::write(
            &spec,
            format!("---- MODULE Assignments ----\nEXTENDS Integers\nVARIABLE x\n{body}\n===="),
        )
        .unwrap();
        for backend in ["jit", "rustc", "auto", "interp"] {
            let out = Command::new(binary())
                .args(["check", "--json", "--cpu", "--cpu-backend", backend])
                .arg(&spec)
                .output()
                .unwrap();
            let result: Value = serde_json::from_slice(&out.stdout).unwrap();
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
    std::fs::write(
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
        std::fs::write(&spec, tla).unwrap();
        for backend in ["jit", "rustc", "auto"] {
            let out = Command::new(binary())
                .args(["check", "--json", "--cpu", "--cpu-backend", backend])
                .arg(&spec)
                .output()
                .unwrap();
            let result: Value = serde_json::from_slice(&out.stdout).unwrap();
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
    for (backend, exit) in [("auto", 13), ("jit", 1), ("rustc", 1), ("gpu", 1)] {
        // no compiled search fixes the order of a read of TLC's statistics
        let extra = "ASSUME PrintT(\"once\")\nLevel == TLCGet(\"level\") < 9";
        let r = run(extra, "INVARIANT Level\nPROPERTY Live", backend, exit);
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
    for backend in ["jit", "rustc"] {
        let pass = run("", "POSTCONDITION Post", backend, 0);
        assert_eq!(pass["cpu_backend"], backend);
        assert_eq!(pass["prints"], json!(["3"]));
        let r = run(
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
    let failed = run(post, "POSTCONDITION Bad", "jit", 10);
    assert_eq!(failed["result"], "violation");
    assert_eq!(failed["violation"]["kind"], "postcondition");
    let earlier = run(post, "INVARIANT Inv\nPOSTCONDITION Bad", "jit", 12);
    assert_eq!(earlier["violation"]["property"], "Inv");
    let missing = run("", "POSTCONDITION Missing", "jit", 255);
    assert_eq!(missing["result"], "error");
}

#[test]
fn stopped_without_snapshot_preserves_startup_output() {
    for backend in ["jit", "rustc", "gpu"] {
        let r = run(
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
    let r = run("", "PROPERTY Live\nALIAS Show", "auto", 13);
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
    let spec = dir.path().join("BigFnSet.tla");
    std::fs::write(
        &spec,
        "---- MODULE BigFnSet ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 3\nInvBig == \\E f \\in [1..4 -> 1..9] : f[1] = x + 1\n====\n",
    )
    .unwrap();
    std::fs::write(
        spec.with_extension("cfg"),
        "INIT Init\nNEXT Next\nINVARIANT InvBig\n",
    )
    .unwrap();
    let run_backend = |backend: &str, exit: i32| -> Value {
        let out = Command::new(binary())
            .args(["check", "--json", "--cpu", "--cpu-backend", backend])
            .arg(&spec)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(exit), "{backend}: {out:?}");
        serde_json::from_slice(&out.stdout).unwrap()
    };

    let auto = run_backend("auto", 0);
    assert_eq!(auto["cpu_backend"], "interp");
    assert_counts(&auto, 4, 3, 3);
    assert_eq!(auto["backend"], "cpu");
    assert!(auto.get("decline").is_none());

    for backend in ["jit", "rustc"] {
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
    std::fs::write(
        &spec,
        "---- MODULE InitInv ----\nEXTENDS Naturals\nVARIABLE x\nInit == x \\in 0..4\nNext == UNCHANGED x\nInv == x # 3\n====\n",
    )
    .unwrap();
    std::fs::write(
        spec.with_extension("cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();
    for backend in ["auto", "jit", "rustc", "interp"] {
        let out = Command::new(binary())
            .args(["check", "--json", "--cpu", "--cpu-backend", backend])
            .arg(&spec)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(12), "{backend}: {out:?}");
        let r: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(r["violation"]["property"], "Inv");
        assert_eq!(r.get("stats"), Some(&Value::Null), "{backend}: {r}");
    }
    let out = Command::new(binary())
        .args(["check"])
        .arg(&spec)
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
    std::fs::write(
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
    std::fs::write(
        seen_spec.with_extension("cfg"),
        "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
    )
    .unwrap();
    for backend in ["auto", "jit", "rustc", "interp"] {
        let out = Command::new(binary())
            .args(["check", "--json", "--cpu", "--cpu-backend", backend])
            .arg(&seen_spec)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(0), "{backend}: {out:?}");
        let r: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(r["result"], "ok", "{backend}: {r}");
        assert_answered_by(&r, backend);
        assert_eq!(r["stats"]["distinct"], 2, "{backend}: {r}");
        assert_eq!(r["stats"]["generated"], 4, "{backend}: {r}");
    }

    // Non-scalar invariant violation decodes through compiled trace replay
    let inv_spec = dir.path().join("NonScalarInv.tla");
    std::fs::write(
        &inv_spec,
        "---- MODULE NonScalarInv ----\n\
         VARIABLES s, rec, flags\n\
         Init == s = \"start\" /\\ rec = [count |-> 0, label |-> \"red\"] /\\ flags = {1, 3}\n\
         Next == s' = \"bad\" /\\ rec' = [count |-> 1, label |-> \"blue\"] /\\ flags' = {2}\n\
         Inv == s # \"bad\"\n\
         ====\n",
    )
    .unwrap();
    std::fs::write(
        inv_spec.with_extension("cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();
    let mut interp_trace: Option<Value> = None;
    for backend in ["interp", "auto", "jit", "rustc"] {
        let out = Command::new(binary())
            .args(["check", "--json", "--cpu", "--cpu-backend", backend])
            .arg(&inv_spec)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(12), "{backend}: {out:?}");
        let r: Value = serde_json::from_slice(&out.stdout).unwrap();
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
    std::fs::write(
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
    std::fs::write(
        pruned_spec.with_extension("cfg"),
        "INIT Init\nNEXT Next\nCONSTRAINT C\nINVARIANT Inv\n",
    )
    .unwrap();
    let mut pruned_interp_trace: Option<Value> = None;
    for backend in ["interp", "auto", "jit", "rustc"] {
        let out = Command::new(binary())
            .args(["check", "--json", "--cpu", "--cpu-backend", backend])
            .arg(&pruned_spec)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(12), "{backend}: {out:?}");
        let r: Value = serde_json::from_slice(&out.stdout).unwrap();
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
    // no stored form bounds the join by the 64 elements a register may hold: 24 copies of q
    // fit where it has 2 elements, and overflow on the pruned successor where it has 3
    std::fs::write(
        &spec,
        "---- MODULE InvOverflow ----\n\
         EXTENDS Sequences, Integers\n\
         VARIABLES x, q\n\
         Init == x \\in 1..257 /\\ q = <<1, 2>>\n\
         Next == x' = x /\\ q' = IF x = 99 THEN Append(q, x * 1000000)\n\
         ELSE IF (Len(q) * x * 501) % 1000 < 2 THEN Append(q, x) ELSE q\n\
         Constraint == q[Len(q)] <= 2\n\
         Six(s) == s \\o s \\o s \\o s \\o s \\o s\n\
         Inv == Len(Six(q) \\o Six(q) \\o Six(q) \\o Six(q)) >= 48\n\
         ====\n",
    )
    .unwrap();
    std::fs::write(
        spec.with_extension("cfg"),
        "INIT Init\nNEXT Next\nCONSTRAINT Constraint\nINVARIANT Inv\n",
    )
    .unwrap();

    for backend in ["interp", "auto"] {
        let out = Command::new(binary())
            .args(["check", "--json", "--cpu", "--cpu-backend", backend])
            .arg(&spec)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(0), "{backend}: {out:?}");
        let r: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(r["result"], "ok", "{backend}: {r}");
        assert_eq!(r["cpu_backend"], "interp", "{backend}: {r}");
        assert_eq!(r["stats"]["distinct"], 257, "{backend}: {r}");
        assert_eq!(r["stats"]["generated"], 514, "{backend}: {r}");
    }

    for backend in ["jit", "rustc"] {
        let out = Command::new(binary())
            .args([
                "check",
                "--json",
                "--cpu",
                "--threads",
                "1",
                "--cpu-backend",
                backend,
            ])
            .arg(&spec)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(1), "{backend}: {out:?}");
        let r: Value = serde_json::from_slice(&out.stdout).unwrap();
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
    std::fs::write(&path, spec).unwrap();
    std::fs::write(
        path.with_extension("cfg"),
        format!("INIT Init\nNEXT Next\n{cfg}\n"),
    )
    .unwrap();
    let mut command = Command::new(binary());
    command.arg("check").arg(path).args([
        "--json",
        "--cpu",
        "--tlc-ints",
        "--cpu-backend",
        backend,
    ]);
    if backend == "auto" {
        command.arg("--cache-dir").arg(dir.path().join("cache"));
    }
    let out = command.output().unwrap();
    let r: Value = serde_json::from_slice(&out.stdout).unwrap();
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
    for backend in ["auto", "interp", "jit", "rustc"] {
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
    for backend in ["auto", "interp", "jit", "rustc"] {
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
    for backend in ["auto", "interp", "jit", "rustc"] {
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
        for backend in ["auto", "interp", "jit", "rustc"] {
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
        for backend in ["auto", "interp", "jit", "rustc"] {
            let r = fold_report(&spec, "", backend, 1);
            assert_eq!(r["result"], "stopped");
            assert_eq!(r["error"]["reason"], "unsupported");
            assert!(r["stats"].is_null() && r["trace"].is_null());
        }
    }
}

#[test]
fn cut_before_and_after_optimization() {
    use warpspec_gen::pipeline::{
        CompileRequest, CompileTarget, CompiledArtifact, EffectGrant,
        core_ir::verify_core,
        lower::lower_raw,
        passes::{analyze, lower, specialize},
        schema::infer_schema,
    };
    use warpspec_interp::{RunConfig, StartupOutcome, startup};
    use warpspec_lir::{
        interp::{Error, Interp, Sink, Value},
        ir::Int,
        traced::{Event, Outcome, TraceWalk},
    };

    #[derive(Default)]
    struct Edge(Option<(u64, Outcome)>);
    impl Sink for Edge {
        fn generated(&mut self) {
            panic!()
        }
        fn overflow(&mut self) {
            panic!()
        }
        fn emit(&mut self, _: Value) {
            panic!()
        }
        fn pruned(&mut self, _: u32) {
            panic!()
        }
        fn trace(&mut self, event: Event<'_>) -> Result<bool, Error> {
            let Event::Build {
                slot: 0,
                copies: 1,
                state: [x],
                outcome,
                ..
            } = event
            else {
                panic!("{event:?}")
            };
            assert!(self.0.replace((*x, outcome)).is_none());
            Ok(false)
        }
    }
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Cut.tla");
    let cfg = spec.with_extension("cfg");
    std::fs::write(&spec, cut("")).unwrap();
    for (checks, expected) in [
        ("", (0, 4, 3, false)),
        ("PROPERTY P", (12, 3, 3, false)),
        ("CONSTRAINT Keep\nINVARIANT Inv", (12, 3, 2, true)),
        ("ACTION_CONSTRAINT Step\nINVARIANT Inv", (12, 3, 2, true)),
    ] {
        std::fs::write(&cfg, format!("INIT Init\nNEXT Next\n{checks}\n")).unwrap();
        let snapshot = startup(
            &spec,
            &cfg,
            RunConfig::recorded(Default::default(), Default::default()),
            |out| {
                let StartupOutcome::Ready(ready) = out else {
                    panic!()
                };
                Ok(ready.snapshot().unwrap().clone())
            },
        )
        .unwrap();
        let input = snapshot
            .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                EffectGrant::Denied,
            )))
            .unwrap();
        let schema = infer_schema(analyze(&input, Default::default()).unwrap()).unwrap();
        let core = verify_core(specialize(schema).unwrap()).unwrap();
        let (CompiledArtifact::Verdict(raw), _) = lower_raw(&core).unwrap() else {
            panic!()
        };
        let package = lower(core).unwrap();
        let opt = package.lir().unwrap();
        assert!(!raw.meta.optimized && opt.meta.optimized);
        for model in [&raw, opt] {
            let it = Interp::new(model).unwrap();
            let state = |x: u64| Value::Array(vec![Value::int(Int::U64, x.into())]);
            let mut path = model.meta.init.clone();
            assert_eq!(path, [0]);
            let mut generated = model.meta.init_generated;
            let mut distinct = path.len();
            let (exit, pruned) = loop {
                let mut edge = Edge::default();
                it.call(
                    TraceWalk::Ordered.name(),
                    &mut [state(*path.last().unwrap())],
                    Some(&mut edge),
                )
                .unwrap();
                let (x, outcome) = edge.0.unwrap();
                generated += 1;
                if path.contains(&x) {
                    assert_eq!(outcome, Outcome::Kept);
                    break (0, false);
                }
                path.push(x);
                assert!(path.len() <= 3);
                match outcome {
                    Outcome::Kept => {
                        distinct += 1;
                        let code = it
                            .call("invariants_hold", &mut [state(x)], None)
                            .unwrap()
                            .bits()
                            .unwrap();
                        if code != 0 {
                            assert_eq!(code, 1);
                            break (12, false);
                        }
                    }
                    Outcome::Pruned { code: 1 } => break (12, true),
                    other => panic!("{other:?}"),
                }
            };
            assert_eq!(path, [0, 1, 2]);
            assert_eq!((exit, generated, distinct, pruned), expected, "{checks}");
        }
    }
}
