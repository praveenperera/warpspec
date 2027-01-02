//! What TLC does with the cfg's PROPERTIES before it computes any state. Setting up the
//! liveness checks (`Liveness.astToLive`) evaluates each constant part of a temporal formula
//! once, so a false Assert there stops TLC with exit 255 and no state, never an invariant
//! violation or a deadlock the search would meet first. Sorting the conjuncts by level
//! (`processConfigProps`) unfolds a call first, so a call that is a state predicate is named
//! by the operator called

use std::path::Path;
use std::process::Command;

use serde_json::json;

use crate::harness::{SelectCpu, cache_dir, json, run, stdout};
use crate::support::{BACKENDS, arg, write_spec};

/// The specs whose PROPERTY holds a false constant Assert, and TLC 2.19's answer for each:
/// exit 255 with "The first argument of Assert evaluated to FALSE" before any state. Without
/// it the search would stop on Inv at x = 2 (exit 12), on the deadlock at x = 1 (exit 11), or
/// pass
const SETUP: [(&str, &str); 3] = [
    (
        "SourceBadThenInv",
        r#"---- MODULE SourceBadThenInv ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Goal == <>[](x # 1 \/ Assert(FALSE,"expanded"))
Inv == x # 2
====
"#,
    ),
    (
        "ImplicitDeadlock",
        r#"---- MODULE ImplicitDeadlock ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x = 0 /\ x' = 1
Goal == <>[](x # 1 \/ Assert(FALSE,"deadlock atom"))
Inv == TRUE
====
"#,
    ),
    (
        "StartupAtomPass",
        r#"---- MODULE StartupAtomPass ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Goal == <>[](x # 1 \/ Assert(FALSE,"constant atom at startup"))
Inv == TRUE
====
"#,
    ),
];

const SETUP_CFG: &str = "INIT Init\nNEXT Next\nPROPERTY Goal\nINVARIANT Inv\n";

/// TLC stops each with exit 255 as it sets up the liveness checks, on both CPU backends, in
/// memory and with the liveness graph spilled, with no trace and no search
#[test]
fn a_false_constant_in_a_property_stops_before_the_search() {
    use super::temporal_shape::{Expected, check_temporal_case};
    check_temporal_case(
        r"\A i \in {}, q \in {IF FALSE THEN x ELSE Head(<<>>)} : FALSE",
        "",
        Expected::TemporalError,
    );
    check_temporal_case(
        r"\E q \in {IF FALSE THEN x ELSE 0} : <>(x = q)",
        "",
        Expected::Pass,
    );
    check_temporal_case(r"[]<>(\E q \in {x} : x = q)", "", Expected::Pass);
    check_temporal_case(r"Never(x)", "", Expected::Config);
    check_temporal_case(r"[](x >= 0) /\ Never(x)", "", Expected::Config);
    check_temporal_case(r"LET N(v) == FALSE IN N(x)", "", Expected::Config);
    check_temporal_case(r"Pick(x, FALSE)", "", Expected::Config);
    check_temporal_case(
        r"\A q \in {IF FALSE THEN x ELSE 1} : FALSE",
        "",
        Expected::Config,
    );
    check_temporal_case(r"Never(1)", "", Expected::Config);
    check_temporal_case(r"[](x >= 0) /\ FALSE", "", Expected::Config);
    check_temporal_case(r"\A q \in {x} : FALSE", "", Expected::InitialProperty);
    for name in ["C", "D", "K"] {
        check_temporal_case(&format!(r"[](x >= 0) /\ {name}"), "", Expected::Config);
    }
    check_temporal_case(
        r"\A q \in {IF TRUE THEN Head(<<>>) ELSE x} : FALSE",
        "",
        Expected::TemporalError,
    );
    check_temporal_case(
        r"\E q \in {IF FALSE THEN x ELSE 1} : <>(x = q)",
        "",
        Expected::Stutter,
    );
    check_temporal_case(r"\A i \in {}, q \in {x} : FALSE", "", Expected::Pass);
    check_temporal_case(
        r"\A i \in {}, q \in {Head(<<>>)} : FALSE",
        "",
        Expected::TemporalError,
    );
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    for b in BACKENDS {
        for (name, tla) in SETUP {
            let (p, f) = write_spec(dir.path(), name, tla, SETUP_CFG);
            for extra in [&[][..], &["--spill", spill, "--spill-ram", "0"]] {
                let mut args = vec![
                    "check",
                    arg(&p),
                    arg(&f),
                    "--cpu",
                    "--cpu-backend",
                    b,
                    "--json",
                ];
                args.extend(extra);
                let out = run(&args);
                let v = json(&out);
                let at = format!("{name} {b} {extra:?}: {v}");
                assert_eq!(out.status.code(), Some(255), "{at}");
                assert_eq!(v["result"], "error", "{at}");
                assert_eq!(v["error"]["kind"], "temporal_evaluation", "{at}");
                assert_eq!(v["error"]["property"], "Goal", "{at}");
                assert!(v["violation"].is_null(), "{at}");
                assert!(v["trace"].as_array().is_none_or(Vec::is_empty), "{at}");
                assert!(v["runner"]["stopped_bfs"].is_null(), "{at}");
            }
        }
    }
}

/// `Drop(a, b) == a` called with a state predicate is that predicate, which TLC checks on
/// the initial states as `Drop` (exit 13, "Property Drop is violated by the initial state",
/// x = 0)
const NAMED: &str = r"---- MODULE BareGuardArgs ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Drop(a,b) == a
Property == Drop(x = 1, x' = 0)
====
";

const NAMED_CFG: &str = "INIT Init\nNEXT Next\nPROPERTY Property\n";

/// `warpspec tlc` on `name` in `dir`, on `backend`
fn tlc(dir: &Path, name: &str, backend: &str) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .args(["tlc", "-workers", "1", name])
        .env("WARPSPEC_CACHE_DIR", cache_dir())
        .cpu_backend_env(backend)
        .env("WARPSPEC_NO_GPU", "1")
        .current_dir(dir)
        .output()
        .expect("run warpspec tlc")
}

/// TLC names the property `Drop`, in `check --json` in memory and spilled and as
/// `warpspec tlc`, on both CPU backends
#[test]
fn a_property_call_is_named_by_the_operator_it_unfolds_to() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    let (p, f) = write_spec(dir.path(), "BareGuardArgs", NAMED, NAMED_CFG);
    for b in BACKENDS {
        for extra in [&[][..], &["--spill", spill, "--spill-ram", "0"]] {
            let mut args = vec![
                "check",
                arg(&p),
                arg(&f),
                "--cpu",
                "--cpu-backend",
                b,
                "--json",
            ];
            args.extend(extra);
            let out = run(&args);
            let v = json(&out);
            let at = format!("{b} {extra:?}: {v}");
            assert_eq!(out.status.code(), Some(13), "{at}");
            assert_eq!(v["violation"]["kind"], "initial", "{at}");
            assert_eq!(v["violation"]["property"], "Drop", "{at}");
            let trace: Vec<_> = v["trace"]
                .as_array()
                .unwrap_or_else(|| panic!("a trace: {at}"))
                .iter()
                .map(|s| s["vars"].clone())
                .collect();
            assert_eq!(trace, [json!({"x": 0})], "{at}");
        }
        let out = tlc(dir.path(), "BareGuardArgs", b);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(13), "{b}: {text}");
        assert!(
            text.contains("Error: Property Drop is violated by the initial state:\nx = 0\n"),
            "{b}: {text}"
        );
    }
}

/// Constant leaves inside temporal properties that invoke `PrintT` or `IOExec` must be refused
/// cleanly without running their side effects during startup classification, tableau setup, or
/// translation (TLC prints `"leaked"` once at tableau setup for `<>PrintT("leaked")` (exit 0)
/// and `PrintT("leaked") \/ <>(x = 1)` (exit 77), so warpspec refuses rather than silently
/// dropping or replaying the effect)
#[test]
fn effectful_constant_property_leaves_never_run_effects_and_are_refused() {
    let dir = tempfile::tempdir().expect("temp dir");
    let print_specs = [
        (
            "ConstLeafPrint",
            r#"---- MODULE ConstLeafPrint ----
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == x' = IF x = 0 THEN 1 ELSE 0
Spec == Init /\ [][Next]_x
Prop == <>PrintT("leaked")
====
"#,
        ),
        (
            "ConstDisjPrint",
            r#"---- MODULE ConstDisjPrint ----
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == x' = IF x = 0 THEN 1 ELSE 0
Spec == Init /\ [][Next]_x
Prop == PrintT("leaked") \/ <>(x = 1)
====
"#,
        ),
        (
            "ConstSetupLeafPrint",
            r#"---- MODULE ConstSetupLeafPrint ----
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == x' = IF x = 0 THEN 1 ELSE 0
Spec == Init /\ [][Next]_x
Prop == <>[](x # 1 \/ PrintT("leaked"))
====
"#,
        ),
    ];
    let cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
    for (name, tla) in print_specs {
        let (p, f) = write_spec(dir.path(), name, tla, cfg);
        for b in BACKENDS.into_iter().chain(["interp"]) {
            let out = run(&[
                "check",
                arg(&p),
                arg(&f),
                "--cpu",
                "--threads",
                "1",
                "--cpu-backend",
                b,
                "--json",
            ]);
            let v = json(&out);
            let at = format!("{name} {b}: {v}");
            assert_eq!(out.status.code(), Some(1), "{at}");
            assert_eq!(v["result"], "stopped", "{at}");
            assert!(
                v["prints"].as_array().is_none_or(|ps| ps.is_empty()),
                "must not run PrintT during liveness setup: {at}"
            );
            assert!(
                !stdout(&out).contains("leaked"),
                "must not leak PrintT output: {at}"
            );
        }
    }

    // IOExec inside a constant leaf (both standalone and under a state-level disjunction) must
    // never spawn the process during setup_leaf, eval_constant, or tlc_atom
    let sentinel = dir.path().join("ioexec_leaked");
    let sentinel_str = sentinel.to_str().expect("utf-8 temp path");
    for (name, prop) in [
        (
            "ConstLeafIoExec",
            format!(r#"<>(IOExec(<<"/bin/sh", "-c", "touch '{sentinel_str}'">>).exitValue = 0)"#),
        ),
        (
            "ConstSetupLeafIoExec",
            format!(
                r#"<>[](x # 1 \/ IOExec(<<"/bin/sh", "-c", "touch '{sentinel_str}'">>).exitValue = 0)"#
            ),
        ),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS IOUtils\nVARIABLE x\nInit == x = 0\nNext == x' = IF x = 0 THEN 1 ELSE 0\nSpec == Init /\\ [][Next]_x\nProp == {prop}\n====\n"
        );
        let (p, f) = write_spec(dir.path(), name, &tla, cfg);
        for b in BACKENDS.into_iter().chain(["interp"]) {
            let out = run(&[
                "check",
                arg(&p),
                arg(&f),
                "--cpu",
                "--threads",
                "1",
                "--cpu-backend",
                b,
                "--json",
            ]);
            let v = json(&out);
            let at = format!("{name} {b}: {v}");
            assert_eq!(out.status.code(), Some(1), "{at}");
            assert_eq!(v["result"], "stopped", "{at}");
            assert!(
                !sentinel.exists(),
                "IOExec side effect leaked to disk during liveness setup: {at}"
            );
        }
    }
}

#[test]
fn liveness_setup_evaluates_constant_parts_as_tlc_does() {
    use crate::harness::{AUTO_COLD, counts};
    use crate::support::check;

    let cases = [
        ("assert_false", r#"<>[](x # 1 \/ Assert(FALSE, "a"))"#, true),
        ("assert_true", r#"<>[](x # 1 \/ Assert(TRUE, "a"))"#, false),
        (
            "assert_state",
            r#"<>[](x # 1 \/ Assert(x = 0, "a"))"#,
            false,
        ),
        (
            "if_true",
            r#"IF TRUE THEN <>(x = 0) ELSE <>Assert(FALSE, "b")"#,
            false,
        ),
        (
            "if_false",
            r#"IF FALSE THEN <>(x = 0) ELSE <>Assert(FALSE, "b")"#,
            true,
        ),
        (
            "forall_assert",
            r#"\A i \in {1} : <>(x = 0 \/ Assert(FALSE, "q"))"#,
            true,
        ),
    ];

    for (name, goal, raises) in cases {
        let dir = tempfile::tempdir().expect("temp dir");
        let tla = format!(
            "---- MODULE Main ----\nEXTENDS Integers, TLC\nVARIABLE x\n\
             Init == x = 0\nNext == UNCHANGED x\nGoal == {goal}\n====\n"
        );
        let (spec, conf) = write_spec(
            dir.path(),
            "Main",
            &tla,
            "INIT Init\nNEXT Next\nPROPERTY Goal\n",
        );
        for backend in ["interp", AUTO_COLD, "jit"] {
            let (code, v) = check(&spec, &conf, backend, &["--no-cache".to_string()]);
            if raises {
                assert_eq!(code, Some(255), "{name} on {backend}: {v}");
                assert_eq!(v["result"], "error", "{name} on {backend}: {v}");
                assert_eq!(
                    v["error"]["kind"], "temporal_evaluation",
                    "{name} on {backend}: {v}"
                );
                assert_eq!(v["error"]["property"], "Goal", "{name} on {backend}: {v}");
            } else {
                assert_eq!(code, Some(0), "{name} on {backend}: {v}");
                assert_eq!(v["result"], "ok", "{name} on {backend}: {v}");
                assert_eq!(counts(&v), (1, 2, 1), "{name} on {backend}: {v}");
            }
        }
    }
}
