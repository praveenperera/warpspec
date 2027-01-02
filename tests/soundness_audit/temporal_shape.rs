//! The shape of a SPECIFICATION or PROPERTY: a recursive definition, on which TLC overflows
//! its stack (exit 255), is refused rather than overflow warpspec's; `[][]P`, `L :: []P`,
//! `[]~<>P`, `~<>P`, and nested safety-temporal formulas are checked through their tableau
//! mid-BFS during `LiveCheck.addNextState` (so a deadlock or invariant failure on that state
//! comes first, and a violation exits 12 with a finite trace); modal constant folding keeps
//! non-constant atoms evaluated as TLC does; an unassigned prime inside `ENABLED` on an
//! initial state exits 151; and operator-parameter action properties keep TLC's naming.

use serde_json::json;

use crate::evaluation_order::{Decline, assert_declined, forces_compiled};
use crate::harness::{AUTO_COLD, counts, json, run, warpspec};
use crate::support::{BACKENDS, Tlc, arg, assert_tlc, write_spec};

#[test]
fn a_recursive_specification_or_property_is_refused_on_every_backend() {
    for module in ["RecSpec", "RecSpecBox", "RecProp"] {
        for backend in ["auto", "interp", "jit"] {
            assert_tlc(module, backend, &Tlc::Refused);
        }
    }
}

#[test]
fn a_box_of_a_box_is_liveness_and_a_box_of_a_name_is_named_by_it() {
    check_temporal_case(r"[]WF_x(FALSE)", "", Expected::Pass);
    check_temporal_case(r"[]WF_x(x' = x + 1)", "", Expected::Stutter);
    check_temporal_case(
        r"[](WF_x(CASE FALSE -> TRUE))",
        "",
        Expected::InitialInvariant,
    );
    check_temporal_case(r"[]SF_x(x' = x + 1)", "", Expected::TemporalError);
    check_temporal_case(
        r"[](WF_x(x' = x + 1) /\ x >= 0)",
        "",
        Expected::TemporalError,
    );
    check_temporal_case(r"WF_x(x' = x + 1)", "", Expected::Stutter);
    // TLC reports the deadlock and then the temporal violation on the same trace (exit 11);
    // without the deadlock check it reports the second alone
    let boxed = "---- MODULE BoxBox ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x = 0 /\\ x' = 1\nProp == [][](x = 0)\n====\n";
    for (cfg, both) in [("", true), ("CHECK_DEADLOCK FALSE\n", false)] {
        let dir = tempfile::tempdir().expect("tempdir");
        let cfg = format!("INIT Init\nNEXT Next\nPROPERTY Prop\n{cfg}");
        let (tla, cfg) = write_spec(dir.path(), "BoxBox", boxed, &cfg);
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let (code, v) = crate::support::check(&tla, &cfg, backend, &[]);
            if both {
                assert_eq!(code, Some(11), "{backend}: {v}");
                assert_eq!(v["result"], "deadlock", "{backend}: {v}");
                assert_eq!(v["also_violated"], "Prop", "{backend}: {v}");
                assert_eq!(counts(&v), (2, 2, 2), "{backend}: {v}");
            } else {
                assert_eq!(code, Some(12), "{backend}: {v}");
                assert_eq!(v["violation"]["property"], "Prop", "{backend}: {v}");
                assert!(v["also_violated"].is_null(), "{backend}: {v}");
            }
            let xs = v["trace"]
                .as_array()
                .unwrap()
                .iter()
                .map(|s| &s["vars"]["x"]);
            assert_eq!(xs.collect::<Vec<_>>(), [0, 1], "{backend}: {v}");
        }
    }

    let x0 = [json!({ "x": 0 })];
    let flip = [json!({ "b": true }), json!({ "b": false })];
    let cases = [
        ("BoxFalse", Tlc::Violated("FALSE", &x0)),
        ("BoxVar", Tlc::Violated("b", &flip)),
        ("BoxConst", Tlc::Violated("C", &x0)),
    ];
    for (module, want) in &cases {
        for backend in ["auto", "interp", "jit"] {
            assert_tlc(module, backend, want);
        }
    }
}

#[test]
fn safety_temporal_properties_match_tlc_phase_and_exit_code_across_backends() {
    let dir = tempfile::tempdir().expect("tempdir");
    // Verified directly against bundled `tools/tla2tools.jar` (`tlc2.TLC -workers 1`):
    // - `L :: [](x = 0)` with `Inv == TRUE` -> exit 12, 3 generated, 3 distinct, trace [0, 1]
    // - `L :: [](x = 0)` with `Inv` failing at `x = 2` -> exit 76 BEFORE `addNextState(x = 1)`
    // - `[][](x = 0)` with `Inv == TRUE` -> exit 12, 3 generated, 3 distinct
    // - `[][](x = 0)` with `Inv` failing at `x = 2` -> exit 76
    // - `[](~<>(x = 0))` and `~<>(x = 0)` with `Inv` failing at `x = 2` -> exit 12, 2 generated,
    //   2 distinct (caught in `addNextState(x = 0)` before expanding `x = 1` to hit `Inv(2)`)
    // - `[](~<>(x = 1))` with `Inv` failing at `x = 2` -> exit 76
    // - `AtMost(1)` (`[](x = 1 => [](x = 0 => [](x = 0)))`) -> exit 12 with finite trace
    let inv_fail = "IF x = 2 THEN <<1>>[2] = 1 ELSE TRUE";
    struct Case {
        name: &'static str,
        prop: &'static str,
        inv: &'static str,
        want_exit: i32,
        want_counts: Option<(u64, u64)>,
        want_trace: &'static [i64],
    }
    let cases = [
        Case {
            name: "LblBoxOk",
            prop: "L :: [](x = 0)",
            inv: "TRUE",
            want_exit: 12,
            want_counts: Some((3, 3)),
            want_trace: &[0, 1],
        },
        Case {
            name: "LblBoxInv",
            prop: "L :: [](x = 0)",
            inv: inv_fail,
            want_exit: 76,
            want_counts: None,
            want_trace: &[],
        },
        Case {
            name: "BoxBoxOk",
            prop: "[][](x = 0)",
            inv: "TRUE",
            want_exit: 12,
            want_counts: Some((3, 3)),
            want_trace: &[0, 1],
        },
        Case {
            name: "BoxBoxInv",
            prop: "[][](x = 0)",
            inv: inv_fail,
            want_exit: 76,
            want_counts: None,
            want_trace: &[],
        },
        Case {
            name: "BoxNotEven0",
            prop: "[](~<>(x = 0))",
            inv: inv_fail,
            want_exit: 12,
            want_counts: Some((2, 2)),
            want_trace: &[0],
        },
        Case {
            name: "NotEven0",
            prop: "~<>(x = 0)",
            inv: inv_fail,
            want_exit: 12,
            want_counts: Some((2, 2)),
            want_trace: &[0],
        },
        Case {
            name: "BoxNotEven1",
            prop: "[](~<>(x = 1))",
            inv: inv_fail,
            want_exit: 76,
            want_counts: None,
            want_trace: &[],
        },
    ];

    for Case {
        name,
        prop,
        inv,
        want_exit,
        want_counts,
        want_trace,
    } in cases
    {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\nInv == {inv}\nSpec == Init /\\ [][Next]_x\nProp == {prop}\n====\n"
        );
        let cfg = "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n";
        let (tla_p, cfg_p) = write_spec(dir.path(), name, &tla, cfg);

        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let out = run(&[
                "check",
                arg(&tla_p),
                arg(&cfg_p),
                "--cpu",
                "--threads",
                "1",
                "--cpu-backend",
                backend,
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(
                out.status.code(),
                Some(want_exit),
                "{name} [{backend}]: {v}"
            );
            assert_eq!(v["exit_code"], want_exit, "{name} [{backend}]: {v}");
            if want_exit == 76 {
                // TLC goes on to report the temporal violation, its exit and counts unchanged
                assert_eq!(v["result"], "error", "{name} [{backend}]: {v}");
                assert_eq!(v["error"]["invariant"], "Inv", "{name} [{backend}]: {v}");
                assert_eq!(v["also_violated"], "Prop", "{name} [{backend}]: {v}");
                assert_eq!(counts(&v), (3, 3, 3), "{name} [{backend}]: {v}");
                assert_eq!(xs(&v), [0, 1, 2], "{name} [{backend}]: {v}");
            }
            if want_exit == 12 {
                assert_eq!(v["result"], "violation", "{name} [{backend}]: {v}");
                assert_eq!(
                    v["violation"]["property"], "Prop",
                    "{name} [{backend}]: {v}"
                );
                let trace: Vec<i64> = v["trace"]
                    .as_array()
                    .unwrap_or_else(|| panic!("{name} [{backend}] finite trace: {v}"))
                    .iter()
                    .map(|s| s["vars"]["x"].as_i64().unwrap())
                    .collect();
                assert_eq!(trace, want_trace, "{name} [{backend}] trace: {v}");
                assert!(
                    v["lasso_trace"].is_null(),
                    "{name} [{backend}] must not be lasso: {v}"
                );
                if let Some((gen_want, dist_want)) = want_counts {
                    let s = crate::harness::closing(&v);
                    assert_eq!(s["generated"], gen_want, "{name} [{backend}]: {v}");
                    assert_eq!(s["distinct"], dist_want, "{name} [{backend}]: {v}");
                }
            }
        }
    }

    // without the temporal PROPERTY the same failure stands alone
    let (spec, cfg) = write_spec(
        dir.path(),
        "InvOnly",
        &format!(
            "---- MODULE InvOnly ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\nInv == {inv_fail}\n====\n"
        ),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let (code, v) = crate::support::check(&spec, &cfg, backend, &[]);
        assert_eq!(code, Some(76), "{backend}: {v}");
        assert_eq!(v["error"]["invariant"], "Inv", "{backend}: {v}");
        assert_eq!(counts(&v), (3, 3, 3), "{backend}: {v}");
        let trace: Vec<_> = v["trace"]
            .as_array()
            .unwrap()
            .iter()
            .map(|step| step["vars"]["x"].as_u64().unwrap())
            .collect();
        assert_eq!(trace, [0, 1, 2], "{backend}: {v}");
    }

    // Storage mode parity (`--spill <dir> --spill-ram 0`) on `L :: [](x = 0)`
    let (tla_p, cfg_p) = write_spec(
        dir.path(),
        "LblBoxStorage",
        "---- MODULE LblBoxStorage ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\nSpec == Init /\\ [][Next]_x\nProp == L :: [](x = 0)\n====\n",
        "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
    );
    let spill_dir = dir.path().join("spill");
    let spill = arg(&spill_dir);
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let out = run(&[
            "check",
            arg(&tla_p),
            arg(&cfg_p),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
            "--spill",
            spill,
            "--spill-ram",
            "0",
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{backend} --spill: {v}");
        assert_eq!(v["violation"]["property"], "Prop", "{backend} --spill: {v}");
        let trace: Vec<i64> = v["trace"]
            .as_array()
            .unwrap()
            .iter()
            .map(|s| s["vars"]["x"].as_i64().unwrap())
            .collect();
        assert_eq!(trace, vec![0, 1], "{backend} --spill trace: {v}");
        let s = crate::harness::closing(&v);
        assert_eq!(s["generated"], 3, "{backend} --spill counts: {v}");
        assert_eq!(s["distinct"], 3, "{backend} --spill counts: {v}");
    }
}

/// The `x` of each state of the finite trace
fn xs(v: &serde_json::Value) -> Vec<i64> {
    let rows = v["trace"].as_array().unwrap_or_else(|| panic!("{v}"));
    rows.iter()
        .map(|s| s["vars"]["x"].as_i64().unwrap())
        .collect()
}

/// A search that stops also makes TLC's liveness step on the same state. The violation it meets
/// there is TLC's second error, which leaves the first one's exit, counts and trace
#[test]
fn a_violation_after_a_stop_keeps_the_first_failure() {
    let source = |name: &str| {
        format!(
            r#"---- MODULE {name} ----
EXTENDS Naturals, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Loop == (x < 2 /\ x' = x + 1) \/ (x = 2 /\ x' = 0)
Small == x < 2
Raises == x < 2 \/ Assert(FALSE, "no")
Act == [][x' # 2]_x
Back == [][x = 2 => x' # 0]_x
Con == IF x = 2 THEN Head(<<>>) ELSE TRUE
Seen == [x |-> x]
Shown == [x |-> PrintT(x)]
Prop == [][](x = 0)
Return == [](x = 2 => [](x # 0))
====
"#
        )
    };
    // TLC 2026.11.28 with one worker: the cfg, exit, counts, trace and second property
    type Case = (
        &'static str,
        i32,
        (u64, u64, u64),
        &'static [i64],
        &'static str,
    );
    let cases: [Case; 5] = [
        (
            "NEXT Next\nINVARIANT Small\nPROPERTY Prop\n",
            12,
            (3, 3, 3),
            &[0, 1, 2],
            "Prop",
        ),
        (
            "NEXT Next\nINVARIANT Raises\nPROPERTY Prop\n",
            76,
            (3, 3, 3),
            &[0, 1, 2],
            "Prop",
        ),
        (
            "NEXT Next\nPROPERTY Act\nPROPERTY Prop\n",
            13,
            (3, 3, 3),
            &[0, 1, 2],
            "Prop",
        ),
        (
            "NEXT Next\nCONSTRAINT Con\nPROPERTY Prop\n",
            255,
            (3, 2, 2),
            &[0, 1, 2],
            "Prop",
        ),
        // the step that fails its check is on the second violation's path
        (
            "NEXT Loop\nPROPERTY Back\nPROPERTY Return\n",
            13,
            (4, 3, 3),
            &[0, 1, 2, 0],
            "Return",
        ),
    ];
    let dir = tempfile::tempdir().expect("tempdir");
    for (i, (cfg, exit, totals, trace, also)) in cases.into_iter().enumerate() {
        let name = format!("Second{i}");
        let cfg = format!("INIT Init\nCHECK_DEADLOCK FALSE\n{cfg}");
        let (tla, cfg) = write_spec(dir.path(), &name, &source(&name), &cfg);
        let spill = dir.path().join(format!("{name}-spill"));
        let storage: [&[&str]; 3] = [
            &[],
            &["--compact", "65536"],
            &["--spill", arg(&spill), "--spill-ram", "0"],
        ];
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let modes = if backend == "interp" {
                1
            } else {
                storage.len()
            };
            for args in &storage[..modes] {
                let args: Vec<String> = args.iter().map(|a| a.to_string()).collect();
                let (code, v) = crate::support::check(&tla, &cfg, backend, &args);
                let at = format!("{name} [{backend} {args:?}]: {v}");
                assert_eq!(code, Some(exit), "{at}");
                assert_eq!(v["also_violated"], also, "{at}");
                assert_eq!(counts(&v), totals, "{at}");
                assert_eq!(xs(&v), trace, "{at}");
            }
        }
    }

    // TLC evaluates the ALIAS on the second error's trace too, which the check does not, so
    // only one that prints is refused
    for alias in ["Seen", "Shown"] {
        let name = format!("Second{alias}");
        let cfg = format!(
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Small\nPROPERTY Prop\nALIAS {alias}\n"
        );
        let (tla, cfg) = write_spec(dir.path(), &name, &source(&name), &cfg);
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let (code, v) = crate::support::check(&tla, &cfg, backend, &[]);
            if alias == "Shown" {
                super::tableau_constants::refused(code, &v, backend);
            } else {
                assert_eq!(code, Some(12), "{name} [{backend}]: {v}");
                assert_eq!(v["violation"]["property"], "Small", "{backend}: {v}");
                assert_eq!(v["also_violated"], "Prop", "{backend}: {v}");
            }
        }
    }
}

#[test]
fn safety_temporal_view_order_effects_and_label_edge_cases_match_tlc() {
    let dir = tempfile::tempdir().expect("tempdir");

    // 1. Aliased VIEW + safety-temporal is refused rather than reporting a false violation
    //    or panicking (`VIEW x \div 10` aliases `0` and `1`).
    let (tla_p, cfg_p) = write_spec(
        dir.path(),
        "ViewSafetyRefused",
        "---- MODULE ViewSafetyRefused ----\nEXTENDS Naturals\nVARIABLE x\nInit == x \\in {0, 10}\nNext == IF x = 10 THEN x' = 1 ELSE x' = x\nV == x \\div 10\nSpec == Init /\\ [][Next]_x\nProp == ~((x = 10) /\\ <>(x = 0))\n====\n",
        "SPECIFICATION Spec\nVIEW V\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let out = run(&[
            "check",
            arg(&tla_p),
            arg(&cfg_p),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        assert_ne!(
            out.status.code(),
            Some(12),
            "ViewSafetyRefused [{backend}] must never report a false violation"
        );
        assert_ne!(
            out.status.code(),
            Some(101),
            "ViewSafetyRefused [{backend}] must not panic"
        );
        let v = json(&out);
        assert_eq!(
            v["result"], "stopped",
            "ViewSafetyRefused [{backend}] refused cleanly: {v}"
        );
    }

    // 2. A safety-temporal violation (`P1 == ~<>(x = 0)`) and a later solution's atom error
    //    (`P2 == []<>(1 \div x = 0)`): TLC ends the step at the violation (exit 12).
    let (tla_p, cfg_p) = write_spec(
        dir.path(),
        "SolutionOrderSafetyFirst",
        "---- MODULE SolutionOrderSafetyFirst ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x\nSpec == Init /\\ [][Next]_x\nP1 == ~<>(x = 0)\nP2 == []<>(1 \\div x = 0)\n====\n",
        "SPECIFICATION Spec\nPROPERTY P1\nPROPERTY P2\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let out = run(&[
            "check",
            arg(&tla_p),
            arg(&cfg_p),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        let at = format!("SolutionOrderSafetyFirst [{backend}]: {v}");
        assert_eq!(out.status.code(), Some(12), "{at}");
        assert_eq!(v["violation"]["property"], "P1", "{at}");
        assert_eq!(xs(&v), [0], "{at}");
        assert_eq!(counts(&v), (2, 1, 1), "{at}");
    }

    // 3. Effects stop at the failing parent without running later parents or replaying `Next`.
    let (tla_p, cfg_p) = write_spec(
        dir.path(),
        "SafetyTemporalPrintOnce",
        "---- MODULE SafetyTemporalPrintOnce ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x \\in {0, 10}\nNext == PrintT(x) /\\ x' = x\nSpec == Init /\\ [][Next]_x\nProp == ~<>(x = 0)\n====\n",
        "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        if forces_compiled(backend) {
            let (code, v) = crate::support::check(&tla_p, &cfg_p, backend, &[]);
            assert_declined("SafetyTemporalPrintOnce", code, &v, Decline::Effects);
            continue;
        }
        let out = run(&[
            "check",
            arg(&tla_p),
            arg(&cfg_p),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
        ]);
        assert_eq!(
            out.status.code(),
            Some(12),
            "SafetyTemporalPrintOnce [{backend}]: stderr={}",
            String::from_utf8_lossy(&out.stderr)
        );
        let printed: Vec<&str> = std::str::from_utf8(&out.stdout)
            .unwrap()
            .lines()
            .map(str::trim)
            .filter(|l| *l == "0" || *l == "10")
            .collect();
        assert_eq!(
            printed,
            vec!["0"],
            "SafetyTemporalPrintOnce [{backend}] printed: stdout={}",
            String::from_utf8_lossy(&out.stdout)
        );
    }

    // 4. Labeled `ENABLED` is state-level (initial property -> exit 13), not temporal (12).
    let (tla_p, cfg_p) = write_spec(
        dir.path(),
        "LabeledEnabledInit",
        "---- MODULE LabeledEnabledInit ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x\nSpec == Init /\\ [][Next]_x\nProp == L :: ENABLED (x = 1 /\\ x' = x)\n====\n",
        "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let out = run(&[
            "check",
            arg(&tla_p),
            arg(&cfg_p),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(
            out.status.code(),
            Some(13),
            "LabeledEnabledInit [{backend}]: {v}"
        );
        assert_eq!(v["exit_code"], 13, "LabeledEnabledInit [{backend}]: {v}");
    }

    // 5. Labeled action property `L :: [][x' = 0]_x` is rejected during setup (exit 255) like TLC.
    let (tla_p, cfg_p) = write_spec(
        dir.path(),
        "LabeledBoxActionRefused",
        "---- MODULE LabeledBoxActionRefused ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = 1\nSpec == Init /\\ [][Next]_x\nProp == L :: [][x' = 0]_x\n====\n",
        "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in BACKENDS {
        let out = run(&[
            "check",
            arg(&tla_p),
            arg(&cfg_p),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(
            out.status.code(),
            Some(255),
            "LabeledBoxActionRefused [{backend}]: {v}"
        );
        assert_eq!(
            v["exit_code"], 255,
            "LabeledBoxActionRefused [{backend}]: {v}"
        );
    }
    let out = run(&[
        "check",
        arg(&tla_p),
        arg(&cfg_p),
        "--cpu",
        "--threads",
        "1",
        "--cpu-backend",
        "interp",
        "--json",
    ]);
    assert_ne!(
        out.status.code(),
        Some(13),
        "LabeledBoxActionRefused [interp] must not report a temporal violation"
    );
    assert_ne!(
        out.status.code(),
        Some(0),
        "LabeledBoxActionRefused [interp] must not pass"
    );

    // 6. States 0 and 1 each complete the violation after 2. TLC walks a state's successors in
    //    the order of their fingerprints, so its `-fp` polynomial decides which one it reports.
    let (tla_p, cfg_p) = write_spec(
        dir.path(),
        "SafetyTemporalFingerprintOrder",
        "---- MODULE SafetyTemporalFingerprintOrder ----\nEXTENDS Naturals\nVARIABLE x\nInit == x \\in {0, 1}\nNext == (x \\in {0, 1} /\\ x' = 2) \\/ (x = 2 /\\ x' = 1) \\/ (x = 2 /\\ x' = 0)\nSpec == Init /\\ [][Next]_x\nProp == ~<>(x = 2 /\\ <>(x \\in {0, 1}))\n====\n",
        "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let out = run(&[
            "check",
            arg(&tla_p),
            arg(&cfg_p),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(
            out.status.code(),
            Some(12),
            "SafetyTemporalFingerprintOrder [{backend}]: {v}"
        );
        assert_eq!(v["violation"]["property"], "Prop", "{backend}: {v}");
        let totals = crate::harness::closing(&v);
        let totals = ["distinct", "generated"].map(|k| totals[k].as_u64());
        assert_eq!(totals, [Some(3), Some(6)], "{backend}: {v}");
        let trace: Vec<i64> = v["trace"]
            .as_array()
            .unwrap()
            .iter()
            .map(|s| s["vars"]["x"].as_i64().unwrap())
            .collect();
        assert!(
            [[0, 2, 0], [0, 2, 1]].iter().any(|t| trace == t),
            "SafetyTemporalFingerprintOrder [{backend}] trace: {v}"
        );
    }

    // 7. Multi-DNF safety-temporal check (`P2`) must not fire ahead of an earlier solution's
    //    atom error (`P1 == []<>(1 \div x = 0)`), matching TLC (exit 255).
    let (tla_p, cfg_p) = write_spec(
        dir.path(),
        "MultiDnfSolutionOrder",
        "---- MODULE MultiDnfSolutionOrder ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x\nSpec == Init /\\ [][Next]_x\nP0 == ~<>(x = 3)\nP1 == []<>(1 \\div x = 0)\nP2 == ~(<>(x = 0) /\\ ([]<>(x = 4) \\/ <>(x = 0)))\n====\n",
        "SPECIFICATION Spec\nPROPERTY P0\nPROPERTY P1\nPROPERTY P2\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in BACKENDS {
        let out = run(&[
            "check",
            arg(&tla_p),
            arg(&cfg_p),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(
            out.status.code(),
            Some(255),
            "MultiDnfSolutionOrder [{backend}]: {v}"
        );
        assert_eq!(
            v["exit_code"], 255,
            "MultiDnfSolutionOrder [{backend}]: {v}"
        );
    }

    // 8. Folded constant-subscript action atom fault beside a safety-temporal check must not
    //    be dropped in tier 0 or compiled backends (TLC exits 255).
    let (tla_p, cfg_p) = write_spec(
        dir.path(),
        "FoldedActionFaultBesideSafety",
        "---- MODULE FoldedActionFaultBesideSafety ----\nEXTENDS Naturals\nVARIABLE x\nC == 0\nInit == x = 0\nNext == x' = x\nSpec == Init /\\ [][Next]_x\nP0 == ~<>(x = 9)\nP1 == <>[][IF x = 0 THEN 1 \\div x = 0 /\\ x' = x ELSE x' = x]_C\n====\n",
        "SPECIFICATION Spec\nPROPERTY P0\nPROPERTY P1\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in BACKENDS {
        let out = run(&[
            "check",
            arg(&tla_p),
            arg(&cfg_p),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(
            out.status.code(),
            Some(255),
            "FoldedActionFaultBesideSafety [{backend}]: {v}"
        );
    }
    let out = run(&[
        "check",
        arg(&tla_p),
        arg(&cfg_p),
        "--cpu",
        "--threads",
        "1",
        "--cpu-backend",
        "interp",
        "--json",
    ]);
    assert_ne!(
        out.status.code(),
        Some(0),
        "FoldedActionFaultBesideSafety [interp] must not report ok"
    );

    // 9. Action-shape validation rejects nested `[]<>A` inside a tableau term (exit 255) while
    //    allowing formulas that simplify away actions before normalization (exit 12, trace [0]).
    let (tla_p, cfg_p) = write_spec(
        dir.path(),
        "NestedActionShapeRefused",
        "---- MODULE NestedActionShapeRefused ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = 1\nSpec == Init /\\ [][Next]_x\nProp == L :: <>(x = 0 /\\ []<>(<<x' = 0>>_x))\n====\n",
        "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in BACKENDS {
        let out = run(&[
            "check",
            arg(&tla_p),
            arg(&cfg_p),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(
            out.status.code(),
            Some(255),
            "NestedActionShapeRefused [{backend}]: {v}"
        );
    }
    let out = run(&[
        "check",
        arg(&tla_p),
        arg(&cfg_p),
        "--cpu",
        "--threads",
        "1",
        "--cpu-backend",
        "interp",
        "--json",
    ]);
    assert_ne!(
        out.status.code(),
        Some(13),
        "NestedActionShapeRefused [interp] must not report a lasso violation"
    );

    let (tla_p, cfg_p) = write_spec(
        dir.path(),
        "SimplifiedActionPropViolated",
        "---- MODULE SimplifiedActionPropViolated ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = 1\nSpec == Init /\\ [][Next]_x\nProp == L :: <>(<<x' = 0>>_x) /\\ FALSE\n====\n",
        "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let out = run(&[
            "check",
            arg(&tla_p),
            arg(&cfg_p),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(
            out.status.code(),
            Some(12),
            "SimplifiedActionPropViolated [{backend}]: {v}"
        );
        let trace: Vec<i64> = v["trace"]
            .as_array()
            .unwrap()
            .iter()
            .map(|s| s["vars"]["x"].as_i64().unwrap())
            .collect();
        assert_eq!(
            trace,
            vec![0],
            "SimplifiedActionPropViolated [{backend}] trace: {v}"
        );
    }

    // 10. Constant-subscript `ENABLED <<A>>_C` must neither erase an illegal action shape nor
    //     lose an initial-state tableau fault ahead of a safety-temporal property or invariant,
    //     and illegal action shapes inside `SPECIFICATION` must not silently pass in tier 0.
    let (tla_p, cfg_p) = write_spec(
        dir.path(),
        "FoldedEnabledErasesIllegalStep",
        "---- MODULE FoldedEnabledErasesIllegalStep ----\nEXTENDS Naturals\nVARIABLE x\nC == 0\nInit == x = 0\nNext == x' = x\nSpec == Init /\\ [][Next]_x\nProp == L :: (<><<x' = 1>>_x /\\ ENABLED <<x' = 1>>_C)\n====\n",
        "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in BACKENDS {
        let out = run(&[
            "check",
            arg(&tla_p),
            arg(&cfg_p),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(
            out.status.code(),
            Some(255),
            "FoldedEnabledErasesIllegalStep [{backend}]: {v}"
        );
    }

    let (tla_p, cfg_p) = write_spec(
        dir.path(),
        "FoldedEnabledLosesInitFault",
        "---- MODULE FoldedEnabledLosesInitFault ----\nEXTENDS Naturals\nVARIABLE x\nC == 0\nInit == x = 0\nNext == x' = x\nSpec == Init /\\ [][Next]_x\nP0 == ~<>(x = 0)\nP1 == ~<>(ENABLED <<IF x = 0 THEN 1 \\div x = 0 /\\ x' = x ELSE x' = x>>_C)\n====\n",
        "SPECIFICATION Spec\nPROPERTY P0\nPROPERTY P1\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in BACKENDS {
        let out = run(&[
            "check",
            arg(&tla_p),
            arg(&cfg_p),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(
            out.status.code(),
            Some(255),
            "FoldedEnabledLosesInitFault [{backend}]: {v}"
        );
    }

    let (tla_p, cfg_p) = write_spec(
        dir.path(),
        "InvalidFairnessShape",
        "---- MODULE InvalidFairnessShape ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x\nF == <><<x' = 1>>_x\nSpec == Init /\\ [][Next]_x /\\ F\nProp == <>(x = 0)\n====\n",
        "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let out = run(&[
            "check",
            arg(&tla_p),
            arg(&cfg_p),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        assert_ne!(
            out.status.code(),
            Some(0),
            "InvalidFairnessShape [{backend}] must not pass"
        );
    }
}

#[test]
fn modal_constant_folding_keeps_non_constant_atoms_evaluated() {
    let dir = tempfile::tempdir().expect("tempdir");
    // Verified against bundled `tools/tla2tools.jar`: TLC (`LNAll.simplify` / `LNEven.simplify`)
    // never folds `<>FALSE`/`<>TRUE`/`[]FALSE`/`[]TRUE` to a Boolean, so non-constant atoms
    // beside them stay evaluated (exit 255), while constant IF guards still short-circuit.
    let cases: &[(&str, &str, i32)] = &[
        (
            "FoldIfEvenFalse",
            "(IF 1 = x % x THEN <>FALSE ELSE FALSE) ~> FALSE",
            255,
        ),
        (
            "FoldAndEvenFalse",
            "((1 = x % x) /\\ <>FALSE) ~> FALSE",
            255,
        ),
        (
            "FoldIfEvenTrue",
            "(IF 1 = x % x THEN <>TRUE ELSE TRUE) ~> FALSE",
            255,
        ),
        (
            "FoldNotIfBoxFalse",
            "~(IF 1 = x % x THEN []FALSE ELSE <>FALSE)",
            255,
        ),
        (
            "FoldDeepLeadsTo",
            "((IF FALSE = (1 /= x % x) THEN [](TRUE ~> FALSE) ELSE FALSE) ~> FALSE) ~> FALSE",
            255,
        ),
        (
            "FoldConstGuard",
            "(IF FALSE THEN 1 \\div 0 = 0 ELSE TRUE) ~> TRUE",
            0,
        ),
    ];

    for &(name, prop, want_exit) in cases {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x\nSpec == Init /\\ [][Next]_x\nProp == {prop}\n====\n"
        );
        let cfg = "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n";
        let (tla_p, cfg_p) = write_spec(dir.path(), name, &tla, cfg);
        for backend in BACKENDS {
            let out = run(&[
                "check",
                arg(&tla_p),
                arg(&cfg_p),
                "--cpu",
                "--threads",
                "1",
                "--cpu-backend",
                backend,
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(
                out.status.code(),
                Some(want_exit),
                "{name} [{backend}]: {v}"
            );
            assert_eq!(v["exit_code"], want_exit, "{name} [{backend}]: {v}");
        }
    }
}

#[test]
fn initial_enabled_unassigned_prime_exits_151_and_op_param_action_keeps_tlc_name() {
    let dir = tempfile::tempdir().expect("tempdir");

    // InitialLivenessEvaluationError: `<>~ENABLED (x' > x)` on initial state exits 151 in TLC.
    let (tla_p, cfg_p) = write_spec(
        dir.path(),
        "InitEnabledUndef",
        "---- MODULE InitEnabledUndef ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == (x = 0 /\\ x' = 1) \\/ UNCHANGED x\nSpec == Init /\\ [][Next]_x\nInv == x = 0\nProp == <>~ENABLED (x' > x)\n====\n",
        "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Prop\n",
    );
    for backend in crate::harness::active_backends(&[AUTO_COLD, "jit", "rustc"]) {
        let out = run(&[
            "check",
            arg(&tla_p),
            arg(&cfg_p),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(
            out.status.code(),
            Some(151),
            "InitEnabledUndef [{backend}]: {v}"
        );
        assert_eq!(v["exit_code"], 151, "InitEnabledUndef [{backend}]: {v}");
    }

    // LetDef2Boxedb: operator parameter holding an OpDefNode names violated `[][A]_v` by the
    // parameter name (`def_arg`), matching TLC `SpecProcessor.processConfigProps`.
    let (tla_p, cfg_p) = write_spec(
        dir.path(),
        "OpParamBoxAction",
        "---- MODULE OpParamBoxAction ----\nVARIABLE x\nvars == x\nx0 == x\nInit == x = TRUE\nNext == x' = ~x\nSpec == Init /\\ [][Next]_vars\nx2(def_arg) == def_arg\nx1(def_arg(_)) == def_arg([][x']_x0)\nProp2 == x1(x2)\n====\n",
        "SPECIFICATION Spec\nPROPERTY Prop2\n",
    );
    for backend in crate::harness::active_backends(&[AUTO_COLD, "jit", "rustc"]) {
        let out = run(&[
            "check",
            arg(&tla_p),
            arg(&cfg_p),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        if forces_compiled(backend) {
            assert_declined(
                "OpParamBoxAction",
                out.status.code(),
                &v,
                Decline::Generation("property def_arg capture 0:0 is a deferred Operator"),
            );
            continue;
        }
        assert_eq!(
            out.status.code(),
            Some(13),
            "OpParamBoxAction [{backend}]: {v}"
        );
        assert_eq!(
            v["violation"]["property"], "def_arg",
            "OpParamBoxAction [{backend}]: {v}"
        );
    }
}

fn startup_case(
    backend: &str,
    simulate: bool,
    prop: &str,
    startup: &str,
    exit: i32,
) -> serde_json::Value {
    let dir = tempfile::tempdir().unwrap();
    let tla = format!(
        r#"---- MODULE Model ----
EXTENDS Naturals, TLC, CSV
VARIABLE x
{startup}
Init == x = 0
Next == x' = 1
Spec == Init /\ [][Next]_x
Prop == {prop}
====
"#
    );
    write_spec(
        dir.path(),
        "Model",
        &tla,
        "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
    );
    let mut cmd = warpspec(&[
        "check",
        "Model.tla",
        "Model.cfg",
        "--cpu-backend",
        backend,
        "--threads",
        "1",
        "--json",
    ]);
    if simulate {
        cmd.args([
            "--simulate",
            "--num-traces",
            "1",
            "--depth",
            "3",
            "--seed",
            "23",
        ]);
    }
    let out = cmd.current_dir(dir.path()).output().unwrap();
    let v = json(&out);
    assert_eq!(
        out.status.code(),
        Some(exit),
        "{backend} {prop} {startup} sim={simulate}: {v}"
    );
    assert_eq!(v["exit_code"], exit, "{v}");
    assert!(!dir.path().join("unexpected.csv").exists(), "{v}");
    v
}

const INTERPRETED_WALK: Decline = Decline::Generation(
    "this walk requires the interpreter for TLC runtime operations, properties or seeded draws",
);
const NO_PLAN: Decline =
    Decline::Generation("the temporal property Prop, which startup gave no liveness plan");

#[test]
fn temporal_startup_precedes_assumptions_in_both_modes() {
    // TLC rejects the label in liveness setup and the empty domain in the config
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for simulate in [false, true] {
            for (prop, startup, code, kind) in [
                (
                    "L :: [][x' = 0]_x",
                    "ASSUME FALSE",
                    255,
                    "temporal_evaluation",
                ),
                ("L :: [][x' = 0]_x", "", 255, "temporal_evaluation"),
                (r"\A i \in {} : x = i", "ASSUME FALSE", 77, "tautology"),
            ] {
                let v = startup_case(backend, simulate, prop, startup, code);
                assert_eq!(v["error"]["kind"], kind, "{v}");
                assert!(v["trace"].is_null() && v["lasso_trace"].is_null(), "{v}");
            }
            let v = startup_case(backend, simulate, "<>(x = 1)", "ASSUME FALSE", 10);
            assert_eq!(v["error"]["kind"], "assumption", "{v}");
            for prop in ["<>(x = 1)", r"(TRUE \/ <>(x = 1)) /\ <>(x = 1)"] {
                if simulate && forces_compiled(backend) {
                    let v = startup_case(backend, simulate, prop, "", 1);
                    assert_declined(prop, Some(1), &v, INTERPRETED_WALK);
                    continue;
                }
                let v = startup_case(backend, simulate, prop, "", 13);
                assert_eq!(v["violation"]["property"], "Prop", "{v}");
                assert_eq!(
                    v["violation"]["lasso"],
                    json!({"stem": 0, "cycle": 1}),
                    "{v}"
                );
                assert_eq!(v["lasso_trace"]["cycle"][0]["vars"], json!({"x": 0}), "{v}");
                assert_eq!(
                    v["lasso_trace"]["back_to"],
                    json!({"state": 1, "action": "Stuttering"}),
                    "{v}"
                );
                if simulate {
                    assert_eq!(v["simulation"]["states_generated"], 4, "{v}");
                    assert_eq!(v["simulation"]["failing_trace"], 0, "{v}");
                } else {
                    assert_eq!(counts(&v), (2, 3, 2), "{v}");
                }
            }
        }
    }
}

#[test]
fn temporal_startup_with_no_solutions_keeps_simulation_checks() {
    // only ModelChecker rejects zero solutions before assumptions. Simulator
    // still checks assumptions and action properties on the simulated steps
    let fold = r"TRUE \/ <>(x = 1)";
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for startup in ["ASSUME FALSE", ""] {
            let v = startup_case(backend, false, fold, startup, 77);
            assert_eq!(v["error"]["kind"], "tautology", "{v}");
        }
        let v = startup_case(backend, true, fold, "ASSUME FALSE", 10);
        assert_eq!(v["error"]["kind"], "assumption", "{v}");
        let mixed = format!(r"({fold}) /\ [][x' = 0]_x");
        if forces_compiled(backend) {
            for (prop, why) in [(fold, NO_PLAN), (&mixed, INTERPRETED_WALK)] {
                let v = startup_case(backend, true, prop, "", 1);
                assert_declined(prop, Some(1), &v, why);
            }
            continue;
        }
        let v = startup_case(backend, true, fold, "", 0);
        assert_eq!(v["simulation"]["traces_completed"], 1, "{v}");
        assert_eq!(v["simulation"]["states_generated"], 4, "{v}");
        assert!(v["trace"].is_null() && v["violation"].is_null(), "{v}");
        let v = startup_case(backend, true, &mixed, "", 13);
        assert_eq!(v["violation"]["kind"], "action", "{v}");
        assert_eq!(v["simulation"]["states_generated"], 2, "{v}");
        assert_eq!(v["trace"].as_array().unwrap().len(), 2, "{v}");
        assert_eq!(v["trace"][0]["vars"]["x"], 0, "{v}");
        assert_eq!(v["trace"][1]["vars"]["x"], 1, "{v}");
    }
}

#[test]
fn temporal_startup_runs_interpreter_effects_once_in_order() {
    let write = r#"ASSUME CSVWrite("%1$s", <<"late">>, "unexpected.csv") /\ FALSE"#;
    for simulate in [false, true] {
        let v = startup_case("interp", simulate, "L :: [][x' = 0]_x", write, 255);
        assert_eq!(v["error"]["kind"], "temporal_evaluation", "{v}");
        assert_eq!(v["prints"], json!([]), "{v}");
        let v = startup_case("interp", simulate, r"\A i \in {} : x = i", write, 77);
        assert_eq!(v["error"]["kind"], "tautology", "{v}");
        assert_eq!(v["prints"], json!([]), "{v}");
        let printing = r#"PrintT("probe") \/ <>(x = 1)"#;
        let v = startup_case("interp", simulate, printing, write, 1);
        assert_eq!(v["result"], "stopped", "{v}");
        let message = v["error"]["message"].as_str().unwrap();
        assert!(message.contains("PrintT"), "{v}");
        assert_eq!(v["prints"], json!([]), "{v}");
        let v = startup_case(
            "interp",
            simulate,
            "<>(x = 1)",
            r#"Start == PrintT("constant")
ASSUME Start /\ PrintT(TLCGet("diameter")) /\ FALSE"#,
            10,
        );
        assert_eq!(v["error"]["kind"], "assumption", "{v}");
        let diameter = if simulate { "0" } else { "1" };
        assert_eq!(v["prints"], json!(["\"constant\"", diameter]), "{v}");
        // TLC prints no totals where an ASSUME fails before the search starts
        for part in ["trace", "simulation", "stats", "stopped_bfs"] {
            assert!(v[part].is_null(), "{part}: {v}");
        }
    }
}

#[test]
fn tableau_classification_refuses_effectful_constant_prints_without_running_them() {
    let dir = tempfile::tempdir().expect("tempdir");
    for (name, prop) in [
        ("TautPrintEventually", "PrintT(\"RUN-ONCE\") \\/ <>(x = 3)"),
        ("TautPrintAction", "PrintT(\"RUN-ONCE\") \\/ <><<x' = x>>_x"),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 2\nP == {prop}\n====\n"
        );
        let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nPROPERTY P\n";
        let (tla_p, cfg_p) = write_spec(dir.path(), name, &tla, cfg);
        for backend in crate::harness::active_backends(&[AUTO_COLD, "interp", "jit", "rustc"]) {
            let out = run(&[
                "check",
                arg(&tla_p),
                arg(&cfg_p),
                "--cpu",
                "--threads",
                "1",
                "--cpu-backend",
                backend,
            ]);
            assert_eq!(
                out.status.code(),
                Some(1),
                "{name} [{backend}]: stderr={}",
                String::from_utf8_lossy(&out.stderr)
            );
            let printed: Vec<&str> = std::str::from_utf8(&out.stdout)
                .unwrap()
                .lines()
                .map(str::trim)
                .filter(|l| *l == "\"RUN-ONCE\"")
                .collect();
            assert!(
                printed.is_empty(),
                "{name} [{backend}] must not leak PrintT during liveness setup: stdout={}",
                String::from_utf8_lossy(&out.stdout)
            );
        }
    }
}

/// Recursive temporal definitions that cycle return TLC's `StackOverflowError` (exit 255) on
/// both constant-argument loops and state-guarded loops, while terminating temporal recursion
/// translates and passes on every backend (verified against `tools/tla2tools.jar`).
#[test]
fn recursive_temporal_cycles_exit_255_while_terminating_recursion_passes() {
    let dir = tempfile::tempdir().expect("tempdir");
    let loop_tla = "---- MODULE RecTempLoop ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 2\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nRECURSIVE Bad(_)\nBad(b) == IF b THEN <>(x = 1) ELSE Bad(b)\nProp == Bad(FALSE)\n====\n";
    let guard_tla = "---- MODULE RecTempGuard ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 2\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nRECURSIVE Op(_)\nOp(n) == IF n = 0 THEN <>(x = 1) ELSE Op(n)\nProp == Op(x)\n====\n";
    let term_tla = "---- MODULE RecTempTerm ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 2\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nRECURSIVE Reach(_)\nReach(n) == IF n = 0 THEN <>(x = 1) ELSE Reach(n - 1)\nProp == Reach(3)\n====\n";
    let cfg = "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n";

    for (name, tla) in [("RecTempLoop", loop_tla), ("RecTempGuard", guard_tla)] {
        let (tla_p, cfg_p) = write_spec(dir.path(), name, tla, cfg);
        for backend in [AUTO_COLD, "interp", "jit"] {
            let out = run(&[
                "check",
                arg(&tla_p),
                arg(&cfg_p),
                "--cpu",
                "--threads",
                "1",
                "--cpu-backend",
                backend,
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(255), "{name} [{backend}]: {v}");
            assert_eq!(v["exit_code"], 255, "{name} [{backend}]: {v}");
            assert_eq!(
                v["error"]["kind"], "temporal_evaluation",
                "{name} [{backend}]: {v}"
            );
            assert!(
                v["error"]["message"]
                    .as_str()
                    .is_some_and(|m| m.contains("StackOverflowError")),
                "{name} [{backend}]: {v}"
            );
        }
    }

    let (tla_p, cfg_p) = write_spec(dir.path(), "RecTempTerm", term_tla, cfg);
    for backend in [AUTO_COLD, "interp", "jit"] {
        let out = run(&[
            "check",
            arg(&tla_p),
            arg(&cfg_p),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        if forces_compiled(backend) {
            assert_declined(
                "RecTempTerm",
                out.status.code(),
                &v,
                Decline::Generation("state predicate 0 capture 0:0 is a deferred Argument"),
            );
            continue;
        }
        assert_eq!(out.status.code(), Some(0), "RecTempTerm [{backend}]: {v}");
        assert_eq!(v["stats"]["distinct"], 2, "RecTempTerm [{backend}]: {v}");
        assert_eq!(v["stats"]["generated"], 3, "RecTempTerm [{backend}]: {v}");
    }
}

/// `[]P` and `[][A]_v` inside `\A` and `LET` in `PROPERTY` are unfolded and checked as TLC's
/// `SpecProcessor.processConfigProps` checks them, including under `--skip-liveness`.
#[test]
fn boxed_and_action_properties_inside_quantifiers_and_lets_match_tlc() {
    let dir = tempfile::tempdir().expect("tempdir");
    // `[]P` inside `\A` (violated at x = 1, exit 12, 2 distinct, 2 generated, also with --skip-liveness)
    let (qbox_tla, qbox_cfg) = write_spec(
        dir.path(),
        "QuantBoxProp",
        "---- MODULE QuantBoxProp ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\nSpec == Init /\\ [][Next]_x\nProp == \\A S \\in {{0, 2}, {0}} : [](x \\in S)\n====\n",
        "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
    );
    // `[]P` inside `LET` (violated at x = 2, exit 12, 3 distinct, 3 generated)
    let (lbox_tla, lbox_cfg) = write_spec(
        dir.path(),
        "LetBoxProp",
        "---- MODULE LetBoxProp ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\nSpec == Init /\\ [][Next]_x\nProp == LET Ok(v) == v < 2 IN [](Ok(x))\n====\n",
        "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
    );
    // `[][A]_v` inside `\A` (violated at x = 1 -> 2, exit 13, 3 distinct, 3 generated)
    let (qact_tla, qact_cfg) = write_spec(
        dir.path(),
        "QuantActProp",
        "---- MODULE QuantActProp ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\nSpec == Init /\\ [][Next]_x\nProp == \\A k \\in {0, 1} : [][x = k => x' = 1]_x\n====\n",
        "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
    );

    for (name, tla_p, cfg_p, extra, want_exit, want_d, want_g, want_xs) in [
        (
            "QuantBoxProp",
            &qbox_tla,
            &qbox_cfg,
            &[][..],
            12,
            2u64,
            2u64,
            &[0i64, 1][..],
        ),
        (
            "QuantBoxPropSkip",
            &qbox_tla,
            &qbox_cfg,
            &["--skip-liveness"][..],
            12,
            2,
            2,
            &[0, 1],
        ),
        (
            "LetBoxProp",
            &lbox_tla,
            &lbox_cfg,
            &[],
            12,
            3,
            3,
            &[0, 1, 2],
        ),
        (
            "LetBoxPropSkip",
            &lbox_tla,
            &lbox_cfg,
            &["--skip-liveness"],
            12,
            3,
            3,
            &[0, 1, 2],
        ),
        (
            "QuantActProp",
            &qact_tla,
            &qact_cfg,
            &[],
            13,
            3,
            3,
            &[0, 1, 2],
        ),
    ] {
        for backend in [AUTO_COLD, "interp", "jit"] {
            let mut args = vec![
                "check",
                arg(tla_p),
                arg(cfg_p),
                "--cpu",
                "--threads",
                "1",
                "--cpu-backend",
                backend,
                "--json",
            ];
            args.extend_from_slice(extra);
            let out = run(&args);
            let v = json(&out);
            assert_eq!(
                out.status.code(),
                Some(want_exit),
                "{name} [{backend}]: {v}"
            );
            let totals = crate::support::stop_totals(&v);
            assert_eq!(totals["distinct"], want_d, "{name} [{backend}]: {v}");
            assert_eq!(totals["generated"], want_g, "{name} [{backend}]: {v}");
            let xs: Vec<i64> = v["trace"]
                .as_array()
                .expect("trace")
                .iter()
                .map(|s| s["vars"]["x"].as_i64().expect("x int"))
                .collect();
            assert_eq!(xs, want_xs, "{name} [{backend}]: {v}");
        }
    }
}

/// Non-standard `SPECIFICATION` shapes and `TLCGet("distinct")` match `tools/tla2tools.jar`:
/// - `[]P` of an `OpApplNode` at state level exits 255 (`TLC cannot handle the temporal formula`)
/// - `[]P` of a non-`OpApplNode` (`LET` or label) routes to temporal and passes when no temporal
///   `PROPERTY` is checked (exit 0, 3 distinct, 3 generated)
/// - `ENABLED` in `SPECIFICATION` conjoins into `Init` (exit 11 deadlock, 2 distinct, 2 generated)
/// - `TLCGet("distinct")` returns `theFPSet.size()` after admitting kept states and without
///   counting `CONSTRAINT`-pruned states.
#[test]
fn nonstandard_specification_shapes_and_tlcget_distinct_match_tlc() {
    let dir = tempfile::tempdir().expect("tempdir");

    let (box_op_tla, box_op_cfg) = write_spec(
        dir.path(),
        "SpecBoxStateOp",
        "---- MODULE SpecBoxStateOp ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\nSpec == Init /\\ [](x < 3) /\\ [][Next]_x\n====\n",
        "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in [AUTO_COLD, "interp", "jit"] {
        let out = run(&[
            "check",
            arg(&box_op_tla),
            arg(&box_op_cfg),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(
            out.status.code(),
            Some(255),
            "SpecBoxStateOp [{backend}]: {v}"
        );
        assert_eq!(
            v["error"]["kind"], "temporal_evaluation",
            "SpecBoxStateOp [{backend}]: {v}"
        );
        assert!(
            v["error"]["message"]
                .as_str()
                .is_some_and(|m| m.contains("TLC cannot handle the temporal formula")),
            "SpecBoxStateOp [{backend}]: {v}"
        );
    }

    for (name, inner) in [
        ("SpecBoxLet", "[](LET ok == x < 1 IN ok)"),
        ("SpecBoxLabel", "[](L :: (x < 1))"),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\nSpec == Init /\\ {inner} /\\ [][Next]_x\n====\n"
        );
        let (tla_p, cfg_p) = write_spec(
            dir.path(),
            name,
            &tla,
            "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in [AUTO_COLD, "interp", "jit"] {
            let out = run(&[
                "check",
                arg(&tla_p),
                arg(&cfg_p),
                "--cpu",
                "--threads",
                "1",
                "--cpu-backend",
                backend,
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(0), "{name} [{backend}]: {v}");
            assert_eq!(v["stats"]["distinct"], 3, "{name} [{backend}]: {v}");
            assert_eq!(v["stats"]["generated"], 3, "{name} [{backend}]: {v}");
        }
    }

    let (en_tla, en_cfg) = write_spec(
        dir.path(),
        "SpecEnabled",
        "---- MODULE SpecEnabled ----\nEXTENDS Naturals\nVARIABLE x\nInit == x \\in {0, 1}\nNext == x = 0 /\\ x' = 1\nSpec == Init /\\ ENABLED Next /\\ [][Next]_x\n====\n",
        "SPECIFICATION Spec\n",
    );
    for backend in [AUTO_COLD, "interp", "jit"] {
        let out = run(&[
            "check",
            arg(&en_tla),
            arg(&en_cfg),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        if forces_compiled(backend) {
            assert_declined(
                "SpecEnabled",
                out.status.code(),
                &v,
                Decline::Generation("an ENABLED outside a predicate over a stored state"),
            );
            continue;
        }
        assert_eq!(out.status.code(), Some(11), "SpecEnabled [{backend}]: {v}");
        assert_eq!(v["result"], "deadlock", "SpecEnabled [{backend}]: {v}");
        let totals = crate::support::stop_totals(&v);
        assert_eq!(totals["distinct"], 2, "SpecEnabled [{backend}]: {v}");
        assert_eq!(totals["generated"], 2, "SpecEnabled [{backend}]: {v}");
    }

    let (dist_tla, dist_cfg) = write_spec(
        dir.path(),
        "DistinctInv",
        "---- MODULE DistinctInv ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x < 4 /\\ x' = x + 1\nStop == TLCGet(\"distinct\") < 3\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Stop\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in [AUTO_COLD, "interp"] {
        let out = run(&[
            "check",
            arg(&dist_tla),
            arg(&dist_cfg),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "DistinctInv [{backend}]: {v}");
        assert_eq!(
            v["violation"]["property"], "Stop",
            "DistinctInv [{backend}]: {v}"
        );
        let totals = crate::support::stop_totals(&v);
        assert_eq!(totals["distinct"], 3, "DistinctInv [{backend}]: {v}");
        assert_eq!(totals["generated"], 3, "DistinctInv [{backend}]: {v}");
        let xs: Vec<i64> = v["trace"]
            .as_array()
            .expect("trace")
            .iter()
            .map(|s| s["vars"]["x"].as_i64().expect("x int"))
            .collect();
        assert_eq!(xs, [0, 1, 2], "DistinctInv [{backend}]: {v}");
    }

    let (pruned_tla, pruned_cfg) = write_spec(
        dir.path(),
        "DistinctPruned",
        "---- MODULE DistinctPruned ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x < 4 /\\ x' = x + 1\nKeep == x < 2\nInv == (x < 2 => TLCGet(\"distinct\") <= 2) /\\ (x = 2 => TLCGet(\"distinct\") = 2)\n====\n",
        "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in [AUTO_COLD, "interp"] {
        let out = run(&[
            "check",
            arg(&pruned_tla),
            arg(&pruned_cfg),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(
            out.status.code(),
            Some(0),
            "DistinctPruned [{backend}]: {v}"
        );
        assert_eq!(v["stats"]["distinct"], 2, "DistinctPruned [{backend}]: {v}");
        assert_eq!(
            v["stats"]["generated"], 3,
            "DistinctPruned [{backend}]: {v}"
        );
    }
}

/// Regression tests verified directly against `tools/tla2tools.jar`:
/// - A labeled subformula inside a temporal property still has its constant parts probed before
///   search (division by zero exits 255 even when an earlier disjunct holds on every state).
/// - A `RECURSIVE`-declared operator whose body does not call itself (`RECURSIVE R(_)`,
///   `R(n) == FALSE /\ x = n`, top-level and inside `LET`) is left whole by `processConfigProps`
///   and checked as an initial-state property (exit 13), not split into a trivially false config
///   error (exit 151).
/// - `G(p) == []p` with `Prop == G(x = 0)` names the violated invariant `p` (not `G`).
#[test]
fn labeled_probe_declared_recursive_and_boxed_param_name_match_tlc() {
    let dir = tempfile::tempdir().expect("tempdir");

    let (lbl_tla, lbl_cfg) = write_spec(
        dir.path(),
        "LabeledDivZero",
        "---- MODULE LabeledDivZero ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x\nProp == <>((x = 0) \\/ (L :: (x = 1 \\/ (1 \\div 0 = 0))))\n====\n",
        "INIT Init\nNEXT Next\nPROPERTY Prop\n",
    );
    for backend in [AUTO_COLD, "jit"] {
        let out = run(&[
            "check",
            arg(&lbl_tla),
            arg(&lbl_cfg),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(
            out.status.code(),
            Some(255),
            "LabeledDivZero [{backend}]: {v}"
        );
        assert_eq!(
            v["error"]["kind"], "temporal_evaluation",
            "LabeledDivZero [{backend}]: {v}"
        );
    }
    // Tier-0 alone must refuse (not falsely pass exit 0) when probing the labeled division by zero.
    let out_interp = run(&[
        "check",
        arg(&lbl_tla),
        arg(&lbl_cfg),
        "--cpu",
        "--threads",
        "1",
        "--cpu-backend",
        "interp",
        "--json",
    ]);
    assert_ne!(
        out_interp.status.code(),
        Some(0),
        "LabeledDivZero [interp] must not falsely pass: {}",
        String::from_utf8_lossy(&out_interp.stdout)
    );

    let (rec_top_tla, rec_top_cfg) = write_spec(
        dir.path(),
        "DeclaredRecTop",
        "---- MODULE DeclaredRecTop ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x\nRECURSIVE R(_)\nR(n) == FALSE /\\ x = n\nProp == R(0)\n====\n",
        "INIT Init\nNEXT Next\nPROPERTY Prop\n",
    );
    let (rec_let_tla, rec_let_cfg) = write_spec(
        dir.path(),
        "DeclaredRecLet",
        "---- MODULE DeclaredRecLet ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x\nProp == LET RECURSIVE R(_)\n            R(n) == FALSE /\\ x = n\n        IN R(0)\n====\n",
        "INIT Init\nNEXT Next\nPROPERTY Prop\n",
    );
    for (name, tla_p, cfg_p) in [
        ("DeclaredRecTop", &rec_top_tla, &rec_top_cfg),
        ("DeclaredRecLet", &rec_let_tla, &rec_let_cfg),
    ] {
        for backend in [AUTO_COLD, "interp", "jit"] {
            let out = run(&[
                "check",
                arg(tla_p),
                arg(cfg_p),
                "--cpu",
                "--threads",
                "1",
                "--cpu-backend",
                backend,
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(13), "{name} [{backend}]: {v}");
            assert_eq!(v["result"], "violation", "{name} [{backend}]: {v}");
            assert_eq!(
                v["violation"]["property"], "Prop",
                "{name} [{backend}]: {v}"
            );
        }
    }

    let (box_p_tla, box_p_cfg) = write_spec(
        dir.path(),
        "BoxedParamName",
        "---- MODULE BoxedParamName ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = 1\nG(p) == []p\nProp == G(x = 0)\n====\n",
        "INIT Init\nNEXT Next\nPROPERTY Prop\n",
    );
    for backend in [AUTO_COLD, "interp", "jit"] {
        let out = run(&[
            "check",
            arg(&box_p_tla),
            arg(&box_p_cfg),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        if forces_compiled(backend) {
            assert_declined(
                "BoxedParamName",
                out.status.code(),
                &v,
                Decline::Generation("invariant p capture 0:0 is a deferred Argument"),
            );
            continue;
        }
        assert_eq!(
            out.status.code(),
            Some(12),
            "BoxedParamName [{backend}]: {v}"
        );
        assert_eq!(
            v["violation"]["property"], "p",
            "BoxedParamName [{backend}]: {v}"
        );
        let totals = crate::support::stop_totals(&v);
        assert_eq!(totals["distinct"], 2, "BoxedParamName [{backend}]: {v}");
        assert_eq!(totals["generated"], 2, "BoxedParamName [{backend}]: {v}");
    }

    // A `RECURSIVE`-declared temporal operator whose body conjoins `FALSE` (`R(n) == FALSE /\
    // <>(x = n)`, top-level or in `LET`) is left whole by `SpecProcessor.processConfigProps`
    // (NOT rejected as a trivially-false config error exit 151) and checked as a temporal
    // property (TLC exits 12, 1 distinct, 2 generated).
    let (rec_tf_tla, rec_tf_cfg) = write_spec(
        dir.path(),
        "RecTempFalse",
        "---- MODULE RecTempFalse ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x\nRECURSIVE R(_)\nR(n) == FALSE /\\ <>(x = n)\nProp == R(0)\n====\n",
        "INIT Init\nNEXT Next\nPROPERTY Prop\n",
    );
    let (rec_tf_let_tla, rec_tf_let_cfg) = write_spec(
        dir.path(),
        "RecTempFalseLet",
        "---- MODULE RecTempFalseLet ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x\nProp == LET RECURSIVE R(_)\n            R(n) == FALSE /\\ <>(x = n)\n        IN R(0)\n====\n",
        "INIT Init\nNEXT Next\nPROPERTY Prop\n",
    );
    for (name, tla_p, cfg_p) in [
        ("RecTempFalse", &rec_tf_tla, &rec_tf_cfg),
        ("RecTempFalseLet", &rec_tf_let_tla, &rec_tf_let_cfg),
    ] {
        for backend in [AUTO_COLD, "interp", "jit"] {
            let out = run(&[
                "check",
                arg(tla_p),
                arg(cfg_p),
                "--cpu",
                "--threads",
                "1",
                "--cpu-backend",
                backend,
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(12), "{name} [{backend}]: {v}");
            assert_eq!(v["result"], "violation", "{name} [{backend}]: {v}");
            assert_eq!(
                v["violation"]["property"], "Prop",
                "{name} [{backend}]: {v}"
            );
            let totals = crate::support::stop_totals(&v);
            assert_eq!(totals["distinct"], 1, "{name} [{backend}]: {v}");
            assert_eq!(totals["generated"], 2, "{name} [{backend}]: {v}");
        }
    }

    // `IF c THEN <>Q ELSE <>R` where `c` is temporal-level (`TRUE \/ <>P` or `FALSE /\ <>P`)
    // short-circuits on the empty state in TLC, selecting the chosen branch without rejecting
    // the temporal-level guard (TLC 2026.11.28: 2 distinct, 3 generated; exit 0 when the
    // chosen branch holds, exit 13 when violated).
    let if_cases = [
        (
            "TemporalIfTruePass",
            "IF TRUE \\/ <>(x = 0) THEN <>(x = 1) ELSE <>(x = 2)",
            0,
        ),
        (
            "TemporalIfFalsePass",
            "IF FALSE /\\ <>(x = 0) THEN <>(x = 2) ELSE <>(x = 1)",
            0,
        ),
        (
            "TemporalIfTrueFail",
            "IF TRUE \\/ <>(x = 0) THEN <>(x = 2) ELSE <>(x = 1)",
            13,
        ),
    ];
    for (name, prop, expected_exit) in if_cases {
        let tla = format!(
            "---- MODULE {name} ----\nVARIABLE x\nInit == x = 0\nNext == x' = IF x = 0 THEN 1 ELSE 0\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nProp == {prop}\n====\n"
        );
        let (tla_p, cfg_p) = write_spec(
            dir.path(),
            name,
            &tla,
            "SPECIFICATION Spec\nPROPERTY Prop\n",
        );
        for backend in [AUTO_COLD, "interp", "jit"] {
            let out = run(&[
                "check",
                arg(&tla_p),
                arg(&cfg_p),
                "--cpu",
                "--threads",
                "1",
                "--cpu-backend",
                backend,
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(
                out.status.code(),
                Some(expected_exit),
                "{name} [{backend}]: {v}"
            );
            assert_eq!(counts(&v), (2, 3, 2), "{name} [{backend}]: {v}");
            if expected_exit == 13 {
                assert_eq!(v["result"], "violation", "{name} [{backend}]: {v}");
                assert_eq!(
                    v["violation"]["property"], "Prop",
                    "{name} [{backend}]: {v}"
                );
            } else {
                assert_eq!(v["result"], "ok", "{name} [{backend}]: {v}");
            }
        }
    }

    // 31 strong-fairness conjuncts wrapped inside `IF TRUE` and a label overflow TLC's 32-bit
    // `LNN.toDNF` count (TLC 2026.11.28: exit 255, and 30 exhaust its heap), an artificial
    // limit. The copies are one SF_x(Next), which TLC checks with 3 conjuncts: exit 0, 2
    // distinct, 3 generated. Every backend checks fairness factored, so each gives that answer
    let (sf_tla, sf_cfg) = write_spec(
        dir.path(),
        "SfIfLabelDnfLimit",
        "---- MODULE SfIfLabelDnfLimit ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nSpec == Init /\\ [][Next]_x /\\ (IF TRUE THEN L :: (\\A i \\in 1..31 : SF_x(Next)) ELSE TRUE)\nProp == <>(x = 1)\n====\n",
        "SPECIFICATION Spec\nPROPERTY Prop\n",
    );
    for backend in [AUTO_COLD, "interp", "jit"] {
        let out = run(&[
            "check",
            arg(&sf_tla),
            arg(&sf_cfg),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(
            out.status.code(),
            Some(0),
            "SfIfLabelDnfLimit [{backend}]: {v}"
        );
        assert_eq!(v["result"], "ok", "SfIfLabelDnfLimit [{backend}]: {v}");
        assert_eq!(counts(&v), (2, 3, 2), "SfIfLabelDnfLimit [{backend}]: {v}");
    }
}

#[test]
fn many_infinitely_often_promises_and_lasso_length_match_tlc() {
    // Negating `\E n \in 1..12 : <>[](hr = n)` gives 12 `[]<>(hr # n)` promises, which
    // builds a linear promise automaton rather than an exponential expansion, and the lasso
    // credits promises met on earlier hops so its cycle has TLC's 12 states (not 24+).
    let dir = tempfile::tempdir().expect("tempdir");
    let (tla_p, cfg_p) = write_spec(
        dir.path(),
        "HourClockSettles",
        "---- MODULE HourClockSettles ----\n\
         EXTENDS Naturals\n\
         VARIABLE hr\n\
         HCini == hr \\in 1..12\n\
         HCnxt == hr' = (hr % 12) + 1\n\
         LSpec == HCini /\\ [][HCnxt]_hr /\\ WF_hr(HCnxt)\n\
         ClockSettles == \\E n \\in 1..12 : <>[](hr = n)\n\
         ====\n",
        "SPECIFICATION LSpec\nPROPERTY ClockSettles\n",
    );
    for backend in crate::harness::active_backends(&[AUTO_COLD, "jit", "rustc"]) {
        let out = run(&[
            "check",
            arg(&tla_p),
            arg(&cfg_p),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(
            out.status.code(),
            Some(13),
            "HourClockSettles [{backend}]: {v}"
        );
        assert_eq!(v["exit_code"], 13, "HourClockSettles [{backend}]: {v}");
        assert_eq!(
            v["stats"]["distinct"], 12,
            "HourClockSettles [{backend}]: {v}"
        );
        assert_eq!(
            v["stats"]["generated"], 24,
            "HourClockSettles [{backend}]: {v}"
        );
        assert_eq!(v["stats"]["depth"], 1, "HourClockSettles [{backend}]: {v}");
        assert_eq!(
            v["violation"]["property"], "ClockSettles",
            "HourClockSettles [{backend}]: {v}"
        );
        assert_eq!(
            v["violation"]["lasso"]["stem"], 0,
            "HourClockSettles [{backend}]: {v}"
        );
        assert_eq!(
            v["violation"]["lasso"]["cycle"], 12,
            "HourClockSettles [{backend}]: {v}"
        );
    }
}

#[test]
fn configuration_then_assumptions_then_properties_precede_initial_states() {
    let dir = tempfile::tempdir().unwrap();
    for (name, prop, assumption, exit, expected) in [
        (
            "BareBeforeSetup",
            "x' = x",
            " /\\ <>(1 \\div 0 = 0)",
            151,
            "action-level",
        ),
        ("BareSquare", "[x' = x]_x", "", 151, "action-level"),
        ("BareAngle", "<<x' = x>>_x", "", 151, "action-level"),
        (
            "SpecBeforeProp",
            "<>(1 \\div 0 = 0)",
            " /\\ WF_x(Next) /\\ SF_x(Next) /\\ <>(<<1>>[2] = 0)",
            255,
            "<<1>>",
        ),
        (
            "PropBeforeInit",
            "<>(1 \\div 0 = 0)",
            " /\\ WF_x(Next) /\\ SF_x(Next)",
            255,
            "\\div",
        ),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE x\nInit == x \\in {{}}\nNext == x' = (x + 1) % 2\nSpec == Init /\\ [][Next]_x{assumption}\nProp == {prop}\n====\n"
        );
        let (p, cfg) = write_spec(
            dir.path(),
            name,
            &tla,
            "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let out = run(&[
                "check",
                arg(&p),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(exit), "{name} {backend}: {v}");
            assert_eq!(v["exit_code"], exit, "{name} {backend}: {v}");
            assert!(
                v["error"]["message"].as_str().unwrap().contains(expected),
                "{name} {backend}: {v}"
            );
            assert!(v["stats"].is_null() && v["trace"].is_null(), "{v}");
        }
    }
}

#[test]
fn mixed_action_and_eventuality_check_the_first_step_before_the_lasso() {
    let dir = tempfile::tempdir().unwrap();
    let (p, cfg) = write_spec(
        dir.path(),
        "MixedStep",
        "---- MODULE MixedStep ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 2\nSpec == Init /\\ [][Next]_x\nProp == [][x' = x]_x /\\ <>(x = 1)\n====\n",
        "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let out = run(&[
            "check",
            arg(&p),
            arg(&cfg),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(13), "{backend}: {v}");
        assert_eq!(v["violation"]["kind"], "action", "{v}");
        assert_eq!(
            v["violation"]["property"],
            "line 7, col 9 to line 7, col 20 of module MixedStep"
        );
        assert_eq!(counts(&v), (2, 2, 2));
        let xs: Vec<_> = v["trace"]
            .as_array()
            .unwrap()
            .iter()
            .map(|s| s["vars"]["x"].as_i64().unwrap())
            .collect();
        assert_eq!(xs, [0, 1]);
        assert!(v["lasso_trace"].is_null());
    }
}

#[test]
fn fairness_does_not_renumber_property_errors() {
    let dir = tempfile::tempdir().unwrap();
    let (p, cfg) = write_spec(
        dir.path(),
        "FairAtom",
        "---- MODULE FairAtom ----\nEXTENDS Naturals, Sequences\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 3\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nProp == []<>(<<0>>[x + 1] = 0)\n====\n",
        "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let out = run(&[
            "check",
            arg(&p),
            arg(&cfg),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(255), "{backend}: {v}");
        assert_eq!(
            v["error"]["atom"], "Prop: state predicate 0",
            "{backend}: {v}"
        );
        let totals = crate::support::stop_totals(&v);
        assert_eq!(totals["generated"], 3, "{backend}: {v}");
        assert_eq!(totals["distinct"], 3, "{backend}: {v}");
        let xs: Vec<_> = v["trace"]
            .as_array()
            .unwrap()
            .iter()
            .map(|s| s["vars"]["x"].as_i64().unwrap())
            .collect();
        assert_eq!(xs, [0, 1], "{backend}: {v}");
    }
}

/// TLC folds each of these PROPERTYs to FALSE and finds the violation as it expands the first
/// state: exit 12 with the trace `[0]`, before `Next` fails on the state after it and before
/// the liveness check of the finished graph, which a `[]<>` or `<>[]` part waits for (exit 13).
/// A compiled backend may decline, without an answer
#[test]
fn a_property_that_folds_to_false_is_decided_on_the_first_expansion() {
    let folded = [
        "IF FALSE THEN <>FALSE ELSE FALSE",
        "IF FALSE THEN [](x < 1) ELSE FALSE",
        "IF FALSE THEN <>(x = 1) ELSE 1 = 2",
        "IF TRUE THEN FALSE ELSE <>(x = 1)",
        r"L :: ([](x >= 0) /\ FALSE)",
        r"L :: (1 = 2 /\ [](x < 9))",
        "IF FALSE THEN <>FALSE ELSE x = 1",
        "IF x = 1 THEN <>(x = 1) ELSE FALSE",
        "L :: ([]([]FALSE))",
    ];
    let step = r"x < 2 /\ x' = x + 1";
    let failing = r"x < 2 /\ x' = <<1>>[x + 1]";
    let mut cases = Vec::new();
    for prop in folded {
        cases.push((prop, step, 12, (2, 2)));
        cases.push((prop, failing, 12, (2, 2)));
        cases.push((prop, "UNCHANGED x", 12, (2, 1)));
    }
    cases.push(("[]<>FALSE", step, 13, (3, 3)));
    cases.push((r"[](x = 0) \/ <>[]FALSE", step, 13, (3, 3)));

    let dir = tempfile::tempdir().expect("tempdir");
    for (prop, next, exit, totals) in cases {
        let tla = format!(
            "---- MODULE Folded ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == {next}\nSpec == Init /\\ [][Next]_x\nProp == {prop}\n====\n"
        );
        let cfg = "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n";
        let (spec, conf) = write_spec(dir.path(), "Folded", &tla, cfg);
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let (code, v) = crate::support::check(&spec, &conf, backend, &[]);
            let at = format!("{prop} with Next == {next} on {backend}: {v}");
            if matches!(backend, "jit" | "rustc") && code == Some(1) {
                assert_eq!(v["result"], "stopped", "{at}");
                assert_eq!(v["error"]["reason"], "unsupported", "{at}");
                assert!(v["violation"].is_null() && v["trace"].is_null(), "{at}");
                continue;
            }
            assert_eq!(code, Some(exit), "{at}");
            assert_eq!(v["result"], "violation", "{at}");
            assert_eq!(v["violation"]["property"], "Prop", "{at}");
            let stats = crate::harness::closing(&v);
            assert_eq!(
                (stats["generated"].as_u64(), stats["distinct"].as_u64()),
                (Some(totals.0), Some(totals.1)),
                "{at}"
            );
            if exit == 12 {
                assert_eq!(v["trace"].as_array().map(Vec::len), Some(1), "{at}");
                assert_eq!(v["trace"][0]["vars"]["x"], 0, "{at}");
                assert!(v["lasso_trace"].is_null(), "{at}");
            } else {
                assert!(v["lasso_trace"].is_object(), "{at}");
            }
        }
    }
}

/// TLC folds the PROPERTYs and the SPECIFICATION together before it looks for an action it takes
/// nowhere (`<><<A>>_v` outside `[]`): beside a PROPERTY that folds to FALSE there is no error, in
/// either order, and one the folding keeps stops the check before any state (exit 255). A
/// simulation walks on where the folding leaves nothing to check. A compiled backend may
/// decline, without an answer
#[test]
fn an_action_form_is_an_error_only_where_folding_keeps_it() {
    let tla = r"---- MODULE Adjacent ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Folded == IF FALSE THEN <>FALSE ELSE FALSE
Other == <><<x' = x + 1>>_x
Taut == IF TRUE THEN TRUE ELSE <>FALSE
Plain == Init /\ [][Next]_x
FalseSpec == Plain /\ Folded
====
";
    // the SPECIFICATION, the PROPERTYs, and TLC's exit code for the search and a simulation
    let cases = [
        ("Plain", "Other Folded", 12, 13),
        ("Plain", "Folded Other", 12, 13),
        ("Plain", "Folded", 12, 13),
        ("Plain", "Other", 255, 255),
        ("Plain", "Other Taut", 255, 255),
        ("Plain", "Taut Other", 255, 255),
        ("FalseSpec", "Other", 77, 0),
        ("FalseSpec", "Other Folded", 77, 0),
    ];
    let simulation = [
        "--simulate",
        "--num-traces",
        "5",
        "--depth",
        "5",
        "--seed",
        "23",
    ]
    .map(String::from);
    let dir = tempfile::tempdir().expect("tempdir");
    for (behavior, props, search, walk) in cases {
        let cfg = format!("SPECIFICATION {behavior}\nPROPERTY {props}\nCHECK_DEADLOCK FALSE\n");
        let (spec, conf) = write_spec(dir.path(), "Adjacent", tla, &cfg);
        for (exit, extra) in [(search, &[][..]), (walk, &simulation[..])] {
            for backend in BACKENDS.into_iter().chain(["interp"]) {
                let (code, v) = crate::support::check(&spec, &conf, backend, extra);
                let at = format!("{behavior} with {props} on {backend} {extra:?}: {v}");
                if exit != 77 && matches!(backend, "jit" | "rustc") && code == Some(1) {
                    assert_eq!(v["result"], "stopped", "{at}");
                    assert_eq!(v["error"]["reason"], "unsupported", "{at}");
                    assert!(v["violation"].is_null() && v["trace"].is_null(), "{at}");
                    continue;
                }
                assert_eq!(code, Some(exit), "{at}");
                match exit {
                    12 => {
                        assert_eq!(v["violation"]["property"], "Folded", "{at}");
                        assert_eq!(v["trace"].as_array().map(Vec::len), Some(1), "{at}");
                        assert_eq!(v["trace"][0]["vars"]["x"], 0, "{at}");
                        let stats = crate::harness::closing(&v);
                        assert_eq!(stats["generated"], 2, "{at}");
                        assert_eq!(stats["distinct"], 2, "{at}");
                    }
                    13 => assert_eq!(v["violation"]["property"], "Folded", "{at}"),
                    255 => {
                        assert_eq!(v["error"]["kind"], "temporal_evaluation", "{at}");
                        assert!(v["trace"].is_null() && v["lasso_trace"].is_null(), "{at}");
                    }
                    77 => {
                        assert_eq!(v["error"]["kind"], "tautology", "{at}");
                        assert!(
                            v["violation"].is_null()
                                && v["trace"].is_null()
                                && v["stats"].is_null(),
                            "{at}"
                        );
                    }
                    _ => assert!(v["violation"].is_null() && v["error"].is_null(), "{at}"),
                }
            }
        }
    }
}

pub(super) enum Expected {
    Pass,
    InitialInvariant,
    LaterInvariant,
    InitialProperty,
    /// The run stutters at x = 0
    Stutter,
    /// The run steps to x = 1 and stutters there
    LateStutter,
    Config,
    TemporalError,
    WitnessError,
}

pub(super) fn check_temporal_case(prop: &str, fair: &str, expected: Expected) {
    use Expected::*;
    let (exit, result, inv) = match expected {
        Pass => (0, "ok", ""),
        InitialInvariant => (12, "violation", "x = 1"),
        LaterInvariant => (12, "violation", "x < 2"),
        InitialProperty | Stutter | LateStutter => (13, "violation", ""),
        Config => (151, "stopped", ""),
        TemporalError | WitnessError => (255, "error", ""),
    };
    let dir = tempfile::tempdir().unwrap();
    let (inv_def, inv_cfg) = if inv.is_empty() {
        (String::new(), "")
    } else {
        (format!("Inv == {inv}"), "INVARIANT Inv")
    };
    let tla = format!(
        r"---- MODULE Probe ----
EXTENDS Naturals, Sequences
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x {fair}
Op(P(_)) == FALSE
L(p) == x
LC(p) == 1
Pred(p) == x = p
C == 1 = 2
D == 42
CONSTANT K
Never(v) == FALSE
Pick(a,b) == b
{inv_def}
Prop == {prop}
====
"
    );
    let cfg = format!(
        "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\nCONSTANT K = 42\n{inv_cfg}\n"
    );
    let (p, f) = write_spec(dir.path(), "Probe", &tla, &cfg);
    for backend in ["interp"].into_iter().chain(BACKENDS) {
        let out = run(&[
            "check",
            arg(&p),
            arg(&f),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        let at = format!("{prop} {backend}: {v}");
        assert_eq!(out.status.code(), Some(exit), "{at}");
        assert_eq!(v["exit_code"], exit, "{at}");
        assert_eq!(v["result"], result, "{at}");
        let stopped = crate::support::stop_totals(&v);
        match expected {
            Pass => assert_eq!(counts(&v), (3, 3, 3), "{at}"),
            Stutter => {
                assert_eq!(counts(&v), (3, 3, 3), "{at}");
                assert_eq!(v["violation"]["property"], "Prop", "{at}");
                let lasso = &v["lasso_trace"];
                assert_eq!(lasso["stem"], json!([]), "{at}");
                assert_eq!(lasso["cycle"].as_array().map(Vec::len), Some(1), "{at}");
                assert_eq!(lasso["cycle"][0]["vars"]["x"], 0, "{at}");
                assert_eq!(lasso["back_to"]["state"], 1, "{at}");
            }
            LateStutter => {
                assert_eq!(counts(&v), (3, 3, 3), "{at}");
                assert_eq!(v["violation"]["property"], "Prop", "{at}");
                let lasso = &v["lasso_trace"];
                let xs = ["stem", "cycle"].map(|part| {
                    let states = lasso[part].as_array().into_iter().flatten();
                    states.map(|s| s["vars"]["x"].clone()).collect::<Vec<_>>()
                });
                assert_eq!(xs, [[json!(0)], [json!(1)]], "{at}");
                assert_eq!(lasso["back_to"]["state"], 2, "{at}");
            }
            InitialInvariant | LaterInvariant | InitialProperty => {
                let (name, states) = match expected {
                    InitialProperty => {
                        // TLC reports the initial state before it closes Init
                        for field in ["stats", "stopped_bfs", "compiled_bfs"] {
                            assert!(v[field].is_null(), "{field}: {at}");
                        }
                        assert_eq!(v["violation"]["kind"], "initial", "{at}");
                        ("Prop", vec![0])
                    }
                    LaterInvariant => {
                        assert_eq!(stopped["generated"], 3, "{at}");
                        assert_eq!(stopped["distinct"], 3, "{at}");
                        ("Inv", vec![0, 1, 2])
                    }
                    _ => ("Inv", vec![0]),
                };
                assert_eq!(v["violation"]["property"], name, "{at}");
                let trace: Vec<_> = v["trace"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|s| s["vars"]["x"].as_i64().unwrap())
                    .collect();
                assert_eq!(trace, states, "{at}");
            }
            Config | TemporalError => {
                assert!(v["stats"].is_null() && stopped.is_null(), "{at}");
                assert_eq!(
                    v["error"]["kind"],
                    if matches!(expected, Config) {
                        "config"
                    } else {
                        "temporal_evaluation"
                    },
                    "{at}"
                );
            }
            WitnessError => {
                assert_eq!(v["error"]["kind"], "liveness_evaluation", "{at}");
                assert_eq!(stopped["generated"], 2, "{at}");
                assert_eq!(stopped["distinct"], 2, "{at}");
                assert_eq!(v["trace"][0]["vars"]["x"], 0, "{at}");
            }
        }
    }
}

#[test]
fn initial_method_errors_and_identity_view_safety_keep_the_initial_trace() {
    // TLC runs every solution of its liveness step before it reports the safety violation,
    // so a later atom dividing by zero adds an exception error to it, which no answer can
    // carry
    for (next, prop, view, exit, count) in [
        (
            "x' = 1",
            r#"<>(Cardinality({x, "a"}) = 1)"#,
            "",
            Some(255),
            1,
        ),
        (
            r"IF x = 0 THEN x' = 1 ELSE x' = 1 \div 0",
            "~<>(x = 0)",
            "VIEW V",
            Some(12),
            2,
        ),
        (
            "x' = 1",
            r"~<>(x = 0) /\ []<>(1 \div x = 0)",
            "VIEW V",
            None,
            2,
        ),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Integers, FiniteSets\nVARIABLE x\nInit == x = 0\nNext == {next}\nV == x\nProp == {prop}\n====\n"
        );
        let cfg = format!("INIT Init\nNEXT Next\nPROPERTY Prop\n{view}\n");
        let (p, c) = write_spec(dir.path(), "M", &tla, &cfg);
        for backend in ["interp"].into_iter().chain(BACKENDS) {
            let (code, v) = crate::support::check(&p, &c, backend, &["--no-cache".into()]);
            // no compiled value holds a set of an integer and a string, and no compiled search
            // checks a safety-temporal PROPERTY under a VIEW
            if view.is_empty() && matches!(backend, "jit" | "rustc") {
                use super::evaluation_order::{Decline, assert_declined};
                assert_declined(backend, code, &v, Decline::RuntimeSort);
                continue;
            }
            let Some(exit) = exit.filter(|_| !matches!(backend, "jit" | "rustc")) else {
                super::tableau_constants::refused(code, &v, backend);
                continue;
            };
            assert_eq!(code, Some(exit), "{backend}: {v}");
            assert_eq!(crate::harness::closing(&v)["generated"], count, "{v}");
            assert_eq!(crate::harness::closing(&v)["distinct"], count, "{v}");
            assert_eq!(crate::harness::closing(&v)["queue"], 1, "{v}");
            assert_eq!(v["trace"].as_array().unwrap().len(), 1);
            assert_eq!(v["trace"][0]["vars"]["x"], 0);
            assert_eq!(v["prints"], json!([]));
        }
    }
}

/// `~<>(x = 0)` fails on the initial state, so TLC stops as it generates x = 1 with a finite
/// trace (exit 12, 2 generated, 2 distinct, 1 on the queue, depth 2), while `<>(x = 0)` and
/// `[]<>(x = 0)` are decided on the whole graph of 4 states
#[test]
fn a_finite_failure_stops_the_search_and_cycle_checks_finish_it() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let modes: [&[&str]; 3] = [
        &[],
        &["--compact", "16"],
        &["--spill", arg(&spill), "--spill-ram", "0"],
    ];
    for (name, prop, exit) in [
        ("FiniteFails", "~<>(x = 0)", 12),
        ("CycleHolds", "<>(x = 0)", 0),
        ("CycleFails", "[]<>(x = 0)", 13),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\
             Next == x < 3 /\\ x' = x + 1\nSpec == Init /\\ [][Next]_x\nProp == {prop}\n====\n"
        );
        let cfg = "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n";
        let (spec, conf) = write_spec(dir.path(), name, &tla, cfg);
        for b in BACKENDS.into_iter().chain(["interp"]) {
            for extra in modes {
                if b == "interp" && !extra.is_empty() {
                    continue;
                }
                let _ = std::fs::remove_dir_all(&spill);
                let mut args = vec!["--threads".to_owned(), "1".to_owned()];
                args.extend(extra.iter().map(|s| s.to_string()));
                let (code, v) = crate::support::check(&spec, &conf, b, &args);
                let at = format!("{name} {b} {extra:?}: {v}");
                assert_eq!(code, Some(exit), "{at}");
                if exit != 12 {
                    assert_eq!(counts(&v), (4, 4, 4), "{at}");
                    assert_eq!(v["lasso_trace"].is_null(), exit == 0, "{at}");
                    continue;
                }
                assert_eq!(v["violation"]["property"], "Prop", "{at}");
                assert!(v["lasso_trace"].is_null(), "{at}");
                let s = crate::support::stop_totals(&v);
                let got = ["generated", "distinct", "queue", "depth"].map(|k| s[k].as_u64());
                assert_eq!(got, [2, 2, 1, 2].map(Some), "{at}");
                let xs: Vec<_> = v["trace"]
                    .as_array()
                    .unwrap_or_else(|| panic!("a trace: {at}"))
                    .iter()
                    .map(|s| s["vars"]["x"].as_i64())
                    .collect();
                assert_eq!(xs, [Some(0)], "{at}");
            }
        }
    }
}
