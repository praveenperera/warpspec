//! Which exit code an invariant that raises an evaluation error gives: TLC checks the
//! invariants on every successor, even one a CONSTRAINT or ACTION_CONSTRAINT prunes, and on a
//! pruned one it then fails to fingerprint that successor as it prints the trace, so it exits
//! 75 rather than the 76 of a kept successor. warpspec once answered 76 for both

use crate::support::{BACKENDS, check, modes, write_spec};

/// A spec whose invariant `Inv` raises an error on the successor `x = 1`: `1` is no tuple
fn spec(name: &str, extra: &str) -> String {
    format!(
        "---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLES x, y\nInit == x = 0 /\\ y = {{}}\nNext == x' = x + 1 /\\ y' = {{}}\nInv == x = 0 \\/ 1 \\in ({{0}} \\X {{0}})\n{extra}\n====\n"
    )
}

/// TLC 2026.11.28's exit code and trace on both CPU backends under exact, `--compact`,
/// `--spill` and `--no-trace`
#[test]
fn an_invariant_error_on_a_pruned_successor_exits_75() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cases = [
        // TLC prints both states, then cannot fingerprint the pruned second one
        ("PrunedErr", "Keep == x < 1", "CONSTRAINT Keep", 75, true),
        (
            "ActionPrunedErr",
            "Keep == x' < 1",
            "ACTION_CONSTRAINT Keep",
            75,
            true,
        ),
        // a kept successor's error is TLC's invariant evaluation error
        ("KeptErr", "", "", 76, false),
    ];
    for (name, extra, cfg, want, pruned) in cases {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &spec(name, extra),
            &format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\n{cfg}\n"),
        );
        let mut runs = modes(dir.path(), name).to_vec();
        runs.push(vec!["--no-trace".to_string()]);
        for backend in BACKENDS {
            for (i, mode) in runs.iter().enumerate() {
                let (code, v) = check(&tla, &cfg, backend, mode);
                let what = format!("{name} mode {i} {backend}: {v}");
                assert_eq!(code, Some(want), "{what}");
                assert_eq!(v["error"]["kind"], "evaluation", "{what}");
                assert_eq!(v["error"]["invariant"], "Inv", "{what}");
                if mode.iter().any(|a| a == "--no-trace") {
                    assert!(v["trace"].is_null(), "{what}");
                    continue;
                }
                let trace = v["trace"].as_array().expect("a trace");
                let xs: Vec<_> = trace.iter().map(|s| s["tla"]["x"].clone()).collect();
                assert_eq!(xs, ["0", "1"], "{what}");
                assert_eq!(
                    trace[1]["pruned"].as_bool().unwrap_or(false),
                    pruned,
                    "{what}"
                );
            }
        }
    }
}

/// `LaterPrunedErr`: `x = 0, 1, 2` are kept and `x = 3` is pruned while raising an invariant
/// evaluation error. Its pruned origin is determined during search, independent of
/// `--trace-limit` and `--no-trace`, across exact/`--compact`/`--spill`/`--continue`, while
/// DFID and `--simulate` keep exit 76 as TLC 2026.11.28 does
#[test]
fn pruned_invariant_origin_is_independent_of_trace_limit_and_mode() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let (tla, cfg) = write_spec(
        dir.path(),
        "LaterPrunedErr",
        "---- MODULE LaterPrunedErr ----\nEXTENDS Integers, TLC, FiniteSets\nVARIABLES x, y\nInit == x = 0 /\\ y = {}\nNext == x' = x + 1 /\\ y' = {}\nInv == x < 3 \\/ 1 \\in ({0} \\X {0})\nKeep == x < 3\n====\n",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\nCONSTRAINT Keep\n",
    );
    let mut bfs_runs = modes(dir.path(), "LaterPrunedErr").to_vec();
    bfs_runs.push(vec!["--trace-limit".into(), "1".into()]);
    bfs_runs.push(vec![
        "--trace-limit".into(),
        "1".into(),
        "--no-trace".into(),
    ]);
    // compact + tight trace limit exercises the compact frontier tie-breaker
    bfs_runs.push(vec![
        "--compact".into(),
        "16".into(),
        "--skip-liveness".into(),
        "--trace-limit".into(),
        "1".into(),
    ]);
    for backend in BACKENDS {
        for (i, extra) in bfs_runs.iter().enumerate() {
            let (code, v) = check(&tla, &cfg, backend, extra);
            let what = format!("LaterPrunedErr run {i} {extra:?} {backend}: {v}");
            assert_eq!(code, Some(75), "{what}");
        }
        // one state cannot place the error in compiled replay. The interpreter
        // counts the search as it goes, even when it cannot keep the trace
        let short = ["--continue", "--trace-limit", "1"].map(String::from);
        let (code, v) = check(&tla, &cfg, backend, &short);
        assert!(v["trace"].is_null(), "{backend}: {v}");
        assert!(v["compiled_bfs"].is_null(), "{backend}: {v}");
        if backend == crate::harness::AUTO_COLD {
            assert_eq!(code, Some(75), "{backend}: {v}");
            assert_eq!(v["cpu_backend"], "interp", "{v}");
            assert_eq!(v["error"]["kind"], "evaluation", "{v}");
            assert_eq!(v["error"]["invariant"], "Inv", "{v}");
            let totals = &v["stopped_bfs"];
            assert_eq!(totals["generated"], 4, "{v}");
            assert_eq!(totals["distinct"], 3, "{v}");
            assert_eq!(totals["depth"], 3, "{v}");
            assert_eq!(totals["queue"], 0, "{v}");
        } else {
            assert_eq!(code, Some(1), "{backend}: {v}");
            assert_eq!(v["error"]["kind"], "runner", "{backend}: {v}");
            assert!(v["stopped_bfs"].is_null(), "{backend}: {v}");
        }
        let (code, v) = check(&tla, &cfg, backend, &["--continue".to_string()]);
        assert_eq!(code, Some(75), "{backend}: {v}");
        assert_eq!(
            v["invariants_before_stop"],
            serde_json::json!([]),
            "{backend}: {v}"
        );
        // DFID and simulation keep exit 76 on pruned invariant evaluation errors (matching TLC)
        for extra in [
            vec!["--dfid".into(), "5".into()],
            vec!["--simulate".into(), "--seed".into(), "1".into()],
        ] {
            let (code, v) = check(&tla, &cfg, backend, &extra);
            let what = format!("LaterPrunedErr {extra:?} {backend}: {v}");
            assert_eq!(code, Some(76), "{what}");
        }
    }
}

/// `PrunedFirst` vs `KeptFirst`: when one parent emits both a pruned successor (`x = 1`) and a
/// kept successor (`x = 2`) that raise the same invariant error, warpspec preserves TLC
/// 2026.11.28's emission order across exact, `--compact`, `--spill`, `--trace-limit 1`, and
/// `--continue` on both CPU backends
#[test]
fn pruned_and_kept_invariant_errors_preserve_tlc_emission_order() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let (pruned_tla, pruned_cfg) = write_spec(
        dir.path(),
        "PrunedFirst",
        "---- MODULE PrunedFirst ----\nEXTENDS Integers, TLC, FiniteSets\nVARIABLE x\nInit == x = 0\nCut == x' = 1\nKept == x' = 2\nNext == Cut \\/ Kept\nKeep == x # 1\nInv == x = 0 \\/ 1 \\in ({0} \\X {0})\n====\n",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\nCONSTRAINT Keep\n",
    );
    let (kept_tla, kept_cfg) = write_spec(
        dir.path(),
        "KeptFirst",
        "---- MODULE KeptFirst ----\nEXTENDS Integers, TLC, FiniteSets\nVARIABLE x\nInit == x = 0\nCut == x' = 1\nKept == x' = 2\nNext == Kept \\/ Cut\nKeep == x # 1\nInv == x = 0 \\/ 1 \\in ({0} \\X {0})\n====\n",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\nCONSTRAINT Keep\n",
    );
    let mut pruned_runs = modes(dir.path(), "PrunedFirst").to_vec();
    pruned_runs.push(vec!["--no-trace".into()]);
    let mut kept_runs = modes(dir.path(), "KeptFirst").to_vec();
    kept_runs.push(vec!["--no-trace".into()]);
    for backend in BACKENDS {
        for (i, mode) in pruned_runs.iter().enumerate() {
            let (code, v) = check(&pruned_tla, &pruned_cfg, backend, mode);
            let what = format!("PrunedFirst mode {i} {backend}: {v}");
            assert_eq!(code, Some(75), "{what}");
            if mode.iter().any(|a| a == "--no-trace") {
                assert!(v["trace"].is_null(), "{what}");
            } else {
                let trace = v["trace"].as_array().expect("a trace");
                let xs: Vec<_> = trace.iter().map(|s| s["tla"]["x"].clone()).collect();
                assert_eq!(xs, ["0", "1"], "{what}");
                assert_eq!(trace[1]["pruned"].as_bool(), Some(true), "{what}");
                assert_eq!(trace[1]["action"].as_str(), Some("Cut"), "{what}");
            }
        }
        for (i, mode) in kept_runs.iter().enumerate() {
            let (code, v) = check(&kept_tla, &kept_cfg, backend, mode);
            let what = format!("KeptFirst mode {i} {backend}: {v}");
            // TLC 2026.11.28 replays the step, where the pruned x = 1 raises the invariant's
            // core error first (exit 75), and every engine replays it the same way
            assert_eq!(code, Some(75), "{what}");
            if mode.iter().any(|a| a == "--no-trace") {
                assert!(v["trace"].is_null(), "{what}");
            } else {
                let trace = v["trace"].as_array().expect("a trace");
                let xs: Vec<_> = trace.iter().map(|s| s["tla"]["x"].clone()).collect();
                assert_eq!(xs, ["0", "2"], "{what}");
                assert!(!trace[1]["pruned"].as_bool().unwrap_or(false), "{what}");
                assert_eq!(trace[1]["action"].as_str(), Some("Kept"), "{what}");
            }
        }
    }
}

/// TLC 2026.11.28's exact BFS exit codes for pruned-successor invariant errors depend on the
/// raised exception class: false `Assert` -> 14, module `EvalException` (`\div` by 0,
/// `--tlc-ints` overflow, `Head(<<>>)`) -> 255, core `Tool`/`Value` error (`<<0>>[2]`) -> 75,
/// even with `--trace-limit 1`, `--no-trace`, or `--continue`, while `--dfid 2` exits 76 on all
/// of them
#[test]
fn pruned_invariant_preserves_tlc_error_cause_and_search_mode_exits() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cases = [
        (
            "PrunedAssertErr",
            "Inv == x = 0 \\/ Assert(FALSE, \"invariant assertion\")",
            false,
            14,
        ),
        (
            "PrunedDivErr",
            "Inv == x = 0 \\/ 1 \\div (x - 1) = 0",
            false,
            255,
        ),
        (
            "PrunedHeadErr",
            "Inv == x = 0 \\/ Head(<<>>) = 0",
            false,
            255,
        ),
        (
            "PrunedIntErr",
            "Inv == x = 0 \\/ 2147483647 + x < 0",
            true,
            255,
        ),
        (
            "PrunedIndexErr",
            "Inv == x = 0 \\/ <<0>>[x + 1] = 0",
            false,
            75,
        ),
    ];
    for (name, inv, tlc_ints, bfs_want) in cases {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &format!(
                "---- MODULE {name} ----\nEXTENDS Integers, Sequences, TLC, FiniteSets\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nKeep == x < 1\n{inv}\n====\n"
            ),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\nCONSTRAINT Keep\n",
        );
        let base: Vec<String> = if tlc_ints {
            vec!["--tlc-ints".into()]
        } else {
            Vec::new()
        };
        let bfs_variants: Vec<Vec<String>> = vec![
            base.clone(),
            [base.clone(), vec!["--no-trace".into()]].concat(),
            [
                base.clone(),
                vec!["--trace-limit".into(), "1".into(), "--no-trace".into()],
            ]
            .concat(),
            [
                base.clone(),
                vec!["--continue".into(), "--trace-limit".into(), "1".into()],
            ]
            .concat(),
        ];
        let dfid_args = [base.clone(), vec!["--dfid".into(), "2".into()]].concat();
        for backend in BACKENDS {
            for extra in &bfs_variants {
                let (code, v) = check(&tla, &cfg, backend, extra);
                let what = format!("{name} {extra:?} {backend}: {v}");
                assert_eq!(code, Some(bfs_want), "{what}");
            }
            let (code, v) = check(&tla, &cfg, backend, &dfid_args);
            let what = format!("{name} dfid {backend}: {v}");
            assert_eq!(code, Some(76), "{what}");
        }
    }
}

/// A pruned successor's invariant that passes a non-integer where a TLC Java override wants
/// one exits as TLC 2026.11.28 classifies the failure: an override taking `IntValue`s
/// (`Integers`' arithmetic, `..` and unary `-`, Bitwise's `shiftR` and `Not`) fails its
/// argument cast before the method runs, a core error (75), while one taking `Value`s and
/// checking them (`Integers`' comparisons) raises a module `EvalException` (255), as does
/// Bitwise's `&`, `|` and `^^`, whose TLA+ definitions compare the operands first
#[test]
fn a_non_integer_override_argument_exits_as_tlc_classifies_it() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cases = [
        ("CastRange", "(1..TRUE) = {}", 75),
        ("CastPlus", "TRUE + 1 = 0", 75),
        ("CastMinus", "TRUE - 1 = 0", 75),
        ("CastNeg", "-TRUE = 0", 75),
        ("CastTimes", "TRUE * 2 = 0", 75),
        ("CastDiv", "TRUE \\div 1 = 0", 75),
        ("CastMod", "TRUE % 2 = 0", 75),
        ("CastPow", "TRUE ^ 2 = 0", 75),
        ("CastShift", "shiftR(1, TRUE) = 0", 75),
        ("CastNot", "Not(TRUE) = 0", 75),
        ("CheckedLt", "TRUE < 1", 255),
        ("CheckedGeq", "TRUE >= 1", 255),
        ("CheckedAnd", "(1 & TRUE) = 0", 255),
        ("CheckedXor", "(TRUE ^^ 1) = 0", 255),
    ];
    for (name, bad, want) in cases {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &format!(
                "---- MODULE {name} ----\nEXTENDS Integers, Bitwise\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nKeep == x = 0\nInv == x = 0 \\/ ({bad})\n====\n"
            ),
            "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        );
        let mut runs = modes(dir.path(), name).to_vec();
        runs.push(vec!["--no-trace".into()]);
        runs.push(vec!["--continue".into()]);
        for backend in BACKENDS {
            for mode in &runs {
                let (code, v) = check(&tla, &cfg, backend, mode);
                let what = format!("{name} {mode:?} {backend}: {v}");
                assert_eq!(code, Some(want), "{what}");
                assert_eq!(v["error"]["invariant"], "Inv", "{what}");
                if mode.iter().any(|a| a == "--no-trace") {
                    continue;
                }
                let xs: Vec<_> = v["trace"]
                    .as_array()
                    .expect("a trace")
                    .iter()
                    .map(|s| s["tla"]["x"].clone())
                    .collect();
                assert_eq!(xs, ["0", "1"], "{what}");
            }
        }
    }
}

/// The error a pruned successor raises in an invariant is classified on the invariant the
/// model checks, on any state the run can name, and as the exception Java throws, as TLC
/// 2026.12.01 exits: `OverridePruned` checks `Inv`, which the cfg replaces with `Alt`, whose
/// Assert fails (14); `PrunedLazy`'s pruned successor holds a `y` TLC cannot print, which
/// the invariant never reads (14); `PrunedEmptyKey` reads `TLCGet("-D")`, whose empty
/// property name throws Java's IllegalArgumentException (75); and `PrunedGetBool` reads
/// `TLCGet(TRUE)`, whose argument TLC refuses with its core EvalException (75), not a module's
/// (255). DFID exits 76 on all of them
#[test]
fn pruned_invariant_errors_are_classified_as_tlc_raises_them() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cases = [
        (
            "OverridePruned",
            "VARIABLE x\nInit == x = 0\nNext == x' = x + 1\nKeep == x < 1\nInv == TRUE\nAlt == x = 0 \\/ Assert(FALSE, \"stop\")",
            "CONSTANT Inv <- Alt\n",
            14,
        ),
        (
            "PrunedLazy",
            "VARIABLES x, y\nBad == (Int \\cap Nat) \\cap ({1} \\X {1})\nInit == x = 0 /\\ y = {}\nNext == x' = 1 /\\ y' = Bad\nKeep == x = 0\nInv == x = 0 \\/ Assert(FALSE, \"stop\")",
            "",
            14,
        ),
        (
            "PrunedEmptyKey",
            "VARIABLE x\nInit == x = 0\nNext == x' = x + 1\nKeep == x < 1\nInv == x = 0 \\/ (TLCGet(\"-D\") = \"\")",
            "",
            75,
        ),
        (
            "PrunedGetBool",
            "VARIABLE x\nInit == x = 0\nNext == x' = x + 1\nKeep == x = 0\nInv == x = 0 \\/ TLCGet(TRUE) = 0",
            "",
            75,
        ),
    ];
    for (name, body, cfg, bfs_want) in cases {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &format!(
                "---- MODULE {name} ----\nEXTENDS Integers, Sequences, FiniteSets, TLC\n{body}\n====\n"
            ),
            &format!(
                "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTRAINT Keep\nINVARIANT Inv\n{cfg}"
            ),
        );
        let mut runs = modes(dir.path(), name).to_vec();
        runs.push(vec!["--continue".into()]);
        runs.push(vec![
            "--no-trace".into(),
            "--trace-limit".into(),
            "1".into(),
        ]);
        for backend in BACKENDS {
            for mode in &runs {
                let (code, v) = check(&tla, &cfg, backend, mode);
                let what = format!("{name} {mode:?} {backend}: {v}");
                assert_eq!(code, Some(bfs_want), "{what}");
                // TLC's -continue stops at the Assert with 2 generated and 1 distinct, at depth
                // 1, and prints x = 0 before it fails recovering the pruned successor; warpspec,
                // which cannot print its `y` either, keeps the verdict and totals, traceless
                if name == "PrunedLazy"
                    && (mode.iter().any(|a| a == "--continue")
                        || mode.is_empty() && matches!(backend, "jit" | "rustc"))
                {
                    if mode.is_empty() {
                        assert_eq!(v["runner"]["trace_unprintable"], true, "{what}");
                    }
                    let s = ["stats", "stopped_bfs", "compiled_bfs"]
                        .into_iter()
                        .map(|k| &v[k])
                        .find(|s| !s.is_null())
                        .unwrap_or_else(|| panic!("{what}"));
                    assert_eq!(
                        (&s["generated"], &s["distinct"], &s["depth"]),
                        (&2.into(), &1.into(), &1.into()),
                        "{what}"
                    );
                    assert!(v["trace"].is_null(), "{what}");
                }
            }
            let (code, v) = check(&tla, &cfg, backend, &["--dfid".into(), "2".into()]);
            assert_eq!(code, Some(76), "{name} dfid {backend}: {v}");
        }
    }
}
