//! Which failed invariant a breadth-first search reports when one level holds several: TLC
//! stops at the first state, in its level and per-parent emission order, that fails any
//! invariant, kept or pruned by a CONSTRAINT. warpspec once reported the level's lowest
//! invariant code, so a later successor violating an earlier invariant hid an earlier
//! successor raising an error in a later one, with another exit code and trace

use crate::gen_error_class::{EVERY_BACKEND, forced};
use crate::support::{
    BACKENDS, Tlc, arg, assert_report, check, modes, stopped_counts, tlc, write_spec,
};

/// `Next == first \/ second`, where `x' = 1` raises an Assert in `Second` and `x' = 2`
/// violates `First`, with `extra` definitions and `cfg` lines
fn spec(name: &str, next: &str, extra: &str) -> String {
    format!(
        "---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nA == x' = 1\nB == x' = 2\nNext == {next}\nFirst == x # 2\nSecond == x # 1 \\/ Assert(FALSE, \"stop\")\n{extra}\n====\n"
    )
}

/// TLC 2026.12.01's verdicts, exit codes and traces on both CPU backends under exact,
/// `--compact`, `--spill`, `--no-trace` and a tight `--trace-limit`
#[test]
fn the_first_failing_successor_wins_whatever_its_invariant() {
    #[derive(Clone, Copy)]
    enum Display {
        Shown,
        Hidden,
        Limited,
    }

    let dir = tempfile::tempdir().expect("a temp dir");
    // (name, Next, extra, cfg, exit, kind, invariant, last x, distinct, generated and depth)
    let cases = [
        // a kept successor raising an Assert in the later invariant comes first: TLC 76
        (
            "KeptOrder",
            "A \\/ B",
            "",
            "",
            76,
            "evaluation",
            "Second",
            "1",
            (3, 2, 2),
        ),
        // the kept violation comes first: TLC 12
        (
            "KeptOrderRev",
            "B \\/ A",
            "",
            "",
            12,
            "violation",
            "First",
            "2",
            (2, 2, 2),
        ),
        // the pruned successor's Assert comes first: TLC 14, its trace ending at the pruned x = 1
        (
            "PrunedBeforeOther",
            "A \\/ B",
            "Keep == x # 1",
            "CONSTRAINT Keep",
            14,
            "evaluation",
            "Second",
            "1",
            (1, 2, 1),
        ),
        (
            "PrunedAfterOther",
            "B \\/ A",
            "Keep == x # 1",
            "CONSTRAINT Keep",
            12,
            "violation",
            "First",
            "2",
            (2, 2, 2),
        ),
    ];
    for (name, next, extra, cfg, want, kind, inv, last, counts) in cases {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &spec(name, next, extra),
            &format!(
                "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT First\nINVARIANT Second\n{cfg}\n"
            ),
        );
        for backend in EVERY_BACKEND {
            // the display limit counts the entire recovered trace, including a pruned last state
            let mut runs = vec![
                (vec![], Display::Shown),
                (vec!["--no-trace".into()], Display::Hidden),
                (vec!["--trace-limit".into(), "1".into()], Display::Limited),
                (vec!["--trace-limit".into(), "2".into()], Display::Shown),
            ];
            if backend != "interp" {
                let [_, compact, spill] = modes(dir.path(), name);
                for storage in [compact, spill] {
                    runs.push((storage.clone(), Display::Shown));
                    let mut limited = storage;
                    limited.extend(["--trace-limit", "1"].map(String::from));
                    runs.push((limited, Display::Limited));
                }
            }
            for (mode, display) in runs {
                let (code, v) = check(&tla, &cfg, backend, &mode);
                let what = format!("{name} {mode:?} {backend}: {v}");
                assert_eq!(code, Some(want), "{what}");
                assert_eq!(stopped_counts(&v), counts, "{what}");
                if kind == "violation" {
                    assert_eq!(v["violation"]["property"], inv, "{what}");
                } else {
                    assert_eq!(v["error"]["kind"], kind, "{what}");
                    assert_eq!(v["error"]["invariant"], inv, "{what}");
                }
                if matches!(display, Display::Limited) {
                    assert!(
                        v["notes"]
                            .as_array()
                            .unwrap()
                            .iter()
                            .any(|note| note
                                == "no counterexample trace: trace exceeds --trace-limit"),
                        "{what}"
                    );
                }
                if !matches!(display, Display::Shown) {
                    assert!(v["trace"].is_null(), "{what}");
                    continue;
                }
                let trace = v["trace"]
                    .as_array()
                    .unwrap_or_else(|| panic!("a trace: {what}"));
                let xs: Vec<_> = trace.iter().map(|s| s["tla"]["x"].clone()).collect();
                assert_eq!(xs, ["0", last], "{what}");
                assert_eq!(
                    trace[1]["pruned"].as_bool().unwrap_or(false),
                    name == "PrunedBeforeOther",
                    "{what}"
                );
            }
        }
    }
}

/// Init's kept and pruned states fail in Init's order, the model listing each one's place, so
/// where a kept initial state and a pruned one fail different invariants every search reports
/// the one Init emits first: TLC 2026.12.01 reports Second on the pruned x = 1
#[test]
fn init_states_failing_different_invariants_fail_in_inits_order() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let (tla, cfg) = write_spec(
        dir.path(),
        "InitMixed",
        "---- MODULE InitMixed ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x \\in {1, 2}\nNext == UNCHANGED x\nKeep == x # 1\nFirst == x # 2\nSecond == x # 1\n====\n",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT First\nINVARIANT Second\nCONSTRAINT Keep\n",
    );
    let mut runs = modes(dir.path(), "InitMixed").to_vec();
    runs.push(vec!["--dfid".into(), "3".into()]);
    for backend in EVERY_BACKEND {
        // a pruned root makes the compiled simulator's initial vector incomplete
        let simulate = ["--simulate", "--seed", "1"].map(String::from);
        let (code, v) = check(&tla, &cfg, backend, &simulate);
        if forced(backend) {
            assert_eq!(v["error"]["kind"], "generation", "{backend}: {v}");
            assert_report(backend, code, v, &Tlc::Unsupported);
        } else {
            assert_report(
                backend,
                code,
                v,
                &Tlc::Violated("Second", &[serde_json::json!({"x": 1})]),
            );
        }
        for mode in &runs {
            if backend == "interp" && mode.iter().any(|a| a == "--compact") {
                continue;
            }
            let (code, v) = check(&tla, &cfg, backend, mode);
            let what = format!("{backend} {mode:?}: {v}");
            assert_eq!(code, Some(12), "{what}");
            assert_eq!(v["violation"]["property"], "Second", "{what}");
            let trace = v["trace"]
                .as_array()
                .unwrap_or_else(|| panic!("a trace: {what}"));
            let xs: Vec<_> = trace.iter().map(|s| s["tla"]["x"].clone()).collect();
            assert_eq!(xs, ["1"], "{what}");
        }
    }
}

/// TLC checks Init's states in Init's order, in its search and before its simulator walks
/// from any whatever the seed, so the first failing one wins, not the earliest invariant in
/// the cfg: TLC 2026.12.01 reports Second on x = 1 under every mode
#[test]
fn the_first_failing_initial_state_wins_whatever_its_invariant() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let (tla, cfg) = write_spec(
        dir.path(),
        "InitKept",
        "---- MODULE InitKept ----\nEXTENDS Integers\nVARIABLE x\nInit == x \\in {1, 2}\nNext == UNCHANGED x\nFirst == x # 2\nSecond == x # 1\n====\n",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT First\nINVARIANT Second\n",
    );
    let mut runs = modes(dir.path(), "InitKept").to_vec();
    runs.push(vec!["--dfid".into(), "3".into()]);
    for seed in ["1", "6"] {
        runs.push(vec!["--simulate".into(), "--seed".into(), seed.into()]);
    }
    for backend in BACKENDS {
        for mode in &runs {
            let (code, v) = check(&tla, &cfg, backend, mode);
            let what = format!("{backend} {mode:?}: {v}");
            assert_eq!(code, Some(12), "{what}");
            assert_eq!(v["violation"]["property"], "Second", "{what}");
            let trace = v["trace"]
                .as_array()
                .unwrap_or_else(|| panic!("a trace: {what}"));
            let xs: Vec<_> = trace.iter().map(|s| s["tla"]["x"].clone()).collect();
            assert_eq!(xs, ["1"], "{what}");
        }
    }
}

/// A successor whose VIEW an earlier successor of its level already has is one TLC never
/// checks, so it neither fails nor stops the level. The replay that settles the first failure
/// once checked such a duplicate before dropping it, so where no trace was kept (`--no-trace`
/// or past `--trace-limit`) it stopped the level there, lost the successors after it and reported
/// the error a later level raised (exit 76, InvB) where TLC 2026.11.28 reports InvA (exit 12).
/// `ViewExit`'s duplicate x = 2 is in the same chunk of the level as x = 1, whose view it has;
/// `ViewChunks`'s x = 11500 is in the level's second chunk of parents, its twin x = 10005 in
/// the first, under one worker and four
#[test]
fn a_successor_whose_view_was_seen_neither_fails_nor_stops_its_level() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cfg = "INIT Init\nNEXT Next\nVIEW View\nINVARIANTS InvA InvB\nCHECK_DEADLOCK FALSE\n";
    // (name, spec body, extra flags, TLC's (distinct, generated, depth), its trace's x)
    let cases = [
        (
            "ViewExit",
            "Init == x = 0\nNext == \\/ x = 0 /\\ x' \\in {1, 2, 3}\n        \\/ x = 1 /\\ x' = 4\nView == IF x = 2 THEN 1 ELSE x\nInvA == x # 3\nInvB == IF x = 2 \\/ x = 4 THEN <<0>>[x] = 0 ELSE TRUE",
            &[][..],
            (3, 4, 2),
            &["0", "3"][..],
        ),
        (
            "ViewChunks",
            "Init == x \\in 0..2047\nNext == x < 2048 /\\ x' = x + 10000\nView == IF x = 11500 THEN 10005 ELSE x\nInvA == x # 11600\nInvB == IF x = 11500 THEN <<0>>[x] = 0 ELSE TRUE",
            &["--int-bits", "20"][..],
            (3648, 3649, 2),
            &["1600", "11600"][..],
        ),
    ];
    for (name, body, extra, want, xs) in cases {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &format!("---- MODULE {name} ----\nEXTENDS Integers\nVARIABLE x\n{body}\n====\n"),
            cfg,
        );
        for backend in BACKENDS {
            for threads in ["1", "4"] {
                for hide in [&[][..], &["--no-trace"][..], &["--trace-limit", "1"]] {
                    let mode: Vec<String> = ["--threads", threads]
                        .iter()
                        .chain(extra)
                        .chain(hide)
                        .map(|a| a.to_string())
                        .collect();
                    let (code, v) = check(&tla, &cfg, backend, &mode);
                    let what = format!("{name} {backend} {mode:?}: {v}");
                    assert_eq!(code, Some(12), "{what}");
                    assert_eq!(v["violation"]["property"], "InvA", "{what}");
                    assert_eq!(stopped_counts(&v), want, "{what}");
                    if hide.is_empty() {
                        let trace = v["trace"]
                            .as_array()
                            .unwrap_or_else(|| panic!("a trace: {what}"));
                        let got: Vec<_> = trace.iter().map(|s| s["tla"]["x"].clone()).collect();
                        assert_eq!(got, xs, "{what}");
                    } else {
                        assert!(v["trace"].is_null(), "{what}");
                    }
                }
            }
        }
    }
}

/// Two invariants failing in one run, `InvA` first in the cfg: TLC reports whichever the
/// first failing state fails, here `InvB`, as a single worker searches, never the cfg's
/// first. TLC 2026.12.01: `MultiInvSucc` stops on `x = 7` after 2 generated and 2 distinct
/// states, and `MultiInvInit` on the initial state `x = 3`, both exit 12
#[test]
fn the_first_failing_state_names_the_invariant_not_the_cfg_order() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT InvA\nINVARIANT InvB\n";
    // (name, spec, the trace's x values, TLC's stopped counts when it prints them)
    let cases = [
        (
            "MultiInvSucc",
            "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nA == x = 0 /\\ x' = 7\nB == x = 0 /\\ x' = 9\nNext == A \\/ B \\/ (x > 0 /\\ UNCHANGED x)\nInvA == x # 9\nInvB == x # 7",
            &["0", "7"][..],
            Some((2, 2, 2)),
        ),
        (
            "MultiInvInit",
            "EXTENDS Naturals\nVARIABLE x\nInit == x \\in 0..2000\nNext == UNCHANGED x\nInvA == x # 1999\nInvB == x # 3",
            &["3"][..],
            None,
        ),
    ];
    for (name, body, xs, counts) in cases {
        let tla = format!("---- MODULE {name} ----\n{body}\n====\n");
        let (p, c) = write_spec(dir.path(), name, &tla, cfg);
        for b in BACKENDS {
            let at = format!("{name} on {b}");
            let (code, v) = check(&p, &c, b, &["--threads".to_string(), "1".to_string()]);
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "InvB", "{at}: {v}");
            let trace: Vec<&str> = v["trace"]
                .as_array()
                .unwrap_or_else(|| panic!("{at}: no trace: {v}"))
                .iter()
                .map(|s| s["tla"]["x"].as_str().unwrap_or_default())
                .collect();
            assert_eq!(trace, xs, "{at}: {v}");
            if let Some(want) = counts {
                assert_eq!(stopped_counts(&v), want, "{at}: {v}");
            }

            let (code, out) = tlc(dir.path(), b, &["-config", arg(&c), arg(&p)]);
            assert_eq!(code, Some(12), "{at} under warpspec tlc: {out}");
            let head = match counts {
                Some(_) => "Error: Invariant InvB is violated.",
                None => "Error: Invariant InvB is violated by the initial state:",
            };
            assert!(
                out.lines().any(|l| l == head),
                "{at} under warpspec tlc: {out}"
            );
            let last = format!("x = {}", xs[xs.len() - 1]);
            assert!(
                out.lines().any(|l| l == last),
                "{at} under warpspec tlc: {out}"
            );
            if let Some((d, g, _)) = counts {
                let line = format!(
                    "{g} states generated, {d} distinct states found, 0 states left on queue."
                );
                assert!(
                    out.lines().any(|l| l == line),
                    "{at} under warpspec tlc: {out}"
                );
            }
        }
    }
}
