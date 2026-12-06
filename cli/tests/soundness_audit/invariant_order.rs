//! Which failed invariant a breadth-first search reports when one level holds several: TLC
//! stops at the first state, in its level and per-parent emission order, that fails any
//! invariant, kept or pruned by a CONSTRAINT. warpspec once reported the level's lowest
//! invariant code, so a later successor violating an earlier invariant hid an earlier
//! successor raising an error in a later one, with another exit code and trace

use crate::support::{BACKENDS, check, modes, write_spec};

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
    let dir = tempfile::tempdir().expect("a temp dir");
    // (name, Next, extra, cfg, exit, kind, invariant, last x of the trace)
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
        ),
    ];
    for (name, next, extra, cfg, want, kind, inv, last) in cases {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &spec(name, next, extra),
            &format!(
                "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT First\nINVARIANT Second\n{cfg}\n"
            ),
        );
        let mut runs = modes(dir.path(), name).to_vec();
        runs.push(vec!["--no-trace".into()]);
        runs.push(vec!["--trace-limit".into(), "1".into()]);
        for backend in BACKENDS {
            for (i, mode) in runs.iter().enumerate() {
                let (code, v) = check(&tla, &cfg, backend, mode);
                let what = format!("{name} mode {i} {backend}: {v}");
                assert_eq!(code, Some(want), "{what}");
                if kind == "violation" {
                    assert_eq!(v["violation"]["property"], inv, "{what}");
                } else {
                    assert_eq!(v["error"]["kind"], kind, "{what}");
                    assert_eq!(v["error"]["invariant"], inv, "{what}");
                }
                // `--trace-limit 1` explores Init's level only, which reaches the successors
                // it prunes but not the kept ones at level 2; only PrunedBeforeOther stops on
                // a pruned one
                if i == 3 || (i == 4 && name != "PrunedBeforeOther") {
                    assert!(v["trace"].is_null(), "{what}");
                    continue;
                }
                let trace = v["trace"]
                    .as_array()
                    .unwrap_or_else(|| panic!("a trace: {what}"));
                let xs: Vec<_> = trace.iter().map(|s| s["tla"]["x"].clone()).collect();
                assert_eq!(xs, ["0", last], "{what}");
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
    runs.push(vec!["--simulate".into(), "--seed".into(), "1".into()]);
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
