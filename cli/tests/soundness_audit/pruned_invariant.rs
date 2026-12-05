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
