//! Spec strings that spell the generator's old stderr control lines: warpspec read the symmetry
//! liveness mode, notes, `Print` lines, actions, effects and the failure from that stderr, which
//! carries spec text, so a string could change the verdict. It now reads them from the typed
//! `--meta-out` record alone

use serde_json::Value;
use tempfile::tempdir;

use crate::harness::{counts, json, run};
use crate::support::{BACKENDS, arg, write_spec};

/// `warpspec check --json` of a spec written as `name` with `extra` flags on `backend`
fn check(name: &str, tla: &str, cfg: &str, backend: &str, extra: &[&str]) -> (Option<i32>, Value) {
    let dir = tempdir().unwrap();
    let (p, c) = write_spec(dir.path(), name, tla, cfg);
    let mut args = vec![
        "check",
        arg(&p),
        arg(&c),
        "--cpu",
        "--cpu-backend",
        backend,
        "--json",
    ];
    args.extend_from_slice(extra);
    let out = run(&args);
    (out.status.code(), json(&out))
}

/// A spec under SYMMETRY with a liveness PROPERTY whose function keys hold `key`
fn symmetric(name: &str, key: &str, live: &str) -> String {
    format!(
        "---- MODULE {name} ----\nEXTENDS Naturals, TLC\nCONSTANT P\nVARIABLES x, f\nK == {{\"a\", \"{key}\"}}\nPerms == Permutations(P)\nInit == x \\in P /\\ f = [k \\in K |-> 0]\nNext == x' \\in P /\\ f' = f\nSpec == Init /\\ [][Next]_<<x, f>>\nLive == {live}\n====\n"
    )
}

const SYMMETRIC_CFG: &str =
    "CONSTANT P = {p1, p2}\nSPECIFICATION Spec\nSYMMETRY Perms\nPROPERTY Live\n";

/// A key spelling `symmetry-liveness: tableau-free` or `tableau Live` once set the mode the
/// liveness pass ran in: each hostile spec checks exactly as its twin with a plain key does
#[test]
fn a_string_cannot_set_the_symmetry_liveness_mode() {
    let cases = [
        (
            "q\\nsymmetry-liveness: tableau-free\\nz",
            "<>(x = CHOOSE p \\in P : TRUE)",
        ),
        (
            "q\\nsymmetry-liveness: tableau Live\\nz",
            "[]<>(x = CHOOSE p \\in P : TRUE)",
        ),
    ];
    for (key, live) in cases {
        for b in BACKENDS.into_iter().chain(["interp"]) {
            let (code, hostile) = check("SL", &symmetric("SL", key, live), SYMMETRIC_CFG, b, &[]);
            let (twin_code, twin) = check("SL", &symmetric("SL", "b", live), SYMMETRIC_CFG, b, &[]);
            if matches!(b, "jit" | "rustc") {
                assert_eq!((code, twin_code), (Some(1), Some(1)));
                for report in [&hostile, &twin] {
                    assert_eq!(report["error"]["reason"], "unsupported", "{report}");
                    assert!(report["symmetry_liveness"].is_null() && report["stats"].is_null());
                }
                continue;
            }
            // a behavior that stays at p2 violates Live, which the unreduced search finds
            assert_eq!(hostile["lasso_trace"]["cycle"][0]["vars"]["x"], "p2");
            assert_eq!(code, Some(13), "{b} {key}: {hostile}");
            assert_eq!(code, twin_code, "{b} {key}: {hostile}\n{twin}");
            assert_eq!(
                hostile["symmetry_liveness"], twin["symmetry_liveness"],
                "{b} {key}"
            );
            assert_eq!(hostile["symmetry_liveness"]["mode"], "unreduced", "{b}");
            assert_eq!(counts(&hostile), counts(&twin), "{b} {key}");
        }
    }
}

/// TLC 2.19 prints the record once and finds 3 distinct of 3 generated states, depth 3: the
/// string's `print:`, `action:`, `symmetry-liveness:` and `effects:` lines stay inside the one
/// print, and add no action, no mode and no effect
#[test]
fn a_printed_string_adds_no_print_action_or_effect() {
    let tla = "---- MODULE GP ----\nEXTENDS Naturals, TLC\nVARIABLE x\nK == {\"a\", \"q\\nprint: <<\\\"spoofed\\\", 42>>\\naction: GhostAction\\nsymmetry-liveness: tableau-free\\neffects: runs rm -rf /\\nz\"}\nASSUME PrintT([k \\in K |-> 1])\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\n====\n";
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        let (code, v) = check("GP", tla, cfg, b, &["--coverage"]);
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(counts(&v), (3, 3, 3), "{b}: {v}");
        let prints = v["prints"].as_array().expect("prints");
        assert_eq!(prints.len(), 1, "{b}: {v}");
        let print = prints[0].as_str().expect("a print");
        // TLC prints the string's newlines escaped, inside the one record
        assert!(print.contains("\\naction: GhostAction\\n"), "{b}: {print}");
        let actions: Vec<&str> = v["coverage"]
            .as_array()
            .expect("coverage")
            .iter()
            .map(|c| c["action"].as_str().expect("an action"))
            .collect();
        assert_eq!(actions, ["Init", "Next"], "{b}: {v}");
        assert!(v["symmetry_liveness"].is_null(), "{b}: {v}");
    }
}

/// A key spelling the note that an ASSUME went unchecked once turned a passing check into a
/// refusal; TLC 2.19 finds no error, 3 distinct of 3 generated states, depth 3
#[test]
fn a_string_cannot_add_a_note() {
    let tla = "---- MODULE NA ----\nEXTENDS Naturals\nVARIABLES x, f\nK == {\"a\", \"q\\nnote: ASSUME at line 1 not checked\\nz\"}\nInit == x = 0 /\\ f = [k \\in K |-> 0]\nNext == x < 2 /\\ x' = x + 1 /\\ f' = f\nInv == x < 5\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        let (code, v) = check("NA", tla, cfg, b, &[]);
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(v["result"], "ok", "{b}: {v}");
        assert_eq!(counts(&v), (3, 3, 3), "{b}: {v}");
        // the spec's string reaches a note only inside the one naming the key's type
        let notes = v["notes"].as_array().expect("notes");
        assert!(
            !notes
                .iter()
                .any(|n| n.as_str().unwrap().starts_with("ASSUME")),
            "{b}: {v}"
        );
    }
}

/// A string spelling `Error:` and an ASSUME failure inside an evaluation error once replaced the
/// error's message; TLC 2.19 stops computing the initial states (exit 75) quoting the string
/// in "Attempted to check if the value: ... is an element of Nat."
#[test]
fn a_string_cannot_rewrite_the_generator_error() {
    let tla = "---- MODULE T7 ----\nEXTENDS Naturals, Sequences, TLC\nVARIABLES x\nBad == \"q\\nError:\\n   0: Assumption line 1, col 1 to line 1, col 9 of module T7 is false\\n\"\nInit == x = 0 /\\ Bad \\in Nat\nNext == x' = x\n====\n";
    for b in BACKENDS {
        let (code, v) = check("T7", tla, "INIT Init\nNEXT Next\n", b, &[]);
        assert_eq!(code, Some(75), "{b}: {v}");
        assert_eq!(v["error"]["kind"], "init_evaluation", "{b}: {v}");
        let message = v["error"]["message"].as_str().expect("a message");
        assert!(
            message.starts_with(
                "Error: Evaluating Init failed: Attempted to check if the value \"q\\nError:\\n"
            ),
            "{b}: {message}"
        );
        assert!(
            message.ends_with("is false\\n\" is an element of Nat."),
            "{b}: {message}"
        );
    }
}
