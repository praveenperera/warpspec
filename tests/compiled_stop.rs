//! What the command line reports where a compiled model stops at a trap or at a value past its
//! layout: nothing but a typed stop under a forced backend, and TLC's answer by default

use std::path::Path;
use std::process::Command;

use serde_json::Value;

fn check(dir: &Path, name: &str, backend: &str) -> (Option<i32>, Value) {
    let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .args(["check", &format!("{name}.tla"), "--cpu", "--json"])
        .args(["--no-cache", "--threads", "1", "--cpu-backend", backend])
        // tier 0 would answer these small checks before a compiled model stops
        .env("WARPSPEC_TIER0", "off")
        .current_dir(dir)
        .output()
        .expect("the binary runs");
    let text = String::from_utf8_lossy(&out.stdout);
    let report = serde_json::from_str(&text).unwrap_or_else(|e| panic!("{name}: {e}: {text}"));
    (out.status.code(), report)
}

#[test]
fn a_compiled_stop_has_no_totals_and_the_default_backend_still_answers() {
    // a trap in Next, a trap in an invariant and a store past the members the
    // widest integer set holds
    let cases = [
        (
            "Depth",
            "EXTENDS Integers\nVARIABLE x\nRECURSIVE Down(_)\n\
             Down(n) == IF n = 0 \\/ n = -40 THEN 0 ELSE Down(n - 1)\n\
             Init == x = 0\nNext == x < 3 /\\ x' = x + 1 + Down(x - 2)\nInv == x < 9",
            4,
        ),
        (
            "Interval",
            "EXTENDS Integers, FiniteSets\nVARIABLES x, y\nInit == x = 0 /\\ y = 1\n\
             Next == x < 14 /\\ x' = x + 1 /\\ y' = (y * 7) % 100003\n\
             Inv == x < 10 \\/ Cardinality(1 .. y) >= 0",
            15,
        ),
        (
            "Members",
            "EXTENDS Integers\nVARIABLES x, s\nInit == x = 0 /\\ s = {}\n\
             Next == x < 70 /\\ x' = x + 1 /\\ s' = s \\cup {x * x * x}\nInv == x < 90",
            71,
        ),
    ];
    let dir = tempfile::tempdir().expect("a spec directory");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for (name, body, states) in cases {
        let module = format!("---- MODULE {name} ----\n{body}\n====\n");
        std::fs::write(dir.path().join(format!("{name}.tla")), module).expect("write");
        std::fs::write(dir.path().join(format!("{name}.cfg")), cfg).expect("write");
        let (code, stopped) = check(dir.path(), name, "jit");
        assert_eq!(code, Some(1), "{name}: {stopped}");
        assert_eq!(stopped["result"], "stopped", "{name}: {stopped}");
        assert!(stopped["error"]["kind"].is_string(), "{name}: {stopped}");
        // an encoding stop may show the path it reached, which is no part of an answer
        for absent in ["stats", "violation"] {
            assert!(stopped[absent].is_null(), "{name} {absent}: {stopped}");
        }
        let (code, answer) = check(dir.path(), name, "auto");
        assert_eq!(code, Some(0), "{name}: {answer}");
        let stats = &answer["stats"];
        assert_eq!(
            (stats["distinct"].as_u64(), stats["generated"].as_u64()),
            (Some(states), Some(states)),
            "{name}: {answer}"
        );
    }
}
