//! What the command line reports where a compiled model stops at a trap or at a value past its
//! layout: nothing but a typed stop under a forced backend, and TLC's answer by default

use std::path::Path;
use std::process::Command;

use serde_json::Value;

#[path = "support/harness.rs"]
mod harness;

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
    // a trap in Next, a trap in an invariant and a store past an integer set's members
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
             Next == x < 40 /\\ x' = x + 1 /\\ s' = s \\cup {x * x * x}\nInv == x < 90",
            41,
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

/// A search that fills a store its flags sized stops with no answer and names the flag to
/// raise, on a cold check, on one that maps the cached image and on the rustc reference
#[test]
fn a_full_store_names_the_flag_that_sized_it() {
    let dir = tempfile::tempdir().expect("a spec directory");
    std::fs::write(
        dir.path().join("Grid.tla"),
        "---- MODULE Grid ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\n\
         Next == \\/ x' = (x + 1) % 100 /\\ y' = y\n        \\/ y' = (y + 1) % 100 /\\ x' = x\n\
         Inv == x < 100 /\\ y < 100\n====\n",
    )
    .expect("write the spec");
    std::fs::write(
        dir.path().join("Grid.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .expect("write the cfg");
    for (flags, hint) in [
        (["--compact", "16"], "--compact"),
        (["--slots", "64"], "--slots"),
        (["--frontier", "4"], "--frontier"),
    ] {
        // one for each flag, so its first check has no image to map
        let cache = dir.path().join(format!("cache{}", flags[0]));
        for (backend, warm) in
            harness::active_rows([("jit", false), ("jit", true), ("rustc", false)], |run| {
                run.0
            })
        {
            let out = Command::new(harness::program(backend))
                .args(["check", "Grid.tla", "--cpu", "--json", "--threads", "1"])
                .args(["--cpu-backend", backend])
                .args(flags)
                .arg("--cache-dir")
                .arg(&cache)
                .current_dir(dir.path())
                .output()
                .expect("the checker runs");
            let report: Value = serde_json::from_slice(&out.stdout).expect("a report");
            let at = format!("{flags:?} {backend} warm {warm}: {report}");
            assert_eq!(out.status.code(), Some(1), "{at}");
            assert_eq!(report["result"], "stopped", "{at}");
            assert_eq!(report["error"]["kind"], "capacity", "{at}");
            let given = report["error"]["hint"].as_str().unwrap_or_default();
            assert!(given.contains(hint), "{at}");
            for absent in ["stats", "violation"] {
                assert!(report[absent].is_null(), "{absent}: {at}");
            }
            // a cached image is not built again
            if backend == "jit" {
                assert_eq!(report["timings"]["build_s"] == 0.0, warm, "{at}");
            }
        }
    }
}
