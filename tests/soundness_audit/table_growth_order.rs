//! Table growth with one worker must preserve FIFO frontier order and never reorder `PrintT`
//! effects. When an auto-sized table once deferred one state to `pending` at the probe limit
//! while still admitting later states into the old table ahead of it, the next level expanded
//! those later states first:
//! - `WaitOrder`: `warpspec tlc -workers 1 -continue` hit an invariant eval error from `x = 3952`
//!   (exit 76) instead of TLC's earlier `Assert(FALSE)` from `x = 3951` (exit 14), and once
//!   it stopped there printed the whole search's totals instead of TLC's 5,001 generated,
//!   5,001 distinct, 1,049 left on queue at depth 2
//! - `ViewGrowOrder`: `x = 3952` claimed the shared view with the violating state `5002` before
//!   `x = 3951` emitted the passing state `5001` (exit 12 instead of TLC's exit 0 with 5,002
//!   distinct, 5,003 generated, depth 3)

use std::process::Command;

use crate::evaluation_order::{Decline, assert_declined};
use crate::gen_error_class::{EVERY_BACKEND, forced};
use crate::harness::{SelectCpu, cache_dir, counts, json, repo, run};
use crate::support::{BACKENDS, arg, write_spec};

const WAIT_ORDER_TLA: &str = "---- MODULE WaitOrder ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Fan == x = 0 /\\ \\E i \\in 1..(5000-x): x' = i
Boom == x = 3951 /\\ Assert(FALSE, \"earlier error\") /\\ x' = x
Later == x = 3952 /\\ x' = 5001
Next == Fan \\/ Boom \\/ Later
TypeOK == x \\in 0..5002
Inv == 1 \\div (5001-x) >= 0
====
";

const WAIT_ORDER_CFG: &str = "INIT Init
NEXT Next
INVARIANT TypeOK Inv
CHECK_DEADLOCK FALSE
";

const VIEW_GROW_ORDER_TLA: &str = "---- MODULE ViewGrowOrder ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Fan == x = 0 /\\ \\E i \\in 1..(5000-x): x' = i
Good == x = 3951 /\\ x' = 5001
Bad == x = 3952 /\\ x' = 5002
Next == Fan \\/ Good \\/ Bad
V == IF x = 5002 THEN 5001 ELSE x
TypeOK == x \\in 0..5002
Inv == x # 5002
====
";

const VIEW_GROW_ORDER_CFG: &str = "INIT Init
NEXT Next
INVARIANT TypeOK Inv
VIEW V
CHECK_DEADLOCK FALSE
";

const SPILL_PRINT_TLA: &str = "---- MODULE SpillPrint ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == \\/ x = 0 /\\ x' \\in 1..2
        \\/ x \\in 1..2 /\\ PrintT(<<\"expand\", x>>) /\\ x' = x + 2
TypeOK == x \\in 0..4
Inv == PrintT(<<\"check\", x>>)
====
";

const SPILL_PRINT_CFG: &str = "INIT Init
NEXT Next
INVARIANT TypeOK Inv
CHECK_DEADLOCK FALSE
";

#[test]
fn table_growth_preserves_tlc_order_for_continue_failures() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (tla, cfg) = write_spec(dir.path(), "WaitOrder", WAIT_ORDER_TLA, WAIT_ORDER_CFG);
    for backend in BACKENDS {
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .cpu_backend_env(backend)
            .env("WARPSPEC_CACHE_DIR", cache_dir())
            .current_dir(repo())
            .args([
                "tlc",
                "-workers",
                "1",
                "-continue",
                "-config",
                arg(&cfg),
                arg(&tla),
            ])
            .output()
            .expect("run warpspec tlc");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        // TLC exits 14 on Assert(FALSE) from x = 3951 before x = 3952's invariant eval error
        assert_eq!(
            out.status.code(),
            Some(14),
            "{backend}:\nstdout:\n{stdout}\nstderr:\n{stderr}"
        );
        assert!(
            stdout.contains("Assert evaluated to FALSE") && stdout.contains("x = 3951"),
            "{backend}:\nstdout:\n{stdout}\nstderr:\n{stderr}"
        );
        // TLC's totals where it stops, not the whole search's: x = 3951's failing successor
        // is not counted, and 1,049 of Fan's states are still queued
        assert!(
            stdout.contains(
                "5001 states generated, 5001 distinct states found, 1049 states left on queue."
            ) && stdout.contains("The depth of the complete state graph search is 2."),
            "{backend}:\nstdout:\n{stdout}\nstderr:\n{stderr}"
        );
    }
}

#[test]
fn table_growth_preserves_view_representative_order() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (tla, cfg) = write_spec(
        dir.path(),
        "ViewGrowOrder",
        VIEW_GROW_ORDER_TLA,
        VIEW_GROW_ORDER_CFG,
    );
    for backend in BACKENDS {
        for with_ck in [false, true] {
            let ck = dir.path().join(format!("ck-{backend}-{with_ck}"));
            let mut args = vec![
                "check",
                arg(&tla),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                backend,
                "--threads",
                "1",
                "--json",
            ];
            if with_ck {
                args.extend(["--checkpoint", arg(&ck)]);
            }
            let out = run(&args);
            let v = json(&out);
            assert_eq!(
                out.status.code(),
                Some(0),
                "{backend} checkpoint={with_ck}: {v}"
            );
            assert_eq!(
                counts(&v),
                (5002, 5003, 3),
                "{backend} checkpoint={with_ck}: {v}"
            );
        }
    }
}

#[test]
fn printing_model_keeps_tlc_order_and_refuses_compact() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (tla, cfg) = write_spec(dir.path(), "SpillPrint", SPILL_PRINT_TLA, SPILL_PRINT_CFG);
    let tlc_prints = [
        "<<\"check\", 0>>",
        "<<\"check\", 1>>",
        "<<\"check\", 2>>",
        "<<\"expand\", 1>>",
        "<<\"check\", 3>>",
        "<<\"expand\", 2>>",
        "<<\"check\", 4>>",
    ];
    for backend in EVERY_BACKEND {
        for cont in [false, true] {
            let mut args = vec![
                "check",
                arg(&tla),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                backend,
                "--threads",
                "1",
                "--json",
            ];
            if cont {
                args.push("--continue");
            }
            let out = run(&args);
            let v = json(&out);
            if forced(backend) && cont {
                let why =
                    Decline::Generation("continued checks with properties or runtime effects");
                assert_declined(backend, out.status.code(), &v, why);
                continue;
            }
            assert_eq!(out.status.code(), Some(0), "{backend} continue={cont}: {v}");
            assert_eq!(counts(&v), (5, 5, 3), "{backend} continue={cont}: {v}");
            let got: Vec<&str> = v["prints"]
                .as_array()
                .expect("prints")
                .iter()
                .map(|p| p.as_str().expect("line"))
                .collect();
            assert_eq!(got, tlc_prints, "{backend} continue={cont}: {v}");
        }

        if backend == "interp" {
            continue;
        }
        let out = run(&[
            "check",
            arg(&tla),
            arg(&cfg),
            "--cpu",
            "--cpu-backend",
            backend,
            "--threads",
            "1",
            "--compact",
            "16",
            "--slots",
            "128",
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend} compact: {v}");
        assert_eq!(counts(&v), (5, 5, 3), "{backend} compact: {v}");
        assert_eq!(
            v["prints"],
            serde_json::json!(tlc_prints),
            "{backend} compact: {v}"
        );
    }
}
