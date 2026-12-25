//! End-to-end backend parity for typed compiled `TrapReason` stops across JIT, rustc, and
//! automatic interpreter fallback

#[path = "support/harness.rs"]
mod harness;

use std::process::{Command, Output};
use tempfile::TempDir;
use warpspec_abi::TrapReason;

use harness::json;

fn write_case(dir: &TempDir, name: &str, body: &str, cfg: &str) -> (String, String) {
    let tla = dir.path().join(format!("{name}.tla"));
    let cfg_path = dir.path().join(format!("{name}.cfg"));
    std::fs::write(&tla, format!("---- MODULE {name} ----\n{body}\n====\n")).unwrap();
    std::fs::write(&cfg_path, cfg).unwrap();
    (tla.display().to_string(), cfg_path.display().to_string())
}

fn run_check(tla: &str, cfg: &str, cpu_backend: &str, extra: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .args([
            "check",
            tla,
            cfg,
            "--json",
            "--no-cache",
            "--cpu-backend",
            cpu_backend,
        ])
        .args(extra)
        .env("WARPSPEC_NO_GPU", "1")
        .env("WARPSPEC_TIER0", "off")
        .output()
        .expect("run warpspec check")
}

#[test]
fn encoding_trap_reports_encoding_overflow_on_jit_and_rustc_and_falls_back_in_auto() {
    let dir = TempDir::new().unwrap();
    let (tla, cfg) = write_case(
        &dir,
        "TrapCapacityNext",
        "EXTENDS Integers\n\
         VARIABLE x\n\
         Init == x = 1\n\
         Next == x' = IF x = 1 THEN x + 2147483647 ELSE 1",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );

    for backend in ["jit", "rustc"] {
        let out = run_check(&tla, &cfg, backend, &[]);
        assert_eq!(out.status.code(), Some(1), "{backend}: {out:?}");
        let v = json(&out);
        assert_eq!(v["result"], "stopped", "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "encoding_overflow", "{backend}: {v}");
        assert_eq!(v["error"]["cause"]["kind"], "limit", "{backend}: {v}");
        assert_eq!(v["error"]["cause"]["at"], "capacity", "{backend}: {v}");
        assert_eq!(
            v["error"]["cause"]["detail"],
            TrapReason::Capacity.description(),
            "{backend}: {v}"
        );
        let msg = v["error"]["message"].as_str().unwrap();
        assert!(
            msg.contains(TrapReason::Capacity.description()),
            "{backend}: {msg}"
        );
    }

    let auto = run_check(&tla, &cfg, "auto", &[]);
    assert!(auto.status.success(), "{auto:?}");
    let v = json(&auto);
    assert_eq!(v["result"], "ok", "{v}");
    assert_eq!(v["stats"]["distinct"], 2, "{v}");
}

#[test]
fn non_encoding_traps_do_not_claim_encoding_overflow_on_jit_or_rustc() {
    let dir = TempDir::new().unwrap();
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

    // Unsupported trap inside Next
    let (unsup_tla, unsup_cfg) = write_case(
        &dir,
        "TrapUnsupportedNext",
        "EXTENDS Integers\n\
         VARIABLES x, s\n\
         Init == x = 0 /\\ s = {1}\n\
         Next == x < 6 /\\ x' = x + 1 /\\ s' = s \\cup {x} /\\ (x < 5 \\/ \\E f \\in [s -> s] : f[1] = 1)",
        cfg,
    );
    for backend in ["jit", "rustc"] {
        let out = run_check(&unsup_tla, &unsup_cfg, backend, &[]);
        assert_eq!(out.status.code(), Some(1), "{backend}: {out:?}");
        let v = json(&out);
        assert_eq!(v["result"], "stopped", "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "runner", "{backend}: {v}");
        assert_eq!(v["error"]["reason"], "unsupported", "{backend}: {v}");
        let msg = v["error"]["message"].as_str().unwrap();
        assert!(
            !msg.contains("left the"),
            "non-encoding trap blamed encoding: {backend}: {msg}"
        );
        assert!(
            msg.contains(TrapReason::Unsupported.description()),
            "{backend}: {msg}"
        );
    }
    let auto = run_check(&unsup_tla, &unsup_cfg, "auto", &[]);
    assert!(auto.status.success(), "{auto:?}");
    let v = json(&auto);
    assert_eq!(v["result"], "ok", "{v}");
    assert_eq!(v["stats"]["distinct"], 7, "{v}");

    // SetCharge trap inside Next
    let (charge_tla, charge_cfg) = write_case(
        &dir,
        "TrapSetChargeNext",
        "EXTENDS Integers, FiniteSets\n\
         VARIABLES x, s\n\
         Init == x = 0 /\\ s = {}\n\
         Next == x < 6 /\\ x' = x + 1 /\\ s' = s \\cup {x} /\\ (x < 5 \\/ Cardinality(SUBSET s) > 1)",
        cfg,
    );
    for backend in ["jit", "rustc"] {
        let out = run_check(&charge_tla, &charge_cfg, backend, &["--max-set-size", "16"]);
        assert_eq!(out.status.code(), Some(1), "{backend}: {out:?}");
        let v = json(&out);
        assert_eq!(v["result"], "stopped", "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "runner", "{backend}: {v}");
        assert_eq!(v["error"]["reason"], "unsettled", "{backend}: {v}");
        let msg = v["error"]["message"].as_str().unwrap();
        assert!(
            !msg.contains("left the"),
            "non-encoding trap blamed encoding: {backend}: {msg}"
        );
        assert!(
            msg.contains(TrapReason::SetCharge.description()),
            "{backend}: {msg}"
        );
    }
    let auto = run_check(&charge_tla, &charge_cfg, "auto", &["--max-set-size", "16"]);
    assert!(auto.status.success(), "{auto:?}");
    let v = json(&auto);
    assert_eq!(v["result"], "ok", "{v}");
    assert_eq!(v["stats"]["distinct"], 7, "{v}");

    // SetOrder trap inside Next (depends on TLC's set iteration order)
    let (order_tla, order_cfg) = write_case(
        &dir,
        "TrapSetOrderNext",
        "EXTENDS Integers, Sequences\n\
         CONSTANT m\n\
         VARIABLE v\n\
         Init == v = 0\n\
         Next == v' = 1 - v /\\ (v = 0 \\/ \
         (LET f == [i \\in SUBSET {1}, j \\in {1} |-> 0] \
          IN (\\E n \\in {f, m, <<1>>} : TRUE) /\\ f[<<{}, 1, 2>>] = 0))",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTANT m = m\n",
    );
    for backend in ["jit", "rustc"] {
        let out = run_check(&order_tla, &order_cfg, backend, &[]);
        assert_eq!(out.status.code(), Some(1), "{backend}: {out:?}");
        let v = json(&out);
        assert_eq!(v["result"], "stopped", "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "runner", "{backend}: {v}");
        assert_eq!(v["error"]["reason"], "unsettled", "{backend}: {v}");
        let msg = v["error"]["message"].as_str().unwrap();
        assert!(
            !msg.contains("left the"),
            "non-encoding trap blamed encoding: {backend}: {msg}"
        );
        assert!(
            msg.contains(TrapReason::SetOrder.description()),
            "{backend}: {msg}"
        );
    }
}

#[test]
fn invariant_traps_preserve_reason_in_bfs_and_dfid() {
    let dir = TempDir::new().unwrap();
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    // SetCharge trap inside INVARIANT
    let (charge_tla, charge_cfg) = write_case(
        &dir,
        "TrapSetChargeInv",
        "EXTENDS Integers, FiniteSets\n\
         VARIABLES x, s\n\
         Init == x = 0 /\\ s = {}\n\
         Next == x < 6 /\\ x' = x + 1 /\\ s' = s \\cup {x}\n\
         Inv == x < 5 \\/ Cardinality(SUBSET s) > 1",
        cfg,
    );
    for extra in [
        &["--max-set-size", "16"][..],
        &["--max-set-size", "16", "--dfid", "10"][..],
    ] {
        let out = run_check(&charge_tla, &charge_cfg, "jit", extra);
        assert_eq!(out.status.code(), Some(1), "{extra:?}: {out:?}");
        let v = json(&out);
        assert_eq!(v["result"], "stopped", "{extra:?}: {v}");
        assert_eq!(v["error"]["kind"], "runner", "{extra:?}: {v}");
        assert_eq!(v["error"]["reason"], "unsettled", "{extra:?}: {v}");
        let msg = v["error"]["message"].as_str().unwrap();
        assert!(
            !msg.contains("left the"),
            "non-encoding invariant trap blamed encoding: {extra:?}: {msg}"
        );
        assert!(
            msg.contains(TrapReason::SetCharge.description()),
            "{extra:?}: {msg}"
        );
    }
    let auto = run_check(&charge_tla, &charge_cfg, "auto", &["--max-set-size", "16"]);
    assert!(auto.status.success(), "{auto:?}");
    let v = json(&auto);
    assert_eq!(v["result"], "ok", "{v}");
    assert_eq!(v["stats"]["distinct"], 7, "{v}");

    // Unsupported trap inside INVARIANT
    let (unsup_tla, unsup_cfg) = write_case(
        &dir,
        "TrapUnsupportedInv",
        "EXTENDS Integers\n\
         VARIABLES x, s\n\
         Init == x = 0 /\\ s = {1}\n\
         Next == x < 6 /\\ x' = x + 1 /\\ s' = s \\cup {x}\n\
         Inv == x < 5 \\/ (\\E f \\in [s -> s] : f[1] = 1)",
        cfg,
    );
    for extra in [&[][..], &["--dfid", "10"][..]] {
        let out = run_check(&unsup_tla, &unsup_cfg, "jit", extra);
        assert_eq!(out.status.code(), Some(1), "{extra:?}: {out:?}");
        let v = json(&out);
        assert_eq!(v["result"], "stopped", "{extra:?}: {v}");
        assert_eq!(v["error"]["kind"], "runner", "{extra:?}: {v}");
        assert_eq!(v["error"]["reason"], "unsupported", "{extra:?}: {v}");
        let msg = v["error"]["message"].as_str().unwrap();
        assert!(
            !msg.contains("left the"),
            "non-encoding invariant trap blamed encoding: {extra:?}: {msg}"
        );
        assert!(
            msg.contains(TrapReason::Unsupported.description()),
            "{extra:?}: {msg}"
        );
    }
    let auto = run_check(&unsup_tla, &unsup_cfg, "auto", &[]);
    assert!(auto.status.success(), "{auto:?}");
    let v = json(&auto);
    assert_eq!(v["result"], "ok", "{v}");
    assert_eq!(v["stats"]["distinct"], 7, "{v}");
}

#[test]
fn simulate_set_charge_trap_reports_unsettled() {
    let dir = TempDir::new().unwrap();
    let (charge_tla, charge_cfg) = write_case(
        &dir,
        "TrapSetChargeSim",
        "EXTENDS Integers, FiniteSets\n\
         VARIABLES x, s\n\
         Init == x = 0 /\\ s = {}\n\
         Next == x < 6 /\\ x' = x + 1 /\\ s' = s \\cup {x} /\\ (x < 5 \\/ Cardinality(SUBSET s) > 1)",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    let out = run_check(
        &charge_tla,
        &charge_cfg,
        "jit",
        &[
            "--max-set-size",
            "16",
            "--simulate",
            "--num-traces",
            "1",
            "--depth",
            "10",
            "--seed",
            "1",
        ],
    );
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let v = json(&out);
    assert_eq!(v["result"], "stopped", "{v}");
    assert_eq!(v["error"]["kind"], "runner", "{v}");
    assert_eq!(v["error"]["reason"], "unsettled", "{v}");
    let msg = v["error"]["message"].as_str().unwrap();
    assert!(
        !msg.contains("left the"),
        "simulation SetCharge trap blamed encoding: {msg}"
    );
    assert!(msg.contains(TrapReason::SetCharge.description()), "{msg}");
}
