//! Non-masking parity check: verifies that forced `--cpu-backend jit` answers JIT-eligible
//! safety, liveness, VIEW, and SYMMETRY specs with `cpu_backend == "jit"`, and that `auto`
//! with `WARPSPEC_TIER0=off` agrees with both `WARPSPEC_TIER0=on` and `interp` so Tier 0
//! can never silently mask a broken compiled path

#[path = "support/harness.rs"]
mod harness;

use std::fs;
use std::process::Command;

use harness::{counts, json};

fn run_check(
    tla: &std::path::Path,
    cfg: &std::path::Path,
    backend: &str,
    tier0_env: Option<&str>,
) -> (Option<i32>, serde_json::Value) {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.args([
        "check",
        tla.to_str().unwrap(),
        cfg.to_str().unwrap(),
        "--cpu",
        "--cpu-backend",
        backend,
        "--no-cache",
        "--json",
    ])
    .env("WARPSPEC_NO_GPU", "1")
    .env("CUDA_VISIBLE_DEVICES", "");
    if let Some(val) = tier0_env {
        cmd.env("WARPSPEC_TIER0", val);
    }
    let out = cmd.output().expect("run warpspec");
    (out.status.code(), json(&out))
}

struct Case {
    name: &'static str,
    tla: &'static str,
    cfg: &'static str,
    exit: i32,
    counts: (u64, u64, u64),
}

#[test]
fn forced_jit_and_tier0_off_agree_with_interp_across_safety_and_liveness() {
    let cases = [
        Case {
            name: "SafetyPass",
            tla: "---- MODULE SafetyPass ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 6\nInv == x < 6\n====\n",
            cfg: "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            exit: 0,
            counts: (6, 7, 6),
        },
        Case {
            name: "SafetyViolation",
            tla: "---- MODULE SafetyViolation ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 6\nInv == x < 4\n====\n",
            cfg: "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            exit: 12,
            counts: (5, 5, 5),
        },
        Case {
            name: "LivenessPass",
            tla: "---- MODULE LivenessPass ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 4\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nLive == []<>(x = 3)\n====\n",
            cfg: "SPECIFICATION Spec\nPROPERTY Live\n",
            exit: 0,
            counts: (4, 5, 4),
        },
        Case {
            name: "LivenessViolation",
            tla: "---- MODULE LivenessViolation ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x \\/ x' = (x + 1) % 3\nSpec == Init /\\ [][Next]_x\nLive == <>[](x = 2)\n====\n",
            cfg: "SPECIFICATION Spec\nPROPERTY Live\n",
            exit: 13,
            counts: (3, 7, 3),
        },
        Case {
            name: "SymmetrySafety",
            tla: "---- MODULE SymmetrySafety ----\nEXTENDS Integers, TLC\nCONSTANT S\nVARIABLE f\nSym == Permutations(S)\nInit == f = [s \\in S |-> 0]\nNext == \\E s \\in S : f' = [f EXCEPT ![s] = (@ + 1) % 2]\nInv == \\A s \\in S : f[s] <= 1\n====\n",
            cfg: "INIT Init\nNEXT Next\nINVARIANT Inv\nSYMMETRY Sym\nCONSTANT S = {a, b, c}\n",
            exit: 0,
            counts: (4, 13, 4),
        },
    ];

    let dir = tempfile::tempdir().expect("tempdir");
    for case in &cases {
        let (name, want_exit, want_counts) = (case.name, case.exit, case.counts);
        let tla_path = dir.path().join(format!("{name}.tla"));
        let cfg_path = dir.path().join(format!("{name}.cfg"));
        fs::write(&tla_path, case.tla).expect("write tla");
        fs::write(&cfg_path, case.cfg).expect("write cfg");

        let (jit_code, jit_v) = run_check(&tla_path, &cfg_path, "jit", None);
        assert_eq!(jit_code, Some(want_exit), "{name} jit: {jit_v}");
        assert_eq!(jit_v["cpu_backend"], "jit", "{name} jit backend: {jit_v}");
        if want_exit == 0 {
            assert_eq!(counts(&jit_v), want_counts, "{name} jit counts: {jit_v}");
        }

        let (no_t0_code, no_t0_v) = run_check(&tla_path, &cfg_path, "auto", Some("off"));
        assert_eq!(
            no_t0_code,
            Some(want_exit),
            "{name} auto(tier0=off): {no_t0_v}"
        );
        assert_eq!(
            no_t0_v["cpu_backend"], "jit",
            "{name} auto(tier0=off) must not fall back off jit: {no_t0_v}"
        );

        let (t0_code, t0_v) = run_check(&tla_path, &cfg_path, "auto", Some("on"));
        assert_eq!(t0_code, Some(want_exit), "{name} auto(tier0=on): {t0_v}");

        let (interp_code, interp_v) = run_check(&tla_path, &cfg_path, "interp", None);
        assert_eq!(interp_code, Some(want_exit), "{name} interp: {interp_v}");
        if want_exit == 0 {
            assert_eq!(
                counts(&interp_v),
                want_counts,
                "{name} interp counts: {interp_v}"
            );
            assert_eq!(
                counts(&t0_v),
                want_counts,
                "{name} auto(tier0=on) counts: {t0_v}"
            );
            assert_eq!(
                counts(&no_t0_v),
                want_counts,
                "{name} auto(tier0=off) counts: {no_t0_v}"
            );
        }
    }
}
