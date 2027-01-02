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

fn run_with_policy(
    tla: &std::path::Path,
    cfg: &std::path::Path,
    backend: &str,
    policy: &str,
    extra: &[&str],
) -> (Option<i32>, serde_json::Value) {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.args([
        "check",
        tla.to_str().unwrap(),
        cfg.to_str().unwrap(),
        "--cpu",
        "--cpu-backend",
        backend,
        "--json",
    ])
    .args(extra)
    .env("WARPSPEC_NO_GPU", "1")
    .env("CUDA_VISIBLE_DEVICES", "")
    .env_remove("WARPSPEC_TIER0")
    .env("WARPSPEC_TIER0_POLICY", policy);
    let out = cmd.output().expect("run warpspec");
    (out.status.code(), json(&out))
}

#[test]
fn compare_both_runs_both_engines_and_agrees_across_safety_liveness_and_symmetry() {
    let cases = [
        (
            "SafetyPass",
            "---- MODULE SafetyPass ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 6\nInv == x < 6\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            0,
            Some((6, 7, 6)),
            "passed",
        ),
        (
            "SafetyViolation",
            "---- MODULE SafetyViolation ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 6\nInv == x < 4\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            12,
            None,
            "violated",
        ),
        (
            "LivenessPass",
            "---- MODULE LivenessPass ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 4\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nLive == []<>(x = 3)\n====\n",
            "SPECIFICATION Spec\nPROPERTY Live\n",
            0,
            Some((4, 5, 4)),
            "passed",
        ),
        (
            "LivenessViolation",
            "---- MODULE LivenessViolation ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x \\/ x' = (x + 1) % 3\nSpec == Init /\\ [][Next]_x\nLive == <>[](x = 2)\n====\n",
            "SPECIFICATION Spec\nPROPERTY Live\n",
            13,
            Some((3, 7, 3)),
            "liveness_violated",
        ),
        (
            "SymmetrySafety",
            "---- MODULE SymmetrySafety ----\nEXTENDS Integers, TLC\nCONSTANT S\nVARIABLE f\nSym == Permutations(S)\nInit == f = [s \\in S |-> 0]\nNext == \\E s \\in S : f' = [f EXCEPT ![s] = (@ + 1) % 2]\nInv == \\A s \\in S : f[s] <= 1\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nSYMMETRY Sym\nCONSTANT S = {a, b, c}\n",
            0,
            Some((4, 13, 4)),
            "passed",
        ),
    ];

    let dir = tempfile::tempdir().expect("tempdir");
    let cache = tempfile::tempdir().expect("cache dir");
    let cache_arg = cache.path().to_str().unwrap();

    for (name, tla, cfg, want_exit, want_counts, want_verdict) in cases {
        let tla_path = dir.path().join(format!("{name}.tla"));
        let cfg_path = dir.path().join(format!("{name}.cfg"));
        fs::write(&tla_path, tla).expect("write tla");
        fs::write(&cfg_path, cfg).expect("write cfg");

        // Run both cold (--no-cache) and twice with a warm cache so warm-cache fast paths are
        // verified not to skip tier 0 under compare-both
        for extra in [
            &["--no-cache"][..],
            &["--cache-dir", cache_arg][..],
            &["--cache-dir", cache_arg][..],
        ] {
            let (code, v) = run_with_policy(&tla_path, &cfg_path, "auto", "compare-both", extra);
            assert_eq!(code, Some(want_exit), "{name} {extra:?}: {v}");
            assert_eq!(v["cpu_backend"], "jit", "{name} {extra:?}: {v}");
            assert!(v["speculative"].is_null(), "{name} {extra:?}: {v}");
            assert_eq!(v["tier0"]["policy"], "compare_both", "{name}: {v}");
            assert_eq!(v["tier0"]["outcome"], "promoted", "{name}: {v}");
            let cmp = &v["tier0"]["compare"];
            assert_eq!(cmp["status"], "agreed", "{name}: {v}");
            assert!(cmp["mismatch"].is_null(), "{name}: {v}");
            assert_eq!(cmp["tier0"]["outcome"], "answered", "{name}: {v}");
            assert_eq!(cmp["compiled"]["outcome"], "answered", "{name}: {v}");
            assert_eq!(cmp["tier0"]["verdict"], want_verdict, "{name}: {v}");
            assert_eq!(cmp["compiled"]["verdict"], want_verdict, "{name}: {v}");
            if let Some((distinct, generated, depth)) = want_counts {
                assert_eq!(counts(&v), (distinct, generated, depth), "{name}: {v}");
                for side in ["tier0", "compiled"] {
                    assert_eq!(cmp[side]["counts"]["distinct"], distinct, "{name}: {v}");
                    assert_eq!(cmp[side]["counts"]["generated"], generated, "{name}: {v}");
                    assert_eq!(cmp[side]["counts"]["depth"], depth, "{name}: {v}");
                }
            }
        }
    }
}

#[test]
fn compare_both_catches_compiled_decline_instead_of_letting_tier0_mask_it() {
    let dir = tempfile::tempdir().expect("tempdir");

    // Case 1: compiler declines before execution (Java override Contains in SequencesExt), while
    // tier 0 answers cleanly
    let declined_tla = dir.path().join("CompilerDeclined.tla");
    let declined_cfg = dir.path().join("CompilerDeclined.cfg");
    fs::write(
        &declined_tla,
        "---- MODULE CompilerDeclined ----\nEXTENDS Naturals, SequencesExt\nVARIABLE x\n\
         Init == x = 0\nNext == x' = IF x < 5 THEN x + 1 ELSE x\n\
         Inv == Contains(<<x, x + 1>>, x)\n====\n",
    )
    .expect("write declined tla");
    fs::write(&declined_cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\n").expect("write cfg");

    // Under first-wins, tier 0 answers ok and masks the compiled decline
    let (fw_code, fw_v) = run_with_policy(
        &declined_tla,
        &declined_cfg,
        "auto",
        "first-wins",
        &["--no-cache"],
    );
    assert_eq!(fw_code, Some(0), "first-wins should pass via tier0: {fw_v}");
    assert_eq!(fw_v["cpu_backend"], "interp", "{fw_v}");

    // Under compare-both, the compiled decline is caught as a mismatch instead of being masked
    let (cb_code, cb_v) = run_with_policy(
        &declined_tla,
        &declined_cfg,
        "auto",
        "compare-both",
        &["--no-cache"],
    );
    assert_eq!(
        cb_code,
        Some(1),
        "compare-both must fail on mismatch: {cb_v}"
    );
    assert_eq!(cb_v["result"], "stopped", "{cb_v}");
    assert_eq!(cb_v["error"]["kind"], "runner", "{cb_v}");
    assert_eq!(cb_v["error"]["reason"], "fault", "{cb_v}");
    assert_eq!(cb_v["tier0"]["policy"], "compare_both", "{cb_v}");
    assert_eq!(cb_v["tier0"]["outcome"], "declined", "{cb_v}");
    assert_eq!(cb_v["tier0"]["compare"]["status"], "mismatch", "{cb_v}");
    assert_eq!(
        cb_v["tier0"]["compare"]["mismatch"], "compiled_unanswered",
        "{cb_v}"
    );
    assert_eq!(
        cb_v["tier0"]["compare"]["tier0"]["outcome"], "answered",
        "{cb_v}"
    );
    assert_eq!(
        cb_v["tier0"]["compare"]["compiled"]["outcome"], "declined",
        "{cb_v}"
    );
    // Stopped report must not leak tier-0 totals or verdict
    assert!(cb_v["stats"].is_null(), "{cb_v}");
    assert!(cb_v["tier0"]["compare"]["tier0"].get("verdict").is_none());
    assert!(cb_v["tier0"]["compare"]["tier0"].get("counts").is_none());

    // Case 2: compiled JIT traps mid-search on unsupported function-set quantification, while
    // tier 0 answers cleanly
    let trapped_tla = dir.path().join("JitTrapped.tla");
    let trapped_cfg = dir.path().join("JitTrapped.cfg");
    fs::write(
        &trapped_tla,
        "---- MODULE JitTrapped ----\nEXTENDS Integers\nVARIABLES x, s\n\
         Init == x = 0 /\\ s = {1}\n\
         Next == x < 6 /\\ x' = x + 1 /\\ s' = s \\cup {x} \
         /\\ (x < 5 \\/ \\E f \\in [s -> s] : f[1] = 1)\n====\n",
    )
    .expect("write trapped tla");
    fs::write(&trapped_cfg, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n").expect("write cfg");

    let (fw_code, fw_v) = run_with_policy(
        &trapped_tla,
        &trapped_cfg,
        "auto",
        "first-wins",
        &["--no-cache"],
    );
    assert_eq!(fw_code, Some(0), "first-wins should pass via tier0: {fw_v}");

    let (cb_code, cb_v) = run_with_policy(
        &trapped_tla,
        &trapped_cfg,
        "auto",
        "compare-both",
        &["--no-cache"],
    );
    assert_eq!(cb_code, Some(1), "compare-both must catch JIT trap: {cb_v}");
    assert_eq!(cb_v["result"], "stopped", "{cb_v}");
    assert_eq!(cb_v["error"]["kind"], "runner", "{cb_v}");
    assert_eq!(cb_v["error"]["reason"], "fault", "{cb_v}");
    assert_eq!(cb_v["tier0"]["compare"]["status"], "mismatch", "{cb_v}");
    assert_eq!(
        cb_v["tier0"]["compare"]["mismatch"], "compiled_unanswered",
        "{cb_v}"
    );
    assert_eq!(
        cb_v["tier0"]["compare"]["tier0"]["outcome"], "answered",
        "{cb_v}"
    );
    assert_eq!(
        cb_v["tier0"]["compare"]["compiled"]["outcome"], "stopped",
        "{cb_v}"
    );
}

#[test]
fn explicit_tier0_policy_modes_and_invalid_value_rejection() {
    let dir = tempfile::tempdir().expect("tempdir");
    let tla = dir.path().join("Small.tla");
    let cfg = dir.path().join("Small.cfg");
    fs::write(
        &tla,
        "---- MODULE Small ----\nEXTENDS Integers\nVARIABLE x\n\
         Init == x = 0\nNext == x' = (x + 1) % 5\nInv == x < 5\n====\n",
    )
    .expect("write tla");
    fs::write(&cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\n").expect("write cfg");

    let (t0_code, t0_v) = run_with_policy(&tla, &cfg, "auto", "tier0-only", &["--no-cache"]);
    assert_eq!(t0_code, Some(0), "tier0-only: {t0_v}");
    assert_eq!(t0_v["cpu_backend"], "interp", "{t0_v}");
    assert!(t0_v["speculative"].is_null(), "{t0_v}");
    assert_eq!(t0_v["compile"]["outcome"], "routed", "{t0_v}");
    assert_eq!(t0_v["compile"]["reason"], "interpreter", "{t0_v}");
    assert_eq!(t0_v["tier0"]["policy"], "tier0_only", "{t0_v}");
    assert_eq!(counts(&t0_v), (5, 6, 5), "{t0_v}");

    let (comp_code, comp_v) = run_with_policy(&tla, &cfg, "auto", "compiled-only", &["--no-cache"]);
    assert_eq!(comp_code, Some(0), "compiled-only: {comp_v}");
    assert_eq!(comp_v["cpu_backend"], "jit", "{comp_v}");
    assert!(comp_v["tier0"].is_null(), "{comp_v}");
    assert_eq!(counts(&comp_v), (5, 6, 5), "{comp_v}");

    let (fw_code, fw_v) = run_with_policy(&tla, &cfg, "auto", "first-wins", &["--no-cache"]);
    assert_eq!(fw_code, Some(0), "first-wins: {fw_v}");
    assert_eq!(counts(&fw_v), (5, 6, 5), "{fw_v}");

    // Invalid policy value must fail explicitly with a usage error
    let (bad_code, bad_v) = run_with_policy(&tla, &cfg, "auto", "invalid-mode", &["--no-cache"]);
    assert_eq!(bad_code, Some(1), "invalid policy: {bad_v}");
    assert_eq!(bad_v["result"], "stopped", "{bad_v}");
    assert_eq!(bad_v["error"]["kind"], "usage", "{bad_v}");

    // Contradictory policy and explicit backend must fail explicitly with a usage error
    let (conflict_code, conflict_v) =
        run_with_policy(&tla, &cfg, "interp", "compare-both", &["--no-cache"]);
    assert_eq!(conflict_code, Some(1), "conflicting policy: {conflict_v}");
    assert_eq!(conflict_v["result"], "stopped", "{conflict_v}");
    assert_eq!(conflict_v["error"]["kind"], "usage", "{conflict_v}");
}
