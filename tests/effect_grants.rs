//! A runner may select only its own complete, effect-free evaluation

#[path = "../src/runner/runtime.rs"]
pub mod runtime;

use runtime::Probe;
use std::fs;
use tempfile::TempDir;
use warpspec_abi::effect_gate::{LiveOwner, Observation, SpeculativeRun};
use warpspec_abi::{
    AfterSearch, DeniedEffect, EffectGate, EffectGateError, LiveExecutionPhase, ReuseBlockedReason,
    StartupPhase,
};
use warpspec_interp::{
    Limits, NoEffects, Options, ProbeAnswer, ProbeFailure, RunConfig, Stop, Verdict,
};

fn run(gate: &EffectGate, dir: &TempDir, body: &str) -> Result<Probe, ProbeFailure> {
    let spec = dir.path().join("M.tla");
    let cfg = dir.path().join("M.cfg");
    fs::write(
        &spec,
        format!("---- MODULE M ----\nEXTENDS TLC, Naturals, Json\nVARIABLE x\n{body}\n===="),
    )
    .unwrap();
    fs::write(&cfg, "INIT Init NEXT Next").unwrap();
    Probe::run(
        gate.probe_ledger(SpeculativeRun::Tier0),
        &spec,
        &cfg,
        RunConfig {
            grant: NoEffects,
            options: Options::default(),
            limits: Limits::default(),
        },
    )
}

#[test]
fn a_clean_probe_can_win_once_and_only_for_its_check() {
    let dir = tempfile::tempdir().unwrap();
    let mut gate = EffectGate::new(AfterSearch::Nothing).unwrap();
    let mut other = EffectGate::new(AfterSearch::Nothing).unwrap();
    let spec = "Init == x = 0\nNext == x' = (x + 1) % 2";
    let first = run(&gate, &dir, spec).unwrap();
    let second = run(&gate, &dir, spec).unwrap();
    let foreign = run(&gate, &dir, spec).unwrap();
    assert_eq!(
        foreign.adopt(&mut other).unwrap_err(),
        EffectGateError::ForeignGate
    );
    assert_eq!(other.live(), LiveExecutionPhase::Unowned);
    assert_eq!(gate.startup(), StartupPhase::Pending);
    let (owner, answer) = first.adopt(&mut gate).unwrap();
    assert_eq!(owner.authority.owner(), LiveOwner::Tier0);
    let ProbeAnswer::Finished(done) = answer else {
        panic!("expected search")
    };
    assert_eq!(done.report.verdict, Verdict::Passed);
    assert_eq!(
        (done.report.stats.generated, done.report.stats.distinct),
        (3, 2)
    );
    assert!(done.report.trace.is_none());
    assert_eq!(
        second.adopt(&mut gate).unwrap_err(),
        EffectGateError::LiveAlreadyOwned
    );
}

#[test]
fn denied_startup_and_search_effects_leave_the_gate_unowned() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("output.json");
    fs::write(&file, "[9]").unwrap();
    let write = format!(r#"JsonSerialize("{}", <<1>>)"#, file.display());
    let gate = EffectGate::new(AfterSearch::Nothing).unwrap();
    for (effect, denied) in [
        ("PrintT(1)", DeniedEffect::Print),
        ("TLCSet(1, 42)", DeniedEffect::RegisterWrite),
        (write.as_str(), DeniedEffect::HostChange),
    ] {
        for body in [
            format!("ASSUME {effect}\nInit == x = 0\nNext == x' = x"),
            format!("Init == x = 0\nNext == x' = x /\\ {effect}"),
        ] {
            assert_eq!(
                run(&gate, &dir, &body).unwrap_err(),
                ProbeFailure::Reuse(ReuseBlockedReason::Denied(denied)),
                "{body}"
            );
            assert_eq!(gate.live(), LiveExecutionPhase::Unowned);
            assert_eq!(gate.startup(), StartupPhase::Pending);
            assert_eq!(fs::read(&file).unwrap(), b"[9]");
        }
    }
}

#[test]
fn a_skipped_read_cannot_supply_an_answer_even_without_replay() {
    let dir = tempfile::tempdir().unwrap();
    let gate = EffectGate::new(AfterSearch::Nothing).unwrap();
    let file = dir.path().join("input.json");
    fs::write(&file, "[1]").unwrap();
    let read = format!(
        r#"Init == x = JsonDeserialize("{}")
Next == x' = x"#,
        file.display()
    );
    for (body, read) in [
        (read.as_str(), Observation::World),
        (
            "ASSUME RandomElement(1..3) > 0\nInit == x = 0\nNext == x' = x",
            Observation::RecordedDraw,
        ),
    ] {
        assert_eq!(
            run(&gate, &dir, body).unwrap_err(),
            ProbeFailure::Reuse(ReuseBlockedReason::Denied(DeniedEffect::Observation(read)))
        );
        assert_eq!(gate.live(), LiveExecutionPhase::Unowned);
    }
    assert!(matches!(
        run(&gate, &dir, "Init == x ="),
        Err(ProbeFailure::Stopped {
            stop: Stop::Spec(_),
            sources: None
        })
    ));
    assert_eq!(gate.startup(), StartupPhase::Pending);
}

/// A cold default check, given a head start long enough that tier 0's probe settles first:
/// the probe answers a spec with no effects, and a spec that prints refuses the probe, so the
/// check that runs instead prints each line once
#[test]
fn the_selected_check_prints_startup_and_search_once() {
    use serde_json::{Value, json};
    use std::process::Command;

    let dir = tempfile::tempdir().unwrap();
    let gate = EffectGate::new(AfterSearch::Nothing).unwrap();
    let check = |backend: &str| -> Value {
        let output = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(dir.path())
            .args([
                "check",
                "M.tla",
                "--cpu",
                "--cpu-backend",
                backend,
                "--no-cache",
                "--json",
            ])
            .env_remove("WARPSPEC_TIER0")
            .env_remove("WARPSPEC_TIER0_RACE")
            .env_remove("WARPSPEC_TIER0_MAX_STATES")
            .env_remove("WARPSPEC_CPU_BACKEND")
            .env("WARPSPEC_TIER0_MAX_MS", "600000")
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        let report: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(report["exit_code"], 0);
        assert!(report["trace"].is_null());
        report
    };

    let quiet = "Init == x = 0\nNext == x' = (x + 1) % 2";
    assert!(run(&gate, &dir, quiet).is_ok());
    for backend in ["auto", "interp"] {
        let report = check(backend);
        assert_eq!(report["cpu_backend"], "interp", "{backend}: {report}");
        assert_eq!(report["stats"]["generated"], 3);
        assert_eq!(report["stats"]["distinct"], 2);
        assert_eq!(report["prints"], json!([]));
    }
    assert_eq!(check("jit")["cpu_backend"], "jit");

    let body = r#"ASSUME PrintT("start") /\ TLCSet(1, 7)
Init == x = TLCGet(1)
Next == x' = x /\ PrintT(x)"#;
    assert_eq!(
        run(&gate, &dir, body).unwrap_err(),
        ProbeFailure::Reuse(ReuseBlockedReason::Denied(DeniedEffect::Print))
    );
    for backend in ["auto", "interp"] {
        let report = check(backend);
        assert_eq!(report["stats"]["generated"], 2);
        assert_eq!(report["stats"]["distinct"], 1);
        assert_eq!(report["prints"], json!(["\"start\"", "7"]));
    }
}
