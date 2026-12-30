//! Exercise the backend fixture loader against recorded startup and verified CPU searches

#[path = "support/pipeline.rs"]
mod pipeline;

use std::{fs, process::Command};

use pipeline::{CompileError, Fixture, StartupError};
use serde_json::{Value, json};
use warpspec_cranelift::{
    CompiledModel, CompiledProbe,
    bfs::{self, Counts, ProbeCounts, ProbeEnd},
};
use warpspec_gen::pipeline::{
    CompileRequest, CompileTarget, CompiledArtifact, DeclineReason, EffectGrant, ProbePlatform,
    lower::LowerError,
};
use warpspec_interp::{Stop, Verdict};

const RING: &str = r#"---- MODULE Ring ----
EXTENDS Naturals
CONSTANT N
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % N
Small == x < 2
====
"#;
const CFG: &str = "CONSTANT N = 3\nINIT Init\nNEXT Next\n";
const VERDICT: CompileRequest = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
const PROBE: CompileRequest = CompileRequest::probe(ProbePlatform::Cpu);

#[test]
fn verdict_and_probe_count_the_same_ring_from_one_startup() {
    let fixture = Fixture::load("Ring", RING, CFG).unwrap();
    let verdict = fixture.compile(VERDICT, Default::default()).unwrap();
    assert_eq!(verdict.request(), VERDICT);
    let model = CompiledModel::compile(verdict.lir().unwrap()).unwrap();
    assert_eq!(
        bfs::search(&model),
        Counts {
            generated: 4,
            distinct: 3,
            depth: 3,
            stop: None
        }
    );

    let probe = fixture.compile(PROBE, Default::default()).unwrap();
    assert_eq!(probe.request(), PROBE);
    assert!(probe.lir().is_none());
    let CompiledArtifact::Probe(module) = probe.artifact() else {
        panic!("expected a probe")
    };
    let model = CompiledProbe::compile(module).unwrap();
    assert_eq!(
        bfs::count(&model),
        ProbeCounts {
            generated: 4,
            distinct: 3,
            depth: 3,
            end: ProbeEnd::Exhausted
        }
    );
}

#[test]
fn configured_invariant_stops_the_verified_search_and_cli() {
    let cfg = format!("{CFG}INVARIANT Small\n");
    let package = Fixture::load("Ring", RING, &cfg)
        .unwrap()
        .compile(VERDICT, Default::default())
        .unwrap();
    let model = CompiledModel::compile(package.lir().unwrap()).unwrap();
    assert_eq!(
        bfs::search(&model),
        Counts {
            generated: 3,
            distinct: 3,
            depth: 3,
            stop: Some(bfs::Stop::Invariant(1))
        }
    );

    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("Ring.tla"), RING).unwrap();
    fs::write(dir.path().join("Ring.cfg"), cfg).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .current_dir(dir.path())
        .args(["check", "Ring.tla", "--cpu-backend", "jit", "--json"])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(12), "{output:?}");
    let report: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(report["exit_code"], 12);
    assert_eq!(report["result"], "violation");
    assert_eq!(report["violation"]["property"], "Small");
    assert!(report["stats"].is_null(), "{report}");
    assert_eq!(
        report["compiled_bfs"],
        json!({"generated":3,"distinct":3,"depth":3,"queue":0,"init":1,"init_generated":1})
    );
    let trace = report["trace"].as_array().unwrap();
    assert_eq!(
        trace
            .iter()
            .map(|state| &state["vars"]["x"])
            .collect::<Vec<_>>(),
        [&json!(0), &json!(1), &json!(2)]
    );
}

#[test]
fn startup_distinguishes_invalid_config_from_failed_assumption() {
    assert!(matches!(
        Fixture::load("Ring", RING, &format!("{CFG}INVARIANT Missing\n")),
        Err(StartupError::Stopped(Stop::Config(_)))
    ));
    let tla = RING.replace("VARIABLE x", "ASSUME N = 2\nVARIABLE x");
    assert!(
        matches!(Fixture::load("Ring", &tla, CFG), Err(StartupError::Settled(report)) if matches!(report.verdict, Verdict::Assumption { .. }))
    );
}

#[test]
fn a_startup_draw_is_a_constant_of_both_requests() {
    let tla = r#"---- MODULE Draw ----
EXTENDS Naturals, TLC, Randomization
VARIABLE x
C == RandomElement(1..3)
ASSUME C \in 1..3
Init == x = C
Next == x' = C
====
"#;
    let fixture = Fixture::load("Draw", tla, "INIT Init\nNEXT Next\n").unwrap();
    let verdict = fixture.compile(VERDICT, Default::default()).unwrap();
    let model = CompiledModel::compile(verdict.lir().unwrap()).unwrap();
    assert_eq!(
        bfs::search(&model),
        Counts {
            generated: 2,
            distinct: 1,
            depth: 1,
            stop: None
        }
    );
    let probe = fixture.compile(PROBE, Default::default()).unwrap();
    let CompiledArtifact::Probe(module) = probe.artifact() else {
        panic!("expected a probe")
    };
    let counts = bfs::count(&CompiledProbe::compile(module).unwrap());
    assert_eq!((counts.generated, counts.distinct), (2, 1));
}

const PRINTS: &str = r#"---- MODULE Effects ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3 /\ PrintT(x)
====
"#;

#[track_caller]
fn assert_effects_declined(fixture: &Fixture, request: CompileRequest) {
    let error = fixture.compile(request, Default::default()).err();
    assert!(
        matches!(
            error,
            Some(CompileError::Compile(LowerError::Declined(
                DeclineReason::UnsupportedEffect { .. }
            )))
        ),
        "{request:?}: {error:?}"
    );
}

#[test]
fn a_gpu_probe_compiles_a_model_that_prints_nothing() {
    let request = CompileRequest::probe(ProbePlatform::Gpu);
    let silent = Fixture::load("Ring", RING, CFG).unwrap();
    let package = silent.compile(request, Default::default()).unwrap();
    assert_eq!(package.request(), request);
    assert!(matches!(package.artifact(), CompiledArtifact::Probe(_)));

    let prints = Fixture::load("Effects", PRINTS, "INIT Init\nNEXT Next\n").unwrap();
    assert_effects_declined(&prints, request);
}

#[test]
fn runtime_grants_do_not_carry_over_to_later_requests() {
    let fixture = Fixture::load("Effects", PRINTS, "INIT Init\nNEXT Next\n").unwrap();
    let runtime = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Runtime));
    let package = fixture.compile(runtime, Default::default()).unwrap();
    assert_eq!(package.request(), runtime);
    assert!(matches!(package.artifact(), CompiledArtifact::Verdict(_)));
    for request in [PROBE, VERDICT] {
        assert_effects_declined(&fixture, request);
    }
}
