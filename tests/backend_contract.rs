//! The same Cut checks and witnesses through each forced runner
#[path = "../src/runner.rs"]
pub mod runner;
use serde_json::{Value, json};
use std::{fs, process::Command, sync::LazyLock};
use warpspec_abi::wire::claim::{
    BfsExit, ClaimError, ExitClaim, ExpansionFault, SearchExit, SuccessorCheck,
};
use warpspec_gen::pipeline::{self, CompileRequest, CompileTarget, EffectGrant};
use warpspec_interp::{CompiledRegisters, CompiledSeenStates, RunConfig, StartupOutcome, startup};

const CUT: &str = r#"
---- MODULE Cut ----
EXTENDS Naturals, TLC, TLCExt
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
P == [](x < 2)
Keep == x < 2
Step == x' < 2
Inv == x < 2
Live == <> (x = 2)
Show == [count |-> x]
Post == PrintT(TLCGet("distinct"))
====
"#;

fn fixture(cfg: &str) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("Cut.tla"), CUT).unwrap();
    fs::write(
        dir.path().join("Cut.cfg"),
        format!("INIT Init\nNEXT Next\n{cfg}\n"),
    )
    .unwrap();
    dir
}

fn check(cfg: &str, args: &[&str], cuda: Option<&str>, exit: i32) -> Value {
    static SCHEMA: LazyLock<jsonschema::Validator> = LazyLock::new(|| {
        jsonschema::draft202012::new(
            &serde_json::from_str(include_str!("../docs/schema/check-v1.json")).unwrap(),
        )
        .unwrap()
    });
    let dir = fixture(cfg);
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.current_dir(dir.path())
        .args(["check", "Cut.tla", "--json"])
        .args(args)
        .env_remove("WARPSPEC_CPU_BACKEND")
        .env_remove("WARPSPEC_CUDA_BACKEND");
    if let Some(compiler) = cuda {
        cmd.env("WARPSPEC_CUDA_BACKEND", compiler);
    }
    let out = cmd.output().unwrap();
    let r: Value = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| panic!("{e}: {out:?}"));
    SCHEMA.validate(&r).unwrap_or_else(|e| panic!("{e}: {r}"));
    assert_eq!(out.status.code(), Some(exit), "{cmd:?}: {r}");
    assert_eq!(r["exit_code"], exit);
    r
}

fn cut(args: &[&str], cuda: Option<&str>, backend: &str, cpu: Option<&str>) {
    for (cfg, property, distinct) in [
        ("", "", 3),
        ("PROPERTY P", "P", 3),
        ("CONSTRAINT Keep\nINVARIANT Inv", "Inv", 2),
        ("ACTION_CONSTRAINT Step\nINVARIANT Inv", "Inv", 2),
    ] {
        let pass = property.is_empty();
        let r = check(cfg, args, cuda, if pass { 0 } else { 12 });
        assert_eq!(r["backend"], backend, "{r}");
        assert_eq!(r["cpu_backend"], json!(cpu));
        assert!(r["gpu_ineligible"].is_null());
        if cpu.is_none() {
            assert!(r["device"].as_str().is_some_and(|s| !s.is_empty()));
            assert!(r["threads"].is_null());
        } else {
            assert!(r["device"].is_null());
        }
        assert_eq!(r["stats"]["distinct"], distinct);
        if pass {
            assert_eq!(r["result"], "ok");
            assert_eq!(r["stats"]["generated"], 4);
            assert_eq!(r["stats"]["depth"], 3);
            assert!(r["trace"].is_null());
        } else {
            assert_eq!(r["result"], "violation");
            assert_eq!(r["stats"]["generated"], 3);
            assert_eq!(r["violation"]["property"], property);
            let rows = r["trace"].as_array().unwrap();
            assert_eq!(
                rows.iter()
                    .map(|row| row["vars"]["x"].as_u64().unwrap())
                    .collect::<Vec<_>>(),
                [0, 1, 2]
            );
            assert_eq!(rows[2]["pruned"] == true, distinct == 2);
        }
    }
}

#[test]
fn forced_cpu_runners() {
    for cpu in ["jit", "rustc"] {
        cut(&["--cpu", "--cpu-backend", cpu], None, "cpu", Some(cpu));
    }
}

#[test]
fn cpu_selection_bypasses_device_admission() {
    for (args, cpu) in [
        (&["--cpu"][..], "jit"),
        (&["--cpu-backend", "jit"], "jit"),
        (&["--cpu-backend", "rustc"], "rustc"),
        (&["--cpu-backend", "interp"], "interp"),
    ] {
        let r = check("", args, Some("oxide"), 0);
        assert_eq!(r["backend"], "cpu");
        assert_eq!(r["cpu_backend"], cpu);
        assert!(r["gpu_ineligible"].is_null());
        assert_eq!(r["stats"]["generated"], 4);
    }
}

#[cfg(all(target_os = "macos", feature = "metal"))]
#[test]
fn metal_and_automatic_selection() {
    cut(&["--gpu"], None, "metal", None);
    cut(&[], None, "metal", None);
}

#[cfg(not(target_os = "macos"))]
#[test]
fn cuda_compilers() {
    if warpspec_cuda::driver::Driver::load()
        .and_then(|driver| driver.device(0))
        .is_err()
    {
        let r = check("", &["--gpu"], None, 1);
        assert_eq!(r["gpu_ineligible"]["outcome"], "refused");
        assert_eq!(r["gpu_ineligible"]["blockers"][0]["kind"], "device");
        return;
    }
    for compiler in ["ptx", "nvrtc"] {
        cut(&["--gpu"], Some(compiler), "gpu", None);
    }
}

#[test]
fn forced_refusal_and_automatic_fallback() {
    for (cfg, cuda, kind) in [
        ("", Some("oxide"), "mode"),
        ("INVARIANT Inv\nPROPERTY Live", None, "liveness"),
    ] {
        let r = check(cfg, &["--gpu"], cuda, 1);
        assert_eq!(r["result"], "stopped");
        for key in [
            "backend",
            "cpu_backend",
            "device",
            "threads",
            "stats",
            "trace",
            "violation",
        ] {
            assert!(r[key].is_null(), "{r}");
        }
        assert_eq!(r["gpu_ineligible"]["outcome"], "refused");
        assert_eq!(r["gpu_ineligible"]["blockers"][0]["kind"], kind, "{r}");
        let fallback = check(cfg, &[], cuda, if cfg.is_empty() { 0 } else { 12 });
        assert_eq!(fallback["backend"], "cpu");
        assert_eq!(
            fallback["cpu_backend"],
            if cfg.is_empty() { "jit" } else { "interp" }
        );
        assert_eq!(fallback["gpu_ineligible"]["outcome"], "cpu_fallback");
        assert_eq!(
            fallback["gpu_ineligible"]["blockers"],
            r["gpu_ineligible"]["blockers"]
        );
    }
}

#[test]
fn damaged_evidence_never_settles() {
    let dir = fixture("PROPERTY P");
    startup(
        &dir.path().join("Cut.tla"),
        &dir.path().join("Cut.cfg"),
        RunConfig::recorded(Default::default(), Default::default()),
        |out| {
            let StartupOutcome::Ready(ready) = out else {
                panic!("expected search")
            };
            let snap = ready.snapshot().unwrap().clone();
            let input = snap
                .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                    EffectGrant::Denied,
                )))
                .unwrap();
            let package = pipeline::compile(&input, Default::default()).unwrap();
            let bound = ready.bind_input(&input).unwrap();
            let words = package.lir().unwrap().meta.words;
            let request = ready.claim_request_words(&bound, words)?;
            let (claim, _, _) = runner::jit::JitRun::new(&package, &request)
                .unwrap()
                .search()
                .unwrap()
                .into_parts();
            assert!(matches!(
                ExitClaim::decode(b"{}", &request),
                Err(ClaimError::Malformed(_))
            ));
            let SearchExit::Bfs(BfsExit::ExpansionFailure(mut failure)) = claim.outcome().clone()
            else {
                panic!("{claim:?}")
            };
            let mut missing = failure.clone();
            missing.history.rows[0].emissions.clear();
            assert!(matches!(
                ExitClaim::new(
                    request.clone(),
                    SearchExit::Bfs(BfsExit::ExpansionFailure(missing))
                ),
                Err(ClaimError::Evidence)
            ));
            let ExpansionFault::Check(SuccessorCheck::Invariant { which, .. }) =
                &mut failure.failure
            else {
                panic!()
            };
            assert_eq!(which.name.as_str(), "P");
            which.name = "Inv".to_owned().try_into().unwrap();
            let swapped =
                ExitClaim::new(request, SearchExit::Bfs(BfsExit::ExpansionFailure(failure)))
                    .unwrap();
            let bind = |claim| {
                ready.bind_packed_claim(
                    &bound,
                    words,
                    claim,
                    CompiledRegisters::Unused(ready.prove_unused().unwrap()),
                    CompiledSeenStates::Unused(ready.prove_unused().unwrap()),
                    |state| runner::canonical(package.layout(), &input.startup.tree, state),
                )
            };
            bind(claim)?;
            let rejected = bind(swapped).and_then(|bound| ready.accept_claim(bound));
            assert!(rejected.is_err());
            Ok(())
        },
    )
    .unwrap();
}
