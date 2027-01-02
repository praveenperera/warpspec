//! The same Cut checks and witnesses through each forced runner

#[path = "support/harness.rs"]
mod harness;
#[path = "../src/runner.rs"]
pub mod runner;
#[allow(dead_code)]
#[path = "../crates/reference/src/rustc/mod.rs"]
mod rustc;
use serde_json::{Value, json};
use std::{fs, process::Command, sync::LazyLock};
use warpspec_abi::wire::claim::{
    BfsExit, ClaimError, ExitClaim, ExpansionFault, SearchExit, SuccessorCheck,
};
use warpspec_gen::pipeline::{self, CompileRequest, CompileTarget, EffectGrant};
use warpspec_interp::{
    CompiledRegisters, CompiledSeenStates, RunConfig, StartupOutcome, Stop, startup,
};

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
Bad == 1 \div (2 - x) >= 0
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

static SCHEMA: LazyLock<jsonschema::Validator> = LazyLock::new(|| {
    jsonschema::draft202012::new(
        &serde_json::from_str(include_str!("../docs/schema/check-v1.json")).unwrap(),
    )
    .unwrap()
});

fn check_spec(
    name: &str,
    tla: &str,
    cfg: &str,
    args: &[&str],
    cuda: Option<&str>,
    exit: i32,
) -> Value {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join(format!("{name}.tla")), tla).unwrap();
    fs::write(dir.path().join(format!("{name}.cfg")), cfg).unwrap();
    let mut cmd = Command::new(harness::program_for(args));
    // tier 0 answers models this small before a cold JIT is built, so with it on, the engine
    // that answers depends on what the code cache already holds
    cmd.current_dir(dir.path())
        .args(["check", &format!("{name}.tla"), "--json"])
        .args(args)
        .env("WARPSPEC_TIER0", "off")
        .env_remove("WARPSPEC_CPU_BACKEND")
        .env_remove("WARPSPEC_CUDA_BACKEND")
        .env_remove("WARPSPEC_NO_GPU");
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

fn check(cfg: &str, args: &[&str], cuda: Option<&str>, exit: i32) -> Value {
    check_spec(
        "Cut",
        CUT,
        &format!("INIT Init\nNEXT Next\n{cfg}\n"),
        args,
        cuda,
        exit,
    )
}

fn stopped_totals(r: &Value) -> &Value {
    assert!(
        r["stats"].is_null(),
        "stopped BFS search must leave stats null: {r}"
    );
    if r["cpu_backend"] == "interp" {
        &r["stopped_bfs"]
    } else {
        &r["compiled_bfs"]
    }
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
        if pass {
            assert_eq!(r["result"], "ok");
            assert_eq!(r["stats"]["distinct"], distinct);
            assert_eq!(r["stats"]["generated"], 4);
            assert_eq!(r["stats"]["depth"], 3);
            assert!(r["trace"].is_null());
        } else {
            let totals = stopped_totals(&r);
            assert_eq!(r["result"], "violation");
            assert_eq!(totals["distinct"], distinct, "{r}");
            assert_eq!(totals["generated"], 3, "{r}");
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
    for cpu in crate::harness::active_backends(&["jit", "rustc"]) {
        cut(&["--cpu", "--cpu-backend", cpu], None, "cpu", Some(cpu));
    }
    let interp = check(
        "CONSTRAINT Bad",
        &["--cpu", "--cpu-backend", "interp"],
        None,
        255,
    );
    assert_eq!(interp["backend"], "cpu", "{interp}");
    assert_eq!(interp["cpu_backend"], "interp", "{interp}");
    assert_eq!(interp["result"], "error", "{interp}");
    assert!(interp["gpu_ineligible"].is_null(), "{interp}");
    let interp_totals = stopped_totals(&interp);
    assert_eq!(interp_totals["generated"], 3, "{interp}");
    assert_eq!(interp_totals["distinct"], 2, "{interp}");
    let rows = interp["trace"].as_array().unwrap();
    assert_eq!(
        rows.iter()
            .map(|row| row["vars"]["x"].as_u64().unwrap())
            .collect::<Vec<_>>(),
        [0, 1, 2]
    );
}

#[test]
fn cpu_selection_bypasses_device_admission() {
    for (args, cpu) in crate::harness::active_rows(
        [
            (&["--cpu"][..], "jit"),
            (&["--cpu", "--cpu-backend", "jit"], "jit"),
            (&["--cpu", "--cpu-backend", "rustc"], "rustc"),
            (&["--cpu", "--cpu-backend", "interp"], "interp"),
            (&["--cpu-backend", "jit"], "jit"),
            (&["--cpu-backend", "rustc"], "rustc"),
            (&["--cpu-backend", "interp"], "interp"),
        ],
        |row| row.1,
    ) {
        let r = check("", args, Some("nvrtc"), 0);
        assert_eq!(r["backend"], "cpu");
        assert_eq!(r["cpu_backend"], cpu);
        assert!(r["gpu_ineligible"].is_null());
        assert_eq!(r["stats"]["generated"], 4);
    }
    // --cpu-backend auto still tries the GPU first and falls back on decline, which --slots
    // makes certain on every machine
    let fallback = check("", &["--cpu-backend", "auto", "--slots", "1024"], None, 0);
    assert_eq!(fallback["backend"], "cpu");
    assert_eq!(fallback["cpu_backend"], "jit");
    assert_eq!(fallback["gpu_ineligible"]["outcome"], "cpu_fallback");
    assert_eq!(fallback["gpu_ineligible"]["blockers"][0]["kind"], "mode");
}

// outcomes the GPU evidence format cannot carry (raising CONSTRAINT, raising invariant,
// unassigned primed variable) are typed declines: forced --gpu refuses with a --cpu hint,
// and automatic mode falls back to CPU and matches TLC's exit code, counts, and trace
fn check_unsupported_gpu_evidence_falls_back_to_tlc(cuda: Option<&str>) {
    // 1. raising CONSTRAINT: TLC exit 255, 3 generated / 2 distinct, trace [0, 1, 2]
    let forced_c = check("CONSTRAINT Bad", &["--gpu"], cuda, 1);
    assert_eq!(forced_c["result"], "stopped", "{forced_c}");
    assert_eq!(
        forced_c["gpu_ineligible"]["outcome"], "refused",
        "{forced_c}"
    );
    assert_eq!(
        forced_c["gpu_ineligible"]["blockers"][0]["kind"], "unsupported_construct",
        "{forced_c}"
    );
    assert_eq!(
        forced_c["gpu_ineligible"]["blockers"][0]["hint"], "run with --cpu",
        "{forced_c}"
    );
    assert!(
        forced_c["gpu_ineligible"]["blockers"][0]["reason"]
            .as_str()
            .is_some_and(|m| m.contains("constraint the device does not name")),
        "{forced_c}"
    );
    let auto_c = check("CONSTRAINT Bad", &[], cuda, 255);
    assert_eq!(auto_c["backend"], "cpu", "{auto_c}");
    assert_eq!(auto_c["result"], "error", "{auto_c}");
    assert_eq!(
        auto_c["gpu_ineligible"]["outcome"], "cpu_fallback",
        "{auto_c}"
    );
    let auto_c_totals = stopped_totals(&auto_c);
    assert_eq!(auto_c_totals["generated"], 3, "{auto_c}");
    assert_eq!(auto_c_totals["distinct"], 2, "{auto_c}");
    assert_eq!(
        auto_c["trace"]
            .as_array()
            .unwrap()
            .iter()
            .map(|row| row["vars"]["x"].as_u64().unwrap())
            .collect::<Vec<_>>(),
        [0, 1, 2]
    );

    // 2. raising invariant: TLC exit 76, 2 generated / 2 distinct / depth 2, trace [0, 1]
    const RAISE_INV: &str = "\
---- MODULE RaiseInv ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\\ x' = x + 1
Inv == 1 \\div (1 - x) > 0
====
";
    const RAISE_INV_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let forced_i = check_spec("RaiseInv", RAISE_INV, RAISE_INV_CFG, &["--gpu"], cuda, 1);
    assert_eq!(forced_i["result"], "stopped", "{forced_i}");
    assert_eq!(
        forced_i["gpu_ineligible"]["outcome"], "refused",
        "{forced_i}"
    );
    assert_eq!(
        forced_i["gpu_ineligible"]["blockers"][0]["kind"], "unsupported_construct",
        "{forced_i}"
    );
    assert_eq!(
        forced_i["gpu_ineligible"]["blockers"][0]["hint"], "run with --cpu",
        "{forced_i}"
    );
    let auto_i = check_spec("RaiseInv", RAISE_INV, RAISE_INV_CFG, &[], cuda, 76);
    assert_eq!(auto_i["backend"], "cpu", "{auto_i}");
    assert_eq!(auto_i["result"], "error", "{auto_i}");
    assert_eq!(
        auto_i["gpu_ineligible"]["outcome"], "cpu_fallback",
        "{auto_i}"
    );
    let auto_i_totals = stopped_totals(&auto_i);
    assert_eq!(auto_i_totals["generated"], 2, "{auto_i}");
    assert_eq!(auto_i_totals["distinct"], 2, "{auto_i}");
    assert_eq!(auto_i_totals["depth"], 2, "{auto_i}");
    assert_eq!(
        auto_i["trace"]
            .as_array()
            .unwrap()
            .iter()
            .map(|row| row["vars"]["x"].as_u64().unwrap())
            .collect::<Vec<_>>(),
        [0, 1]
    );

    // 3. unassigned primed variable: TLC exit 75, 2 generated / 1 distinct / depth 1
    const UNASSIGNED: &str = "\
---- MODULE Unassigned ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\\ y = 0
Next == x < 2 /\\ x' = x + 1
====
";
    const UNASSIGNED_CFG: &str = "INIT Init\nNEXT Next\n";
    let forced_u = check_spec(
        "Unassigned",
        UNASSIGNED,
        UNASSIGNED_CFG,
        &["--gpu"],
        cuda,
        1,
    );
    assert_eq!(forced_u["result"], "stopped", "{forced_u}");
    assert_eq!(
        forced_u["gpu_ineligible"]["outcome"], "refused",
        "{forced_u}"
    );
    assert_eq!(
        forced_u["gpu_ineligible"]["blockers"][0]["hint"], "run with --cpu",
        "{forced_u}"
    );
    let auto_u = check_spec("Unassigned", UNASSIGNED, UNASSIGNED_CFG, &[], cuda, 75);
    assert_eq!(auto_u["backend"], "cpu", "{auto_u}");
    assert_eq!(auto_u["result"], "error", "{auto_u}");
    assert_eq!(
        auto_u["gpu_ineligible"]["outcome"], "cpu_fallback",
        "{auto_u}"
    );
    let auto_u_totals = stopped_totals(&auto_u);
    assert_eq!(auto_u_totals["generated"], 2, "{auto_u}");
    assert_eq!(auto_u_totals["distinct"], 1, "{auto_u}");
    assert_eq!(auto_u_totals["depth"], 1, "{auto_u}");
}

#[cfg(all(target_os = "macos", feature = "metal"))]
#[test]
fn metal_and_automatic_selection() {
    cut(&["--gpu"], None, "metal", None);
    cut(&[], None, "metal", None);
    check_unsupported_gpu_evidence_falls_back_to_tlc(None);
}

#[cfg(not(target_os = "macos"))]
#[test]
fn a_forced_check_without_a_cuda_device_is_refused() {
    let dir = fixture("");
    let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .current_dir(dir.path())
        .args(["check", "Cut.tla", "--json", "--gpu"])
        .env("CUDA_VISIBLE_DEVICES", "")
        .env("WARPSPEC_TIER0", "off")
        .env_remove("WARPSPEC_CPU_BACKEND")
        .env_remove("WARPSPEC_CUDA_BACKEND")
        .env_remove("WARPSPEC_NO_GPU")
        .output()
        .unwrap();
    let r: Value = serde_json::from_slice(&out.stdout).unwrap();
    SCHEMA.validate(&r).unwrap_or_else(|e| panic!("{e}: {r}"));
    assert_eq!(out.status.code(), Some(1), "{r}");
    assert_eq!(r["exit_code"], 1);
    assert_eq!(r["error"]["kind"], "gpu_unavailable");
    assert_eq!(r["gpu_ineligible"]["outcome"], "refused");
    assert_eq!(r["gpu_ineligible"]["blockers"][0]["kind"], "device");
}

#[cfg(not(target_os = "macos"))]
#[test]
#[ignore = "needs an NVIDIA GPU: run through the GPU queue with --ignored"]
fn cuda_compilers() {
    for compiler in ["ptx", "nvrtc"] {
        cut(&["--gpu"], Some(compiler), "gpu", None);
        check_unsupported_gpu_evidence_falls_back_to_tlc(Some(compiler));
    }
}

#[test]
fn text_output_reports_decline_note_and_forced_refusal_hint() {
    let dir = fixture("");
    let run_text = |args: &[&str]| {
        Command::new(harness::program_for(args))
            .current_dir(dir.path())
            .args(["check", "Cut.tla"])
            .args(args)
            .env_remove("WARPSPEC_CPU_BACKEND")
            .env_remove("WARPSPEC_NO_GPU")
            .env_remove("WARPSPEC_CUDA_BACKEND")
            .output()
            .unwrap()
    };
    // only a CPU search takes --slots, so the GPU declines on every machine
    let fallback = run_text(&["--slots", "1024"]);
    assert_eq!(fallback.status.code(), Some(0));
    let stderr = String::from_utf8_lossy(&fallback.stderr);
    assert!(
        stderr.contains("GPU ineligible") && stderr.contains("--slots"),
        "expected GPU fallback note on stderr: {stderr:?}"
    );
    // fallback note also appears on stderr when the CPU fallback itself stops
    let fallback_stop = run_text(&["--slots", "1"]);
    assert_eq!(fallback_stop.status.code(), Some(1));
    let stop_stderr = String::from_utf8_lossy(&fallback_stop.stderr);
    assert!(
        stop_stderr.contains("GPU ineligible") && stop_stderr.contains("--slots"),
        "expected GPU fallback note on stopped CPU fallback stderr: {stop_stderr:?}"
    );
    let quiet = run_text(&["--slots", "1024", "--quiet"]);
    assert_eq!(quiet.status.code(), Some(0));
    assert!(
        quiet.stderr.is_empty(),
        "expected --quiet to suppress stderr note: {:?}",
        String::from_utf8_lossy(&quiet.stderr)
    );
    let refused = run_text(&["--gpu", "--slots", "1024"]);
    assert_eq!(refused.status.code(), Some(1));
    let refused_err = String::from_utf8_lossy(&refused.stderr);
    assert!(
        refused_err.contains("hint: run with --cpu"),
        "expected forced refusal hint on stderr: {refused_err:?}"
    );
    let refused_json = check("", &["--gpu", "--slots", "1024"], None, 1);
    assert_eq!(refused_json["error"]["hint"], "run with --cpu");
    // preflight refusals that CPU also refuses carry no misleading "run with --cpu" hint
    let no_cpu_hint = check("", &["--gpu", "--continue"], None, 1);
    assert_eq!(no_cpu_hint["result"], "stopped", "{no_cpu_hint}");
    assert!(no_cpu_hint["error"]["hint"].is_null(), "{no_cpu_hint}");
    // WARPSPEC_NO_GPU keeps checks off the GPU in both forced and automatic modes
    let no_gpu_forced = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .current_dir(dir.path())
        .args(["check", "Cut.tla", "--json", "--gpu"])
        .env_remove("WARPSPEC_CPU_BACKEND")
        .env_remove("WARPSPEC_CUDA_BACKEND")
        .env("WARPSPEC_NO_GPU", "1")
        .output()
        .unwrap();
    assert_eq!(no_gpu_forced.status.code(), Some(1));
    let no_gpu_forced_json: Value = serde_json::from_slice(&no_gpu_forced.stdout).unwrap();
    assert_eq!(
        no_gpu_forced_json["error"]["kind"], "gpu_unavailable",
        "{no_gpu_forced_json}"
    );
    assert_eq!(
        no_gpu_forced_json["gpu_ineligible"]["blockers"][0]["subject"]["name"], "WARPSPEC_NO_GPU",
        "{no_gpu_forced_json}"
    );
    let no_gpu_auto = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .current_dir(dir.path())
        .args(["check", "Cut.tla", "--json"])
        .env_remove("WARPSPEC_CPU_BACKEND")
        .env_remove("WARPSPEC_CUDA_BACKEND")
        .env("WARPSPEC_NO_GPU", "1")
        .output()
        .unwrap();
    assert_eq!(no_gpu_auto.status.code(), Some(0));
    let no_gpu_auto_json: Value = serde_json::from_slice(&no_gpu_auto.stdout).unwrap();
    assert_eq!(no_gpu_auto_json["backend"], "cpu", "{no_gpu_auto_json}");
    assert_eq!(
        no_gpu_auto_json["gpu_ineligible"]["outcome"], "cpu_fallback",
        "{no_gpu_auto_json}"
    );
    assert!(
        no_gpu_auto_json["notes"]
            .as_array()
            .unwrap()
            .iter()
            .any(|n| n.as_str().is_some_and(|s| s.contains("WARPSPEC_NO_GPU"))),
        "expected fallback note in JSON notes: {no_gpu_auto_json}"
    );
    #[cfg(target_os = "macos")]
    {
        let no_cuda = check("", &["--gpu"], Some("ptx"), 1);
        assert_eq!(no_cuda["error"]["kind"], "gpu_unavailable", "{no_cuda}");
        assert_eq!(no_cuda["gpu_ineligible"]["blockers"][0]["kind"], "device");
    }
}

#[test]
fn forced_refusal_and_automatic_fallback() {
    let check_with_gpu_env = |cfg: &str, args: &[&str], no_gpu: bool, exit: i32| -> Value {
        let dir = fixture(cfg);
        let mut cmd = Command::new(harness::program_for(args));
        cmd.current_dir(dir.path())
            .args(["check", "Cut.tla", "--json"])
            .args(args)
            .env("WARPSPEC_TIER0", "off")
            .env_remove("WARPSPEC_CPU_BACKEND")
            .env_remove("WARPSPEC_CUDA_BACKEND");
        if no_gpu {
            cmd.env("WARPSPEC_NO_GPU", "1");
        } else {
            cmd.env_remove("WARPSPEC_NO_GPU");
        }
        let out = cmd.output().unwrap();
        let r: Value =
            serde_json::from_slice(&out.stdout).unwrap_or_else(|e| panic!("{e}: {out:?}"));
        assert_eq!(out.status.code(), Some(exit), "{cmd:?}: {r}");
        assert_eq!(r["exit_code"], exit);
        r
    };

    // mode flags exclude the GPU before hardware probing in both forced and automatic modes,
    // with or without a usable GPU
    for no_gpu in [false, true] {
        let r = check_with_gpu_env("", &["--gpu", "--slots", "1024"], no_gpu, 1);
        assert_eq!(r["result"], "stopped", "{r}");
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
        assert_eq!(r["gpu_ineligible"]["outcome"], "refused", "{r}");
        assert_eq!(r["gpu_ineligible"]["blockers"][0]["kind"], "mode", "{r}");

        let fallback = check_with_gpu_env("", &["--slots", "1024"], no_gpu, 0);
        assert_eq!(fallback["backend"], "cpu", "{fallback}");
        assert_eq!(fallback["cpu_backend"], "jit", "{fallback}");
        assert_eq!(
            fallback["gpu_ineligible"]["outcome"], "cpu_fallback",
            "{fallback}"
        );
        assert_eq!(
            fallback["gpu_ineligible"]["blockers"],
            r["gpu_ineligible"]["blockers"]
        );
        assert_eq!(fallback["result"], "ok", "{fallback}");
        assert_eq!(fallback["stats"]["generated"], 4, "{fallback}");
        assert_eq!(fallback["stats"]["distinct"], 3, "{fallback}");
        assert_eq!(fallback["stats"]["depth"], 3, "{fallback}");
    }

    // compile-time GPU blocker (VIEW + temporal PROPERTY):
    // - forced --gpu compiles before probing hardware, so it always reports "liveness"
    // - automatic mode probes hardware before GPU compilation, so without a GPU it reports
    //   "device" instead of compiling for GPU, and with a GPU it reports "liveness"
    let cfg = "VIEW Show\nPROPERTY Live";
    let forced_no_gpu = check_with_gpu_env(cfg, &["--gpu"], true, 1);
    assert_eq!(forced_no_gpu["result"], "stopped", "{forced_no_gpu}");
    assert_eq!(
        forced_no_gpu["gpu_ineligible"]["outcome"], "refused",
        "{forced_no_gpu}"
    );
    assert_eq!(
        forced_no_gpu["gpu_ineligible"]["blockers"][0]["kind"], "liveness",
        "{forced_no_gpu}"
    );

    let auto_no_gpu = check_with_gpu_env(cfg, &[], true, 13);
    assert_eq!(auto_no_gpu["backend"], "cpu", "{auto_no_gpu}");
    assert_eq!(auto_no_gpu["result"], "violation", "{auto_no_gpu}");
    assert_eq!(
        auto_no_gpu["violation"]["property"], "Live",
        "{auto_no_gpu}"
    );
    assert_eq!(
        auto_no_gpu["gpu_ineligible"]["outcome"], "cpu_fallback",
        "{auto_no_gpu}"
    );
    assert_eq!(
        auto_no_gpu["gpu_ineligible"]["blockers"][0]["kind"], "device",
        "{auto_no_gpu}"
    );
    assert_eq!(
        auto_no_gpu["gpu_ineligible"]["blockers"][0]["subject"]["name"], "WARPSPEC_NO_GPU",
        "{auto_no_gpu}"
    );

    let forced_default = check_with_gpu_env(cfg, &["--gpu"], false, 1);
    assert_eq!(forced_default["result"], "stopped", "{forced_default}");
    assert_eq!(
        forced_default["gpu_ineligible"]["outcome"], "refused",
        "{forced_default}"
    );
    assert_eq!(
        forced_default["gpu_ineligible"]["blockers"][0]["kind"], "liveness",
        "{forced_default}"
    );

    let auto_default = check_with_gpu_env(cfg, &[], false, 13);
    assert_eq!(auto_default["backend"], "cpu", "{auto_default}");
    assert_eq!(auto_default["result"], "violation", "{auto_default}");
    assert_eq!(
        auto_default["violation"]["property"], "Live",
        "{auto_default}"
    );
    assert_eq!(
        auto_default["gpu_ineligible"]["outcome"], "cpu_fallback",
        "{auto_default}"
    );
    let auto_kind = auto_default["gpu_ineligible"]["blockers"][0]["kind"]
        .as_str()
        .expect("blocker kind");
    #[cfg(all(target_os = "macos", feature = "metal"))]
    {
        // Apple silicon has a usable Metal GPU, so automatic mode proceeds to GPU compile and
        // reports the same liveness blocker as forced --gpu
        assert_eq!(auto_kind, "liveness", "{auto_default}");
        assert_eq!(
            auto_default["gpu_ineligible"]["blockers"],
            forced_default["gpu_ineligible"]["blockers"]
        );
    }
    #[cfg(not(all(target_os = "macos", feature = "metal")))]
    {
        // on hosts with a usable CUDA GPU automatic mode reports "liveness"; without one it
        // probes hardware first and falls back with "device"
        assert!(matches!(auto_kind, "liveness" | "device"), "{auto_default}");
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

            let request = ready.packed_request(&bound, &package)?;
            let (claim, _, _) = runner::jit::JitRun::new(&package, &request)
                .unwrap()
                .search_with(&Default::default())
                .unwrap()
                .into_parts();
            assert!(matches!(
                ExitClaim::decode(b"{}", &request),
                Err(ClaimError::Malformed(_))
            ));
            let SearchExit::Bfs(BfsExit::ExpansionStop(mut failure)) = claim.outcome().clone()
            else {
                panic!("{claim:?}")
            };
            let mut missing = failure.clone();
            missing.path.last.emissions.clear();
            assert!(matches!(
                ExitClaim::new(
                    request.clone(),
                    SearchExit::Bfs(BfsExit::ExpansionStop(missing))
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
                ExitClaim::new(request, SearchExit::Bfs(BfsExit::ExpansionStop(failure))).unwrap();
            let bind = |claim| {
                ready.bind_packed_claim(
                    &bound,
                    &package,
                    claim,
                    CompiledRegisters::Unused(ready.prove_unused().unwrap()),
                    CompiledSeenStates::Unused(ready.prove_unused().unwrap()),
                    Default::default(),
                )
            };
            bind(claim)?;
            let Err(Stop::Fault(msg)) = bind(swapped).and_then(|bound| ready.accept_claim(bound))
            else {
                panic!("expected swapped check claim to stop with Stop::Fault");
            };
            assert!(
                msg.starts_with("compiled evidence differs from the started interpreter: ")
                    && msg.contains("failure mismatch"),
                "unexpected rejection stop message: {msg:?}"
            );
            Ok(())
        },
    )
    .unwrap();
}

#[path = "../src/device.rs"]
pub mod device;

#[test]
fn equal_width_models_cannot_exchange_executables_or_finished_claims() {
    use device::{DeviceRequest, DeviceStop, Mismatch, cuda};
    use std::num::NonZeroU64;
    use warpspec_lir::Dialect;

    let dir = fixture("INVARIANT Inv");
    let spec = dir.path().join("Cut.tla");
    let cfg = dir.path().join("Cut.cfg");
    let cpu = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
    let gpu = CompileRequest::verdict(CompileTarget::Gpu);
    let config = || RunConfig::recorded(Default::default(), Default::default());
    // even the module name, invariant name and state decoder agree
    fs::write(&spec, CUT.replace("Inv == x < 2", "Inv == x < 3")).unwrap();
    let (first, finished) = startup(&spec, &cfg, config(), |out| {
        let StartupOutcome::Ready(ready) = out else {
            panic!("expected search")
        };
        let snapshot = ready.snapshot().unwrap();
        let input = snapshot.compiler_input(cpu).unwrap();
        let package = pipeline::compile(&input, Default::default()).unwrap();
        let bound = ready.bind_input(&input).unwrap();
        let request = ready.packed_request(&bound, &package)?;
        let (claim, _, _) = runner::jit::JitRun::new(&package, &request)
            .unwrap()
            .search_with(&Default::default())
            .unwrap()
            .into_parts();
        let SearchExit::Bfs(BfsExit::Finished { totals, .. }) = claim.outcome() else {
            panic!("{claim:?}")
        };
        assert_eq!((totals.generated, totals.distinct, totals.queue), (4, 3, 0));
        let next = ready.bind_input(&input).unwrap();
        let again = ready.packed_request(&next, &package)?;
        assert_ne!(request.execution, again.execution);
        assert_eq!(request.startup, again.startup);
        assert_eq!(
            rustc::prepare(&package, &request).unwrap().label(),
            rustc::prepare(&package, &again).unwrap().label()
        );
        assert!(
            ready
                .bind_packed_claim(
                    &next,
                    &package,
                    claim.clone(),
                    CompiledRegisters::Unused(ready.prove_unused().unwrap()),
                    CompiledSeenStates::Unused(ready.prove_unused().unwrap()),
                    Default::default()
                )
                .is_err()
        );
        Ok((snapshot.clone(), claim))
    })
    .unwrap();

    fs::write(&spec, CUT).unwrap();
    startup(&spec, &cfg, config(), |out| {
        let StartupOutcome::Ready(ready) = out else { panic!("expected search") };
        let snapshot = ready.snapshot().unwrap();
        let input = snapshot.compiler_input(cpu).unwrap();
        let passing = pipeline::compile(&first.compiler_input(cpu).unwrap(), Default::default()).unwrap();
        let device_a = pipeline::compile(&first.compiler_input(gpu).unwrap(), Default::default()).unwrap();
        let failing = pipeline::compile(&input, Default::default()).unwrap();
        let bound = ready.bind_input(&input).unwrap();
        let request = ready.packed_request(&bound, &failing)?;
        let other = finished.request();
        assert_eq!(request.words, other.words);
        assert_eq!(passing.lir().unwrap().meta.layout, failing.lir().unwrap().meta.layout);
        assert_ne!(request.encoding, other.encoding);
        assert_eq!(request.model, other.model);
        assert_eq!(request.search, other.search);
        assert_eq!(request.deadlock, other.deadlock);
        assert_eq!(request.liveness, other.liveness);
        assert_ne!(request.startup, other.startup);
        assert!(ready.packed_request(&bound, &passing).is_err());
        assert!(matches!(runner::jit::JitRun::new(&passing, &request),
            Err(runner::jit::JitError::Refused(_))));
        assert!(matches!(rustc::prepare(&passing, &request),
            Err(rustc::Refused::Request(_))));
        let exit = runner::jit::JitRun::new(&failing, &request).unwrap().search_with(&Default::default()).unwrap();
        assert!(matches!(exit.claim().outcome(), SearchExit::Bfs(BfsExit::ExpansionStop(e))
            if matches!(&e.failure, ExpansionFault::Check(SuccessorCheck::Invariant { which, .. }) if which.name.as_str() == "Inv")));
        let reject = |claim| ready.bind_packed_claim(&bound, &failing, claim,
            CompiledRegisters::Unused(ready.prove_unused().unwrap()),
            CompiledSeenStates::Unused(ready.prove_unused().unwrap()),Default::default()).is_err();
        assert!(reject(finished.clone()));
        let mut foreign = request.clone();
        foreign.startup = other.startup;
        assert!(reject(ExitClaim::new(foreign, finished.outcome().clone()).unwrap()));

        let input = snapshot.compiler_input(gpu).unwrap();
        let device_b = pipeline::compile(&input, Default::default()).unwrap();
        let request = ready.packed_request(&ready.bind_input(&input).unwrap(), &device_b)?;
        for dialect in [Dialect::Msl, Dialect::Cuda] {
            let artifact = device_a.runnable_gpu(dialect).unwrap();
            assert!(matches!(DeviceRequest::for_runnable(request.clone(), &artifact, Default::default(), NonZeroU64::MAX),
                Err(DeviceStop::Request(Mismatch::Model))));
            let artifact = device_b.runnable_gpu(dialect).unwrap();
            assert_eq!(DeviceRequest::for_runnable(request.clone(), &artifact, Default::default(), NonZeroU64::MAX).unwrap().claim(), &request);
        }
        let scalar = ready.claim_request(&ready.bind_input(&input).unwrap())?;
        let gpu_b = device_b.runnable_gpu(Dialect::Msl).unwrap();
        assert!(matches!(DeviceRequest::for_runnable(scalar.clone(), &gpu_b, Default::default(), NonZeroU64::MAX), Err(DeviceStop::Request(Mismatch::Model))));
        let model_b = cuda::model(&device_b).unwrap();
        assert!(matches!(DeviceRequest::for_module(scalar, cuda::sealed(&model_b).unwrap(), Default::default(), NonZeroU64::MAX), Err(DeviceStop::Request(Mismatch::Model))));
        let model = cuda::model(&device_a).unwrap();
        assert!(matches!(DeviceRequest::for_module(request, cuda::sealed(&model).unwrap(), Default::default(), NonZeroU64::MAX),
            Err(DeviceStop::Request(Mismatch::Model))));
        Ok(())
    }).unwrap();
}

/// A test whose runs are all rustc's must not pass where rustc is left out
#[test]
fn a_gate_that_leaves_nothing_to_run_panics() {
    use crate::harness::{BackendList, rows_to_run};
    use std::panic::catch_unwind;

    assert!(catch_unwind(|| rows_to_run(["rustc", "rustc"], |b| b, false)).is_err());
    assert_eq!(rows_to_run(["rustc"], |b| b, true).concat(), "rustc");
    assert_eq!(rows_to_run(["jit", "rustc"], |b| b, false), ["jit"]);
    assert_eq!(rows_to_run(["jit", "rustc"], |b| b, true), ["jit", "rustc"]);
    assert_eq!(rows_to_run([""; 0], |b| b, false), [""; 0]);

    let only_rustc = BackendList {
        all: &["rustc"],
        fast: &[],
    };
    assert!(catch_unwind(|| only_rustc.to_run(false)).is_err());
    assert_eq!(only_rustc.to_run(true).concat(), "rustc");
    let mixed = BackendList {
        all: &["jit", "rustc"],
        fast: &["jit"],
    };
    assert_eq!(mixed.to_run(false), ["jit"]);
    let empty = BackendList {
        all: &[],
        fast: &[],
    };
    assert!(empty.to_run(false).is_empty());
}
