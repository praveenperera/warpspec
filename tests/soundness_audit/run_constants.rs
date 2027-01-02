//! Run-constant `TLCGet` folding (`TLCGet("-D<property>")` and `TLCGet("config")` fields / domain)
//! across CPU backends, storage modes, search modes, expression positions, and compiled caches.
//!
//! Expectations in every test match TLC (rev `faafd1753ce53f89ea378419a697cfd2c905f3b7`, run with
//! `-workers 1 -noGenerateSpecTE -metadir <tmp>`).

use std::path::Path;
use std::process::Command;

use serde_json::Value;

use crate::harness::{AUTO_COLD, BackendList, SelectCpu, counts, json, run};
use crate::support::{arg, write_spec};

const CHECK_BACKENDS: BackendList = BackendList {
    all: &["interp", AUTO_COLD, "jit", "rustc"],
    fast: &["interp", AUTO_COLD, "jit"],
};

const COMPILED_BACKENDS: BackendList = BackendList {
    all: &["jit", "rustc"],
    fast: &["jit"],
};

fn run_check(
    tla: &Path,
    cfg: &Path,
    backend: &str,
    extra: &[&str],
    cache: Option<&Path>,
) -> (Option<i32>, Value) {
    if let Some(cache_dir) = cache {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
        cmd.args(["check", arg(tla), arg(cfg), "--cpu", "--json"]);
        cmd.cpu_backend_arg(backend);
        cmd.args(extra);
        cmd.env("WARPSPEC_CACHE_DIR", cache_dir);
        cmd.env("WARPSPEC_NO_GPU", "1");
        let out = cmd.output().expect("run warpspec check");
        return (out.status.code(), json(&out));
    }
    let mut args = vec!["check", arg(tla), arg(cfg), "--cpu", "--json"];
    if backend != AUTO_COLD {
        args.extend(["--cpu-backend", backend]);
    }
    args.extend_from_slice(extra);
    let out = run(&args);
    (out.status.code(), json(&out))
}

fn assert_bfs_passed(label: &str, code: Option<i32>, v: &Value, want: (u64, u64, u64)) {
    assert_eq!(code, Some(0), "{label}: {v}");
    assert_eq!(v["result"], "ok", "{label}: {v}");
    assert_eq!(counts(v), want, "{label}: {v}");
}

fn assert_dfid_passed(label: &str, code: Option<i32>, v: &Value, distinct: u64, generated: u64) {
    assert_eq!(code, Some(0), "{label}: {v}");
    assert_eq!(v["result"], "ok", "{label}: {v}");
    assert_eq!(
        v["stats"]["distinct"].as_u64(),
        Some(distinct),
        "{label}: {v}"
    );
    assert_eq!(
        v["stats"]["generated"].as_u64(),
        Some(generated),
        "{label}: {v}"
    );
}

fn assert_sim_passed(label: &str, code: Option<i32>, v: &Value, traces: u64, generated: u64) {
    assert_eq!(code, Some(0), "{label}: {v}");
    assert_eq!(v["result"], "ok", "{label}: {v}");
    assert_eq!(
        v["simulation"]["traces_completed"].as_u64(),
        Some(traces),
        "{label}: {v}"
    );
    assert_eq!(
        v["simulation"]["states_generated"].as_u64(),
        Some(generated),
        "{label}: {v}"
    );
}

/// Both specs from the brief (`TLCGet("-Dtlc2.tool.impl.Tool.cdot")` and `TLCGet("config").mode`)
/// match TLC on `interp`, `auto`, `jit`, `jit --compact`, `jit --spill`, `--dfid 3`, and
/// `--simulate --num-traces 2 --depth 3 --seed 7` (plus `rustc` when `WARPSPEC_TEST_RUSTC=1`).
#[test]
fn brief_specs_match_tlc_across_backends_storage_and_modes() {
    let dir = tempfile::tempdir().expect("temp dir");
    let specs = [
        (
            "CdotInit",
            "---- MODULE CdotInit ----\nEXTENDS TLC, Integers\nVARIABLE x\nInit == x = TLCGet(\"-Dtlc2.tool.impl.Tool.cdot\")\nNext == UNCHANGED x\n====\n",
        ),
        (
            "ConfigModeInit",
            "---- MODULE ConfigModeInit ----\nEXTENDS TLC, Integers\nVARIABLE x\nInit == x = TLCGet(\"config\").mode\nNext == UNCHANGED x\n====\n",
        ),
    ];

    for (name, body) in specs {
        let (tla, cfg) = write_spec(dir.path(), name, body, "INIT Init\nNEXT Next\n");

        for backend in CHECK_BACKENDS {
            let (code, v) = run_check(&tla, &cfg, backend, &[], None);
            assert_bfs_passed(&format!("{name} bfs {backend}"), code, &v, (1, 2, 1));

            let (code, v) = run_check(&tla, &cfg, backend, &["--dfid", "3"], None);
            assert_dfid_passed(&format!("{name} dfid {backend}"), code, &v, 1, 2);

            let (code, v) = run_check(
                &tla,
                &cfg,
                backend,
                &[
                    "--simulate",
                    "--num-traces",
                    "2",
                    "--depth",
                    "3",
                    "--seed",
                    "7",
                ],
                None,
            );
            assert_sim_passed(&format!("{name} sim {backend}"), code, &v, 2, 7);
        }

        let spill_dir = dir.path().join(format!("{name}-spill"));
        for storage in [vec!["--compact", "64"], vec!["--spill", arg(&spill_dir)]] {
            let (code, v) = run_check(&tla, &cfg, "jit", &storage, None);
            assert_bfs_passed(&format!("{name} jit {storage:?}"), code, &v, (1, 2, 1));
        }
    }
}

/// Run-constant `TLCGet` works in `Next`, `INVARIANT`, `CONSTRAINT`, operator parameters, `\o`
/// constant concatenation, `["field"]` lookup, `DOMAIN`, and `PrintT`, while runtime-only keys
/// continue to stop with the named unsupported-feature reason on compiled backends.
#[test]
fn positions_match_tlc_across_backends_storage_and_modes() {
    let dir = tempfile::tempdir().expect("temp dir");

    // Next
    let (next_tla, next_cfg) = write_spec(
        dir.path(),
        "PosNext",
        "---- MODULE PosNext ----\nEXTENDS TLC, Integers\nVARIABLE x\nInit == x = \"start\"\nNext == x' = TLCGet(\"config\").mode\n====\n",
        "INIT Init\nNEXT Next\n",
    );
    // Invariant (BFS & Simulate)
    let (inv_tla, inv_cfg) = write_spec(
        dir.path(),
        "PosInv",
        "---- MODULE PosInv ----\nEXTENDS TLC, Integers\nVARIABLE x\nInit == x = 0\nNext == x' = IF x < 1 THEN 1 ELSE x\nInv == TLCGet(\"config\").mode = \"bfs\" /\\ TLCGet(\"-Dtlc2.tool.impl.Tool.cdot\") = \"true\"\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    let (inv_sim_tla, inv_sim_cfg) = write_spec(
        dir.path(),
        "PosInvSim",
        "---- MODULE PosInvSim ----\nEXTENDS TLC, Integers\nVARIABLE x\nInit == x = 0\nNext == x' = IF x < 1 THEN 1 ELSE x\nInv == TLCGet(\"config\").mode = \"simulate\" /\\ TLCGet(\"config\").seed = \"7\"\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    // Constraint
    let (con_tla, con_cfg) = write_spec(
        dir.path(),
        "PosConstraint",
        "---- MODULE PosConstraint ----\nEXTENDS TLC, Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nKeep == IF TLCGet(\"config\").mode = \"bfs\" THEN x < 2 ELSE x < 4\n====\n",
        "INIT Init\nNEXT Next\nCONSTRAINT Keep\n",
    );
    // Operator argument
    let (op_tla, op_cfg) = write_spec(
        dir.path(),
        "PosOpArg",
        "---- MODULE PosOpArg ----\nEXTENDS TLC, Integers\nVARIABLE x\nReadMode(k) == TLCGet(k).mode\nReadProp(k) == TLCGet(k)\nInit == x = ReadMode(\"config\")\nNext == x' = ReadProp(\"-Dtlc2.tool.impl.Tool.cdot\")\n====\n",
        "INIT Init\nNEXT Next\n",
    );
    // Concatenation (\o), bracket access, and DOMAIN
    let (cat_tla, cat_cfg) = write_spec(
        dir.path(),
        "PosConcat",
        "---- MODULE PosConcat ----\nEXTENDS TLC, Sequences, Integers\nVARIABLE x\nInit == x = TLCGet(\"con\" \\o \"fig\")[\"mode\"]\nNext == x' = TLCGet(\"-D\" \\o \"tlc2.tool.impl.Tool.cdot\")\nInv == \"mode\" \\in DOMAIN TLCGet(\"con\" \\o \"fig\")\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    // PrintT output parity: startup ASSUME PrintT runs across every backend and storage mode,
    // and Init PrintT runs on interp/auto (compiled models have EffectGrant::Denied).
    let (prt_tla, prt_cfg) = write_spec(
        dir.path(),
        "PosAssumePrint",
        "---- MODULE PosAssumePrint ----\nEXTENDS TLC, Sequences, Integers\nVARIABLE x\nRead(k) == TLCGet(k).mode\nASSUME PrintT(<<Read(\"con\" \\o \"fig\"), TLCGet(\"-Dtlc2.tool.impl.Tool.cdot\")>>)\nInit == x = Read(\"con\" \\o \"fig\")\nNext == UNCHANGED x\n====\n",
        "INIT Init\nNEXT Next\n",
    );
    let (init_prt_tla, init_prt_cfg) = write_spec(
        dir.path(),
        "PosInitPrint",
        "---- MODULE PosInitPrint ----\nEXTENDS TLC, Sequences, Integers\nVARIABLE x\nRead(k) == TLCGet(k).mode\nInit == x = 0 /\\ PrintT(<<Read(\"con\" \\o \"fig\"), TLCGet(\"-Dtlc2.tool.impl.Tool.cdot\")>>)\nNext == UNCHANGED x\n====\n",
        "INIT Init\nNEXT Next\n",
    );

    let bfs_cases = [
        ("PosNext", &next_tla, &next_cfg, (2, 3, 2)),
        ("PosInv", &inv_tla, &inv_cfg, (2, 3, 2)),
        ("PosConstraint", &con_tla, &con_cfg, (2, 3, 2)),
        ("PosOpArg", &op_tla, &op_cfg, (2, 3, 2)),
        ("PosConcat", &cat_tla, &cat_cfg, (2, 3, 2)),
    ];

    for (name, tla, cfg, want) in bfs_cases {
        for backend in CHECK_BACKENDS {
            let (code, v) = run_check(tla, cfg, backend, &[], None);
            assert_bfs_passed(&format!("{name} bfs {backend}"), code, &v, want);
        }
        let spill = dir.path().join(format!("{name}-spill"));
        for storage in [vec!["--compact", "64"], vec!["--spill", arg(&spill)]] {
            let (code, v) = run_check(tla, cfg, "jit", &storage, None);
            assert_bfs_passed(&format!("{name} jit {storage:?}"), code, &v, want);
        }
    }

    // Mode checks for Next, Constraint, and Simulate Invariant
    for backend in CHECK_BACKENDS {
        let (code, v) = run_check(&next_tla, &next_cfg, backend, &["--dfid", "3"], None);
        assert_dfid_passed(&format!("PosNext dfid {backend}"), code, &v, 2, 4);

        let (code, v) = run_check(&con_tla, &con_cfg, backend, &["--dfid", "3"], None);
        assert_dfid_passed(&format!("PosConstraint dfid {backend}"), code, &v, 2, 4);

        let (code, v) = run_check(
            &next_tla,
            &next_cfg,
            backend,
            &[
                "--simulate",
                "--num-traces",
                "2",
                "--depth",
                "3",
                "--seed",
                "7",
            ],
            None,
        );
        assert_sim_passed(&format!("PosNext sim {backend}"), code, &v, 2, 7);

        // Next reading both TLCGet("config").mode and TLCGet("-D...") under --simulate must not
        // trip NameTable::made_strings, because TLC's Simulator.createConfig() interns "simulate"
        // before ASSUME just as AbstractChecker.createConfig() interns "bfs".
        let (code, v) = run_check(
            &op_tla,
            &op_cfg,
            backend,
            &[
                "--simulate",
                "--num-traces",
                "2",
                "--depth",
                "3",
                "--seed",
                "7",
            ],
            None,
        );
        assert_sim_passed(&format!("PosOpArg sim {backend}"), code, &v, 2, 7);

        let (code, v) = run_check(
            &inv_sim_tla,
            &inv_sim_cfg,
            backend,
            &[
                "--simulate",
                "--num-traces",
                "2",
                "--depth",
                "3",
                "--seed",
                "7",
            ],
            None,
        );
        assert_sim_passed(&format!("PosInvSim sim {backend}"), code, &v, 2, 7);
    }

    // Prints match TLC's exact output (`<<"bfs", "true">>`) across backends and storage modes
    for backend in CHECK_BACKENDS {
        let (code, v) = run_check(&prt_tla, &prt_cfg, backend, &[], None);
        assert_bfs_passed(&format!("PosPrint {backend}"), code, &v, (1, 2, 1));
        assert_eq!(
            v["prints"],
            serde_json::json!(["<<\"bfs\", \"true\">>"]),
            "PosPrint {backend}: {v}"
        );
    }
    let prt_spill = dir.path().join("PosPrint-spill");
    for storage in [vec!["--compact", "64"], vec!["--spill", arg(&prt_spill)]] {
        let (code, v) = run_check(&prt_tla, &prt_cfg, "jit", &storage, None);
        assert_bfs_passed(
            &format!("PosAssumePrint jit {storage:?}"),
            code,
            &v,
            (1, 2, 1),
        );
        assert_eq!(
            v["prints"],
            serde_json::json!(["<<\"bfs\", \"true\">>"]),
            "PosAssumePrint jit {storage:?}: {v}"
        );
    }
    for backend in ["interp", AUTO_COLD] {
        let (code, v) = run_check(&init_prt_tla, &init_prt_cfg, backend, &[], None);
        assert_bfs_passed(&format!("PosInitPrint {backend}"), code, &v, (1, 2, 1));
        assert_eq!(
            v["prints"],
            serde_json::json!(["<<\"bfs\", \"true\">>"]),
            "PosInitPrint {backend}: {v}"
        );
    }

    // Runtime-only key: interp and auto answer (4 generated, 2 distinct, depth 1); compiled
    // backends stop with exit 1 naming the runtime register key reason.
    let (rt_tla, rt_cfg) = write_spec(
        dir.path(),
        "PosRuntimeKey",
        "---- MODULE PosRuntimeKey ----\nEXTENDS TLC, Integers\nVARIABLE k\nInit == k \\in {\"-Dtlc2.tool.impl.Tool.cdot\", \"-Dunset.prop\"}\nNext == UNCHANGED k\nInv == TLCGet(k) # \"\"\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    for backend in ["interp", AUTO_COLD] {
        let (code, v) = run_check(&rt_tla, &rt_cfg, backend, &[], None);
        assert_bfs_passed(&format!("PosRuntimeKey {backend}"), code, &v, (2, 4, 1));
    }
    for backend in COMPILED_BACKENDS {
        let (code, v) = run_check(&rt_tla, &rt_cfg, backend, &[], None);
        assert_eq!(code, Some(1), "PosRuntimeKey {backend}: {v}");
        assert_eq!(v["result"], "stopped", "PosRuntimeKey {backend}: {v}");
        assert_eq!(
            v["error"]["reason"], "unsupported",
            "PosRuntimeKey {backend}: {v}"
        );
        assert!(
            v["error"]["message"]
                .as_str()
                .is_some_and(|m| m.contains("a register key known only at run time")),
            "PosRuntimeKey {backend}: {v}"
        );
        for part in ["stats", "violation", "trace"] {
            assert!(v[part].is_null(), "PosRuntimeKey {backend} {part}: {v}");
        }
    }
}

/// Every `TLCGet` key whose value changes during a run keeps its existing behavior:
/// named dynamic counters/records still stop with exit 1 (`unsupported`) on forced `jit` with
/// no partial answer, and integer registers keep their runtime register semantics (exit 75 when
/// read unset, matching TLC).
#[test]
fn dynamic_tlcget_keys_keep_existing_behavior() {
    let dir = tempfile::tempdir().expect("temp dir");
    let refused_cases = [
        ("DynLevel", "TLCGet(\"level\") >= 0"),
        ("DynDistinct", "TLCGet(\"distinct\") >= 0"),
        ("DynGenerated", "TLCGet(\"generated\") >= 0"),
        ("DynDiameter", "TLCGet(\"diameter\") >= 0"),
        ("DynQueue", "TLCGet(\"queue\") >= 0"),
        ("DynDuration", "TLCGet(\"duration\") >= 0"),
        ("DynStats", "TLCGet(\"stats\").distinct >= 0"),
        ("DynAll", "TLCGet(\"all\") = TLCGet(\"all\")"),
    ];
    for (name, expr) in refused_cases {
        let tla_src = format!(
            "---- MODULE {name} ----\nEXTENDS TLC, Integers\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == {expr}\n====\n"
        );
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &tla_src,
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        let (code, v) = run_check(&tla, &cfg, "jit", &[], None);
        assert_eq!(code, Some(1), "{name} jit: {v}");
        assert_eq!(v["result"], "stopped", "{name} jit: {v}");
        assert_eq!(v["error"]["reason"], "unsupported", "{name} jit: {v}");
        for part in ["stats", "violation", "trace"] {
            assert!(v[part].is_null(), "{name} jit {part}: {v}");
        }
    }

    // Integer register: reading unset TLCGet(1) raises TLC's evaluation error (exit 75) on
    // both interp and jit (unchanged from existing runtime register support).
    let (reg_tla, reg_cfg) = write_spec(
        dir.path(),
        "DynIntReg",
        "---- MODULE DynIntReg ----\nEXTENDS TLC, Integers\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == TLCGet(1) = 0 \\/ TRUE\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    for backend in ["interp", "jit"] {
        let (code, v) = run_check(&reg_tla, &reg_cfg, backend, &[], None);
        assert_eq!(code, Some(75), "DynIntReg {backend}: {v}");
        assert_eq!(v["result"], "error", "DynIntReg {backend}: {v}");
        assert_eq!(v["error"]["kind"], "evaluation", "DynIntReg {backend}: {v}");
    }
}

/// A cached JIT model must never be reused when a read run constant changes: `-D`, mode
/// (plain BFS vs `--dfid` vs `--simulate`), worker count (`--threads`), and `--seed` each
/// produce the new run's answer on both passing-to-failing and passing-to-passing transitions
/// (exercising both `.wscode` cache keys and the pre-startup warm JIT manifest).
#[test]
fn compiled_cache_isolates_changed_run_constants() {
    let dir = tempfile::tempdir().expect("temp dir");

    // 1. Changed -D property in a shared cache via `warpspec java`
    let prop_cache = dir.path().join("cache-prop");
    let (prop_tla, _prop_cfg) = write_spec(
        dir.path(),
        "CacheProp",
        "---- MODULE CacheProp ----\nEXTENDS TLC, Integers\nVARIABLE x\nInit == x = TLCGet(\"-Dmy.cache.key\")\nNext == UNCHANGED x\nInv == x = \"alpha\"\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    let run_java = |props: &[&str]| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
        cmd.arg("java");
        cmd.args(props);
        cmd.args([
            "-cp",
            "tla2tools.jar",
            "tlc2.TLC",
            "-workers",
            "1",
            arg(&prop_tla),
        ]);
        cmd.env("WARPSPEC_CACHE_DIR", &prop_cache);
        cmd.env("WARPSPEC_NO_GPU", "1");
        cmd.cpu_backend_env("jit");
        cmd.env_remove("JAVA_TOOL_OPTIONS");
        cmd.env_remove("JDK_JAVA_OPTIONS");
        cmd.env_remove("_JAVA_OPTIONS");
        cmd.current_dir(dir.path());
        cmd.output().expect("run warpspec java")
    };
    let out1 = run_java(&["-Dmy.cache.key=alpha"]);
    assert_eq!(
        out1.status.code(),
        Some(0),
        "alpha: {}",
        String::from_utf8_lossy(&out1.stdout)
    );
    let out2 = run_java(&["-Dmy.cache.key=beta"]);
    assert_eq!(
        out2.status.code(),
        Some(12),
        "beta must not reuse alpha cache: {}",
        String::from_utf8_lossy(&out2.stdout)
    );
    let out3 = run_java(&[]);
    assert_eq!(
        out3.status.code(),
        Some(12),
        "unset must not reuse alpha cache: {}",
        String::from_utf8_lossy(&out3.stdout)
    );
    let out4 = run_java(&["-Dmy.cache.key=alpha"]);
    assert_eq!(
        out4.status.code(),
        Some(0),
        "alpha again: {}",
        String::from_utf8_lossy(&out4.stdout)
    );

    // 2. Changed mode (plain BFS -> --dfid -> --simulate -> plain BFS) in a shared cache
    let mode_cache = dir.path().join("cache-mode");
    let (mode_tla, mode_cfg) = write_spec(
        dir.path(),
        "CacheMode",
        "---- MODULE CacheMode ----\nEXTENDS TLC, Integers\nVARIABLE x\nInit == x = TLCGet(\"config\").mode\nNext == UNCHANGED x\nInv == x = \"bfs\"\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    let (c1, v1) = run_check(&mode_tla, &mode_cfg, "jit", &[], Some(&mode_cache));
    assert_bfs_passed("CacheMode bfs", c1, &v1, (1, 2, 1));
    let (c2, v2) = run_check(
        &mode_tla,
        &mode_cfg,
        "jit",
        &["--dfid", "3"],
        Some(&mode_cache),
    );
    assert_dfid_passed("CacheMode dfid", c2, &v2, 1, 2);
    let (c3, v3) = run_check(
        &mode_tla,
        &mode_cfg,
        "jit",
        &[
            "--simulate",
            "--num-traces",
            "1",
            "--depth",
            "2",
            "--seed",
            "1",
        ],
        Some(&mode_cache),
    );
    assert_eq!(c3, Some(12), "CacheMode sim must violate Inv: {v3}");
    assert_eq!(v3["violation"]["property"], "Inv", "CacheMode sim: {v3}");
    assert_eq!(
        v3["trace"][0]["vars"]["x"], "simulate",
        "CacheMode sim: {v3}"
    );
    let (c4, v4) = run_check(&mode_tla, &mode_cfg, "jit", &[], Some(&mode_cache));
    assert_bfs_passed("CacheMode bfs again", c4, &v4, (1, 2, 1));

    // 3. Changed worker count (--threads 1 vs --threads 2) in a shared cache, both violation
    //    and passing-to-passing PrintT (which exercises the warm startup cache too).
    let worker_cache = dir.path().join("cache-worker");
    let (w_tla, w_cfg) = write_spec(
        dir.path(),
        "CacheWorker",
        "---- MODULE CacheWorker ----\nEXTENDS TLC, Integers\nVARIABLE x\nInit == x = TLCGet(\"config\").worker\nNext == UNCHANGED x\nInv == x = 1\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    let (c1, v1) = run_check(
        &w_tla,
        &w_cfg,
        "jit",
        &["--threads", "1"],
        Some(&worker_cache),
    );
    assert_bfs_passed("CacheWorker t=1", c1, &v1, (1, 2, 1));
    let (c2, v2) = run_check(
        &w_tla,
        &w_cfg,
        "jit",
        &["--threads", "2"],
        Some(&worker_cache),
    );
    assert_eq!(c2, Some(12), "CacheWorker t=2 must violate Inv: {v2}");
    assert_eq!(v2["trace"][0]["vars"]["x"], 2, "CacheWorker t=2: {v2}");

    // 4. Changed --seed (--seed 11 vs --seed 22) in a shared cache, both under `--simulate`
    //    and under `warpspec tlc -seed` in BFS.
    let seed_cache = dir.path().join("cache-seed");
    let (s_tla, s_cfg) = write_spec(
        dir.path(),
        "CacheSeed",
        "---- MODULE CacheSeed ----\nEXTENDS TLC, Integers\nVARIABLE x\nInit == x = TLCGet(\"config\").seed\nNext == UNCHANGED x\nInv == x = \"11\"\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    let (c1, v1) = run_check(
        &s_tla,
        &s_cfg,
        "jit",
        &[
            "--simulate",
            "--num-traces",
            "1",
            "--depth",
            "2",
            "--seed",
            "11",
        ],
        Some(&seed_cache),
    );
    assert_sim_passed("CacheSeed sim seed=11", c1, &v1, 1, 3);
    let (c2, v2) = run_check(
        &s_tla,
        &s_cfg,
        "jit",
        &[
            "--simulate",
            "--num-traces",
            "1",
            "--depth",
            "2",
            "--seed",
            "22",
        ],
        Some(&seed_cache),
    );
    assert_eq!(c2, Some(12), "CacheSeed sim seed=22 must violate Inv: {v2}");
    assert_eq!(
        v2["trace"][0]["vars"]["x"], "22",
        "CacheSeed sim seed=22: {v2}"
    );

    let run_tlc_seed = |seed: &str| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
        cmd.args(["tlc", "-workers", "1", "-seed", seed, arg(&s_tla)]);
        cmd.env("WARPSPEC_CACHE_DIR", &seed_cache);
        cmd.env("WARPSPEC_NO_GPU", "1");
        cmd.cpu_backend_env("jit");
        cmd.current_dir(dir.path());
        cmd.output().expect("run warpspec tlc")
    };
    let tlc_s1 = run_tlc_seed("11");
    assert_eq!(
        tlc_s1.status.code(),
        Some(0),
        "tlc -seed 11: {}",
        String::from_utf8_lossy(&tlc_s1.stdout)
    );
    let tlc_s2 = run_tlc_seed("22");
    assert_eq!(
        tlc_s2.status.code(),
        Some(12),
        "tlc -seed 22 must not reuse seed=11 cache: {}",
        String::from_utf8_lossy(&tlc_s2.stdout)
    );

    // Passing-to-passing warm-cache isolation: CONSTRAINT depends on worker count, so both runs
    // pass (exercising the warm startup manifest) with different exact state counts.
    let warm_cache = dir.path().join("cache-warm-constraint");
    let (wp_tla, wp_cfg) = write_spec(
        dir.path(),
        "CacheWarmConstraint",
        "---- MODULE CacheWarmConstraint ----\nEXTENDS TLC, Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nKeep == x < TLCGet(\"config\").worker\n====\n",
        "INIT Init\nNEXT Next\nCONSTRAINT Keep\n",
    );
    let (c1, v1) = run_check(
        &wp_tla,
        &wp_cfg,
        "jit",
        &["--threads", "1"],
        Some(&warm_cache),
    );
    assert_bfs_passed("CacheWarmConstraint t=1", c1, &v1, (1, 2, 1));
    let (c2, v2) = run_check(
        &wp_tla,
        &wp_cfg,
        "jit",
        &["--threads", "2"],
        Some(&warm_cache),
    );
    assert_bfs_passed("CacheWarmConstraint t=2", c2, &v2, (2, 3, 2));
    let (c3, v3) = run_check(
        &wp_tla,
        &wp_cfg,
        "jit",
        &["--threads", "1"],
        Some(&warm_cache),
    );
    assert_bfs_passed("CacheWarmConstraint t=1 warm", c3, &v3, (1, 2, 1));
}
