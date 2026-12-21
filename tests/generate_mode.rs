//! Integration tests for TLC `-generate` / `warpspec check --generate` probabilistic
//! single-successor behavior generation, verifying exit codes, state counts, `-tool` framing,
//! `file=PREFIX`, `-depth -1`, `-aril`, invariants, action properties, temporal liveness,
//! postconditions, soundness guards, and side-by-side TLC agreement.

#[path = "support/harness.rs"]
mod harness;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use harness::{AUTO_COLD, cache_dir, cpu_backend, json, repo};

const BACKENDS: &[&str] = &[AUTO_COLD, "jit", "rustc"];

fn bin() -> &'static str {
    env!("CARGO_BIN_EXE_warpspec")
}

fn run_raw(cwd: &Path, args: &[&str], env: &[(&str, &str)]) -> Output {
    let mut cmd = Command::new(bin());
    cmd.args(args)
        .current_dir(cwd)
        .env("WARPSPEC_CACHE_DIR", cache_dir())
        .env("WARPSPEC_CACHE_MAX", "2G")
        .env_remove("WARPSPEC_CODE_CACHE_MAX")
        .env_remove("WARPSPEC_TIER0_RACE");
    for &(k, v) in env {
        cmd.env(k, v);
    }
    cmd.output().expect("run warpspec")
}

fn tlc_on(backend: &str, cwd: &Path, args: &[&str]) -> Output {
    let mut full = vec!["tlc"];
    full.extend_from_slice(args);
    let mut env = vec![("WARPSPEC_CPU_BACKEND", cpu_backend(backend))];
    if backend != AUTO_COLD {
        env.push(("WARPSPEC_TIER0", "off"));
    }
    run_raw(cwd, &full, &env)
}

fn check_on(backend: &str, cwd: &Path, args: &[&str]) -> Output {
    let mut full = vec!["check", "--cpu", "--cpu-backend", cpu_backend(backend)];
    if backend == AUTO_COLD {
        full.push("--no-cache");
    }
    full.extend_from_slice(args);
    let mut env = Vec::new();
    if backend != AUTO_COLD {
        env.push(("WARPSPEC_TIER0", "off"));
    }
    run_raw(cwd, &full, &env)
}

fn stdout(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn stderr(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

fn write_file(dir: &Path, name: &str, text: &str) -> PathBuf {
    let p = dir.join(name);
    std::fs::write(&p, text).expect("write fixture file");
    p
}

fn assert_strict_tool_frames(text: &str) {
    let mut inside = false;
    let mut frames = 0usize;
    for line in text.lines() {
        if line.starts_with("@!@!@STARTMSG ") && line.ends_with(" @!@!@") {
            assert!(!inside, "nested STARTMSG: {line}\n{text}");
            inside = true;
            frames += 1;
        } else if line.starts_with("@!@!@ENDMSG ") && line.ends_with(" @!@!@") {
            assert!(inside, "unmatched ENDMSG: {line}\n{text}");
            inside = false;
        } else {
            assert!(
                inside,
                "text written outside -tool frames: {line:?}\n{text}"
            );
        }
    }
    assert!(!inside, "unclosed -tool frame:\n{text}");
    assert!(frames > 0, "no -tool frames found:\n{text}");
}

fn tla2tools_jar() -> Option<PathBuf> {
    if let Some(p) = std::env::var_os("TLA2TOOLS_JAR") {
        let path = PathBuf::from(p);
        if path.is_file() {
            return Some(path);
        }
    }
    let candidates = [
        repo().join("tools/tla2tools.jar"),
        PathBuf::from("/home/praveen/code/warpspec/tools/tla2tools.jar"),
    ];
    candidates.into_iter().find(|p| p.is_file())
}

fn run_real_tlc(cwd: &Path, args: &[&str]) -> Option<Output> {
    let jar = tla2tools_jar()?;
    let mut cmd = Command::new("java");
    cmd.arg("-cp")
        .arg(jar)
        .arg("tlc2.TLC")
        .args(args)
        .current_dir(cwd);
    cmd.output().ok()
}

#[test]
fn generate_counts_one_successor_per_step_vs_simulate_and_matches_tlc() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_file(
        dir.path(),
        "GenCount.tla",
        "---- MODULE GenCount ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x \\in {0, 1}\nNext == x' \\in {x, (x + 1) % 3}\nInv == x < 3\nPost == TLCGet(\"stats\").traces = 2\n====\n",
    );
    write_file(
        dir.path(),
        "GenCount.cfg",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION Post\n",
    );

    // 2 initial states + 2 behaviors * 5 steps * 1 successor/step = 12 states generated
    // (-simulate generates 2 + 2 * 5 * 2 = 22 states)
    for backend in BACKENDS {
        let out = tlc_on(
            backend,
            dir.path(),
            &[
                "-workers",
                "1",
                "-generate",
                "num=2",
                "-depth",
                "5",
                "-tool",
                "GenCount",
            ],
        );
        let text = stdout(&out);
        assert_eq!(
            out.status.code(),
            Some(0),
            "{backend}: {text}\n{}",
            stderr(&out)
        );
        assert_strict_tool_frames(&text);
        assert!(
            text.contains("@!@!@STARTMSG 2188:0 @!@!@")
                && text.contains("@!@!@STARTMSG 2209:0 @!@!@")
                && text.contains("@!@!@STARTMSG 2210:0 @!@!@")
                && text.contains("The number of states generated: 12\n"),
            "{backend}: {text}"
        );

        let sim_out = tlc_on(
            backend,
            dir.path(),
            &[
                "-workers",
                "1",
                "-simulate",
                "num=2",
                "-depth",
                "5",
                "-tool",
                "GenCount",
            ],
        );
        let sim_text = stdout(&sim_out);
        assert_eq!(sim_out.status.code(), Some(0), "{backend}: {sim_text}");
        assert!(
            sim_text.contains("The number of states generated: 22\n"),
            "{backend}: {sim_text}"
        );
    }

    for backend in ["jit", "rustc"] {
        let gen_out = check_on(
            backend,
            dir.path(),
            &[
                "GenCount.tla",
                "GenCount.cfg",
                "--generate",
                "--num-traces",
                "2",
                "--depth",
                "5",
                "--seed",
                "42",
                "--json",
            ],
        );
        assert_eq!(
            gen_out.status.code(),
            Some(0),
            "{backend}: {}\n{}",
            stdout(&gen_out),
            stderr(&gen_out)
        );
        let v = json(&gen_out);
        assert_eq!(v["simulation"]["states_generated"], 12, "{backend}: {v}");
        assert_eq!(v["simulation"]["traces_completed"], 2, "{backend}: {v}");
        assert_eq!(v["simulation"]["max_depth_reached"], 5, "{backend}: {v}");

        let sim_out = check_on(
            backend,
            dir.path(),
            &[
                "GenCount.tla",
                "GenCount.cfg",
                "--simulate",
                "--num-traces",
                "2",
                "--depth",
                "5",
                "--seed",
                "42",
                "--json",
            ],
        );
        assert_eq!(sim_out.status.code(), Some(0), "{backend}");
        let sv = json(&sim_out);
        assert_eq!(sv["simulation"]["states_generated"], 22, "{backend}: {sv}");
    }

    if let Some(tlc_out) = run_real_tlc(
        dir.path(),
        &[
            "-workers",
            "1",
            "-generate",
            "num=2",
            "-depth",
            "5",
            "-seed",
            "42",
            "-tool",
            "GenCount",
        ],
    ) {
        let text = stdout(&tlc_out);
        assert_eq!(tlc_out.status.code(), Some(0), "TLC: {text}");
        assert!(
            text.contains("The number of states generated: 12\n"),
            "TLC: {text}"
        );
    }
}

#[test]
fn generate_checks_only_chosen_successor_for_invariants_action_props_and_errors() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_file(
        dir.path(),
        "PickInv.tla",
        "---- MODULE PickInv ----\nVARIABLE x\nInit == x = 0\nA == x' = 0\nB == x' = 1\nNext == A \\/ B\nInv == x = 0\n====\n",
    );
    write_file(
        dir.path(),
        "PickInv.cfg",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    write_file(
        dir.path(),
        "PickAct.tla",
        "---- MODULE PickAct ----\nVARIABLE x\nInit == x = 0\nA == x' = 0\nB == x' = 1\nNext == A \\/ B\nProp == [][x' = 0]_x\n====\n",
    );
    write_file(
        dir.path(),
        "PickAct.cfg",
        "INIT Init\nNEXT Next\nPROPERTY Prop\n",
    );
    write_file(
        dir.path(),
        "PickErr.tla",
        "---- MODULE PickErr ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nA == x' = 0\nB == x' = 1 \\div x\nNext == A \\/ B\n====\n",
    );
    write_file(dir.path(), "PickErr.cfg", "INIT Init\nNEXT Next\n");

    for backend in ["interp", AUTO_COLD, "jit", "rustc"] {
        // Under --simulate, PickInv ALWAYS fails (exit 12) because all successors are checked
        let sim_out = check_on(
            backend,
            dir.path(),
            &[
                "PickInv.tla",
                "PickInv.cfg",
                "--simulate",
                "--num-traces",
                "1",
                "--depth",
                "1",
                "--seed",
                "1",
                "--json",
            ],
        );
        assert_eq!(sim_out.status.code(), Some(12), "{backend}");

        // Under --generate, some seeds pick A (exit 0, 2 states) and some pick B (exit 12, 2 states)
        let (mut saw_pass, mut saw_fail) = (false, false);
        for seed in 1..=20 {
            let s = seed.to_string();
            let out = check_on(
                backend,
                dir.path(),
                &[
                    "PickInv.tla",
                    "PickInv.cfg",
                    "--generate",
                    "--num-traces",
                    "1",
                    "--depth",
                    "1",
                    "--seed",
                    &s,
                    "--json",
                ],
            );
            let v = json(&out);
            match out.status.code() {
                Some(0) => {
                    assert_eq!(v["simulation"]["states_generated"], 2, "{backend}: {v}");
                    saw_pass = true;
                }
                Some(12) => {
                    assert_eq!(v["simulation"]["states_generated"], 2, "{backend}: {v}");
                    saw_fail = true;
                }
                other => panic!("{backend} seed={seed}: unexpected exit {other:?}: {v}"),
            }
            if saw_pass && saw_fail {
                break;
            }
        }
        assert!(
            saw_pass && saw_fail,
            "{backend}: pass={saw_pass}, fail={saw_fail}"
        );

        // Action property [][x' = 0]_x: some seeds pick A (exit 0), some pick B (exit 13)
        if matches!(backend, "jit" | "rustc") {
            let out = check_on(
                backend,
                dir.path(),
                &[
                    "PickAct.tla",
                    "--generate",
                    "--num-traces",
                    "1",
                    "--depth",
                    "1",
                    "--seed",
                    "1",
                    "--json",
                ],
            );
            let report = json(&out);
            assert_eq!(out.status.code(), Some(1), "{backend}: {report}");
            assert_eq!(report["error"]["reason"], "unsupported");
            for key in ["simulation", "trace", "violation", "stats"] {
                assert_eq!(report.get(key), Some(&serde_json::Value::Null), "{report}");
            }
        } else {
            let (mut act_pass, mut act_fail) = (false, false);
            for seed in 1..=20 {
                let s = seed.to_string();
                let out = check_on(
                    backend,
                    dir.path(),
                    &[
                        "PickAct.tla",
                        "PickAct.cfg",
                        "--generate",
                        "--num-traces",
                        "1",
                        "--depth",
                        "1",
                        "--seed",
                        &s,
                        "--json",
                    ],
                );
                let v = json(&out);
                match out.status.code() {
                    Some(0) => {
                        assert_eq!(v["simulation"]["states_generated"], 2, "{backend}: {v}");
                        act_pass = true;
                    }
                    Some(13) => {
                        assert_eq!(v["simulation"]["states_generated"], 2, "{backend}: {v}");
                        act_fail = true;
                    }
                    other => {
                        panic!("{backend} PickAct seed={seed}: unexpected exit {other:?}: {v}")
                    }
                }
                if act_pass && act_fail {
                    break;
                }
            }
            assert!(
                act_pass && act_fail,
                "{backend}: act_pass={act_pass}, act_fail={act_fail}"
            );
        }

        // Error branch 1 \div 0: some seeds pick A (exit 0, 2 states), some pick B (exit 255, 1 state)
        let (mut err_pass, mut err_fail) = (false, false);
        for seed in 1..=20 {
            let s = seed.to_string();
            let out = check_on(
                backend,
                dir.path(),
                &[
                    "PickErr.tla",
                    "PickErr.cfg",
                    "--generate",
                    "--num-traces",
                    "1",
                    "--depth",
                    "1",
                    "--seed",
                    &s,
                    "--tlc-ints",
                    "--json",
                ],
            );
            let v = json(&out);
            match out.status.code() {
                Some(0) => {
                    assert_eq!(v["simulation"]["states_generated"], 2, "{backend}: {v}");
                    err_pass = true;
                }
                Some(255) => {
                    assert_eq!(v["simulation"]["states_generated"], 1, "{backend}: {v}");
                    err_fail = true;
                }
                other => panic!("{backend} PickErr seed={seed}: unexpected exit {other:?}: {v}"),
            }
            if err_pass && err_fail {
                break;
            }
        }
        assert!(
            err_pass && err_fail,
            "{backend}: err_pass={err_pass}, err_fail={err_fail}"
        );
    }
}

#[test]
fn generate_pruned_constraint_retries_and_all_pruned_deadlocks() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_file(
        dir.path(),
        "PruneRetry.tla",
        "---- MODULE PruneRetry ----\nVARIABLE x\nInit == x = 0\nNext == x' \\in {0, 1}\nC == x = 0\n====\n",
    );
    write_file(
        dir.path(),
        "PruneRetry.cfg",
        "INIT Init\nNEXT Next\nCONSTRAINT C\n",
    );
    write_file(
        dir.path(),
        "AllPruned.tla",
        "---- MODULE AllPruned ----\nVARIABLE x\nInit == x = 0\nNext == x' \\in {1, 2}\nC == x = 0\n====\n",
    );
    write_file(
        dir.path(),
        "AllPruned.cfg",
        "INIT Init\nNEXT Next\nCONSTRAINT C\n",
    );

    for backend in ["jit", "rustc"] {
        // One successor kept, one pruned: retries pruned successor, reaches full depth without deadlock
        let retry = check_on(
            backend,
            dir.path(),
            &[
                "PruneRetry.tla",
                "PruneRetry.cfg",
                "--generate",
                "--num-traces",
                "5",
                "--depth",
                "5",
                "--seed",
                "7",
                "--json",
            ],
        );
        assert_eq!(
            retry.status.code(),
            Some(0),
            "{backend}: {}",
            stdout(&retry)
        );
        let rv = json(&retry);
        assert_eq!(rv["simulation"]["traces_completed"], 5, "{backend}: {rv}");
        assert_eq!(rv["simulation"]["max_depth_reached"], 5, "{backend}: {rv}");
        let generated = rv["simulation"]["states_generated"]
            .as_u64()
            .expect("generated");
        assert!(
            (26..=51).contains(&generated),
            "{backend}: expected 26..=51, got {generated}"
        );

        // All successors pruned: deadlock (exit 11) with deadlock checking on, exit 0 with --no-deadlock
        let dead = check_on(
            backend,
            dir.path(),
            &[
                "AllPruned.tla",
                "AllPruned.cfg",
                "--generate",
                "--num-traces",
                "2",
                "--depth",
                "3",
                "--seed",
                "1",
                "--json",
            ],
        );
        assert_eq!(dead.status.code(), Some(11), "{backend}: {}", stdout(&dead));

        let no_dead = check_on(
            backend,
            dir.path(),
            &[
                "AllPruned.tla",
                "AllPruned.cfg",
                "--generate",
                "--no-deadlock",
                "--num-traces",
                "2",
                "--depth",
                "3",
                "--seed",
                "1",
                "--json",
            ],
        );
        assert_eq!(
            no_dead.status.code(),
            Some(0),
            "{backend}: {}",
            stdout(&no_dead)
        );
        let ndv = json(&no_dead);
        assert_eq!(ndv["simulation"]["traces_completed"], 2, "{backend}: {ndv}");
    }

    if let Some(tlc_dead) = run_real_tlc(
        dir.path(),
        &[
            "-workers",
            "1",
            "-generate",
            "num=1",
            "-depth",
            "3",
            "-seed",
            "1",
            "AllPruned",
        ],
    ) {
        assert_eq!(
            tlc_dead.status.code(),
            Some(11),
            "TLC: {}",
            stdout(&tlc_dead)
        );
    }
    if let Some(tlc_ok) = run_real_tlc(
        dir.path(),
        &[
            "-workers",
            "1",
            "-deadlock",
            "-generate",
            "num=2",
            "-depth",
            "3",
            "-seed",
            "1",
            "AllPruned",
        ],
    ) {
        assert_eq!(tlc_ok.status.code(), Some(0), "TLC: {}", stdout(&tlc_ok));
    }
}

#[test]
fn generate_file_prefix_depth_minus_one_aril_replay_and_seed_refusal() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_file(
        dir.path(),
        "TwoVar.tla",
        "---- MODULE TwoVar ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == x = 0 /\\ y = 1\nNext == (x < 3 /\\ x' = x + 1 /\\ y' = y + 1) \\/ (x = 3 /\\ x' = 0 /\\ y' = 1)\n====\n",
    );
    write_file(dir.path(), "TwoVar.cfg", "INIT Init\nNEXT Next\n");

    write_file(
        dir.path(),
        "DeepFail.tla",
        "---- MODULE DeepFail ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nInv == x < 120\n====\n",
    );
    write_file(
        dir.path(),
        "DeepFail.cfg",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );

    write_file(
        dir.path(),
        "Branch.tla",
        "---- MODULE Branch ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' \\in {x, (x + 1) % 7, (x + 2) % 7}\nInv == x # 5\n====\n",
    );
    write_file(
        dir.path(),
        "Branch.cfg",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );

    for backend in ["jit", "rustc"] {
        // -generate num=3,file=PREFIX,stats=off writes 3 valid TLA+ modules
        let out_dir = tempfile::tempdir().expect("out_dir");
        let prefix = out_dir.path().join("gen");
        let opt = format!("num=3,file={},stats=off", prefix.display());
        let out = tlc_on(
            backend,
            dir.path(),
            &[
                "-workers",
                "1",
                "-generate",
                &opt,
                "-depth",
                "4",
                "-seed",
                "42",
                "TwoVar",
            ],
        );
        assert_eq!(
            out.status.code(),
            Some(0),
            "{backend}: {}\n{}",
            stdout(&out),
            stderr(&out)
        );
        for idx in 0..3 {
            let p = out_dir.path().join(format!("gen_0_{idx}"));
            let body = std::fs::read_to_string(&p)
                .unwrap_or_else(|e| panic!("{backend}: missing {}: {e}", p.display()));
            assert!(
                body.contains(&format!("MODULE gen_0_{idx}"))
                    && body.contains("STATE_1 ==")
                    && body.contains("STATE_5 ==")
                    && body.contains("x = 0"),
                "{backend}: {body}"
            );
        }

        // -generate -depth -1 on deterministic DeepFail: exit 12, code 2120/2216, 121 states
        let deep = tlc_on(
            backend,
            dir.path(),
            &[
                "-workers",
                "1",
                "-generate",
                "num=1",
                "-depth",
                "-1",
                "-seed",
                "1",
                "-tool",
                "DeepFail",
            ],
        );
        let deep_text = stdout(&deep);
        assert_eq!(deep.status.code(), Some(12), "{backend}: {deep_text}");
        assert_strict_tool_frames(&deep_text);
        assert!(
            deep_text.contains("@!@!@STARTMSG 2120:0 @!@!@")
                && deep_text.contains("@!@!@STARTMSG 2216:4 @!@!@")
                && deep_text.contains("The number of states generated: 121\n"),
            "{backend}: {deep_text}"
        );

        // -generate -seed N on non-deterministic spec refuses rather than forging TLC's draws
        let refused = tlc_on(
            backend,
            dir.path(),
            &[
                "-workers",
                "1",
                "-generate",
                "num=1",
                "-depth",
                "2",
                "-seed",
                "5",
                "Branch",
            ],
        );
        assert_eq!(
            refused.status.code(),
            Some(1),
            "{backend}: {}",
            stdout(&refused)
        );
        assert!(
            stdout(&refused).contains("does not reproduce the draws of TLC's simulator"),
            "{backend}: {}",
            stdout(&refused)
        );

        // --generate --seed + --aril + --replay reproducibility
        let run1 = check_on(
            backend,
            dir.path(),
            &[
                "Branch.tla",
                "Branch.cfg",
                "--generate",
                "--num-traces",
                "100",
                "--depth",
                "15",
                "--seed",
                "7",
                "--aril",
                "0",
                "--json",
            ],
        );
        assert_eq!(run1.status.code(), Some(12), "{backend}");
        let v1 = json(&run1);
        let failing = v1["simulation"]["failing_trace"]
            .as_u64()
            .expect("failing trace");
        let replay = check_on(
            backend,
            dir.path(),
            &[
                "Branch.tla",
                "Branch.cfg",
                "--generate",
                "--num-traces",
                "100",
                "--depth",
                "15",
                "--seed",
                "7",
                "--aril",
                "0",
                "--replay",
                &failing.to_string(),
                "--json",
            ],
        );
        assert_eq!(replay.status.code(), Some(12), "{backend}");
        let vr = json(&replay);
        assert_eq!(vr["trace"], v1["trace"], "{backend}: replay trace mismatch");
    }

    if let Some(tlc_deep) = run_real_tlc(
        dir.path(),
        &[
            "-workers",
            "1",
            "-generate",
            "num=1",
            "-depth",
            "-1",
            "-seed",
            "1",
            "-tool",
            "DeepFail",
        ],
    ) {
        let text = stdout(&tlc_deep);
        assert_eq!(tlc_deep.status.code(), Some(12), "TLC: {text}");
        assert!(
            text.contains("@!@!@STARTMSG 2120:0 @!@!@")
                && text.contains("@!@!@STARTMSG 2216:4 @!@!@")
                && text.contains("The number of states generated: 121\n"),
            "TLC: {text}"
        );
    }
}

#[test]
fn generate_postcondition_liveness_and_soundness_guards() {
    let dir = tempfile::tempdir().expect("tempdir");

    // Temporal liveness property under -generate
    write_file(
        dir.path(),
        "GenLive.tla",
        "---- MODULE GenLive ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nLive == <>(x = 1)\n====\n",
    );
    write_file(
        dir.path(),
        "GenLive.cfg",
        "INIT Init\nNEXT Next\nPROPERTY Live\n",
    );

    // False postcondition under -generate exits 255
    write_file(
        dir.path(),
        "GenPostFail.tla",
        "---- MODULE GenPostFail ----\nEXTENDS TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x\nPost == TLCGet(\"stats\").traces = 99\n====\n",
    );
    write_file(
        dir.path(),
        "GenPostFail.cfg",
        "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
    );

    // generation has its own mode even while evaluating assumptions
    write_file(
        dir.path(),
        "GenConfig.tla",
        "---- MODULE GenConfig ----\nEXTENDS TLC\nVARIABLE x\nASSUME TLCGet(\"config\").mode = \"generate\"\nInit == x = 0\nNext == x' = x\n====\n",
    );
    write_file(dir.path(), "GenConfig.cfg", "INIT Init\nNEXT Next\n");

    // Multi-successor TLCSet side effect: must refuse with exit 1 instead of over-counting
    write_file(
        dir.path(),
        "GenMultiSet.tla",
        "---- MODULE GenMultiSet ----\nEXTENDS Naturals, TLC\nVARIABLE x\nASSUME TLCSet(1, 0)\nInit == x = 0\nNext == x' \\in {0, 1}\nStats == TLCSet(1, TLCGet(1) + 1)\nPost == TLCGet(1) = 4\n====\n",
    );
    write_file(
        dir.path(),
        "GenMultiSet.cfg",
        "INIT Init\nNEXT Next\nCONSTRAINT Stats\nPOSTCONDITION Post\n",
    );

    for backend in ["jit", "rustc"] {
        let live = tlc_on(
            backend,
            dir.path(),
            &[
                "-workers",
                "1",
                "-generate",
                "num=2",
                "-depth",
                "3",
                "GenLive",
            ],
        );
        let live_text = stdout(&live);
        assert_eq!(live.status.code(), Some(13), "{backend}: {live_text}");
        assert!(
            live_text.contains("The number of states generated: 4\n"),
            "{backend}: {live_text}"
        );

        let post_fail = tlc_on(
            backend,
            dir.path(),
            &[
                "-workers",
                "1",
                "-generate",
                "num=2",
                "-depth",
                "3",
                "GenPostFail",
            ],
        );
        assert_eq!(
            post_fail.status.code(),
            Some(10),
            "{backend}: {}",
            stdout(&post_fail)
        );

        let cfg_guard = tlc_on(
            backend,
            dir.path(),
            &[
                "-workers",
                "1",
                "-generate",
                "num=1",
                "-depth",
                "2",
                "GenConfig",
            ],
        );
        assert_eq!(
            cfg_guard.status.code(),
            Some(0),
            "{backend}: {}",
            stdout(&cfg_guard)
        );
        assert!(
            stdout(&cfg_guard).contains("The number of states generated: 3"),
            "{backend}: {}",
            stdout(&cfg_guard)
        );

        let fx_guard = tlc_on(
            backend,
            dir.path(),
            &[
                "-workers",
                "1",
                "-generate",
                "num=1",
                "-depth",
                "3",
                "GenMultiSet",
            ],
        );
        assert_eq!(
            fx_guard.status.code(),
            Some(1),
            "{backend}: {}",
            stdout(&fx_guard)
        );
        assert!(
            stdout(&fx_guard)
                .contains("cannot reproduce TLC's per-successor TLCSet/Print/PrintT side effects"),
            "{backend}: {}",
            stdout(&fx_guard)
        );
    }

    if let Some(tlc_live) = run_real_tlc(
        dir.path(),
        &[
            "-workers",
            "1",
            "-generate",
            "num=2",
            "-depth",
            "3",
            "-seed",
            "1",
            "GenLive",
        ],
    ) {
        assert_eq!(
            tlc_live.status.code(),
            Some(13),
            "TLC: {}",
            stdout(&tlc_live)
        );
        assert!(
            stdout(&tlc_live).contains("The number of states generated: 4\n"),
            "TLC: {}",
            stdout(&tlc_live)
        );
    }

    // DiningPhilosophers without TLCGet("config") / TLCSet: verify 1 + 10 * 20 = 201 states
    // generated under -generate, matching TLC's DiningPhilosophers_stats state count
    let dp_dir = [
        repo().join("corpus/examples/specifications/DiningPhilosophers"),
        PathBuf::from(
            "/home/praveen/code/warpspec/corpus/examples/specifications/DiningPhilosophers",
        ),
    ]
    .into_iter()
    .find(|p| p.join("DiningPhilosophers.tla").is_file());
    if let Some(dp_dir) = dp_dir {
        let generate = [
            "-workers",
            "1",
            "-generate",
            "num=10",
            "-depth",
            "20",
            "-config",
        ];
        let run = |cfg: &str, options: &[&str]| {
            let mut args = options.to_vec();
            args.extend(generate);
            args.extend([cfg, "DiningPhilosophers.tla"]);
            tlc_on("jit", &dp_dir, &args)
        };
        // warpspec cannot report NoLivelock and NoStarvation jointly. TLC checks both
        // on generated behaviors even with exhaustive cycle checking disabled
        for options in [&["-tool"][..], &["-tool", "-lncheck", "off"]] {
            let refused = run("DiningPhilosophers.cfg", options);
            let text = stdout(&refused);
            assert_eq!(
                refused.status.code(),
                Some(1),
                "DiningPhilosophers: {text}\n{}",
                stderr(&refused)
            );
            // distinguish a simulation refusal from failure to load the spec or config
            assert!(
                text.contains("@!@!@ENDMSG 2185 @!@!@\n@!@!@STARTMSG 1000:1 @!@!@"),
                "{text}"
            );
        }
        let safety = write_file(
            dir.path(),
            "Safety.cfg",
            "CONSTANTS N = 5\nSPECIFICATION Spec\nINVARIANT TypeOK NoDeadlock\n",
        );
        let out = run(safety.to_str().unwrap(), &["-lncheck", "off"]);
        let text = stdout(&out);
        assert_eq!(
            out.status.code(),
            Some(0),
            "DiningPhilosophers: {text}\n{}",
            stderr(&out)
        );
        assert!(
            text.contains("The number of states generated: 201\n"),
            "DiningPhilosophers: {text}"
        );

        // Real DiningPhilosophers_stats.tla reads TLCGet("config").mode = "generate" -> exit 1 refusal
        let stats_out = tlc_on(
            "jit",
            &dp_dir,
            &[
                "-workers",
                "1",
                "-generate",
                "num=2",
                "-depth",
                "5",
                "DiningPhilosophers_stats.tla",
            ],
        );
        assert_eq!(
            stats_out.status.code(),
            Some(1),
            "DiningPhilosophers_stats: {}",
            stdout(&stats_out)
        );
    }
}

#[test]
fn generate_regression_effects_pruned_trace_file_and_env_isolation() {
    let dir = tempfile::tempdir().expect("tempdir");

    // Disabled branch writes a register before a single enabled successor reads it
    write_file(
        dir.path(),
        "FalseBranchWrite.tla",
        "---- MODULE FalseBranchWrite ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nA == TLCSet(1, 7) /\\ FALSE\nB == TLCGet(1) = 7 /\\ x' = 1\nNext == A \\/ B\n====\n",
    );
    write_file(dir.path(), "FalseBranchWrite.cfg", "INIT Init\nNEXT Next\n");

    // Single-successor CONSTRAINT with TLCSet alongside an INVARIANT (TLC checks INV before CONSTRAINT)
    write_file(
        dir.path(),
        "SingleConstraintEffect.tla",
        "---- MODULE SingleConstraintEffect ----\nEXTENDS Naturals, TLC\nVARIABLE x\nASSUME TLCSet(1, 0)\nInit == x = 0\nNext == x' = x + 1\nC == TLCSet(1, x)\nInv == x < 5\n====\n",
    );
    write_file(
        dir.path(),
        "SingleConstraintEffect.cfg",
        "INIT Init\nNEXT Next\nCONSTRAINT C\nINVARIANT Inv\n",
    );

    // Two distinct pruned successors failing the same invariant: trace must report the drawn one
    write_file(
        dir.path(),
        "TwoPrunedFail.tla",
        "---- MODULE TwoPrunedFail ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 3\nUp1 == x' = x + 1\nUp2 == x' = x + 2\nNext == Up1 \\/ Up2\nC == x <= 3\nInv == x <= 3\n====\n",
    );
    write_file(
        dir.path(),
        "TwoPrunedFail.cfg",
        "INIT Init\nNEXT Next\nCONSTRAINT C\nINVARIANT Inv\n",
    );

    // Constraint prunes one candidate and keeps two others: -generate file=PREFIX must stay aligned
    write_file(
        dir.path(),
        "PruneAndKeepTwo.tla",
        "---- MODULE PruneAndKeepTwo ----\nEXTENDS Naturals, Sequences\nVARIABLES x, h\nInit == x = 0 /\\ h = <<>>\nNext == \\E v \\in {1, 2, 9} : x' = v /\\ h' = Append(h, v)\nC == x # 9\nStopAt4 == Len(h) < 4 \\/ x = 9\n====\n",
    );
    write_file(
        dir.path(),
        "PruneAndKeepTwo.cfg",
        "INIT Init\nNEXT Next\nCONSTRAINT C\n",
    );
    write_file(
        dir.path(),
        "PruneAndKeepTwoFail.cfg",
        "INIT Init\nNEXT Next\nCONSTRAINT C\nINVARIANT StopAt4\n",
    );

    // Sole deterministic successor printing once with no constraints has unambiguous effect order
    write_file(
        dir.path(),
        "SolePrint.tla",
        "---- MODULE SolePrint ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == PrintT(x) /\\ x' = x + 1\n====\n",
    );
    write_file(dir.path(), "SolePrint.cfg", "INIT Init\nNEXT Next\n");

    // Spec with 2 successors per step for checking inherited env isolation on --simulate
    write_file(
        dir.path(),
        "SimTwo.tla",
        "---- MODULE SimTwo ----\nEXTENDS Naturals\nVARIABLE x\nInit == x \\in {0, 1}\nNext == x' \\in {x, (x + 1) % 3}\n====\n",
    );
    write_file(dir.path(), "SimTwo.cfg", "INIT Init\nNEXT Next\n");

    for backend in ["jit", "rustc"] {
        // 1. Disabled-branch register write with only 1 generated successor is refused
        let fb = tlc_on(
            backend,
            dir.path(),
            &[
                "-workers",
                "1",
                "-generate",
                "num=1",
                "-depth",
                "2",
                "FalseBranchWrite",
            ],
        );
        assert_eq!(fb.status.code(), Some(1), "{backend}: {}", stdout(&fb));
        assert!(
            stdout(&fb)
                .contains("cannot reproduce TLC's per-successor TLCSet/Print/PrintT side effects"),
            "{backend}: {}",
            stdout(&fb)
        );

        // 2. Single-successor CONSTRAINT effect alongside INVARIANT is refused
        let sc = tlc_on(
            backend,
            dir.path(),
            &[
                "-workers",
                "1",
                "-generate",
                "num=1",
                "-depth",
                "2",
                "SingleConstraintEffect",
            ],
        );
        assert_eq!(sc.status.code(), Some(1), "{backend}: {}", stdout(&sc));
        assert!(
            stdout(&sc)
                .contains("cannot reproduce TLC's per-successor TLCSet/Print/PrintT side effects"),
            "{backend}: {}",
            stdout(&sc)
        );

        // 3. Drawn pruned successor (Up1 -> x=4 vs Up2 -> x=5) is reported accurately in trace
        let (mut saw_4, mut saw_5) = (false, false);
        for seed in 1..=25 {
            let s = seed.to_string();
            let out = check_on(
                backend,
                dir.path(),
                &[
                    "TwoPrunedFail.tla",
                    "TwoPrunedFail.cfg",
                    "--generate",
                    "--num-traces",
                    "1",
                    "--depth",
                    "1",
                    "--seed",
                    &s,
                    "--json",
                ],
            );
            assert_eq!(out.status.code(), Some(12), "{backend} seed={seed}");
            let v = json(&out);
            let last_x = v["trace"]
                .as_array()
                .and_then(|a| a.last())
                .and_then(|st| st["vars"]["x"].as_i64())
                .expect("final state x");
            match last_x {
                4 => saw_4 = true,
                5 => saw_5 = true,
                other => panic!("{backend} seed={seed}: unexpected pruned x={other}: {v}"),
            }
            if saw_4 && saw_5 {
                break;
            }
        }
        assert!(
            saw_4 && saw_5,
            "{backend}: expected both pruned successors x=4 and x=5, got saw_4={saw_4}, saw_5={saw_5}"
        );

        // 4. -generate file=PREFIX with pruned + 2 kept candidates matches checked kept sequence
        let out_dir = tempfile::tempdir().expect("out_dir");
        let prefix = out_dir.path().join("pk");
        let opt = format!("num=1,file={}", prefix.display());
        let pk = tlc_on(
            backend,
            dir.path(),
            &[
                "-workers",
                "1",
                "-generate",
                &opt,
                "-depth",
                "4",
                "PruneAndKeepTwo",
            ],
        );
        let pk_stdout = stdout(&pk);
        assert_eq!(
            pk.status.code(),
            Some(0),
            "{backend}: {pk_stdout}\n{}",
            stderr(&pk)
        );
        let seed_str = pk_stdout
            .lines()
            .find_map(|l| {
                l.strip_prefix("Simulation using seed ")
                    .and_then(|rest| rest.split_whitespace().next())
            })
            .unwrap_or_else(|| panic!("{backend}: seed not found in {pk_stdout}"));
        let body =
            std::fs::read_to_string(out_dir.path().join("pk_0_0")).expect("behavior file written");
        let file_xs: Vec<i64> = body
            .lines()
            .filter_map(|l| {
                l.trim()
                    .strip_prefix("/\\ x = ")
                    .and_then(|v| v.trim().parse::<i64>().ok())
            })
            .collect();
        assert_eq!(file_xs.len(), 5, "{backend}: {body}");
        assert!(!file_xs.contains(&9), "{backend}: {body}");

        // Replay the same seed through `--generate` with StopAt4 failing at step 4 and verify
        // the checked trace's `x` sequence matches `pk_0_0` state-for-state
        let checked = check_on(
            backend,
            dir.path(),
            &[
                "PruneAndKeepTwo.tla",
                "PruneAndKeepTwoFail.cfg",
                "--generate",
                "--num-traces",
                "1",
                "--depth",
                "4",
                "--seed",
                seed_str,
                "--json",
            ],
        );
        assert_eq!(
            checked.status.code(),
            Some(12),
            "{backend}: {}",
            stdout(&checked)
        );
        let cv = json(&checked);
        let checked_xs: Vec<i64> = cv["trace"]
            .as_array()
            .expect("trace states")
            .iter()
            .map(|st| st["vars"]["x"].as_i64().expect("x"))
            .collect();
        assert_eq!(
            file_xs, checked_xs,
            "{backend}: file=PREFIX sequence diverged from checked -generate sequence"
        );

        // 4b. Sole deterministic successor printing once with no constraints succeeds
        let sole = tlc_on(
            backend,
            dir.path(),
            &[
                "-workers",
                "1",
                "-generate",
                "num=1",
                "-depth",
                "3",
                "SolePrint",
            ],
        );
        assert_eq!(
            sole.status.code(),
            Some(0),
            "{backend}: {}\n{}",
            stdout(&sole),
            stderr(&sole)
        );
        assert!(
            stdout(&sole).contains("The number of states generated: 4\n"),
            "{backend}: {}",
            stdout(&sole)
        );

        // 5. Inherited WARPSPEC_SIMULATE_GENERATE=1 must NOT override explicit --simulate
        let mut env = vec![
            ("WARPSPEC_SIMULATE_GENERATE", "1"),
            ("WARPSPEC_TIER0", "off"),
        ];
        if backend == "rustc" {
            env.push(("WARPSPEC_CPU_BACKEND", "rustc"));
        }
        let sim = run_raw(
            dir.path(),
            &[
                "check",
                "--cpu",
                "--cpu-backend",
                cpu_backend(backend),
                "SimTwo.tla",
                "SimTwo.cfg",
                "--simulate",
                "--num-traces",
                "2",
                "--depth",
                "5",
                "--seed",
                "42",
                "--json",
            ],
            &env,
        );
        assert_eq!(sim.status.code(), Some(0), "{backend}: {}", stdout(&sim));
        let sv = json(&sim);
        assert_eq!(
            sv["simulation"]["states_generated"], 22,
            "{backend}: inherited WARPSPEC_SIMULATE_GENERATE=1 hijacked --simulate: {sv}"
        );
    }
}

#[test]
fn seeded_walks_replay_the_same_failure_across_cpu_backends() {
    let cache = tempfile::tempdir().unwrap();
    let run = |backend: &str, mode: &str, threads: &str, replay: bool| {
        let mut args = vec![
            "check",
            "tests/specs/Jugs.tla",
            "--cpu",
            "--cpu-backend",
            backend,
            mode,
            "--seed",
            "7",
            "--aril",
            "3",
            "--traces",
            "300",
            "--depth",
            "30",
            "--threads",
            threads,
            "--json",
        ];
        if replay {
            args.extend(["--replay", "256"]);
        }
        let out = run_raw(
            &repo(),
            &args,
            &[("WARPSPEC_CACHE_DIR", cache.path().to_str().unwrap())],
        );
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{args:?}: {v}");
        assert_eq!(
            v["cpu_backend"],
            if backend == "auto" { "jit" } else { backend }
        );
        assert_eq!(v["simulation"]["failing_trace"], 256);
        assert_eq!(
            v["simulation"]["traces_completed"],
            if replay { 0 } else { 256 }
        );
        assert_eq!(v["violation"]["property"], "NotSolved");
        v
    };
    for (mode, generated, len) in [("--simulate", 46225, 25), ("--generate", 7708, 28)] {
        let reference = run("interp", mode, "1", false);
        let expected = &reference["trace"];
        assert_eq!(expected.as_array().unwrap().len(), len);
        assert_eq!(expected[len - 1]["vars"]["big"], 4);
        for (backend, threads) in [
            ("auto", "1"),
            ("auto", "4"),
            ("jit", "4"),
            ("rustc", "1"),
            ("interp", "4"),
        ] {
            let full = run(backend, mode, threads, false);
            if backend == "auto" && mode == "--simulate" {
                assert_eq!(full["cache"]["hit"], threads == "4", "{full}");
            }
            assert_eq!(full["simulation"]["states_generated"], generated);
            assert_eq!(&full["trace"], expected);
            let replay = run(backend, mode, if threads == "4" { "1" } else { "4" }, true);
            assert_eq!(&replay["trace"], expected);
        }
    }
}

#[test]
fn simulation_files_wait_for_postconditions_and_alias_precedes_post() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    write_file(
        d,
        "Walk.tla",
        r#"---- MODULE Walk ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == x = 0
Alias == [y |-> x]
Post == PrintT(<<"POST", TLCGet("config").traces>>)
Unknown == TLCGet("stats").generated = 5
====
"#,
    );
    let run = |suffix: &str, workers: &str| {
        write_file(d, "Walk.cfg", &format!("INIT Init\nNEXT Next\n{suffix}"));
        tlc_on(
            "interp",
            d,
            &[
                "-workers",
                workers,
                "-simulate",
                "num=2,file=path,stats=off",
                "-depth",
                "2",
                "-tool",
                "Walk",
            ],
        )
    };
    let stop = run("POSTCONDITION Unknown\n", "1");
    assert_eq!(stop.status.code(), Some(1), "{}", stdout(&stop));
    assert!(!d.join("path_0_0").exists());
    let failed = run("INVARIANT Inv\nALIAS Alias\nPOSTCONDITION Post\n", "1");
    let log = stdout(&failed);
    assert_eq!(failed.status.code(), Some(12), "{log}");
    let positions = [
        "y = 0",
        "y = 1",
        "The number of states generated: 2",
        "<<\"POST\", 2>>",
    ]
    .map(|s| log.find(s).unwrap_or_else(|| panic!("{log}")));
    assert!(positions.windows(2).all(|p| p[0] < p[1]), "{log}");
    let pass = run("", "2");
    assert_eq!(pass.status.code(), Some(0), "{}", stdout(&pass));
    assert!(stdout(&pass).contains("The number of states generated: 9"));
    for worker in 0..2 {
        for id in 0..2 {
            let body = std::fs::read_to_string(d.join(format!("path_{worker}_{id}"))).unwrap();
            assert!(
                body.contains("STATE_3 ==") && body.contains("x = 2"),
                "{body}"
            );
        }
    }
}
