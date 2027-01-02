//! Integration tests for TLC `-generate` / `warpspec check --generate` probabilistic
//! single-successor behavior generation, verifying exit codes, state counts, `-tool` framing,
//! `file=PREFIX`, `-depth -1`, `-aril`, invariants, action properties, temporal liveness,
//! postconditions, soundness guards, and side-by-side TLC agreement.

#[path = "support/harness.rs"]
mod harness;
#[path = "../src/runner.rs"]
pub mod runner;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use harness::{AUTO_COLD, SelectCpu, cache_dir, json, repo};
use serde_json::Value;

const BACKENDS: &[&str] = &[AUTO_COLD, "jit", "rustc"];

fn bin() -> &'static str {
    env!("CARGO_BIN_EXE_warpspec")
}

fn command(cwd: &Path, args: &[&str], env: &[(&str, &str)]) -> Command {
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
    cmd
}

fn run_raw(cwd: &Path, args: &[&str], env: &[(&str, &str)]) -> Output {
    command(cwd, args, env).output().expect("run warpspec")
}

fn tlc_on(backend: &str, cwd: &Path, args: &[&str]) -> Output {
    let mut full = vec!["tlc"];
    full.extend_from_slice(args);
    let mut env = Vec::new();
    if backend != AUTO_COLD {
        env.push(("WARPSPEC_TIER0", "off"));
    }
    command(cwd, &full, &env)
        .cpu_backend_env(backend)
        .output()
        .expect("run warpspec")
}

fn check_on(backend: &str, cwd: &Path, args: &[&str]) -> Output {
    let mut full = vec!["check", "--cpu"];
    if backend == AUTO_COLD {
        full.push("--no-cache");
    }
    full.extend_from_slice(args);
    let mut env = Vec::new();
    if backend != AUTO_COLD {
        env.push(("WARPSPEC_TIER0", "off"));
    }
    command(cwd, &full, &env)
        .cpu_backend_arg(backend)
        .output()
        .expect("run warpspec")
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

/// Resolves a repository-relative path in this checkout or its shared git worktree root
fn repo_checkout(rel: &str) -> Option<PathBuf> {
    let local = repo().join(rel);
    if local.exists() {
        return Some(local);
    }
    let out = Command::new("git")
        .args(["rev-parse", "--path-format=absolute", "--git-common-dir"])
        .current_dir(repo())
        .output()
        .ok()
        .filter(|o| o.status.success())?;
    let common = PathBuf::from(String::from_utf8(out.stdout).ok()?.trim());
    let candidate = common.parent()?.join(rel);
    candidate.exists().then_some(candidate)
}

fn tla2tools_jar() -> Option<PathBuf> {
    if let Some(p) = std::env::var_os("TLA2TOOLS_JAR") {
        let path = PathBuf::from(p);
        if path.is_file() {
            return Some(path);
        }
    }
    repo_checkout("tools/tla2tools.jar").filter(|p| p.is_file())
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

/// TLC's simulator exits 255 with "There is no state satisfying the initial state predicate."
/// where its exhaustive and depth-first searches pass with zero states
#[test]
fn walks_of_a_spec_without_variables_stop_without_an_answer() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_file(
        dir.path(),
        "M.tla",
        "---- MODULE M ----\nEXTENDS TLC\nASSUME PrintT(\"A\")\nT == TRUE\n====\n",
    );
    for cfg in ["", "INVARIANT T\n", "PROPERTY T\n"] {
        write_file(dir.path(), "M.cfg", cfg);
        for backend in [AUTO_COLD, "jit", "rustc", "interp"] {
            let check = |mode: &[&str]| {
                let mut args = vec!["M.tla", "M.cfg", "--json"];
                args.extend_from_slice(mode);
                let out = check_on(backend, dir.path(), &args);
                let v = json(&out);
                let what = format!("{cfg:?} {backend} {mode:?}: {v}");
                assert_eq!(v["prints"], serde_json::json!(["\"A\""]), "{what}");
                (out.status.code(), v, what)
            };
            for mode in ["--simulate", "--generate"] {
                let (code, v, what) = check(&[mode, "--num-traces", "1"]);
                assert_eq!(code, Some(1), "{what}");
                assert_eq!(v["result"], "stopped", "{what}");
                assert_eq!(v["error"]["reason"], "unsupported", "{what}");
                for part in ["stats", "simulation", "violation", "trace"] {
                    assert!(v[part].is_null(), "{part}: {what}");
                }
            }
            for mode in [&[][..], &["--dfid", "3"]] {
                let (code, v, what) = check(mode);
                assert_eq!(code, Some(0), "{what}");
                assert_eq!(v["result"], "ok", "{what}");
                assert_eq!(v["stats"]["generated"], 0, "{what}");
                assert_eq!(v["stats"]["distinct"], 0, "{what}");
            }
        }
    }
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

    for backend in ["interp", "jit", "rustc"] {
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
        assert_eq!(sv["cpu_backend"], backend);
        assert_eq!(sv["simulation"]["traces_completed"], 2);
        assert_eq!(sv["simulation"]["states_generated"], 22, "{backend}: {sv}");
        assert_eq!(sv["simulation"]["max_depth_reached"], 5);
        assert_eq!(sv["simulation"]["mean_depth"], 5.0);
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

/// A successor whose check raises still leaves TLC a draw over all the others. A compiled walk
/// that cannot list them all must give no answer, and one that can must draw as the
/// interpreter does
#[test]
fn generate_draws_past_a_raising_successor_or_refuses() {
    let dir = tempfile::tempdir().expect("tempdir");
    let from_state = "x' \\in s /\\ UNCHANGED s";
    let literal = "x' \\in {1, 2, 3} /\\ UNCHANGED s";
    let raises = |x: u32| format!("IF x = {x} THEN 1 \\div 0 = 1 ELSE TRUE");
    let raises_next = |x: u32| format!("IF x' = {x} THEN 1 \\div 0 = 1 ELSE TRUE");
    // TLC draws x = 1, x = 3 and the raising successor of each. An error Next raises ends the
    // interpreter's draw of its action, so only one with no successor after it draws alike
    for (name, next, constraint, exits, compiled) in [
        (
            "SetSecondRaises",
            from_state,
            format!("CONSTRAINT C\n|{}", raises(2)),
            &[0, 12, 255][..],
            false,
        ),
        (
            "SetFirstRaises",
            from_state,
            format!("CONSTRAINT C\n|{}", raises(1)),
            &[0, 12, 255],
            false,
        ),
        (
            "SetActionRaises",
            from_state,
            format!("ACTION_CONSTRAINT C\n|{}", raises_next(1)),
            &[0, 12, 255],
            false,
        ),
        (
            "NextRaises",
            "UNCHANGED s /\\ (x' = 1 \\/ x' = 1 \\div x \\/ x' = 3)",
            "|TRUE".into(),
            &[0, 255],
            false,
        ),
        (
            "LiteralRaises",
            literal,
            format!("CONSTRAINT C\n|{}", raises(2)),
            &[0, 12, 255],
            false,
        ),
        (
            "NextRaisesLast",
            "UNCHANGED s /\\ (x' = 1 \\/ x' = 3 \\/ x' = 1 \\div x)",
            "|TRUE".into(),
            &[0, 12, 255],
            true,
        ),
    ] {
        let (cfg, c) = constraint.split_once('|').unwrap();
        write_file(
            dir.path(),
            &format!("{name}.tla"),
            &format!(
                "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLES x, s\n\
                 Init == x = 0 /\\ s = {{1, 2, 3}}\nNext == {next}\nC == {c}\nInv == x # 3\n====\n"
            ),
        );
        write_file(
            dir.path(),
            &format!("{name}.cfg"),
            &format!("INIT Init\nNEXT Next\n{cfg}INVARIANT Inv\nCHECK_DEADLOCK FALSE\n"),
        );
        let walk = |backend: &str, seed: u32| {
            let out = check_on(
                backend,
                dir.path(),
                &[
                    &format!("{name}.tla"),
                    "--generate",
                    "--num-traces",
                    "1",
                    "--depth",
                    "1",
                    "--seed",
                    &seed.to_string(),
                    "--json",
                ],
            );
            (out.status.code().expect("an exit code"), json(&out))
        };
        let mut seen = std::collections::BTreeSet::new();
        for seed in 1..=10 {
            let (code, want) = walk("interp", seed);
            seen.insert(code);
            for backend in [AUTO_COLD, "jit", "rustc"] {
                let (got, v) = walk(backend, seed);
                let at = format!("{name} seed {seed} {backend}: {v}");
                if compiled || backend == AUTO_COLD {
                    assert_eq!(got, code, "{at}");
                    assert_eq!(
                        v["simulation"]["states_generated"], want["simulation"]["states_generated"],
                        "{at}"
                    );
                    assert_eq!(v["trace"], want["trace"], "{at}");
                    continue;
                }
                assert_eq!(got, 1, "{at}");
                assert_eq!(v["result"], "stopped", "{at}");
                assert_eq!(v["error"]["reason"], "unsupported", "{at}");
                for part in ["stats", "simulation", "violation", "trace"] {
                    assert!(v[part].is_null(), "{part}: {at}");
                }
            }
        }
        assert_eq!(seen.into_iter().collect::<Vec<_>>(), exits, "{name}");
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
fn walks_with_a_seed_or_a_property_match_tlc_on_every_backend() {
    let dir = tempfile::tempdir().unwrap();
    let cwd = dir.path();
    write_file(
        cwd,
        "Walk.tla",
        "---- MODULE Walk ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nStart == x = 0\nStep == [][x' = 0]_x\n====\n",
    );
    for property in ["", "PROPERTY Start", "PROPERTY Step"] {
        write_file(
            cwd,
            "Walk.cfg",
            &format!("INIT Init\nNEXT Next\n{property}\n"),
        );
        for backend in ["auto", "jit", "rustc"] {
            let mut args = vec![
                "tlc",
                "--cpu-backend",
                backend,
                "-workers",
                "1",
                "-simulate",
                "num=2",
                "-depth",
                "3",
            ];
            if property.is_empty() {
                args.extend(["-seed", "7"]);
            }
            args.push("Walk");
            let out = run_raw(cwd, &args, &[]);
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(0), "{backend} {property}: {text}");
            assert!(
                text.contains("The number of states generated: 7\n"),
                "{text}"
            );
            if !property.is_empty() {
                let out = check_on(
                    backend,
                    cwd,
                    &[
                        "Walk.tla",
                        "--simulate",
                        "--traces",
                        "2",
                        "--depth",
                        "3",
                        "--json",
                    ],
                );
                let report = json(&out);
                assert_eq!(out.status.code(), Some(0), "{report}");
                if backend != "auto" {
                    assert_eq!(report["cpu_backend"], backend);
                }
                assert_eq!(report["simulation"]["states_generated"], 7);
            }
        }
    }
}

/// TLC picks at random the action it tries first and then among the kept successors of that
/// action. A run given its `-seed` answers where neither choice matters, and stops elsewhere
#[test]
fn a_seeded_walk_answers_where_tlcs_draws_cannot_matter() {
    // the exit codes of `-simulate` and `-generate`, 1 where the seed decides what TLC finds
    let cases = [
        ("Plain", "x = 0", "x' = (x + 1) % 7", "x # 5", "", 12, 12),
        (
            "TwoActions",
            "x = 0",
            "(x < 3 /\\ x' = x + 1) \\/ (x = 3 /\\ x' = 0)",
            "x < 9",
            "",
            0,
            0,
        ),
        (
            "TwoFail",
            "x = 0",
            "(x < 3 /\\ x' = x + 1) \\/ (x = 3 /\\ x' = 7)",
            "x < 7",
            "",
            12,
            12,
        ),
        ("Ends", "x = 0", "x < 3 /\\ x' = x + 1", "x < 9", "", 11, 11),
        (
            "Cut",
            "x = 0",
            "(x < 5 /\\ x' = x + 1) \\/ (x = 9 /\\ x' = 0)",
            "x < 4",
            "CONSTRAINT C",
            11,
            11,
        ),
        (
            "RaisesLast",
            "x = 0",
            "(x < 2 /\\ x' = x + 1) \\/ (x = 2 /\\ x' = 1 \\div 0)",
            "x < 9",
            "",
            255,
            255,
        ),
        (
            "RaisesFirst",
            "x = 0",
            "(x = 2 /\\ x' = 1 \\div 0) \\/ (x < 2 /\\ x' = x + 1)",
            "x < 9",
            "",
            255,
            255,
        ),
        (
            "InitFails",
            "x \\in 0..9",
            "x' \\in 0..9",
            "x # 5",
            "",
            12,
            12,
        ),
        (
            "FailsSecond",
            "x = 0",
            "x' \\in {x + 1, x + 5}",
            "x < 5",
            "",
            12,
            1,
        ),
        (
            "RaisesSecond",
            "x = 0",
            "x' \\in {1, 2} /\\ 1 \\div (2 - x') > 0",
            "x < 9",
            "",
            255,
            1,
        ),
        (
            "AllCut",
            "x = 0",
            "x' \\in {x + 3, x + 10}",
            "x < 90",
            "CONSTRAINT C",
            11,
            1,
        ),
        (
            "OneKept",
            "x = 0",
            "x' \\in {x + 1, x + 50}",
            "x # 2",
            "CONSTRAINT C",
            12,
            1,
        ),
        ("Choice", "x = 0", "x' \\in 0..9", "x < 10", "", 1, 1),
        (
            "RaisesOrSteps",
            "x = 0",
            "(x = 2 /\\ x' = 1 \\div 0) \\/ (x <= 2 /\\ x' = x + 1)",
            "x < 9",
            "",
            1,
            1,
        ),
        ("Starts", "x \\in 0..1", "x' = x", "x < 9", "", 1, 1),
    ];
    let dir = tempfile::tempdir().unwrap();
    for (name, init, next, inv, constraint, simulate, generate) in cases {
        write_file(
            dir.path(),
            &format!("{name}.tla"),
            &format!(
                "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLE x\nInit == {init}\nNext == {next}\nInv == {inv}\nC == x < 3\n====\n"
            ),
        );
        write_file(
            dir.path(),
            &format!("{name}.cfg"),
            &format!("INIT Init\nNEXT Next\nINVARIANT Inv\n{constraint}\n"),
        );
        for (mode, code) in [("-simulate", simulate), ("-generate", generate)] {
            let args = [
                "-workers", "1", mode, "num=1", "-depth", "6", "-seed", "7", name,
            ];
            for backend in ["auto", "jit", "interp"] {
                let out = tlc_on(backend, dir.path(), &args);
                let text = stdout(&out);
                let at = format!("{name} {mode} {backend}: {text}");
                assert_eq!(out.status.code(), Some(code), "{at}");
                let counted = text.contains("The number of states generated:");
                assert_eq!(counted, code != 1, "{at}");
                let why = "does not reproduce the draws of TLC's simulator for -seed";
                assert_eq!(text.contains(why), code == 1, "{at}");
            }
            if code != 1
                && let Some(tlc) = run_real_tlc(dir.path(), &args)
            {
                assert_eq!(tlc.status.code(), Some(code), "TLC: {}", stdout(&tlc));
            }
        }
    }
}

#[test]
fn a_walk_checks_an_action_property_on_every_successor_it_could_take() {
    let dir = tempfile::tempdir().unwrap();
    write_file(
        dir.path(),
        "Pair.tla",
        "---- MODULE Pair ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nA == x = 0 /\\ x' \\in {1, 2}\nB == x = 5 /\\ x' = 6\nNext == A \\/ B\nStep == [][x' # 2]_x\n====\n",
    );
    write_file(
        dir.path(),
        "Pair.cfg",
        "INIT Init\nNEXT Next\nPROPERTY Step\nCHECK_DEADLOCK FALSE\n",
    );
    // TLC checks both successors before it picks one, so every seed gives 13
    for seed in ["1", "2", "3", "4"] {
        for backend in [AUTO_COLD, "jit", "interp"] {
            let args = [
                "Pair.tla",
                "Pair.cfg",
                "--simulate",
                "--traces",
                "1",
                "--seed",
                seed,
                "--json",
            ];
            let out = check_on(backend, dir.path(), &args);
            let report = json(&out);
            assert_eq!(out.status.code(), Some(13), "{backend} {seed}: {report}");
            assert_eq!(
                report["trace"].as_array().map(Vec::len),
                Some(2),
                "{report}"
            );
        }
        if let Some(tlc) = run_real_tlc(
            dir.path(),
            &["-workers", "1", "-simulate", "num=1", "-seed", seed, "Pair"],
        ) {
            assert_eq!(tlc.status.code(), Some(13), "TLC: {}", stdout(&tlc));
        }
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

    for backend in ["interp", AUTO_COLD] {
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
    }

    for backend in ["jit", "rustc"] {
        let refused = tlc_on(
            backend,
            dir.path(),
            &["-generate", "num=3,file=gen", "-depth", "4", "TwoVar"],
        );
        assert_eq!(refused.status.code(), Some(1), "{}", stdout(&refused));
        assert!(stdout(&refused).contains("compiled walks do not emit behavior trace files"));
        assert!(!dir.path().join("gen_0_0").exists());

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

    for backend in ["interp", AUTO_COLD] {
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
    let dp_dir = repo_checkout("corpus/examples/specifications/DiningPhilosophers")
        .filter(|p| p.join("DiningPhilosophers.tla").is_file());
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
            tlc_on(AUTO_COLD, &dp_dir, &args)
        };
        // warpspec cannot report NoLivelock and NoStarvation jointly. TLC checks both
        // on generated behaviors even with exhaustive cycle checking disabled
        let refused = run("DiningPhilosophers.cfg", &["-tool"]);
        let text = stdout(&refused);
        assert_eq!(refused.status.code(), Some(1), "{text}");
        assert!(
            text.contains("@!@!@ENDMSG 2185 @!@!@\n@!@!@STARTMSG 1000:1 @!@!@"),
            "{text}"
        );
        let off = run("DiningPhilosophers.cfg", &["-tool", "-lncheck", "off"]);
        let text = stdout(&off);
        assert_eq!(off.status.code(), Some(1), "{text}");
        assert!(
            text.contains("@!@!@STARTMSG 1102:1 @!@!@")
                && text.contains("the TLC option -lncheck off is not supported")
                && !text.contains("@!@!@STARTMSG 2185:"),
            "{text}"
        );
        let safety = write_file(
            dir.path(),
            "Safety.cfg",
            "CONSTANTS N = 5\nSPECIFICATION Spec\nINVARIANT TypeOK NoDeadlock\n",
        );
        let out = run(safety.to_str().unwrap(), &[]);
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
            AUTO_COLD,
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

    for backend in ["interp", AUTO_COLD, "jit", "rustc"] {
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
            stdout(&fb).contains(if matches!(backend, "jit" | "rustc") {
                "requires the interpreter"
            } else {
                "cannot reproduce TLC's per-successor TLCSet/Print/PrintT side effects"
            }),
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
            stdout(&sc).contains(if matches!(backend, "jit" | "rustc") {
                "requires the interpreter"
            } else {
                "cannot reproduce TLC's per-successor TLCSet/Print/PrintT side effects"
            }),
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
            AUTO_COLD,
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
        if matches!(backend, "jit" | "rustc") {
            assert_eq!(sole.status.code(), Some(1), "{}", stdout(&sole));
            assert!(stdout(&sole).contains("requires the interpreter"));
        } else {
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
        }
        // 5. Inherited WARPSPEC_SIMULATE_GENERATE=1 must NOT override explicit --simulate
        let mut env = vec![
            ("WARPSPEC_SIMULATE_GENERATE", "1"),
            ("WARPSPEC_TIER0", "off"),
        ];
        if backend == "rustc" {
            env.push(("WARPSPEC_CPU_BACKEND", "rustc"));
        }
        let sim = command(
            dir.path(),
            &[
                "check",
                "--cpu",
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
        )
        .cpu_backend_arg(backend)
        .output()
        .expect("run warpspec");
        assert_eq!(sim.status.code(), Some(0), "{backend}: {}", stdout(&sim));
        let sv = json(&sim);
        assert_eq!(
            sv["simulation"]["states_generated"], 22,
            "{backend}: inherited WARPSPEC_SIMULATE_GENERATE=1 hijacked --simulate: {sv}"
        );
    }
}

#[test]
fn completed_depths_and_initial_failures_match_the_interpreter() {
    let dir = tempfile::tempdir().unwrap();
    let cwd = dir.path();
    write_file(
        cwd,
        "Short.tla",
        "---- MODULE Short ----\nEXTENDS Naturals\nVARIABLE x\nInit == x \\in 0..1\nNext == x < 1 /\\ x' = 1\nZero == x = 0\n====\n",
    );
    write_file(cwd, "Short.cfg", "INIT Init NEXT Next");
    write_file(cwd, "Fail.cfg", "INIT Init NEXT Next INVARIANT Zero");
    for backend in ["interp", "jit", "rustc"] {
        let run = |cfg| {
            check_on(
                backend,
                cwd,
                &[
                    "Short.tla",
                    cfg,
                    "--simulate",
                    "--no-deadlock",
                    "--traces",
                    "4",
                    "--depth",
                    "3",
                    "--seed",
                    "7",
                    "--json",
                ],
            )
        };
        // the four starts are 0, 0, 1, 1, so the walk depths are 1, 1, 0, 0
        let pass = run("Short.cfg");
        let report = json(&pass);
        assert_eq!(pass.status.code(), Some(0), "{report}");
        assert_eq!(report["cpu_backend"], backend);
        let stats = &report["simulation"];
        assert_eq!(stats["traces_completed"], 4);
        assert_eq!(stats["states_generated"], 4);
        assert_eq!(stats["max_depth_reached"], 1);
        assert_eq!(stats["mean_depth"], 0.5);
        let failed = run("Fail.cfg");
        let report = json(&failed);
        assert_eq!(failed.status.code(), Some(12), "{report}");
        assert_eq!(report["cpu_backend"], backend);
        assert_eq!(report["violation"]["property"], "Zero");
        assert_eq!(report["trace"][0]["vars"]["x"], 1);
        let stats = &report["simulation"];
        assert_eq!(stats["failing_trace"], 0);
        assert_eq!(stats["traces_completed"], 0);
        assert_eq!(stats["states_generated"], 2);
        assert_eq!(stats["max_depth_reached"], 0);
        assert_eq!(stats["mean_depth"], 0.0);
    }
}

#[test]
fn compiled_walk_rejects_false_evidence_on_the_active_startup() {
    use runner::jit::JitRun;
    use warpspec_abi::wire::claim::{ExitClaim, ExpansionFault, SearchExit, WalkEnd};
    use warpspec_gen::pipeline::{CompileRequest, CompileTarget, EffectGrant, compile};
    use warpspec_interp::{
        RunConfig, SimOptions, StartupOutcome, Stop, Verdict, WalkKind, WalkPlan, startup_walk,
    };

    let dir = tempfile::tempdir().unwrap();
    let spec = write_file(
        dir.path(),
        "Steps.tla",
        "---- MODULE Steps ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nAdvance == x' = (x + 1) % 4\nNext == Advance\nInv == x # 3\n====\n",
    );
    let cfg = write_file(
        dir.path(),
        "Steps.cfg",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    #[derive(Clone, Copy, Debug)]
    enum Change {
        None,
        Count,
        State,
        Emission,
        Verdict,
        Endpoint,
    }
    for change in [
        Change::None,
        Change::Count,
        Change::State,
        Change::Emission,
        Change::Verdict,
        Change::Endpoint,
    ] {
        let plan = WalkPlan {
            kind: WalkKind::Simulate,
            configured_traces: 5,
            aril: 0,
            options: SimOptions {
                traces: 5,
                depth: 4,
                seed: 7,
                startup_seed: 7,
                replay: None,
                refuse_draws: false,
                file: None,
                workers: 1,
                per_worker: None,
            },
        };
        let result = startup_walk(
            &spec,
            &cfg,
            RunConfig::recorded(Default::default(), Default::default()),
            plan,
            move |out| {
                let StartupOutcome::Ready(ready) = out else {
                    panic!("expected walk")
                };
                let snapshot = ready.snapshot().unwrap().clone();
                let input = snapshot
                    .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                        EffectGrant::Denied,
                    )))
                    .unwrap();
                let package = compile(&input, Default::default()).unwrap();
                let bound = ready.bind_input(&input).unwrap();
                let request = ready.walk_request(&bound, &package)?;
                let exit = JitRun::new(&package, &request)
                    .unwrap()
                    .search_with(&Default::default())
                    .unwrap();
                let SearchExit::Simulate(mut walk) = exit.claim().outcome().clone() else {
                    panic!("{:?}", exit.claim())
                };
                let WalkEnd::Failure {
                    path,
                    successors,
                    failure,
                } = &mut walk.end
                else {
                    panic!("{walk:?}")
                };
                match change {
                    Change::None => (),
                    Change::Count => walk.stats.completed_walks = 1,
                    Change::State => path.steps[0].state.clone_from(&path.initial.state),
                    Change::Emission => path.steps[0].occurrence.emission += 1,
                    Change::Verdict => *failure = ExpansionFault::Deadlock,
                    Change::Endpoint => successors
                        .last_mut()
                        .unwrap()
                        .state
                        .clone_from(&path.initial.state),
                }
                let claim = ExitClaim::new(request, SearchExit::Simulate(walk)).unwrap();
                let (generated, distinct) = package.lir().unwrap().meta.init_counts();
                ready.accept_walk(
                    &bound,
                    &package,
                    warpspec_interp::InitCount {
                        generated,
                        distinct,
                    },
                    claim,
                )
            },
        );
        if matches!(change, Change::None) {
            let report = result.unwrap();
            assert_eq!(
                report.report.verdict,
                Verdict::Violated {
                    invariant: "Inv".into()
                }
            );
            let stats = report.simulation.unwrap().stats;
            assert_eq!((stats.failing_trace, stats.states_generated), (Some(0), 4));
            let trace = report.report.trace.unwrap().json;
            for (i, label) in ["Initial predicate", "Advance", "Advance", "Advance"]
                .into_iter()
                .enumerate()
            {
                assert_eq!(trace["trace"][i]["action"], label);
                assert_eq!(trace["trace"][i]["vars"]["x"], i);
            }
        } else {
            assert!(matches!(result, Err(Stop::Fault(_))), "{change:?}");
        }
    }
}

#[test]
fn seeded_walks_replay_the_same_failure_across_cpu_backends() {
    let cache = tempfile::tempdir().unwrap();
    let run = |backend: &str, mode: &str, threads: &str, failing_trace: u64, replay: bool| {
        let trace_arg = failing_trace.to_string();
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
            args.extend(["--replay", &trace_arg]);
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
        assert_eq!(v["simulation"]["failing_trace"], failing_trace);
        assert_eq!(
            v["simulation"]["max_depth_reached"],
            if replay { 0 } else { 30 }
        );
        assert_eq!(
            v["simulation"]["mean_depth"],
            if replay { 0.0 } else { 30.0 }
        );
        assert_eq!(
            v["simulation"]["traces_completed"],
            if replay { 0 } else { failing_trace }
        );
        assert_eq!(v["violation"]["property"], "NotSolved");
        v
    };
    for (mode, failing_trace, generated, len) in
        [("--simulate", 21, 647, 17), ("--generate", 256, 7708, 28)]
    {
        let reference = run("interp", mode, "1", failing_trace, false);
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
            let full = run(backend, mode, threads, failing_trace, false);
            if backend == "auto" && mode == "--simulate" {
                assert_eq!(full["cache"]["hit"], threads == "4", "{full}");
            }
            assert_eq!(full["simulation"]["states_generated"], generated);
            assert_eq!(&full["trace"], expected);
            let replay = run(
                backend,
                mode,
                if threads == "4" { "1" } else { "4" },
                failing_trace,
                true,
            );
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

#[test]
fn unbounded_walk_depth_and_multiworker_traces_match_tlc() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();

    // TLC's Simulator reports unbounded depth (-1 or 2147483647) as -1 in TLCGet("config").depth
    write_file(
        d,
        "DepthCfg.tla",
        r#"---- MODULE DepthCfg ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = x + 1
Inv == TLCGet("config").depth > 0
====
"#,
    );
    write_file(d, "DepthCfg.cfg", "INIT Init\nNEXT Next\nINVARIANT Inv\n");

    for backend in [AUTO_COLD, "interp"] {
        for args in [
            &[
                "-workers",
                "1",
                "-deadlock",
                "-simulate",
                "num=1",
                "-depth",
                "-1",
                "DepthCfg",
            ][..],
            &[
                "-workers",
                "1",
                "-deadlock",
                "-generate",
                "num=1",
                "-depth",
                "-1",
                "DepthCfg",
            ][..],
            &[
                "-workers",
                "1",
                "-deadlock",
                "-simulate",
                "num=1",
                "-depth",
                "2147483647",
                "DepthCfg",
            ][..],
        ] {
            let out = tlc_on(backend, d, args);
            assert_eq!(
                out.status.code(),
                Some(12),
                "{backend} {args:?}: {}\n{}",
                stdout(&out),
                stderr(&out)
            );
        }

        let finite = tlc_on(
            backend,
            d,
            &[
                "-workers",
                "1",
                "-deadlock",
                "-simulate",
                "num=1",
                "-depth",
                "2147483646",
                "DepthCfg",
            ],
        );
        assert_eq!(
            finite.status.code(),
            Some(0),
            "{backend} finite depth: {}\n{}",
            stdout(&finite),
            stderr(&finite)
        );

        let check = check_on(
            backend,
            d,
            &[
                "--simulate",
                "--traces",
                "1",
                "--depth",
                "-1",
                "--no-deadlock",
                "DepthCfg.tla",
            ],
        );
        assert_eq!(
            check.status.code(),
            Some(12),
            "check {backend}: {}\n{}",
            stdout(&check),
            stderr(&check)
        );
    }

    if let Some(tlc_unbounded) = run_real_tlc(
        d,
        &[
            "-workers",
            "1",
            "-deadlock",
            "-simulate",
            "num=1",
            "-depth",
            "-1",
            "DepthCfg",
        ],
    ) {
        assert_eq!(
            tlc_unbounded.status.code(),
            Some(12),
            "{}",
            stdout(&tlc_unbounded)
        );
    }
    if let Some(tlc_max_int) = run_real_tlc(
        d,
        &[
            "-workers",
            "1",
            "-deadlock",
            "-simulate",
            "num=1",
            "-depth",
            "2147483647",
            "DepthCfg",
        ],
    ) {
        assert_eq!(
            tlc_max_int.status.code(),
            Some(12),
            "{}",
            stdout(&tlc_max_int)
        );
    }
    if let Some(tlc_finite) = run_real_tlc(
        d,
        &[
            "-workers",
            "1",
            "-deadlock",
            "-simulate",
            "num=1",
            "-depth",
            "2147483646",
            "DepthCfg",
        ],
    ) {
        assert_eq!(tlc_finite.status.code(), Some(0), "{}", stdout(&tlc_finite));
    }

    // Omitting num= with multiple workers must stay unbounded and match TLC's wrapped 32-bit
    // TLCGet("config").traces value (Long.MAX_VALUE * workers narrowed to int)
    write_file(
        d,
        "MultiWorkerUnbounded.tla",
        r#"---- MODULE MultiWorkerUnbounded ----
EXTENDS Naturals, TLC
VARIABLE x
ASSUME PrintT(<<"cfg", TLCGet("config").traces>>)
Init == x = 0
Next == x' = x + 1
Inv == x < 2
====
"#,
    );
    write_file(
        d,
        "MultiWorkerUnbounded.cfg",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );

    for backend in [AUTO_COLD, "interp"] {
        for args in [
            &[
                "-workers",
                "3",
                "-simulate",
                "-depth",
                "5",
                "MultiWorkerUnbounded",
            ][..],
            &[
                "-workers",
                "3",
                "-simulate",
                "num=9223372036854775807",
                "-depth",
                "5",
                "MultiWorkerUnbounded",
            ][..],
        ] {
            let out = tlc_on(backend, d, args);
            let text = stdout(&out);
            assert_eq!(
                out.status.code(),
                Some(12),
                "{backend} {args:?}: {text}\n{}",
                stderr(&out)
            );
            assert!(
                text.contains("<<\"cfg\", -3>>"),
                "{backend} {args:?}: {text}"
            );
        }

        let auto_workers = tlc_on(
            backend,
            d,
            &[
                "-workers",
                "auto",
                "-simulate",
                "-depth",
                "5",
                "MultiWorkerUnbounded",
            ],
        );
        assert_eq!(
            auto_workers.status.code(),
            Some(12),
            "{backend} -workers auto: {}\n{}",
            stdout(&auto_workers),
            stderr(&auto_workers)
        );
    }

    if let Some(tlc_w3) = run_real_tlc(
        d,
        &[
            "-workers",
            "3",
            "-simulate",
            "-depth",
            "5",
            "MultiWorkerUnbounded",
        ],
    ) {
        let text = stdout(&tlc_w3);
        assert_eq!(tlc_w3.status.code(), Some(12), "{text}");
        assert!(text.contains("<<\"cfg\", -3>>"), "{text}");
    }
}

#[test]
fn simulation_checks_initial_properties_instead_of_copying_tlc_bug() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let specs_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/specs/tlc");
    std::fs::copy(specs_dir.join("Counter.tla"), d.join("Counter.tla")).unwrap();
    std::fs::copy(specs_dir.join("Counter.cfg"), d.join("Counter.cfg")).unwrap();
    std::fs::copy(
        specs_dir.join("CounterInitProperty.cfg"),
        d.join("CounterInitProperty.cfg"),
    )
    .unwrap();
    std::fs::write(
        d.join("ValidInitProp.tla"),
        "---- MODULE ValidInitProp ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x\nStartsAtZero == x = 0\n====\n",
    )
    .unwrap();
    std::fs::write(
        d.join("ValidInitProp.cfg"),
        "INIT Init\nNEXT Next\nPROPERTY StartsAtZero\n",
    )
    .unwrap();

    for backend in ["interp", "auto"] {
        let out = Command::new(bin())
            .current_dir(d)
            .args([
                "check",
                "--cpu",
                "--cpu-backend",
                backend,
                "--simulate",
                "--traces",
                "1",
                "--depth",
                "1",
                "--seed",
                "7",
                "--json",
                "Counter.tla",
                "CounterInitProperty.cfg",
            ])
            .output()
            .unwrap();
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(13), "{backend}: {text}");
        let v: Value = serde_json::from_str(&text).unwrap();
        assert_eq!(v["result"], "violation", "{backend}: {text}");
        assert_eq!(v["violation"]["kind"], "initial", "{backend}: {text}");
        assert_eq!(
            v["violation"]["property"], "StartsAtOne",
            "{backend}: {text}"
        );

        // neighboring Counter.cfg without initial PROPERTY still passes with 2 generated states
        let ok = Command::new(bin())
            .current_dir(d)
            .args([
                "check",
                "--cpu",
                "--cpu-backend",
                backend,
                "--simulate",
                "--traces",
                "1",
                "--depth",
                "1",
                "--seed",
                "7",
                "--json",
                "Counter.tla",
                "Counter.cfg",
            ])
            .output()
            .unwrap();
        let ok_text = stdout(&ok);
        assert_eq!(ok.status.code(), Some(0), "{backend}: {ok_text}");
        let ok_v: Value = serde_json::from_str(&ok_text).unwrap();
        assert_eq!(ok_v["result"], "ok", "{backend}: {ok_text}");
        assert_eq!(
            ok_v["simulation"]["states_generated"], 2,
            "{backend}: {ok_text}"
        );

        // a holding initial property passes instead of being refused
        let valid = Command::new(bin())
            .current_dir(d)
            .args([
                "check",
                "--cpu",
                "--cpu-backend",
                backend,
                "--simulate",
                "--traces",
                "1",
                "--depth",
                "1",
                "--seed",
                "7",
                "--json",
                "ValidInitProp.tla",
            ])
            .output()
            .unwrap();
        let valid_text = stdout(&valid);
        assert_eq!(valid.status.code(), Some(0), "{backend}: {valid_text}");
        let valid_v: Value = serde_json::from_str(&valid_text).unwrap();
        assert_eq!(valid_v["result"], "ok", "{backend}: {valid_text}");
    }
}

#[test]
fn simulation_stops_after_first_enabled_action_matching_tlc_counts() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let specs_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/specs/tlc");
    std::fs::copy(
        specs_dir.join("SimTwoActions.tla"),
        d.join("SimTwoActions.tla"),
    )
    .unwrap();
    std::fs::copy(
        specs_dir.join("SimTwoActions.cfg"),
        d.join("SimTwoActions.cfg"),
    )
    .unwrap();
    std::fs::write(
        d.join("PrunedFirst.tla"),
        "---- MODULE PrunedFirst ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nA == x = 0 /\\ x' = 1\nB == x = 0 /\\ x' = 2\nNext == A \\/ B\nC == x # 1\n====\n",
    )
    .unwrap();
    std::fs::write(
        d.join("PrunedFirst.cfg"),
        "INIT Init\nNEXT Next\nCONSTRAINT C\n",
    )
    .unwrap();

    for backend in ["interp", "auto", "jit", "rustc"] {
        let out = tlc_on(
            backend,
            d,
            &[
                "-workers",
                "1",
                "-simulate",
                "num=1",
                "-depth",
                "1",
                "SimTwoActions",
            ],
        );
        let text = stdout(&out);
        assert_eq!(
            out.status.code(),
            Some(0),
            "{backend}: {text}\n{}",
            stderr(&out)
        );
        assert!(
            text.contains("The number of states generated: 2"),
            "{backend}: {text}"
        );

        let json_out = Command::new(bin())
            .current_dir(d)
            .args([
                "check",
                "--cpu",
                "--cpu-backend",
                backend,
                "--simulate",
                "--traces",
                "1",
                "--depth",
                "1",
                "--seed",
                "7",
                "--json",
                "SimTwoActions.tla",
            ])
            .output()
            .unwrap();
        let json_text = stdout(&json_out);
        assert_eq!(
            json_out.status.code(),
            Some(0),
            "{backend}: {json_text}\n{}",
            stderr(&json_out)
        );
        let v: Value = serde_json::from_str(&json_text).unwrap();
        assert_eq!(v["result"], "ok", "{backend}: {json_text}");
        assert_eq!(
            v["simulation"]["states_generated"], 2,
            "{backend}: {json_text}"
        );
    }

    // verify pruned-action fallback counts match across all four backends and cover both 2 and 3
    let mut seen_counts = std::collections::BTreeSet::new();
    for seed in 1u64..=12 {
        let mut per_backend = Vec::new();
        for backend in ["interp", "auto", "jit", "rustc"] {
            let out = Command::new(bin())
                .current_dir(d)
                .args([
                    "check",
                    "--cpu",
                    "--cpu-backend",
                    backend,
                    "--simulate",
                    "--traces",
                    "1",
                    "--depth",
                    "1",
                    "--seed",
                    &seed.to_string(),
                    "--json",
                    "PrunedFirst.tla",
                ])
                .output()
                .unwrap();
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(0), "seed={seed} {backend}: {text}");
            let v: Value = serde_json::from_str(&text).unwrap();
            let generated = v["simulation"]["states_generated"].as_u64().unwrap();
            per_backend.push((backend, generated));
        }
        let first = per_backend[0].1;
        for (b, generated) in &per_backend {
            assert_eq!(*generated, first, "seed={seed} {b}: {per_backend:?}");
        }
        seen_counts.insert(first);
    }
    assert_eq!(
        seen_counts,
        [2u64, 3u64].into_iter().collect(),
        "expected both 2 (kept action first) and 3 (pruned action first)"
    );

    if let Some(tlc_out) = run_real_tlc(
        d,
        &[
            "-workers",
            "1",
            "-simulate",
            "num=1",
            "-depth",
            "1",
            "SimTwoActions",
        ],
    ) {
        let text = stdout(&tlc_out);
        assert_eq!(tlc_out.status.code(), Some(0), "{text}");
        assert!(text.contains("The number of states generated: 2"), "{text}");
    }
}
