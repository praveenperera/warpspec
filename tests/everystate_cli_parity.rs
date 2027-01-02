//! Integration tests for CLI parity with TLC and EveryState across `-simulate`, stale PlusCal
//! translation warnings, `-lncheck off`, `--coverage --json`, `warpspec java
//! tla2sany.xml.XMLExporter`, and `JavaTime` handling in `warpspec tlc`.

#[path = "support/harness.rs"]
mod harness;
#[path = "support/live_tlc.rs"]
mod live_tlc;

use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use harness::{AUTO_COLD, SelectCpu, cache_dir, json};

const BACKENDS: crate::harness::BackendList = crate::harness::BackendList {
    all: &[AUTO_COLD, "jit", "rustc"],
    fast: &[AUTO_COLD, "jit"],
};

fn bin() -> &'static str {
    env!("CARGO_BIN_EXE_warpspec")
}

fn run_raw(cwd: &Path, args: &[&str], env: &[(&str, &str)]) -> Output {
    command(cwd, args, env).output().expect("run warpspec")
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

/// Checks that every non-empty line in `-tool` stdout sits strictly inside
/// `@!@!@STARTMSG ... @!@!@` / `@!@!@ENDMSG ... @!@!@` frames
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

/// Checks that a forced compiled engine left a walk to the interpreter with no part of an answer
fn assert_declined(out: &Output, why: &str) {
    let text = stdout(out);
    assert_eq!(out.status.code(), Some(1), "{text}");
    assert!(text.contains(why), "{text}");
    assert!(!text.contains("states generated"), "{text}");
}

/// Why a compiled engine leaves a seeded walk, or one that reads TLC's runtime, to the interpreter
const NEEDS_INTERPRETER: &str = "this walk requires the interpreter";

#[test]
fn simulate_file_prefix_writes_valid_tla_modules() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_file(
        dir.path(),
        "TwoVar.tla",
        "---- MODULE TwoVar ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == x = 0 /\\ y = 1\nNext == (x < 3 /\\ x' = x + 1 /\\ y' = y + 1) \\/ (x = 3 /\\ x' = 0 /\\ y' = 1)\nInv == x < 2\n====\n",
    );
    write_file(dir.path(), "TwoVar.cfg", "INIT Init\nNEXT Next\n");
    write_file(
        dir.path(),
        "TwoVarFail.cfg",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );

    let mut interpreted = Vec::new();
    for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
        let out_dir = tempfile::tempdir().expect("out_dir");
        let prefix = out_dir.path().join("sim");
        let sim_opt = format!("num=3,file={}", prefix.display());
        let out = tlc_on(
            backend,
            dir.path(),
            &[
                "-workers",
                "1",
                "-simulate",
                &sim_opt,
                "-depth",
                "4",
                "-seed",
                "42",
                "TwoVar",
            ],
        );
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {text}");
        assert!(
            text.contains("The number of states generated:"),
            "{backend}: {text}"
        );

        for i in 0..3 {
            let file = out_dir.path().join(format!("sim_0_{i}"));
            assert!(file.is_file(), "{backend}: missing {}", file.display());
            let body = std::fs::read_to_string(&file).expect("read trace file");
            if backend == "interp" {
                interpreted.push(body.clone());
            }
            assert_eq!(body, interpreted[i], "{backend}: {}", file.display());
            assert!(
                body.contains(&format!("MODULE sim_0_{i}")),
                "{backend}: {body}"
            );
            assert!(body.contains("STATE_1 == "), "{backend}: {body}");
            assert!(body.contains("/\\ x = 0"), "{backend}: {body}");
            assert!(body.contains("/\\ y = 1"), "{backend}: {body}");
            assert!(body.contains("STATE_5 == "), "{backend}: {body}");
            assert!(body.contains("===="), "{backend}: {body}");

            // Each written behavior module parses cleanly as TLA+ syntax (matching TLC's
            // SimulationWorker format, which omits VARIABLE declarations so SANY reports only
            // undeclared identifiers with exit 4, never a parse error exit 255)
            let tla_copy = out_dir.path().join(format!("sim_0_{i}.tla"));
            std::fs::copy(&file, &tla_copy).expect("copy as .tla");
            let sany = run_raw(
                out_dir.path(),
                &["sany", tla_copy.to_str().expect("utf-8")],
                &[],
            );
            assert_eq!(
                sany.status.code(),
                Some(4),
                "{backend} sany unexpected parse error on {}:\n{}\n{}",
                file.display(),
                stdout(&sany),
                stderr(&sany)
            );
        }
        assert!(
            !out_dir.path().join("sim_0_3").exists(),
            "{backend}: unexpected 4th trace file"
        );

        // When behavior 0 fails an invariant, TLC writes no trace file for the failed behavior
        let fail_dir = tempfile::tempdir().expect("fail_dir");
        let fail_prefix = fail_dir.path().join("fail");
        let fail_opt = format!("num=2,file={}", fail_prefix.display());
        let fail_out = tlc_on(
            backend,
            dir.path(),
            &[
                "-workers",
                "1",
                "-simulate",
                &fail_opt,
                "-depth",
                "4",
                "-config",
                "TwoVarFail.cfg",
                "TwoVar",
            ],
        );
        assert_eq!(
            fail_out.status.code(),
            Some(12),
            "{backend}: {}",
            stdout(&fail_out)
        );
        assert!(
            !fail_dir.path().join("fail_0_0").exists(),
            "{backend}: failed behavior 0 should not write a completed trace file"
        );
    }

    // `-simulate file=` without `num=` (or with TLC's Long.MAX_VALUE sentinel) is rejected during
    // CLI parsing, matching TLC
    for bad_opt in ["file=bad", "file=bad,num=9223372036854775807"] {
        let no_num = tlc_on("jit", dir.path(), &["-simulate", bad_opt, "TwoVar"]);
        assert_eq!(
            no_num.status.code(),
            Some(1),
            "{bad_opt}: {}",
            stdout(&no_num)
        );
        assert!(
            stdout(&no_num).contains("need to specify a 'num' argument"),
            "{bad_opt}: {}",
            stdout(&no_num)
        );
    }

    // Multi-worker `-simulate num=1,file=stut` writes worker-local `_0_0` and `_1_0` and collapses
    // consecutive stuttering states, matching TLC
    write_file(
        dir.path(),
        "Stut.tla",
        "---- MODULE Stut ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == PrintT(\"step\") /\\ x' = x\n====\n",
    );
    write_file(dir.path(), "Stut.cfg", "INIT Init\nNEXT Next\n");
    for backend in crate::harness::active_backends(&["interp", "jit"]) {
        let stut_dir = tempfile::tempdir().expect("stut_dir");
        let stut_opt = format!("num=1,file={}", stut_dir.path().join("stut").display());
        let stut_out = tlc_on(
            backend,
            dir.path(),
            &[
                "-tool",
                "-workers",
                "2",
                "-simulate",
                &stut_opt,
                "-depth",
                "3",
                "Stut",
            ],
        );
        let stut_text = stdout(&stut_out);
        assert_eq!(stut_out.status.code(), Some(0), "{backend}: {stut_text}");
        // In TLC `-tool`, `PrintT` lines are unframed user output; every other line must be framed,
        // and file replay must NOT emit extra `PrintT` calls (2 workers * 3 steps = 6 prints total)
        assert_eq!(
            stut_text.lines().filter(|&l| l == "\"step\"").count(),
            6,
            "file replay must not re-emit PrintT on {backend}:\n{stut_text}"
        );
        let framed_only: String = stut_text
            .lines()
            .filter(|&l| l != "\"step\"")
            .collect::<Vec<_>>()
            .join("\n");
        assert_strict_tool_frames(&framed_only);
        for worker in 0..2 {
            let f = stut_dir.path().join(format!("stut_{worker}_0"));
            assert!(f.is_file(), "missing {}", f.display());
            let body = std::fs::read_to_string(&f).expect("read stut file");
            assert!(body.contains("STATE_1 == "), "{body}");
            assert!(
                !body.contains("STATE_2 == "),
                "consecutive stuttering states should be collapsed:\n{body}"
            );
        }
        assert!(!stut_dir.path().join("stut_0_1").exists());
    }
}

/// A compiled walk leaves a failed `[][A]_v` conjunct to the interpreter, which reports it
/// after the files of the behaviors before it. `log` grows, so its values live in an arena
#[test]
fn a_late_failure_keeps_the_trace_files_before_it() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_file(
        dir.path(),
        "LateStep.tla",
        "---- MODULE LateStep ----\nEXTENDS Naturals, Sequences\nVARIABLES x, log\nInit == x \\in 0..15 /\\ log = <<>>\nNext == UNCHANGED x /\\ log' = Append(log, x)\nP == [][x # 15]_log\n====\n",
    );
    write_file(
        dir.path(),
        "LateStep.cfg",
        "INIT Init\nNEXT Next\nPROPERTY P\n",
    );
    for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
        // the first behavior fails in one run of 16
        let wrote = (0..8).any(|_| {
            let out_dir = tempfile::tempdir().expect("out_dir");
            let opt = format!("num=600,file={}", out_dir.path().join("late").display());
            let out = tlc_on(
                backend,
                dir.path(),
                &[
                    "-workers",
                    "1",
                    "-simulate",
                    &opt,
                    "-depth",
                    "3",
                    "LateStep",
                ],
            );
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(13), "{backend}: {text}");
            let files = std::fs::read_dir(out_dir.path()).expect("out_dir").count();
            for i in 0..files {
                let path = out_dir.path().join(format!("late_0_{i}"));
                let body = std::fs::read_to_string(&path)
                    .unwrap_or_else(|e| panic!("{backend}: {}: {e}", path.display()));
                let x = body
                    .lines()
                    .find_map(|line| line.strip_prefix("/\\ x = "))
                    .unwrap_or_else(|| panic!("{backend}: {body}"));
                assert_ne!(x, "15", "{backend}: {body}");
                assert!(
                    body.contains(&format!("/\\ log = <<{x}, {x}, {x}>>")),
                    "{backend}: {body}"
                );
            }
            files > 0
        });
        assert!(wrote, "{backend}: no run wrote a trace file");
    }
}

#[test]
fn simulate_unbounded_runs_until_error_or_signal() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_file(
        dir.path(),
        "AlwaysFail.tla",
        "---- MODULE AlwaysFail ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nInv == x < 3\n====\n",
    );
    write_file(
        dir.path(),
        "AlwaysFail.cfg",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    // Omitting `num=` stops as soon as an error is found
    let out = tlc_on(
        "jit",
        dir.path(),
        &["-workers", "1", "-simulate", "-depth", "5", "AlwaysFail"],
    );
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(12), "{text}");
    assert!(text.contains("Invariant Inv is violated."), "{text}");

    // On a passing spec, omitting `num=` keeps simulating past 10,000 until killed by SIGINT
    #[cfg(unix)]
    {
        write_file(
            dir.path(),
            "SafeLoop.tla",
            "---- MODULE SafeLoop ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 3\nInv == x < 3\n====\n",
        );
        write_file(
            dir.path(),
            "SafeLoop.cfg",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        use std::os::unix::process::{CommandExt, ExitStatusExt};
        use std::time::{Duration, Instant};

        let progress = dir.path().join("simulation.log");
        let mut cmd = Command::new(bin());
        cmd.args([
            "tlc",
            "-workers",
            "1",
            "-simulate",
            "-depth",
            "2",
            "SafeLoop",
        ])
        .current_dir(dir.path())
        .env("WARPSPEC_CACHE_DIR", cache_dir())
        .env("WARPSPEC_CACHE_MAX", "2G")
        .env("WARPSPEC_CPU_BACKEND", "jit")
        .env("WARPSPEC_TIER0", "off")
        .env("WARPSPEC_NO_GPU", "1")
        .env("WARPSPEC_PROGRESS_INTERVAL", "0.05");
        // background shells can ignore or block SIGINT. Give this child the
        // foreground disposition the CLI preserves during startup and search
        // SAFETY: only async-signal-safe calls between fork and exec
        unsafe {
            cmd.pre_exec(|| {
                let mut signals = std::mem::zeroed();
                libc::sigemptyset(&mut signals);
                libc::sigaddset(&mut signals, libc::SIGINT);
                if libc::signal(libc::SIGINT, libc::SIG_DFL) == libc::SIG_ERR
                    || libc::sigprocmask(libc::SIG_UNBLOCK, &signals, std::ptr::null_mut()) != 0
                {
                    return Err(std::io::Error::last_os_error());
                }
                Ok(())
            });
        }
        for running in [false, true] {
            let mut child = cmd
                .stdout(std::fs::File::create(&progress).unwrap())
                .spawn()
                .unwrap();
            if running {
                let deadline = Instant::now() + Duration::from_secs(90);
                loop {
                    let text = std::fs::read_to_string(&progress).unwrap();
                    if text.lines().any(|line| {
                        line.strip_prefix("Progress(")
                            .and_then(|rest| rest.split_once(')'))
                            .and_then(|(n, _)| n.parse::<u64>().ok())
                            .is_some_and(|n| n > 10_000)
                    }) {
                        break;
                    }
                    if child.try_wait().unwrap().is_some() || Instant::now() >= deadline {
                        let _ = child.kill();
                        let _ = child.wait();
                        panic!("simulation did not pass 10,000 traces: {text}");
                    }
                    std::thread::sleep(Duration::from_millis(20));
                }
            }
            let text = std::fs::read_to_string(&progress).unwrap();
            if running {
                let before: Vec<_> = text
                    .lines()
                    .take_while(|l| !l.starts_with("Progress("))
                    .skip_while(|l| !l.starts_with("Computed "))
                    .collect();
                assert!(
                    matches!(before[..], ["Computed 1 initial states...", init]
                        if init.starts_with("Finished computing initial states: 1 distinct state generated at ")),
                    "{text}"
                );
                assert!(!text.contains("Computing initial states"), "{text}");
            }
            // SAFETY: this child has not been reaped
            let sent = unsafe { libc::kill(child.id() as libc::pid_t, libc::SIGINT) };
            let status = harness::wait_for_exit(&mut child, Duration::from_secs(5));
            assert_eq!(sent, 0);
            assert_eq!(status.signal(), Some(libc::SIGINT), "{status}");
        }
    }
}

#[test]
fn simulate_depth_minus_one_walks_past_default_depth() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_file(
        dir.path(),
        "DeepFail.tla",
        "---- MODULE DeepFail ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nInv == x < 150\n====\n",
    );
    write_file(
        dir.path(),
        "DeepFail.cfg",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );

    // Default depth 100 misses x = 150
    let bounded = tlc_on(
        "jit",
        dir.path(),
        &["-workers", "1", "-simulate", "num=1", "DeepFail"],
    );
    assert_eq!(bounded.status.code(), Some(0), "{}", stdout(&bounded));

    // `warpspec tlc -depth -1` reaches x = 150 and reports violation (exit 12)
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let out = tlc_on(
            backend,
            dir.path(),
            &[
                "-workers",
                "1",
                "-simulate",
                "num=1",
                "-depth",
                "-1",
                "DeepFail",
            ],
        );
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(12), "{backend}: {text}");
        assert!(
            text.contains("Invariant Inv is violated."),
            "{backend}: {text}"
        );
        // Under `-depth -1`, TLC emits code 2120 ("The error state is:") instead of the full trace
        assert!(text.contains("The error state is:"), "{backend}: {text}");
        assert!(text.contains("x = 150"), "{backend}: {text}");
    }

    // `-tool -depth -1` frames message 2120 and 2216
    let tool_out = tlc_on(
        "jit",
        dir.path(),
        &[
            "-tool",
            "-workers",
            "1",
            "-simulate",
            "num=1",
            "-depth",
            "-1",
            "DeepFail",
        ],
    );
    let tool_text = stdout(&tool_out);
    assert_eq!(tool_out.status.code(), Some(12), "{tool_text}");
    assert_strict_tool_frames(&tool_text);
    assert!(
        tool_text.contains("@!@!@STARTMSG 2120:0 @!@!@"),
        "{tool_text}"
    );
    assert!(
        tool_text.contains("@!@!@STARTMSG 2216:4 @!@!@"),
        "{tool_text}"
    );

    // `warpspec check --simulate --depth -1` also reaches x = 150 (exit 12)
    let chk = check_on(
        "jit",
        dir.path(),
        &[
            "DeepFail.tla",
            "DeepFail.cfg",
            "--simulate",
            "--num-traces",
            "1",
            "--depth",
            "-1",
            "--json",
        ],
    );
    assert_eq!(chk.status.code(), Some(12), "{}", stdout(&chk));
    let report = json(&chk);
    assert_eq!(report["result"], "violation");
    assert_eq!(report["violation"]["property"], "Inv");

    // `-depth -1` and `-depth 2147483647` both leave the depth unbounded, which TLC gives as -1
    // wherever `TLCGet("config")` is read, an EXCEPT selector and a function's domain included
    write_file(
        dir.path(),
        "DepthCfg.tla",
        "---- MODULE DepthCfg ----\nEXTENDS Integers, TLC\nVARIABLE x\nD[i \\in {TLCGet(\"config\").depth}] == i\nE == [[k \\in {-1, 7} |-> 0] EXCEPT ![TLCGet(\"config\").depth] = 1]\nInit == x = 0 /\\ PrintT(<<\"depth\", TLCGet(\"config\").depth, DOMAIN D, E[-1]>>)\nNext == x < 3 /\\ x' = x + 1\n====\n",
    );
    write_file(dir.path(), "DepthCfg.cfg", "INIT Init\nNEXT Next\n");
    for (depth, printed) in [
        ("-1", r#"<<"depth", -1, {-1}, 1>>"#),
        ("2147483647", r#"<<"depth", -1, {-1}, 1>>"#),
        ("7", r#"<<"depth", 7, {7}, 0>>"#),
    ] {
        let args = [
            "-workers",
            "1",
            "-deadlock",
            "-simulate",
            "num=1",
            "-depth",
            depth,
            "DepthCfg",
        ];
        for backend in ["interp", AUTO_COLD] {
            let out = tlc_on(backend, dir.path(), &args);
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(0), "{backend} {depth}: {text}");
            assert_eq!(
                text.lines()
                    .filter(|l| l.starts_with("<<"))
                    .collect::<Vec<_>>(),
                [printed],
                "{backend} {depth}: {text}"
            );
            assert!(
                text.contains("The number of states generated: 4\n"),
                "{backend} {depth}: {text}"
            );
        }
        for backend in crate::harness::active_backends(&["jit", "rustc"]) {
            assert_declined(&tlc_on(backend, dir.path(), &args), NEEDS_INTERPRETER);
        }
    }
}

#[test]
fn simulate_aril_is_honored_and_mixes_rng_seed() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_file(
        dir.path(),
        "BranchAril.tla",
        "---- MODULE BranchAril ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == IF x < 3 THEN x' \\in {0, x + 1} ELSE x' = 4\nInv == x # 4\n====\n",
    );
    write_file(
        dir.path(),
        "BranchAril.cfg",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    write_file(
        dir.path(),
        "DetAril.tla",
        "---- MODULE DetAril ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 3\n====\n",
    );
    write_file(dir.path(), "DetAril.cfg", "INIT Init\nNEXT Next\n");

    // In `warpspec tlc`, `-aril 7` emits no ignored-flag warning and prints `and aril 7`
    let out = tlc_on(
        "jit",
        dir.path(),
        &[
            "-workers",
            "1",
            "-simulate",
            "num=2",
            "-depth",
            "4",
            "-seed",
            "42",
            "-aril",
            "7",
            "DetAril",
        ],
    );
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}");
    assert!(
        text.contains("Simulation using seed 42 and aril 7"),
        "{text}"
    );
    assert!(!text.contains("-aril is ignored"), "{text}");

    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let out = tlc_on(
            backend,
            dir.path(),
            &["-simulate", "num=2", "-seed", "42", "-aril", "7", "DetAril"],
        );
        assert_eq!(out.status.code(), Some(0), "{backend}: {}", stdout(&out));
    }

    // TLC ignores `-aril` without `-seed` and treats negative `-aril` as 0
    let no_seed = tlc_on(
        "jit",
        dir.path(),
        &[
            "-workers",
            "1",
            "-simulate",
            "num=1",
            "-depth",
            "2",
            "-aril",
            "7",
            "DetAril",
        ],
    );
    assert_eq!(no_seed.status.code(), Some(0), "{}", stdout(&no_seed));
    assert!(
        stdout(&no_seed).contains("and aril 0"),
        "{}",
        stdout(&no_seed)
    );

    let neg = tlc_on(
        "jit",
        dir.path(),
        &[
            "-workers",
            "1",
            "-simulate",
            "num=1",
            "-depth",
            "2",
            "-seed",
            "42",
            "-aril",
            "-5",
            "DetAril",
        ],
    );
    assert_eq!(neg.status.code(), Some(0), "{}", stdout(&neg));
    assert!(
        stdout(&neg).contains("Simulation using seed 42 and aril 0"),
        "{}",
        stdout(&neg)
    );

    // Mixing different `aril` values into the same base seed alters the random trajectories
    let run_aril = |aril: &str| {
        let o = check_on(
            "jit",
            dir.path(),
            &[
                "BranchAril.tla",
                "BranchAril.cfg",
                "--simulate",
                "--num-traces",
                "200",
                "--depth",
                "20",
                "--seed",
                "42",
                "--aril",
                aril,
                "--json",
            ],
        );
        assert_eq!(o.status.code(), Some(12), "{}", stdout(&o));
        let v = json(&o);
        (
            v["simulation"]["failing_trace"].as_u64(),
            v["simulation"]["states_generated"].as_u64(),
            v["trace"].clone(),
        )
    };
    let a0 = run_aril("0");
    let a0_repeat = run_aril("0");
    assert_eq!(a0, a0_repeat, "same seed and aril must be reproducible");
    // Try a few aril values; at least one must produce a different trajectory/count
    let diff = ["7", "13", "99"].iter().any(|aril| run_aril(aril) != a0);
    assert!(diff, "mixing aril into RNG seed should vary random walks");

    // Human reproduction note advertises `--aril` whenever aril is nonzero
    let human = check_on(
        "jit",
        dir.path(),
        &[
            "DetAril.tla",
            "DetAril.cfg",
            "--simulate",
            "--num-traces",
            "2",
            "--depth",
            "4",
            "--seed",
            "42",
            "--aril",
            "7",
        ],
    );
    assert_eq!(human.status.code(), Some(0), "{}", stdout(&human));
    assert!(
        stdout(&human).contains("--seed 42 --aril 7"),
        "{}",
        stdout(&human)
    );
}

#[test]
fn stale_pluscal_warnings_in_sany_check_and_tlc() {
    let dir = tempfile::tempdir().expect("tempdir");
    let src = "\
---- MODULE PcalStale ----
EXTENDS Naturals
(*--algorithm PcalStale
variable x = 0;
begin
  Step: x := x + 1;
end algorithm; *)
====
";
    let path = write_file(dir.path(), "PcalStale.tla", src);
    // Translate cleanly using `warpspec pcal`
    let tr = run_raw(
        dir.path(),
        &["pcal", "-nocfg", path.to_str().expect("utf-8")],
        &[],
    );
    assert_eq!(
        tr.status.code(),
        Some(0),
        "pcal failed:\n{}\n{}",
        stdout(&tr),
        stderr(&tr)
    );
    write_file(
        dir.path(),
        "PcalStale.cfg",
        "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n",
    );
    let fresh = std::fs::read_to_string(&path).expect("read translated");

    // 1. Fresh translation produces NO stale-translation warnings
    let sany_ok = run_raw(dir.path(), &["sany", "--json", "PcalStale.tla"], &[]);
    assert_eq!(sany_ok.status.code(), Some(0));
    assert!(
        json(&sany_ok)["specs"][0]["warnings"]
            .as_array()
            .expect("warnings")
            .is_empty(),
        "fresh translation should emit no warnings: {}",
        stdout(&sany_ok)
    );

    let tlc_ok = tlc_on("jit", dir.path(), &["-tool", "-workers", "1", "PcalStale"]);
    let tlc_ok_text = stdout(&tlc_ok);
    assert_eq!(tlc_ok.status.code(), Some(0), "{tlc_ok_text}");
    assert_strict_tool_frames(&tlc_ok_text);
    assert!(
        !tlc_ok_text.contains("changed since the last translation"),
        "{tlc_ok_text}"
    );

    // 2. Edit ONLY the TLA+ translation -> TLA-only warning
    let tla_edited = fresh.replace("x' = x + 1", "x' = x + 2");
    assert_ne!(tla_edited, fresh);
    std::fs::write(&path, &tla_edited).expect("write tla-edited");

    let want_tla =
        "The TLA+ translation in module PcalStale has changed since the last translation.";
    let sany_tla = run_raw(dir.path(), &["sany", "PcalStale.tla"], &[]);
    assert_eq!(sany_tla.status.code(), Some(0));
    assert!(
        stderr(&sany_tla).contains(want_tla),
        "{}",
        stderr(&sany_tla)
    );

    let sany_tla_json = run_raw(dir.path(), &["sany", "--json", "PcalStale.tla"], &[]);
    assert_eq!(sany_tla_json.status.code(), Some(0));
    assert!(
        json(&sany_tla_json)["specs"][0]["warnings"]
            .as_array()
            .expect("warnings")
            .iter()
            .any(|w| w["message"].as_str() == Some(want_tla)),
        "{}",
        stdout(&sany_tla_json)
    );

    let chk_tla = check_on(
        "jit",
        dir.path(),
        &["PcalStale.tla", "PcalStale.cfg", "--json"],
    );
    assert_eq!(chk_tla.status.code(), Some(0));
    assert!(
        json(&chk_tla)["notes"]
            .as_array()
            .expect("notes")
            .iter()
            .any(|n| n.as_str() == Some(want_tla)),
        "{}",
        stdout(&chk_tla)
    );

    let tlc_tla_tool = tlc_on("jit", dir.path(), &["-tool", "-workers", "1", "PcalStale"]);
    let tlc_tla_text = stdout(&tlc_tla_tool);
    assert_eq!(tlc_tla_tool.status.code(), Some(0), "{tlc_tla_text}");
    assert_strict_tool_frames(&tlc_tla_text);
    assert!(tlc_tla_text.contains(want_tla), "{tlc_tla_text}");
    assert!(
        stderr(&tlc_tla_tool).is_empty(),
        "tlc -tool should not leak warnings to stderr: {}",
        stderr(&tlc_tla_tool)
    );

    // 3. Edit ONLY the PlusCal algorithm -> PlusCal-only warning
    let pcal_edited = fresh.replace("x := x + 1;", "x := x + 2;");
    assert_ne!(pcal_edited, fresh);
    std::fs::write(&path, &pcal_edited).expect("write pcal-edited");
    let want_pcal =
        "The PlusCal algorithm in module PcalStale has changed since the last translation.";
    let tlc_pcal = tlc_on("jit", dir.path(), &["-workers", "1", "PcalStale"]);
    assert_eq!(tlc_pcal.status.code(), Some(0));
    assert!(
        stdout(&tlc_pcal).contains(want_pcal),
        "{}",
        stdout(&tlc_pcal)
    );

    // 4. Edit BOTH -> combined warning (even with `-nowarning`, matching TLC)
    let both_edited = fresh
        .replace("x := x + 1;", "x := x + 2;")
        .replace("x' = x + 1", "x' = x + 3");
    std::fs::write(&path, &both_edited).expect("write both-edited");
    let want_both = "Both the PlusCal algorithm and its TLA+ translation in module PcalStale have changed since the last translation.";
    let tlc_both = tlc_on(
        "jit",
        dir.path(),
        &["-tool", "-nowarning", "-workers", "1", "PcalStale"],
    );
    let tlc_both_text = stdout(&tlc_both);
    assert_eq!(tlc_both.status.code(), Some(0), "{tlc_both_text}");
    assert_strict_tool_frames(&tlc_both_text);
    assert!(tlc_both_text.contains(want_both), "{tlc_both_text}");

    // 5. Syntax-breaking edit in the PlusCal block still emits the stale warning while the
    //    existing TLA+ translation parses and runs, matching TLC's Validator
    let broken_pcal = fresh.replace("Step: x := x + 1;", "Step: x := ;;;");
    std::fs::write(&path, &broken_pcal).expect("write broken pcal");
    let tlc_broken = tlc_on("jit", dir.path(), &["-workers", "1", "PcalStale"]);
    assert_eq!(tlc_broken.status.code(), Some(0));
    assert!(
        stdout(&tlc_broken).contains(want_pcal),
        "syntax-breaking PlusCal edit should still warn: {}",
        stdout(&tlc_broken)
    );

    // 6. Uppercase hex in recorded checksum does not match (TLC compares checksums case-sensitively)
    let upper_hex: String = fresh
        .lines()
        .map(|l| {
            if l.starts_with("\\* BEGIN TRANSLATION") {
                l.to_uppercase()
            } else {
                l.to_string()
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
        + "\n";
    let upper_hex = upper_hex
        .replace("CHKSUM(PCAL)", "chksum(pcal)")
        .replace("CHKSUM(TLA)", "chksum(tla)");
    if upper_hex != fresh {
        std::fs::write(&path, &upper_hex).expect("write upper hex");
        let sany_upper = run_raw(dir.path(), &["sany", "--json", "PcalStale.tla"], &[]);
        assert_eq!(sany_upper.status.code(), Some(0));
        assert!(
            !json(&sany_upper)["specs"][0]["warnings"]
                .as_array()
                .expect("warnings")
                .is_empty(),
            "uppercase hex checksum should trigger stale warning: {}",
            stdout(&sany_upper)
        );
    }

    // 7. Wildcard `\in STRING` suppresses both checksums
    let suppressed: String = both_edited
        .lines()
        .map(|l| {
            if l.starts_with("\\* BEGIN TRANSLATION") {
                "\\* BEGIN TRANSLATION (chksum(pcal) \\in STRING /\\ chksum(tla) \\in STRING)"
            } else {
                l
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
        + "\n";
    std::fs::write(&path, &suppressed).expect("write wildcard");
    let sany_wild = run_raw(dir.path(), &["sany", "--json", "PcalStale.tla"], &[]);
    assert_eq!(sany_wild.status.code(), Some(0));
    assert!(
        json(&sany_wild)["specs"][0]["warnings"]
            .as_array()
            .expect("warnings")
            .is_empty(),
        "wildcard checksum should suppress warnings: {}",
        stdout(&sany_wild)
    );
}

#[test]
fn lncheck_off_skips_temporal_liveness_and_preserves_init_and_action_properties() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_file(
        dir.path(),
        "LiveOff.tla",
        "---- MODULE LiveOff ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\nSpec == Init /\\ [][Next]_x\nInitBad == x = 1\nBoxBad == [](x < 1)\nActBad == [][x' = 0]_x\nTempBad == <>(x = 5)\n====\n",
    );
    for (cfg_name, prop) in [
        ("InitBad.cfg", "PROPERTY InitBad\n"),
        ("BoxBad.cfg", "PROPERTY BoxBad\n"),
        ("ActBad.cfg", "PROPERTY ActBad\n"),
        ("TempBad.cfg", "PROPERTY TempBad\n"),
        ("Mixed.cfg", "PROPERTY ActBad\nPROPERTY TempBad\n"),
    ] {
        write_file(dir.path(), cfg_name, &format!("SPECIFICATION Spec\n{prop}"));
    }

    for backend in BACKENDS {
        // Temporal liveness property fails without `-lncheck off` (exit 13), passes with `-lncheck off` (exit 0)
        let normal = tlc_on(
            backend,
            dir.path(),
            &[
                "-workers",
                "1",
                "-deadlock",
                "-config",
                "TempBad.cfg",
                "LiveOff",
            ],
        );
        assert_eq!(
            normal.status.code(),
            Some(13),
            "{backend}: {}",
            stdout(&normal)
        );

        let temp_off = tlc_on(
            backend,
            dir.path(),
            &[
                "-workers",
                "1",
                "-deadlock",
                "-lncheck",
                "off",
                "-config",
                "TempBad.cfg",
                "LiveOff",
            ],
        );
        assert_eq!(
            temp_off.status.code(),
            Some(0),
            "{backend}: {}",
            stdout(&temp_off)
        );

        // `[]P` remains checked as an invariant (exit 12)
        let box_off = tlc_on(
            backend,
            dir.path(),
            &[
                "-workers",
                "1",
                "-deadlock",
                "-lncheck",
                "off",
                "-config",
                "BoxBad.cfg",
                "LiveOff",
            ],
        );
        assert_eq!(
            box_off.status.code(),
            Some(12),
            "{backend}: {}",
            stdout(&box_off)
        );

        // Initial-state PROPERTY remains checked (exit 13)
        let init_off = tlc_on(
            backend,
            dir.path(),
            &[
                "-workers",
                "1",
                "-deadlock",
                "-lncheck",
                "off",
                "-config",
                "InitBad.cfg",
                "LiveOff",
            ],
        );
        assert_eq!(
            init_off.status.code(),
            Some(13),
            "{backend}: {}",
            stdout(&init_off)
        );
        assert!(
            stdout(&init_off).contains("Property InitBad is violated by the initial state"),
            "{backend}: {}",
            stdout(&init_off)
        );

        // Action PROPERTY `[][A]_v` remains checked (exit 13)
        let act_off = tlc_on(
            backend,
            dir.path(),
            &[
                "-workers",
                "1",
                "-deadlock",
                "-lncheck",
                "off",
                "-config",
                "ActBad.cfg",
                "LiveOff",
            ],
        );
        assert_eq!(
            act_off.status.code(),
            Some(13),
            "{backend}: {}",
            stdout(&act_off)
        );
        assert!(
            stdout(&act_off).contains("Action property ActBad is violated"),
            "{backend}: {}",
            stdout(&act_off)
        );

        // Mixed action + temporal liveness still catches the action property (exit 13), matching TLC
        let mixed_off = tlc_on(
            backend,
            dir.path(),
            &[
                "-workers",
                "1",
                "-deadlock",
                "-lncheck",
                "off",
                "-config",
                "Mixed.cfg",
                "LiveOff",
            ],
        );
        assert_eq!(
            mixed_off.status.code(),
            Some(13),
            "{backend}: {}",
            stdout(&mixed_off)
        );
        assert!(
            stdout(&mixed_off).contains("Action property ActBad is violated"),
            "{backend}: {}",
            stdout(&mixed_off)
        );
    }

    // `-lncheck off` applies only to exhaustive BFS: `-simulate -lncheck off` still checks
    // temporal properties on each simulated behavior, matching TLC (exit 13)
    for backend in ["interp", AUTO_COLD] {
        let args = [
            "-workers",
            "1",
            "-deadlock",
            "-simulate",
            "num=3",
            "-depth",
            "4",
            "-lncheck",
            "off",
            "-config",
            "TempBad.cfg",
            "LiveOff",
        ];
        let sim_off = tlc_on(backend, dir.path(), &args);
        let text = stdout(&sim_off);
        assert_eq!(sim_off.status.code(), Some(13), "{backend}: {text}");
        assert!(
            text.contains("Temporal property TempBad was violated."),
            "{backend}: {text}"
        );
    }

    // `-lncheck off` still evaluates temporal state atoms on every reachable state (catching
    // out-of-bounds tuple indexing just like TLC) and skips `LET`-wrapped temporal violations
    write_file(
        dir.path(),
        "LiveAtoms.tla",
        "---- MODULE LiveAtoms ----\nEXTENDS Naturals, Sequences\nVARIABLE x\nInit == x = 0\nNext == x' = x\nSpec == Init /\\ [][Next]_x\nStateErr == <>(<<7, 8>>[x] = 9)\nLetTemp == LET Q == x = 1 IN <>Q\n====\n",
    );
    write_file(
        dir.path(),
        "StateErr.cfg",
        "SPECIFICATION Spec\nPROPERTY StateErr\n",
    );
    write_file(
        dir.path(),
        "LetTemp.cfg",
        "SPECIFICATION Spec\nPROPERTY LetTemp\n",
    );
    for backend in BACKENDS {
        let err_out = tlc_on(
            backend,
            dir.path(),
            &[
                "-workers",
                "1",
                "-lncheck",
                "off",
                "-config",
                "StateErr.cfg",
                "LiveAtoms",
            ],
        );
        assert_eq!(
            err_out.status.code(),
            Some(255),
            "{backend}: {}",
            stdout(&err_out)
        );

        let let_out = tlc_on(
            backend,
            dir.path(),
            &[
                "-workers",
                "1",
                "-lncheck",
                "off",
                "-config",
                "LetTemp.cfg",
                "LiveAtoms",
            ],
        );
        assert_eq!(
            let_out.status.code(),
            Some(0),
            "{backend}: {}",
            stdout(&let_out)
        );
    }
}

/// `-lncheck off` under a SYMMETRY, with and without a VIEW, is TLC's check of everything but
/// cycles. With three symmetric values, and a counter the VIEW hides, TLC `-workers 1
/// -deadlock` gives each row's exit, counts and trace, the same with the VIEW as without it.
/// `FromA` and `FromB` ask about one of the symmetric values, and as with an invariant TLC
/// checks the steps of the states it keeps. The safety part of a temporal property is no such
/// claim. `NoB` is TLC's false violation (exit 12), since `y` takes `x`'s value, and `BB` its
/// false pass: without the SYMMETRY TLC passes `NoB`, 10 states generated, 7 distinct, and
/// exits 12 on `BB`. Under the SYMMETRY alone both get the verdict of every state, and under
/// both the check stops. With the search for cycles both together stay refused
#[test]
fn lncheck_off_answers_temporal_properties_under_symmetry_and_view() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_file(
        dir.path(),
        "Hide.tla",
        r"---- MODULE Hide ----
EXTENDS Naturals, FiniteSets, TLC
CONSTANTS S, a, b
VARIABLES s, n
Init == s = {} /\ n = 0
Next == \E v \in S \ s : s' = s \cup {v} /\ n' = n + 1
Spec == Init /\ [][Next]_<<s, n>> /\ WF_<<s, n>>(Next)
Perms == Permutations(S)
V == s
Full == <>(Cardinality(s) = 3)
Never == <>(Cardinality(s) = 4)
InitBad == n = 1
ActBad == [][n' < 2]_<<s, n>>
ActRaise == [][<<7, 8>>[n'] > 0]_<<s, n>>
FromA == [][s # {a}]_<<s, n>>
FromB == [][s # {b}]_<<s, n>>
Raise == <>(<<7, 8, 9>>[Cardinality(s)] = 9)
====
",
    );
    write_file(
        dir.path(),
        "Path.tla",
        r"---- MODULE Path ----
EXTENDS Naturals, TLC
CONSTANTS S, a, b
VARIABLES x, y, n
Init == x = S /\ y = {} /\ n = 0
Next == \/ n = 0 /\ n' = 1 /\ \E v \in S : x' = {v} /\ y' = {}
        \/ n = 1 /\ n' = 2 /\ y' = x /\ x' = {}
        \/ n = 2 /\ UNCHANGED <<x, y, n>>
Spec == Init /\ [][Next]_<<x, y, n>>
Perms == Permutations(S)
V == <<x, y, n>>
Ends == (~<>(n = 2)) /\ <>[](n = 2)
NoB == (~<>(x = {b} /\ <>(y = {a}))) /\ <>[](n = 2)
BB == (~<>(x = {b} /\ <>(y = {b}))) /\ <>[](n = 2)
====
",
    );
    let full = "7 states generated, 4 distinct states found, 0 states left on queue.";
    let at = "State 1: <Initial predicate>\n/\\ n = 0\n/\\ s = {}\n";
    let two = "State 2: <Next>\n/\\ n = 1\n/\\ s = {a}\n";
    let three = "State 3: <Next>\n/\\ n = 2\n/\\ s = {a, b}\n";
    let four = "State 4: <Next>\n/\\ n = 3\n/\\ s = {a, b, c}\n";
    let trace = |states: &[&str]| states.concat();
    let rows = [
        ("Hide", "Full", 0, full, String::new()),
        ("Hide", "Never", 0, full, String::new()),
        ("Hide", "FromB Full", 0, full, String::new()),
        ("Hide", "InitBad Full", 13, "", String::new()),
        (
            "Hide",
            "ActBad Full",
            13,
            "5 states generated, 3 distinct",
            trace(&[at, two, three]),
        ),
        (
            "Hide",
            "FromA Full",
            13,
            "5 states generated, 3 distinct",
            trace(&[at, two, three]),
        ),
        (
            "Hide",
            "ActRaise Full",
            75,
            "7 states generated, 4 distinct",
            trace(&[at, two, three, four]),
        ),
        (
            "Hide",
            "Raise",
            255,
            "1 states generated, 1 distinct",
            String::new(),
        ),
        (
            "Path",
            "Ends",
            12,
            "6 states generated, 3 distinct",
            String::new(),
        ),
    ];
    // the exit, counts and trace under the SYMMETRY alone
    let path = [
        "State 1: <Initial predicate>\n/\\ n = 0\n/\\ x = {a, b, c}\n/\\ y = {}\n",
        "State 2: <Next>\n/\\ n = 1\n/\\ x = {b}\n/\\ y = {}\n",
        "State 3: <Next>\n/\\ n = 2\n/\\ x = {}\n/\\ y = {b}\n",
    ];
    for (property, exit, states) in [("NoB", 0, String::new()), ("BB", 12, trace(&path))] {
        for (view, exit) in [("", exit), ("VIEW V\n", 1)] {
            let text = format!(
                "CONSTANTS a = a b = b S = {{a, b, c}}\nSPECIFICATION Spec\nSYMMETRY Perms\n\
                 PROPERTY {property}\n{view}"
            );
            write_file(dir.path(), "Part.cfg", &text);
            let args = ["-workers", "1", "-deadlock", "-lncheck", "off", "-config"];
            for backend in ["interp", "jit", AUTO_COLD] {
                let out = tlc_on(
                    backend,
                    dir.path(),
                    &[&args[..], &["Part.cfg", "Path"]].concat(),
                );
                let text = stdout(&out);
                let at = format!("{backend} {property} {view}: {text}");
                assert_eq!(out.status.code(), Some(exit), "{at}");
                let counted = text.contains("6 states generated, 3 distinct states found");
                assert_eq!(counted, exit != 1, "{at}");
                assert_eq!(text.contains("State 1:"), exit == 12, "{at}");
                let shown = text.replace("\n\n", "\n");
                assert!(exit != 12 || shown.contains(&states), "{at}");
            }
        }
    }
    for (i, (module, properties, exit, counts, states)) in rows.iter().enumerate() {
        for view in ["", "VIEW V\n"] {
            let cfg = format!("Row{i}{}.cfg", view.len());
            let text = format!(
                "CONSTANTS a = a b = b S = {{a, b, c}}\nSPECIFICATION Spec\nSYMMETRY Perms\n\
                 PROPERTIES {properties}\n{view}"
            );
            write_file(dir.path(), &cfg, &text);
            for backend in ["interp", "jit", AUTO_COLD] {
                let args = ["-workers", "1", "-deadlock", "-lncheck", "off", "-config"];
                let out = tlc_on(backend, dir.path(), &[&args[..], &[&cfg, module]].concat());
                let text = stdout(&out);
                let at = format!("{backend} {properties} {view}: {text}");
                assert_eq!(out.status.code(), Some(*exit), "{at}");
                assert!(text.contains(counts), "{at}");
                assert!(text.replace("\n\n", "\n").contains(states), "{at}");
                let counted = text.contains(" distinct states found");
                assert_eq!(counted, !counts.is_empty(), "{at}");
                assert!(*exit != 1 || !text.contains("State 1:"), "{at}");
            }
        }
        if *exit != 0 {
            continue;
        }
        let cfg = format!("Row{i}7.cfg");
        let args = ["-workers", "1", "-deadlock", "-config", &cfg, module];
        let out = tlc_on("interp", dir.path(), &args);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(1), "{properties}: {text}");
        assert!(!text.contains("states generated"), "{properties}: {text}");
    }
}

/// TLC's counts and messages under each strategy: `off` finishes the search and says nothing of
/// temporal properties, where `final` goes on to search the graph
#[test]
fn lncheck_final_searches_for_the_cycles_that_off_leaves_out() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_file(
        dir.path(),
        "LiveOff.tla",
        "---- MODULE LiveOff ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\nSpec == Init /\\ [][Next]_x\nInitBad == x = 1\nBoxBad == [](x < 1)\nActBad == [][x' = 0]_x\nTempBad == <>(x = 5)\nHolds == <>[](x < 5)\n====\n",
    );
    let cases = [
        (
            "InitBad.cfg",
            "PROPERTY InitBad\n",
            13,
            "Property InitBad is violated by the initial state",
        ),
        (
            "BoxBad.cfg",
            "PROPERTY BoxBad\n",
            12,
            "Invariant BoxBad is violated.",
        ),
        (
            "ActBad.cfg",
            "PROPERTY ActBad\n",
            13,
            "Action property ActBad is violated",
        ),
        (
            "TempBad.cfg",
            "PROPERTY TempBad\n",
            13,
            "Temporal property TempBad was violated.",
        ),
        (
            "Mixed.cfg",
            "PROPERTY ActBad\nPROPERTY TempBad\n",
            13,
            "Action property ActBad is violated",
        ),
        (
            "Holds.cfg",
            "PROPERTY Holds\n",
            0,
            "Model checking completed. No error has been found.",
        ),
    ];
    for (cfg, properties, code, found) in cases {
        write_file(
            dir.path(),
            cfg,
            &format!("SPECIFICATION Spec\n{properties}"),
        );
        let args = |lncheck| {
            [
                "-workers",
                "1",
                "-deadlock",
                "-lncheck",
                lncheck,
                "-config",
                cfg,
                "LiveOff",
            ]
        };
        for backend in BACKENDS {
            let out = tlc_on(backend, dir.path(), &args("final"));
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(code), "{backend} {cfg}: {text}");
            assert!(text.contains(found), "{backend} {cfg}: {text}");
        }
        let (code, found, temporal) = match cfg {
            "TempBad.cfg" | "Holds.cfg" => (
                0,
                "Model checking completed. No error has been found.",
                Some("3 states generated, 3 distinct states found, 0 states left on queue."),
            ),
            _ => (code, found, None),
        };
        for backend in ["interp", AUTO_COLD, "jit"] {
            let out = tlc_on(backend, dir.path(), &args("off"));
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(code), "{backend} {cfg}: {text}");
            assert!(text.contains(found), "{backend} {cfg}: {text}");
            assert!(!text.contains("hecking temporal properties"), "{text}");
            if let Some(counts) = temporal {
                // once as the search ends and once more in the closing totals
                assert_eq!(text.matches(counts).count(), 2, "{backend} {cfg}: {text}");
            }
        }
    }
}

/// TLC keeps its own files in `-metadir`, where warpspec saves only what `-checkpoint` asks for
#[test]
fn metadir_alone_changes_no_answer() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_file(
        dir.path(),
        "Meta.tla",
        "---- MODULE Meta ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\nSpec == Init /\\ [][Next]_x\nSmall == x < 2\nReached == <>(x = 5)\n====\n",
    );
    for (cfg, checks, code, totals) in [
        ("Plain.cfg", "", 0, "4 states generated, 4 distinct"),
        (
            "Small.cfg",
            "INVARIANT Small\n",
            12,
            "3 states generated, 3 distinct",
        ),
        (
            "Reached.cfg",
            "PROPERTY Reached\n",
            13,
            "4 states generated, 4 distinct",
        ),
    ] {
        write_file(dir.path(), cfg, &format!("SPECIFICATION Spec\n{checks}"));
        for backend in ["interp", AUTO_COLD, "jit"] {
            for checkpoint in [&[][..], &["-checkpoint", "0"]] {
                let args = [
                    &["-metadir", "meta", "-workers", "1", "-deadlock"][..],
                    checkpoint,
                    &["-config", cfg, "Meta"],
                ]
                .concat();
                let out = tlc_on(backend, dir.path(), &args);
                let text = stdout(&out);
                assert_eq!(out.status.code(), Some(code), "{backend} {cfg}: {text}");
                assert!(text.contains(totals), "{backend} {cfg}: {text}");
                assert!(!dir.path().join("meta").exists(), "{backend} {cfg}");
            }
        }
    }
}

#[test]
fn coverage_json_reports_init_and_actions_cleanly() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_file(
        dir.path(),
        "CovSpec.tla",
        "---- MODULE CovSpec ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nInc == x < 2 /\\ x' = x + 1\nReset == x = 2 /\\ x' = 0\nNext == Inc \\/ Reset\n====\n",
    );
    write_file(dir.path(), "CovSpec.cfg", "INIT Init\nNEXT Next\n");

    let out = check_on(
        "jit",
        dir.path(),
        &["CovSpec.tla", "CovSpec.cfg", "--coverage", "--json"],
    );
    assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
    let v = json(&out);
    let rows = v["coverage"].as_array().expect("coverage array");
    assert_eq!(rows.len(), 3, "{v:#}");
    assert_eq!(rows[0]["action"], "Init");
    assert_eq!(rows[0]["distinct"], 1);
    assert_eq!(rows[0]["generated"], 1);
    assert!(rows[0]["location"].is_string());

    let by_name: HashMap<&str, (u64, u64)> = rows
        .iter()
        .map(|r| {
            (
                r["action"].as_str().expect("action"),
                (
                    r["distinct"].as_u64().expect("distinct"),
                    r["generated"].as_u64().expect("generated"),
                ),
            )
        })
        .collect();
    assert_eq!(by_name.get("Inc"), Some(&(2, 2)), "{rows:#?}");
    assert_eq!(by_name.get("Reset"), Some(&(0, 1)), "{rows:#?}");
}

#[test]
fn java_xmlexporter_exports_sany_xml_and_matches_tla2tools() {
    let dir = tempfile::tempdir().expect("tempdir");
    let inc_dir = dir.path().join("inc");
    std::fs::create_dir(&inc_dir).expect("mkdir inc");
    write_file(
        &inc_dir,
        "Helper.tla",
        "---- MODULE Helper ----\nEXTENDS Naturals\nDouble(n) == n + n\n====\n",
    );
    let spec = write_file(
        dir.path(),
        "XmlSample.tla",
        "---- MODULE XmlSample ----\nEXTENDS Naturals, Helper\nCONSTANT N\nVARIABLE x\nASSUME N > 0\nInc(a) == Double(a) + 1\nInit == x = 0\nNext == x' = Inc(x)\nTHEOREM T == TRUE\n====\n",
    );

    // `-h` prints usage and exits 0
    let help = run_raw(
        dir.path(),
        &[
            "java",
            "-cp",
            "tla2tools.jar",
            "tla2sany.xml.XMLExporter",
            "-h",
        ],
        &[],
    );
    assert_eq!(help.status.code(), Some(0), "{}", stdout(&help));
    assert!(stdout(&help).contains("XMLExporter"));

    // Standard flags `-I`, `-o`, `-u`, `-s`, `-r`, `-t`
    let out = run_raw(
        dir.path(),
        &[
            "java",
            "-cp",
            "tla2tools.jar",
            "tla2sany.xml.XMLExporter",
            "-I",
            inc_dir.to_str().expect("utf-8"),
            "-o",
            "-u",
            "-s",
            spec.to_str().expect("utf-8"),
        ],
        &[],
    );
    let xml = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "stderr: {}", stderr(&out));
    assert!(
        xml.starts_with("<?xml version=\"1.0\" encoding=\"UTF-8\""),
        "{xml}"
    );
    assert!(xml.contains("<RootModule>XmlSample</RootModule>"), "{xml}");
    assert!(xml.contains("<uniquename>Inc</uniquename>"), "{xml}");
    assert!(xml.contains("<uniquename>Double</uniquename>"), "{xml}");
    assert!(xml.contains("<leibnizparam>"), "{xml}");
    assert!(xml.contains("<ModuleNodeRef>"), "{xml}");
    assert!(xml.contains("<TheoremDefRef>"), "{xml}");
    assert!(
        !xml.contains("<TheoremDefNodeRef>"),
        "sany.xsd names TheoremDefNode references TheoremDefRef:\n{xml}"
    );
    // Without `-r`, `<modules>` lists `<ModuleNodeRef>` for dependencies as well as root
    let after_ctx = xml.split("</context>").nth(1).unwrap_or("");
    assert!(
        after_ctx.matches("<ModuleNodeRef>").count() >= 2,
        "non-restricted XML should list dependency ModuleNodeRefs:\n{after_ctx}"
    );

    // Every `<...Ref><UID>k</UID>` must resolve to an `<entry><UID>k</UID>` in `<context>`
    let defined_uids: std::collections::HashSet<&str> = xml
        .split("<entry>")
        .skip(1)
        .filter_map(|chunk| {
            let after = chunk.split("<UID>").nth(1)?;
            Some(after.split("</UID>").next()?.trim())
        })
        .collect();
    assert!(!defined_uids.is_empty());
    for part in xml.split("Ref>").skip(1) {
        if let Some(after) = part.split("<UID>").nth(1)
            && let Some(uid) = after.split("</UID>").next()
            && !part.starts_with("\n  <")
        {
            let uid = uid.trim();
            if uid.chars().all(|c| c.is_ascii_digit()) && !uid.is_empty() {
                assert!(
                    defined_uids.contains(uid),
                    "dangling UID {uid} in XMLExporter output"
                );
            }
        }
    }

    // `-t` terse mode produces single-line XML
    let terse = run_raw(
        dir.path(),
        &[
            "java",
            "-cp",
            "tla2tools.jar",
            "tla2sany.xml.XMLExporter",
            "-I",
            inc_dir.to_str().expect("utf-8"),
            "-r",
            "-t",
            spec.to_str().expect("utf-8"),
        ],
        &[],
    );
    assert_eq!(terse.status.code(), Some(0), "{}", stderr(&terse));
    assert_eq!(stdout(&terse).lines().count(), 1);

    // Invalid syntax exits 2
    let bad = write_file(
        dir.path(),
        "Broken.tla",
        "---- MODULE Broken ----\nInit == =\n====\n",
    );
    let bad_out = run_raw(
        dir.path(),
        &[
            "java",
            "tla2sany.xml.XMLExporter",
            bad.to_str().expect("utf-8"),
        ],
        &[],
    );
    assert_eq!(bad_out.status.code(), Some(2));

    // XML 1.0-forbidden control characters (such as `\f`) are rejected with exit 7 (matching TLC)
    let ff = write_file(
        dir.path(),
        "FormFeed.tla",
        "---- MODULE FormFeed ----\nS == \"\\f\"\n====\n",
    );
    let ff_out = run_raw(
        dir.path(),
        &[
            "java",
            "tla2sany.xml.XMLExporter",
            ff.to_str().expect("utf-8"),
        ],
        &[],
    );
    assert_eq!(ff_out.status.code(), Some(7), "{}", stderr(&ff_out));

    // Literal `\r` in TLA+ strings is escaped as `&#13;` so XML 1.0 parsers preserve it
    let cr = write_file(
        dir.path(),
        "Carriage.tla",
        "---- MODULE Carriage ----\nS == \"a\\rb\"\n====\n",
    );
    let cr_out = run_raw(
        dir.path(),
        &[
            "java",
            "tla2sany.xml.XMLExporter",
            "-r",
            cr.to_str().expect("utf-8"),
        ],
        &[],
    );
    assert_eq!(cr_out.status.code(), Some(0), "{}", stderr(&cr_out));
    assert!(
        stdout(&cr_out).contains("<StringValue>a&#13;b</StringValue>"),
        "{}",
        stdout(&cr_out)
    );

    // Proof steps: ModuleNode's TheoremNodeRef must point to theorem `T`, not proof step `<1>1`
    let ps = write_file(
        dir.path(),
        "ProofSteps.tla",
        "---- MODULE ProofSteps ----\nTHEOREM T == TRUE\n<1>1. TRUE\n  OBVIOUS\n<1>2. QED\n  BY <1>1\n====\n",
    );
    let ps_out = run_raw(
        dir.path(),
        &[
            "java",
            "tla2sany.xml.XMLExporter",
            "-r",
            ps.to_str().expect("utf-8"),
        ],
        &[],
    );
    let ps_xml = stdout(&ps_out);
    assert_eq!(ps_out.status.code(), Some(0), "{}", stderr(&ps_out));
    let mod_section = ps_xml.split("<ModuleNode>").nth(1).expect("ModuleNode");
    let mod_thm_uid = mod_section
        .split("<TheoremNodeRef>")
        .nth(1)
        .and_then(|s| s.split("<UID>").nth(1))
        .and_then(|s| s.split("</UID>").next())
        .expect("ModuleNode TheoremNodeRef")
        .trim();
    let thm_entry = ps_xml
        .split("<entry>")
        .find(|e| e.contains(&format!("<UID>{mod_thm_uid}</UID>")))
        .expect("TheoremNode entry");
    assert!(
        thm_entry.contains("<steps>"),
        "ModuleNode's TheoremNodeRef should target top-level theorem T (with <steps>), got:\n{thm_entry}"
    );

    // Every `<ModuleNodeRef><UID>k</UID>` in `<context>` must resolve to a `<ModuleNode>` entry
    let entry_tag_by_uid: HashMap<&str, &str> = xml
        .split("<entry>")
        .skip(1)
        .filter_map(|chunk| {
            let uid = chunk.split("<UID>").nth(1)?.split("</UID>").next()?.trim();
            let after_uid = chunk.split("</UID>").nth(1)?;
            let tag = after_uid.split('<').nth(1)?.split('>').next()?.trim();
            Some((uid, tag))
        })
        .collect();
    for part in xml.split("<ModuleNodeRef>").skip(1) {
        let uid = part
            .split("<UID>")
            .nth(1)
            .and_then(|s| s.split("</UID>").next())
            .expect("ModuleNodeRef UID")
            .trim();
        assert_eq!(
            entry_tag_by_uid.get(uid).copied(),
            Some("ModuleNode"),
            "ModuleNodeRef UID {uid} did not target a ModuleNode"
        );
    }

    // both produce the same core symbol set
    if let Some(jar) = live_tlc::jar() {
        let tlc_xml = Command::new("java")
            .args([
                "-cp",
                jar.to_str().expect("utf-8"),
                "tla2sany.xml.XMLExporter",
                "-I",
                inc_dir.to_str().expect("utf-8"),
                "-r",
                spec.to_str().expect("utf-8"),
            ])
            .output()
            .expect("run java");
        assert!(tlc_xml.status.success(), "{tlc_xml:?}");
        let tlc_text = stdout(&tlc_xml);
        for sym in ["XmlSample", "N", "x", "Inc", "Init", "Next", "a"] {
            let tag = format!("<uniquename>{sym}</uniquename>");
            assert!(
                tlc_text.contains(&tag) && xml.contains(&tag),
                "symbol {sym} mismatch between TLC XMLExporter and warpspec XMLExporter"
            );
        }
    }
}

#[test]
fn tlc_java_time_works_at_startup_and_refuses_per_state_cleanly() {
    let dir = tempfile::tempdir().expect("tempdir");
    // Constant/ASSUME `JavaTime` works in `warpspec tlc`
    write_file(
        dir.path(),
        "StartupTime.tla",
        "---- MODULE StartupTime ----\nEXTENDS Naturals, TLC\nVARIABLE x\nASSUME JavaTime >= 0\nInit == x = 0\nNext == x' = x\n====\n",
    );
    write_file(dir.path(), "StartupTime.cfg", "INIT Init\nNEXT Next\n");
    let ok = tlc_on("jit", dir.path(), &["-workers", "1", "StartupTime"]);
    assert_eq!(ok.status.code(), Some(0), "{}", stdout(&ok));

    // Per-state `JavaTime` is refused cleanly with a diagnostic (never silently returning 0)
    write_file(
        dir.path(),
        "StateTime.tla",
        "---- MODULE StateTime ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nInv == IF x = 0 THEN JavaTime >= 0 ELSE TRUE\n====\n",
    );
    write_file(
        dir.path(),
        "StateTime.cfg",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    let refused = tlc_on("jit", dir.path(), &["-workers", "1", "StateTime"]);
    assert_eq!(refused.status.code(), Some(1), "{}", stdout(&refused));
    assert!(
        stdout(&refused).contains("JavaTime"),
        "{}",
        stdout(&refused)
    );
}
